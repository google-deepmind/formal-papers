/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SpectralSmoothness.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Orbital Fourier Kernel and Infinite-Order Spectral Smoothness

This module establishes $C^\infty$ smoothness of symmetric spectral functions
$A \mapsto h(\lambda(A))$ on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` under standard Lean axioms.

1. **Inclusion–exclusion decomposition of symmetric exponential sums**:
   Every sum $\sum_{\sigma \in S_n} \exp(2\pi i \langle \xi, x \circ \sigma \rangle)$ decomposes as
   a finite $\mathbb{C}$-linear combination of products of power-sum exponential traces
   $\sum_{l=1}^n \exp(2\pi i (w \cdot \xi) x_l)$ with integer weight vectors $w \in \mathbb{Z}^n$.
2. **Operator-exponential Duhamel calculus on $\mathcal{S}_n(\mathbb{R})$**:
   Realizing $\sum_{l=1}^n \exp(i s \lambda_l(A)) = \mathrm{tr}(\exp(i s A))$ on
   $\mathbb{C}^n$, Duhamel's integral formula yields uniform iterated Fréchet derivative bounds
   $\|D^k(A \mapsto \mathrm{tr}(\exp(i s A)))(X)\| \le C_k |s|^k$, so the symmetrized orbital
   Fourier kernel $K(\xi, A) = (n!)^{-1} \sum_{\sigma \in S_n} \exp(2\pi i \langle \xi,
   \lambda(A) \circ \sigma \rangle)$ belongs to $C^\infty(\mathbb{R}^n \times
   \mathcal{S}_n(\mathbb{R}), \mathbb{C})$ with polynomial growth $(1 + \|\xi\|)^k$ in $D_A^k K$.
3. **Compactly supported and global $C^\infty$ spectral smoothness**:
   Combining Fourier inversion with parametric differentiation under the integral sign yields
   `PaperLib.Matrix.contDiff_top_comp_selfAdjointEigenvalues_of_hasCompactSupport`, and localizing
   via `PaperLib.Matrix.exists_isometric_invariant_contDiff_hasCompactSupport_eq_nhds` yields
   global $C^\infty$ smoothness `PaperLib.Matrix.contDiff_top_comp_selfAdjointEigenvalues`.

## Main results

- `PaperLib.Matrix.contDiff_top_comp_selfAdjointEigenvalues_of_hasCompactSupport`: compactly
  supported $S_n$-invariant $C^\infty$ functions compose with `selfAdjointEigenvalues` to $C^\infty$
  maps.
- `PaperLib.Matrix.contDiff_top_comp_selfAdjointEigenvalues`: arbitrary $S_n$-invariant $C^\infty$
  functions compose with `selfAdjointEigenvalues` to $C^\infty$ maps.

## References

- J. Sylvester, "On the differentiability of $O(n)$ invariant functions of symmetric matrices",
  *Duke Math. J.* 52(2) (1985), 475–483 (DOI: `10.1215/s0012-7094-85-05223-8`).
- M. Šilhavý, "Differentiability properties of isotropic functions", *Duke Math. J.* 104(3) (2000),
  367–373 (DOI: `10.1215/s0012-7094-00-10431-0`).
- R. Bhatia, *Matrix Analysis*, Springer, 1997 (DOI: `10.1007/978-1-4612-0653-8`).
-/

public section

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Matrix.Norms.Elementwise RealInnerProductSpace

namespace PaperLib.Matrix

/-! ### Section 1: Inclusion–Exclusion Decomposition for Symmetric Exponential Sums -/

section InclusionExclusion

private lemma list_neg_sum {α : Type*} [AddCommGroup α] (l : List α) :
    -l.sum = (l.map (-·)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_comm]

private lemma list_sum_flatMap {α β γ : Type*} [AddCommMonoid γ] (l : List α)
    (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_append, List.sum_append, ih]

private lemma finset_sum_list_sum {α β γ : Type*} [AddCommMonoid γ] (s : Finset α)
    (l : List β) (f : β → α → γ) :
    ∑ a ∈ s, (l.map fun b ↦ f b a).sum = (l.map fun b ↦ ∑ a ∈ s, f b a).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Finset.sum_add_distrib, ih]

private lemma snoc_injective {k n : ℕ} (φ' : Fin k ↪ Fin n) {l : Fin n}
    (hl : l ∉ Finset.univ.image φ') :
    Function.Injective (Fin.snoc (α := fun _ ↦ Fin n) φ' l) := by
  intro i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · intro _; rfl
  · intro hij; exfalso; rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact hl (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩)
  · intro hij; exfalso; rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
    exact hl (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩)
  · intro hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
    exact congr_arg Fin.castSucc (φ'.injective hij)

private def embSplitEquiv (k n : ℕ) :
    (Fin (k + 1) ↪ Fin n) ≃
      Σ φ' : Fin k ↪ Fin n, {l : Fin n // l ∉ Finset.univ.image φ'} where
  toFun φ := ⟨Fin.castSuccEmb.trans φ, ⟨φ (Fin.last k), by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj; exact Fin.castSucc_ne_last j (φ.injective hj)⟩⟩
  invFun p := ⟨Fin.snoc (α := fun _ ↦ Fin n) p.1 p.2.val, snoc_injective p.1 p.2.property⟩
  left_inv φ := Function.Embedding.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv p := by
    rcases p with ⟨φ', ⟨l, hl⟩⟩; dsimp only
    have h1 : Fin.castSuccEmb.trans ⟨Fin.snoc (α := fun _ ↦ Fin n) φ' l,
        snoc_injective φ' hl⟩ = φ' := Function.Embedding.ext fun i ↦ by simp
    exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [h1]).mpr (by simp))

private lemma sum_emb_succ_prod {α : Type*} [CommRing α] {k n : ℕ}
    (F : Fin (k + 1) → Fin n → α) :
    ∑ φ : Fin (k + 1) ↪ Fin n, ∏ j : Fin (k + 1), F j (φ j) =
      (∑ φ' : Fin k ↪ Fin n, ∏ j : Fin k, F j.castSucc (φ' j)) *
        (∑ l : Fin n, F (Fin.last k) l) -
      ∑ r : Fin k, ∑ φ' : Fin k ↪ Fin n,
        (∏ j : Fin k, F j.castSucc (φ' j)) * F (Fin.last k) (φ' r) := by
  have h1 : ∑ φ : Fin (k + 1) ↪ Fin n, ∏ j : Fin (k + 1), F j (φ j) =
      ∑ p : Σ φ' : Fin k ↪ Fin n, {l : Fin n // l ∉ Finset.univ.image φ'},
        (∏ j : Fin k, F j.castSucc (p.1 j)) * F (Fin.last k) p.2.val :=
    Fintype.sum_equiv (embSplitEquiv k n) _ _ fun φ ↦ by rw [Fin.prod_univ_castSucc]; rfl
  rw [h1, Fintype.sum_sigma]
  have h2 (φ' : Fin k ↪ Fin n) :
      ∑ l : {l : Fin n // l ∉ Finset.univ.image φ'},
          (∏ j : Fin k, F j.castSucc (φ' j)) * F (Fin.last k) l.val =
        (∏ j : Fin k, F j.castSucc (φ' j)) *
          ((∑ l : Fin n, F (Fin.last k) l) - ∑ r : Fin k, F (Fin.last k) (φ' r)) := by
    rw [← Finset.mul_sum]; congr 1
    have hs : ∑ l : {l : Fin n // l ∉ Finset.univ.image φ'}, F (Fin.last k) l.val =
        ∑ l ∈ Finset.univ \ Finset.univ.image φ', F (Fin.last k) l := by
      rw [← Finset.sum_coe_sort (Finset.univ \ Finset.univ.image φ')]
      exact Fintype.sum_equiv
        { toFun := fun ⟨l, hl⟩ ↦ ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl⟩⟩
          invFun := fun ⟨l, hl⟩ ↦ ⟨l, (Finset.mem_sdiff.mp hl).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hs, Finset.sum_sdiff_eq_sub (Finset.subset_univ _),
      Finset.sum_image (fun _ _ _ _ h ↦ φ'.injective h)]
  simp_rw [h2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma sum_snoc_weight {k : ℕ} (w : Fin k → ℤ) (c : ℤ) (a : Fin (k + 1) → ℝ) :
    ∑ j : Fin (k + 1), ((Fin.snoc (α := fun _ ↦ ℤ) w c j : ℤ) : ℝ) * a j =
      (∑ j : Fin k, (w j : ℝ) * a j.castSucc) + (c : ℝ) * a (Fin.last k) := by
  rw [Fin.sum_univ_castSucc]; simp

private lemma sum_weight_update {k : ℕ} (w : Fin k → ℤ) (r : Fin k) (s : ℤ)
    (a : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, (w j : ℝ) *
        (if j = r then a r.castSucc + (s : ℝ) * a (Fin.last k) else a j.castSucc) =
      ∑ j : Fin (k + 1), ((Fin.snoc (α := fun _ ↦ ℤ) w (w r * s) j : ℤ) : ℝ) * a j := by
  rw [sum_snoc_weight]
  have h1 (j : Fin k) : (w j : ℝ) *
      (if j = r then a r.castSucc + (s : ℝ) * a (Fin.last k) else a j.castSucc) =
      (w j : ℝ) * a j.castSucc +
        if j = r then (w r : ℝ) * ((s : ℝ) * a (Fin.last k)) else 0 := by
    split_ifs with h <;> [subst h; skip] <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast; ring

private lemma exists_sum_emb_decomp (Φ : ℝ → ℝ → ℂ) (pairs : List (ℚ × ℤ))
    (hmul : ∀ c d y : ℝ,
      Φ c y * Φ d y = (pairs.map fun p ↦ (p.1 : ℂ) * Φ (c + (p.2 : ℝ) * d) y).sum)
    (k n : ℕ) :
    ∃ terms : List (ℂ × List (Fin k → ℤ)),
      ∀ (a : Fin k → ℝ) (x : Fin n → ℝ),
        ∑ φ : Fin k ↪ Fin n, ∏ j : Fin k, Φ (a j) (x (φ j)) =
          (terms.map fun t ↦ t.1 *
            (t.2.map fun w ↦ ∑ l : Fin n,
              Φ (∑ j : Fin k, (w j : ℝ) * a j) (x l)).prod).sum := by
  induction k with
  | zero =>
    refine ⟨[(1, [])], fun a x ↦ ?_⟩
    have : Unique (Fin 0 ↪ Fin n) :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩, uniq := fun φ ↦ by ext i; exact i.elim0 }
    simp
  | succ k ih =>
    obtain ⟨terms, hterms⟩ := ih
    let liftW (w : Fin k → ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) w 0
    let lastW : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) 0 1
    let mergeW (r : Fin k) (s : ℤ) (w : Fin k → ℤ) : Fin (k + 1) → ℤ :=
      Fin.snoc (α := fun _ ↦ ℤ) w (w r * s)
    let firstTerms := terms.map fun t ↦ (t.1, lastW :: t.2.map liftW)
    let mergeTerms := (List.finRange k).flatMap fun r ↦ pairs.flatMap fun p ↦
      terms.map fun t ↦ (-((p.1 : ℂ) * t.1), t.2.map (mergeW r p.2))
    refine ⟨firstTerms ++ mergeTerms, fun a x ↦ ?_⟩
    let eval (ts : List (ℂ × List (Fin (k + 1) → ℤ))) : ℂ :=
      (ts.map fun t ↦ t.1 * (t.2.map fun w ↦ ∑ l : Fin n,
        Φ (∑ j : Fin (k + 1), (w j : ℝ) * a j) (x l)).prod).sum
    change _ = eval (firstTerms ++ mergeTerms)
    rw [sum_emb_succ_prod (fun j l ↦ Φ (a j) (x l))]
    have hmerge_prod (r : Fin k) (φ' : Fin k ↪ Fin n) :
        (∏ j : Fin k, Φ (a j.castSucc) (x (φ' j))) * Φ (a (Fin.last k)) (x (φ' r)) =
        (pairs.map fun p ↦ (p.1 : ℂ) * ∏ j : Fin k,
          Φ (if j = r then a r.castSucc + (p.2 : ℝ) * a (Fin.last k) else a j.castSucc)
            (x (φ' j))).sum := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), mul_right_comm, hmul,
        ← List.sum_map_mul_right]
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      rw [mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]; simp only [ite_true]; congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hfirst_eval : (∑ φ' : Fin k ↪ Fin n, ∏ j : Fin k, Φ (a j.castSucc) (x (φ' j))) *
        (∑ l : Fin n, Φ (a (Fin.last k)) (x l)) = eval firstTerms := by
      rw [hterms (fun j ↦ a j.castSucc) x, ← List.sum_map_mul_right]
      simp only [eval, firstTerms, List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
      congr 1; refine List.map_congr_left fun t _ ↦ ?_
      simp_rw [show ∑ j : Fin (k + 1), (lastW j : ℝ) * a j = a (Fin.last k) by
        simp [lastW, sum_snoc_weight],
        show ∀ w : Fin k → ℤ, ∑ j : Fin (k + 1), (liftW w j : ℝ) * a j =
          ∑ j : Fin k, (w j : ℝ) * a j.castSucc from fun w ↦ by simp [liftW, sum_snoc_weight]]
      ring
    have hmerge_eval : -(∑ r : Fin k, ∑ φ' : Fin k ↪ Fin n,
        (∏ j : Fin k, Φ (a j.castSucc) (x (φ' j))) * Φ (a (Fin.last k)) (x (φ' r))) =
        eval mergeTerms := by
      simp_rw [hmerge_prod]; dsimp only [eval]
      rw [list_sum_flatMap, ← Fin.sum_univ_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [list_sum_flatMap, finset_sum_list_sum, list_neg_sum, List.map_map]
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      simp only [Function.comp_def, ← Finset.mul_sum]
      rw [hterms (fun j ↦ if j = r then a r.castSucc + (p.2 : ℝ) * a (Fin.last k)
            else a j.castSucc) x,
        ← List.sum_map_mul_left, list_neg_sum, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ ↦ ?_
      simp only [Function.comp_def, List.map_map]
      have heq : (t.2.map fun w ↦ ∑ l : Fin n, Φ (∑ j : Fin k, (w j : ℝ) *
            (if j = r then a r.castSucc + (p.2 : ℝ) * a (Fin.last k) else a j.castSucc))
            (x l)).prod =
          (t.2.map fun w ↦ ∑ l : Fin n,
            Φ (∑ j : Fin (k + 1), (mergeW r p.2 w j : ℝ) * a j) (x l)).prod := by
        congr 1; refine List.map_congr_left fun w _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1; simpa [mergeW] using sum_weight_update w r p.2 a
      rw [heq]; ring
    rw [sub_eq_add_neg, hfirst_eval, hmerge_eval]; simp [eval]

private noncomputable def fourierExp (c y : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * (c * y)) * Complex.I)

private lemma exists_exp_sum_emb_decomp (n : ℕ) :
    ∃ terms : List (ℂ × List (Fin n → ℤ)),
      ∀ (a x : Fin n → ℝ),
        ∑ φ : Fin n ↪ Fin n, ∏ j : Fin n, fourierExp (a j) (x (φ j)) =
          (terms.map fun t ↦ t.1 * (t.2.map fun w ↦ ∑ l : Fin n,
            fourierExp (∑ j : Fin n, (w j : ℝ) * a j) (x l)).prod).sum :=
  exists_sum_emb_decomp fourierExp [(1, 1)] (fun c d y ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one,
      one_mul, Int.cast_one, fourierExp, ← Complex.exp_add]
    congr 1; push_cast; ring) n n

private noncomputable def permActEuc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

private lemma permActEuc_ofLp {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : (permActEuc σ x).ofLp j = x.ofLp (σ.symm j) := rfl

private noncomputable def permEquivEmb (n : ℕ) : Equiv.Perm (Fin n) ≃ (Fin n ↪ Fin n) where
  toFun σ := σ⁻¹.toEmbedding
  invFun φ := (Equiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.injective))⁻¹
  left_inv σ := by ext i; simp
  right_inv φ := by ext i; simp

private lemma sum_perm_fourierExp_eq_sum_emb {n : ℕ} (ξ x : EuclideanSpace ℝ (Fin n)) :
    ∑ σ : Equiv.Perm (Fin n),
        Complex.exp (↑(2 * Real.pi * ⟪ξ, permActEuc σ x⟫_ℝ) * Complex.I) =
      ∑ φ : Fin n ↪ Fin n, ∏ j : Fin n, fourierExp (ξ.ofLp j) (x.ofLp (φ j)) := by
  refine Fintype.sum_equiv (permEquivEmb n) _ _ fun σ ↦ ?_
  have hinner : ⟪ξ, permActEuc σ x⟫_ℝ = ∑ j : Fin n, ξ.ofLp j * x.ofLp (σ.symm j) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [permActEuc_ofLp, mul_comm]
  rw [hinner, Finset.mul_sum]; simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

end InclusionExclusion

/-! ### Section 2: Operator Exponential, Duhamel's Formula, and Iterated Derivative Bounds -/

section OperatorExponential

private noncomputable def matToOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap A.toEuclideanLin

private lemma matToOp_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (matToOp A v).ofLp i = ∑ j : Fin n, A i j * v.ofLp j := rfl

private lemma matToOp_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matToOp (A * B) = matToOp A * matToOp B := by
  ext v i; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, matToOp_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma matToOp_one (n : ℕ) : matToOp (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext v i; simp [matToOp_apply, Matrix.one_apply, ContinuousLinearMap.one_def]

private lemma matToOp_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matToOp (A + B) = matToOp A + matToOp B := by
  ext v i; simp [matToOp_apply, add_mul, Finset.sum_add_distrib]

private lemma matToOp_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matToOp (c • A) = c • matToOp A := by
  ext v i; simp [matToOp_apply, mul_assoc, ← Finset.mul_sum]

private noncomputable def opTraceCLM (n : ℕ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ∑ j : Fin n, (T (EuclideanSpace.single j (1 : ℂ))).ofLp j
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, Complex.real_smul] }
    (n : ℝ) fun T ↦
      calc ‖∑ j : Fin n, (T (EuclideanSpace.single j (1 : ℂ))).ofLp j‖
          ≤ ∑ j : Fin n, ‖(T (EuclideanSpace.single j (1 : ℂ))).ofLp j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ‖T (EuclideanSpace.single j (1 : ℂ))‖ :=
            Finset.sum_le_sum fun j _ ↦ PiLp.norm_apply_le _ j
        _ ≤ ∑ _j : Fin n, ‖T‖ * ‖EuclideanSpace.single _j (1 : ℂ)‖ :=
            Finset.sum_le_sum fun j _ ↦ T.le_opNorm _
        _ = (n : ℝ) * ‖T‖ := by simp [PiLp.norm_single]

private lemma opTraceCLM_matToOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    opTraceCLM n (matToOp A) = A.trace := by
  simp only [opTraceCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matToOp_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private noncomputable def symPart {n : ℕ} (Z : Fin n × Fin n → ℝ) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.of fun i j ↦ (2 : ℝ)⁻¹ * (Z (i, j) + Z (j, i)), isSelfAdjoint_iff.mpr <| by
    ext i j; simp [add_comm]⟩

private lemma coe_symPart_of_selfAdjoint {n : ℕ}
    (X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (symPart (fun p : Fin n × Fin n ↦ (X : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) :
      Matrix (Fin n) (Fin n) ℝ) = X := by
  have hX : (X : Matrix (Fin n) (Fin n) ℝ)ᵀ = X := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      isSelfAdjoint_iff.mp X.property
  ext i j
  have hij : (X : Matrix (Fin n) (Fin n) ℝ) j i = (X : Matrix (Fin n) (Fin n) ℝ) i j :=
    congr_fun₂ hX i j
  change (2 : ℝ)⁻¹ * ((X : Matrix (Fin n) (Fin n) ℝ) i j +
    (X : Matrix (Fin n) (Fin n) ℝ) j i) = (X : Matrix (Fin n) (Fin n) ℝ) i j
  rw [hij]; ring

private noncomputable def iMatOpCLM (n : ℕ) :
    (Fin n × Fin n → ℝ) →L[ℝ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ Complex.I • matToOp ((symPart Z : Matrix (Fin n) (Fin n) ℝ).map
        Complex.ofReal)
      map_add' := fun X Y ↦ by
        have h : (symPart (X + Y) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
            (symPart X : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal +
              (symPart Y : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal := by
          ext i j; simp [symPart]; ring
        rw [h, matToOp_add, smul_add]
      map_smul' := fun r X ↦ by
        change Complex.I • matToOp ((symPart (r • X) : Matrix (Fin n) (Fin n) ℝ).map
          Complex.ofReal) =
          r • (Complex.I • matToOp ((symPart X : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal))
        have h : (symPart (r • X) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
            (r : ℂ) • (symPart X : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal := by
          ext i j; simp [symPart]; ring
        rw [h, matToOp_smul, smul_smul, mul_comm, ← smul_smul, Complex.coe_smul] }

private noncomputable def gExp {n : ℕ} (Y : Fin n × Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  NormedSpace.exp (iMatOpCLM n Y)

private lemma contDiff_gExp (n : ℕ) : ContDiff ℝ ∞ (gExp (n := n)) :=
  (contDiff_iff_contDiffAt.mpr fun A ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt).comp (iMatOpCLM n).contDiff

private lemma map_ofReal_mul {k l r : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (B : Matrix (Fin l) (Fin r) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma exists_orth_diag {n : ℕ} (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      (A : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (selfAdjointEigenvalues A) * Uᵀ := by
  let hA := isHermitian_iff_isSelfAdjoint.mpr A.property
  let W : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hWWt : W * Wᵀ = 1 := by
    simpa [W, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hWtW : Wᵀ * W = 1 := by
    simpa [W, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let d := hA.eigenvalues
  let σ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ d)
  let P : Matrix (Fin n) (Fin n) ℝ := σ⁻¹.permMatrix ℝ
  have hPPt : P * Pᵀ = 1 := by
    dsimp only [P]; rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hPtP : Pᵀ * P = 1 := by
    dsimp only [P]; rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  have hPdiag : P * Matrix.diagonal (d ∘ σ) * Pᵀ = Matrix.diagonal d := by
    dsimp only [P]; rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j; simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.Perm.inv_def]
    by_cases hij : i = j <;> simp [hij]
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  have hspecR : (A : Matrix (Fin n) (Fin n) ℝ) = W * Matrix.diagonal d * Wᵀ := by
    simpa [W, star_eq_conjTranspose, Function.comp_def, Matrix.mul_assoc] using hspec
  have hWP_eq : (A : Matrix (Fin n) (Fin n) ℝ) =
      (W * P) * Matrix.diagonal (d ∘ σ) * (W * P)ᵀ := by
    rw [hspecR, ← hPdiag, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hWPtWP : (W * P)ᵀ * (W * P) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWtW, Matrix.one_mul, hPtP]
  have heig : selfAdjointEigenvalues A = d ∘ σ :=
    ((selfAdjointEigenvalues_eq_iff_charpoly_eq A (diagSelfAdjointCLM n (d ∘ σ))).mpr (by
      rw [hWP_eq, coe_diagSelfAdjointCLM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        hWPtWP, Matrix.one_mul])).trans
      (selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone
        (fun _ _ hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ d) hij))
  refine ⟨W * P, ?_, hWPtWP, by rw [heig]; exact hWP_eq⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPPt, Matrix.one_mul, hWWt]

private lemma exp_realOrth_conj_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) (v : Fin n → ℂ) :
    NormedSpace.exp (matToOp (U.map Complex.ofReal * Matrix.diagonal v * Uᵀ.map Complex.ofReal)) =
      matToOp (U.map Complex.ofReal *
        Matrix.diagonal (fun j ↦ Complex.exp (v j)) * Uᵀ.map Complex.ofReal) := by
  let Uℂ := U.map Complex.ofReal; let Utℂ := Uᵀ.map Complex.ofReal
  have h1 : Uℂ * Utℂ = 1 := by rw [← map_ofReal_mul, hU1, map_ofReal_one]
  have h2 : Utℂ * Uℂ = 1 := by rw [← map_ofReal_mul, hU2, map_ofReal_one]
  let ψL : (Fin n → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun w ↦ matToOp (Uℂ * Matrix.diagonal w * Utℂ)
      map_add' := fun w₁ w₂ ↦ by
        rw [← matToOp_add, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]; rfl
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply]; rw [← matToOp_smul, Matrix.diagonal_smul,
          Matrix.mul_smul, Matrix.smul_mul] }
  let ψ : (Fin n → ℂ) →+* (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := ψL, map_zero' := ψL.map_zero, map_add' := ψL.map_add,
      map_one' := by simp [ψL, h1, matToOp_one],
      map_mul' := fun w₁ w₂ ↦ by
        dsimp only [ψL, LinearMap.coe_mk, AddHom.coe_mk]; rw [← matToOp_mul]; congr 1
        rw [show Matrix.diagonal (w₁ * w₂) = Matrix.diagonal w₁ * Matrix.diagonal w₂ from
          (Matrix.diagonal_mul_diagonal w₁ w₂).symm]
        calc Uℂ * (Matrix.diagonal w₁ * Matrix.diagonal w₂) * Utℂ
            = Uℂ * Matrix.diagonal w₁ * (Utℂ * Uℂ) * Matrix.diagonal w₂ * Utℂ := by
              rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uℂ * Matrix.diagonal w₁ * Utℂ * (Uℂ * Matrix.diagonal w₂ * Utℂ) := by
              simp only [Matrix.mul_assoc] }
  change NormedSpace.exp (ψ v) = ψ (fun j ↦ Complex.exp (v j))
  rw [← NormedSpace.map_exp ψ (LinearMap.continuous_of_finiteDimensional ψL) v]; congr 1; ext j
  exact (NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n ↦ ℂ) j)
    (continuous_apply j) v).trans (by simp [Complex.exp_eq_exp_ℂ])

private lemma iMat_smul_diag_conj {n : ℕ} (s : ℝ) (Z : Fin n × Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hZ : (symPart Z : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal d * Uᵀ) :
    iMatOpCLM n (s • Z) = matToOp (U.map Complex.ofReal *
      Matrix.diagonal (fun j ↦ Complex.I * ↑(s * d j)) * Uᵀ.map Complex.ofReal) := by
  have hsym_smul : (symPart (s • Z) : Matrix (Fin n) (Fin n) ℝ) =
      s • (symPart Z : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [symPart]; ring
  change Complex.I • matToOp ((symPart (s • Z) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) = _
  rw [hsym_smul, ← matToOp_smul]; congr 1; ext i j
  rw [hZ]
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrk : r = k <;> simp [hrk]; ring

private lemma opTrace_gExp_smul {n : ℕ} (s : ℝ) (Z : Fin n × Fin n → ℝ) :
    opTraceCLM n (gExp (s • Z)) =
      ∑ j : Fin n, Complex.exp (↑(s * selfAdjointEigenvalues (symPart Z) j) * Complex.I) := by
  obtain ⟨U, hU1, hU2, hZ⟩ := exists_orth_diag (symPart Z)
  rw [gExp, iMat_smul_diag_conj s Z U (selfAdjointEigenvalues (symPart Z)) hZ,
    exp_realOrth_conj_diag U hU1 hU2, opTraceCLM_matToOp, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← map_ofReal_mul, hU2, map_ofReal_one, Matrix.one_mul,
    Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf

private lemma norm_matToOp_le_one_of_unitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Aᴴ * A = 1) : ‖matToOp A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  suffices ∑ i : Fin n, ‖(matToOp A v).ofLp i‖ ^ 2 = ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 from this.le
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hre, ← Complex.re_sum]; congr 1
  simp_rw [matToOp_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap : ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      star (A i j) * star (v.ofLp j) * (A i k * v.ofLp k) = ∑ j : Fin n, ∑ k : Fin n,
        (∑ i : Fin n, Aᴴ j i * A i k) * (star (v.ofLp j) * v.ofLp k) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Matrix.conjTranspose_apply]; ring
  rw [hswap]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ k : Fin n, ∑ i : Fin n, Aᴴ j i * A i k = if j = k then 1 else 0 from
    fun k ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hA j) k]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private lemma norm_gExp_le_one {n : ℕ} (Y : Fin n × Fin n → ℝ) : ‖gExp Y‖ ≤ 1 := by
  obtain ⟨U, hU1, hU2, hY⟩ := exists_orth_diag (symPart Y)
  have hspec : gExp Y = matToOp (U.map Complex.ofReal *
      Matrix.diagonal (fun j ↦ Complex.exp (Complex.I *
        ↑(1 * selfAdjointEigenvalues (symPart Y) j))) *
      Uᵀ.map Complex.ofReal) := by
    conv_lhs => rw [← one_smul ℝ Y, gExp,
      iMat_smul_diag_conj 1 Y U (selfAdjointEigenvalues (symPart Y)) hY]
    exact exp_realOrth_conj_diag U hU1 hU2 _
  rw [hspec]
  apply norm_matToOp_le_one_of_unitary
  let Uℂ := U.map Complex.ofReal
  let D := Matrix.diagonal (fun j ↦
    Complex.exp (Complex.I * ↑(1 * selfAdjointEigenvalues (symPart Y) j)))
  have hUc : Uℂᴴ = Uᵀ.map Complex.ofReal := by ext i j; simp [Uℂ, Matrix.conjTranspose_apply]
  have h1 : Uℂ * Uℂᴴ = 1 := by rw [hUc, ← map_ofReal_mul, hU1, map_ofReal_one]
  have h2 : Uℂᴴ * Uℂ = 1 := by rw [hUc, ← map_ofReal_mul, hU2, map_ofReal_one]
  have hD : Dᴴ * D = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
        RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add, one_mul]
      rw [show (-Complex.I * ↑(selfAdjointEigenvalues (symPart Y) i)) +
        (Complex.I * ↑(selfAdjointEigenvalues (symPart Y) i)) = 0 by ring, Complex.exp_zero]
    · simp [h]
  rw [show U.map Complex.ofReal * D * Uᵀ.map Complex.ofReal = Uℂ * D * Uℂᴴ by rw [hUc],
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Uℂ * (Dᴴ * Uℂᴴ) * (Uℂ * D * Uℂᴴ)
      = Uℂ * Dᴴ * (Uℂᴴ * Uℂ) * D * Uℂᴴ := by simp only [Matrix.mul_assoc]
    _ = Uℂ * (Dᴴ * D) * Uℂᴴ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, h1]

private lemma fderiv_gExp_apply {n : ℕ} (Y H : Fin n × Fin n → ℝ) :
    fderiv ℝ (gExp (n := n)) Y H =
      ∫ t in Set.Ioc (0 : ℝ) 1, gExp ((1 - t) • Y) * iMatOpCLM n H * gExp (t • Y) := by
  let A := iMatOpCLM n Y; let B := iMatOpCLM n H
  let kern (ε t : ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    gExp ((1 - t) • Y) * B * gExp (t • (Y + ε • H))
  have hdiff_line (ε : ℝ) :
      gExp (Y + ε • H) - gExp Y = ε • ∫ t in (0 : ℝ)..1, kern ε t := by
    let φ (t : ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      NormedSpace.exp ((1 - t) • A) * NormedSpace.exp (t • (A + ε • B))
    have hderiv : ∀ t : ℝ, HasDerivAt φ (ε • kern ε t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((1 - u) • A))
          (-(NormedSpace.exp ((1 - t) • A) * A)) t := by
        simpa [Function.comp_def, neg_one_smul] using
          HasDerivAt.scomp t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (1 - t))
            ((hasDerivAt_id t).const_sub (1 : ℝ))
      convert h1.mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A + ε • B) t) using 1
      simp only [kern, gExp, A, B, map_add, map_smul, neg_mul, mul_add, add_mul,
        smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
    have hcont : Continuous (fun t : ℝ ↦ ε • kern ε t) := by
      have := (contDiff_gExp n).continuous; dsimp only [kern]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at hftc
    simpa [φ, gExp, A, B, map_add, map_smul, NormedSpace.exp_zero] using hftc.symm
  have hslope_eq : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ε⁻¹ • (gExp (Y + ε • H) - gExp Y) = ∫ t in Set.Ioc (0 : ℝ) 1, kern ε t := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [hdiff_line ε, smul_smul, inv_mul_cancel₀ hε, one_smul,
      intervalIntegral.integral_of_le zero_le_one]
  have htend1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (gExp (Y + ε • H) - gExp Y)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (gExp (n := n)) Y H)) := by
    have hg : HasFDerivAt (gExp (n := n)) (fderiv ℝ (gExp (n := n)) Y) (Y + (0 : ℝ) • H) := by
      simpa using ((contDiff_gExp n).differentiable (by simp) Y).hasFDerivAt
    have hl : HasDerivAt (fun u : ℝ ↦ Y + u • H) H 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add Y
    simpa only [Function.comp_apply, zero_add, zero_smul, add_zero] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hg.comp_hasDerivAt 0 hl)
  have htend2 : Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, kern ε t)
      (𝓝[≠] 0) (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, kern 0 t)) := by
    have := (contDiff_gExp n).continuous
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖B‖) (Eventually.of_forall fun ε ↦
        (by dsimp only [kern]; fun_prop : Continuous (kern ε)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun t ↦ by
        calc ‖kern ε t‖
            ≤ ‖gExp ((1 - t) • Y)‖ * ‖B‖ * ‖gExp (t • (Y + ε • H))‖ :=
              (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ 1 * ‖B‖ * 1 := by gcongr <;> exact norm_gExp_le_one _
          _ = ‖B‖ := by ring)
      (integrableOn_const (by simp))
      (Eventually.of_forall fun t ↦
        ((by dsimp only [kern]; fun_prop : Continuous (fun ε ↦ kern ε t)).tendsto 0).mono_left
          nhdsWithin_le_nhds)
  simpa only [kern, zero_smul, add_zero] using tendsto_nhds_unique (htend1.congr' hslope_eq) htend2

private noncomputable def duhamelBilin (n : ℕ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
        ((Fin n × Fin n → ℝ) →L[ℝ]
          (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
  LinearMap.mkContinuous₂
    { toFun := fun P ↦
        { toFun := fun Q ↦ LinearMap.toContinuousLinearMap
            { toFun := fun H ↦ P * iMatOpCLM n H * Q
              map_add' := fun _ _ ↦ by simp [map_add, mul_add, add_mul]
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext H v; simp [mul_add]
          map_smul' := fun _ _ ↦ by ext H v; simp }
      map_add' := fun _ _ ↦ by ext Q H v; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext Q H v; simp }
    ‖iMatOpCLM n‖ fun P Q ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦
        calc ‖P * iMatOpCLM n H * Q‖
            ≤ ‖P‖ * ‖iMatOpCLM n H‖ * ‖Q‖ :=
              (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ ‖P‖ * (‖iMatOpCLM n‖ * ‖H‖) * ‖Q‖ := by
              gcongr; exact (iMatOpCLM n).le_opNorm H
          _ = ‖iMatOpCLM n‖ * ‖P‖ * ‖Q‖ * ‖H‖ := by ring

private lemma continuous_ftaylorSeries_left
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ → E₂ → F} (hf : ContDiff ℝ ∞ f.uncurry) (x : E₁) (i : ℕ) :
    Continuous (fun y : E₂ ↦ ftaylorSeries ℝ (fun z ↦ f z y) x i) := by
  have heq : (fun y : E₂ ↦ ftaylorSeries ℝ (fun z ↦ f z y) x i) =
      fun y ↦ (iteratedFDeriv ℝ i f.uncurry (x, y)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ E₁ E₂) := by
    ext y m
    have hcomp : (fun z : E₁ ↦ f z y) =
        (fun w : E₁ × E₂ ↦ f.uncurry (w + (0, y))) ∘
          ContinuousLinearMap.inl ℝ E₁ E₂ := funext fun z ↦ by simp [uncurry]
    have hshift : ContDiff ℝ ∞ (fun w : E₁ × E₂ ↦ f.uncurry (w + (0, y))) :=
      hf.comp (contDiff_id.add contDiff_const)
    change (iteratedFDeriv ℝ i (fun z ↦ f z y) x) m = _
    rw [hcomp, (ContinuousLinearMap.inl ℝ E₁ E₂).iteratedFDeriv_comp_right hshift x (by simp),
      iteratedFDeriv_comp_add_right]; simp
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp <|
    (hf.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_const.prodMk continuous_id)

private lemma continuous_ftaylorSeries_right
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ → E₂ → F} (hf : ContDiff ℝ ∞ f.uncurry) (y : E₂) (i : ℕ) :
    Continuous (fun x : E₁ ↦ ftaylorSeries ℝ (f x) y i) :=
  continuous_ftaylorSeries_left (f := flip f) (hf.comp (contDiff_snd.prodMk contDiff_fst)) y i

private lemma norm_iteratedFDeriv_comp_smul_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (r : ℝ) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E ↦ f (r • y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (r • x)‖ * |r| ^ j := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf (x := x) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ |r| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun y ↦ by
    simp [L, norm_smul, Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, ‖L‖
      ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, |r| := by gcongr
    _ = ‖iteratedFDeriv ℝ j f (r • x)‖ * |r| ^ j := by simp [L]

private lemma exists_norm_iteratedFDeriv_gExp_le (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ Y : Fin n × Fin n → ℝ,
      ‖iteratedFDeriv ℝ j (gExp (n := n)) Y‖ ≤ C := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun j hj Y ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDeriv_zero]; exact norm_gExp_le_one Y
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    let F : (Fin n × Fin n → ℝ) → ℝ →
        ((Fin n × Fin n → ℝ) →L[ℝ]
          (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
      fun Y t ↦ duhamelBilin n (gExp ((1 - t) • Y)) (gExp (t • Y))
    have hF_smooth : ContDiff ℝ ∞ F.uncurry :=
      ((duhamelBilin n).contDiff.comp <| (contDiff_gExp n).comp <|
        (contDiff_const.sub contDiff_snd).smul contDiff_fst).clm_apply <|
        (contDiff_gExp n).comp (contDiff_snd.smul contDiff_fst)
    have hF_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i ≤ k, ∀ Y : Fin n × Fin n → ℝ,
        ‖iteratedFDeriv ℝ i (fun Z ↦ F Z t) Y‖ ≤
          ‖duhamelBilin n‖ * (2 : ℝ) ^ i * C * C := by
      intro t ht i hi Y
      have ht_le : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
      have h1t_le : |1 - t| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
      have hsmul (r : ℝ) : ContDiff ℝ ∞ (fun Z : Fin n × Fin n → ℝ ↦ r • Z) :=
        (r • ContinuousLinearMap.id ℝ (Fin n × Fin n → ℝ)).contDiff
      refine ((duhamelBilin n).norm_iteratedFDeriv_le_of_bilinear
        ((contDiff_gExp n).comp (hsmul (1 - t))) ((contDiff_gExp n).comp (hsmul t))
        Y (n := i) (by simp)).trans ?_
      have hscale (r : ℝ) (hr : |r| ≤ 1) (m : ℕ) (hm : m ≤ k) :
          ‖iteratedFDeriv ℝ m (fun Z : Fin n × Fin n → ℝ ↦ gExp (r • Z)) Y‖ ≤ C :=
        (norm_iteratedFDeriv_comp_smul_le (contDiff_gExp n) r m Y).trans <|
          (mul_le_mul (hC m hm _) (pow_le_one₀ (abs_nonneg r) hr) (by positivity) hC0).trans
            (by rw [mul_one])
      have hbin : ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) = (2 : ℝ) ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      calc ‖duhamelBilin n‖ * ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) *
            ‖iteratedFDeriv ℝ m (fun Z : Fin n × Fin n → ℝ ↦ gExp ((1 - t) • Z)) Y‖ *
            ‖iteratedFDeriv ℝ (i - m) (fun Z : Fin n × Fin n → ℝ ↦ gExp (t • Z)) Y‖
          ≤ ‖duhamelBilin n‖ *
              ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * C * C := by
            gcongr with m hm
            · exact hscale (1 - t) h1t_le m
                (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hi)
            · exact hscale t ht_le (i - m) (le_trans (Nat.sub_le i m) hi)
        _ = ‖duhamelBilin n‖ *
              ((∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) * (C * C)) := by
            rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ‖duhamelBilin n‖ * (2 : ℝ) ^ i * C * C := by rw [hbin]; ring
    have hfderiv_eq :
        fderiv ℝ (gExp (n := n)) = fun Y ↦ ∫ t in Set.Ioc (0 : ℝ) 1, F Y t := by
      funext Y; apply ContinuousLinearMap.ext; intro H; rw [fderiv_gExp_apply Y H]
      have hFi : IntegrableOn (F Y) (Set.Ioc (0 : ℝ) 1) :=
        ((hF_smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [ContinuousLinearMap.integral_apply hFi H]; rfl
    have htaylor : HasFTaylorSeriesUpToOn (k : ℕ∞ω)
        (fun Y : Fin n × Fin n → ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, F Y t)
        (fun Y i ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ftaylorSeries ℝ (fun Z ↦ F Z t) Y i)
        Set.univ :=
      hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
        (bound := fun i _ ↦ ‖duhamelBilin n‖ * (2 : ℝ) ^ i * C * C)
        (fun Y _ i _ ↦ by
          have := secondCountableTopologyEither_of_left ℝ
            ((Fin n × Fin n → ℝ) [×i]→L[ℝ] (Fin n × Fin n → ℝ) →L[ℝ]
              (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
          exact (continuous_ftaylorSeries_left hF_smooth Y i).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht Y _ i hi
            exact hF_bound t ht i (by exact_mod_cast hi) Y)
        (fun _ _ ↦ integrableOn_const (by simp))
        (Eventually.of_forall fun t ↦
          ((hF_smooth.comp (contDiff_id.prodMk (contDiff_const (c := t)))).ftaylorSeries.of_le
            (m := (k : ℕ∞ω)) (by simp)).hasFTaylorSeriesUpToOn (s := Set.univ))
    refine ⟨max C (‖duhamelBilin n‖ * (2 : ℝ) ^ k * C * C), le_trans hC0 (le_max_left _ _),
      fun j hj Y ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hj with hjk | rfl
    · exact (hC j hjk Y).trans (le_max_left _ _)
    · rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
      have heq_k := (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) le_rfl
        uniqueDiffOn_univ (mem_univ Y)).symm
      rw [iteratedFDerivWithin_univ] at heq_k; rw [heq_k]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on
          (((continuous_ftaylorSeries_left hF_smooth Y k).norm.continuousOn
            ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc
          fun t ht ↦ hF_bound t ht k le_rfl Y).trans (by simp)

private lemma exists_norm_iteratedFDeriv_trace_gExp_smul_le (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (X : Fin n × Fin n → ℝ),
      ‖iteratedFDeriv ℝ k (fun Z : Fin n × Fin n → ℝ ↦ opTraceCLM n (gExp (s • Z))) X‖ ≤
        C * |s| ^ k := by
  obtain ⟨M, _, hM⟩ := exists_norm_iteratedFDeriv_gExp_le n k
  refine ⟨‖opTraceCLM n‖ * M, by positivity, fun s X ↦ ?_⟩
  let g (Z : Fin n × Fin n → ℝ) :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := gExp (s • Z)
  have hs : ContDiff ℝ ∞ g :=
    (contDiff_gExp n).comp (s • ContinuousLinearMap.id ℝ (Fin n × Fin n → ℝ)).contDiff
  refine ((opTraceCLM n).norm_iteratedFDeriv_comp_left (hs.contDiffAt (x := X))
    (n := k) (by simp)).trans ?_
  rw [mul_assoc]; gcongr
  exact (norm_iteratedFDeriv_comp_smul_le (contDiff_gExp n) s k X).trans
    (by gcongr; exact hM k le_rfl _)

/-! ### Section 3: Polynomial Derivative Bounds on the Symmetrized Orbital Fourier Kernel -/

private def HasPolyDerivBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → E → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ ξ X, ‖iteratedFDeriv ℝ k (K ξ) X‖ ≤ C * (1 + ‖ξ‖) ^ k

private lemma exists_linearComb_listProd_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (terms : List (ℂ × List (Fin d → ℤ)))
    (factor : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → E → ℂ)
    (hfac_smooth : ∀ w, ContDiff ℝ ∞ (factor w).uncurry)
    (hfac_bound : ∀ w, HasPolyDerivBounds (factor w)) :
    let K : EuclideanSpace ℝ (Fin d) → E → ℂ := fun ξ X ↦
      (terms.map fun t ↦ t.1 * (t.2.map fun w ↦ factor w ξ X).prod).sum
    ContDiff ℝ ∞ K.uncurry ∧ HasPolyDerivBounds K := by
  have hprod : ∀ ws : List (Fin d → ℤ),
      ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × E ↦
        (ws.map fun w ↦ factor w p.1 p.2).prod) ∧
      HasPolyDerivBounds (fun ξ Z ↦ (ws.map fun w ↦ factor w ξ Z).prod) := fun ws ↦ by
    induction ws with
    | nil =>
      refine ⟨by simpa using contDiff_const, fun k ↦ ?_⟩
      cases k with
      | zero => exact ⟨1, fun _ _ ↦ by simp⟩
      | succ k => exact ⟨0, fun _ _ ↦ by simp [iteratedFDeriv_succ_const]⟩
    | cons w ws ih =>
      refine ⟨by simp only [List.map_cons, List.prod_cons]; exact (hfac_smooth w).mul ih.1,
        fun k ↦ ?_⟩
      choose Cf hCf using hfac_bound w; choose Cg hCg using ih.2
      refine ⟨∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * max (Cf i) 0 * max (Cg (k - i)) 0, fun ξ X ↦ ?_⟩
      simp only [List.map_cons, List.prod_cons]
      have h1s : ContDiff ℝ ∞ (factor w ξ) :=
        (hfac_smooth w).comp (contDiff_const.prodMk contDiff_id)
      have h2s : ContDiff ℝ ∞ (fun Z ↦ (ws.map fun w' ↦ factor w' ξ Z).prod) :=
        ih.1.comp (contDiff_const.prodMk contDiff_id)
      refine (norm_iteratedFDeriv_mul_le h1s h2s X (n := k) (by simp)).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have h1 : ‖iteratedFDeriv ℝ i (factor w ξ) X‖ ≤ max (Cf i) 0 * (1 + ‖ξ‖) ^ i :=
        (hCf i ξ X).trans (by gcongr; exact le_max_left _ _)
      have h2 : ‖iteratedFDeriv ℝ (k - i)
          (fun Z ↦ (ws.map fun w' ↦ factor w' ξ Z).prod) X‖ ≤
          max (Cg (k - i)) 0 * (1 + ‖ξ‖) ^ (k - i) :=
        (hCg (k - i) ξ X).trans (by gcongr; exact le_max_left _ _)
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (factor w ξ) X‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun Z ↦ (ws.map fun w' ↦ factor w' ξ Z).prod) X‖
          ≤ (k.choose i : ℝ) * (max (Cf i) 0 * (1 + ‖ξ‖) ^ i) *
            (max (Cg (k - i)) 0 * (1 + ‖ξ‖) ^ (k - i)) := by gcongr
        _ = (k.choose i : ℝ) * max (Cf i) 0 * max (Cg (k - i)) 0 * (1 + ‖ξ‖) ^ k := by
            have hp : (1 + ‖ξ‖) ^ i * (1 + ‖ξ‖) ^ (k - i) = (1 + ‖ξ‖) ^ k := by
              rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
            rw [← hp]; ring
  induction terms with
  | nil =>
    refine ⟨by change ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) × E ↦ (0 : ℂ))
               exact contDiff_const, fun k ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
    cases k with | zero => simp | succ k => simp
  | cons t ts ih =>
    refine ⟨by change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × E ↦
                 t.1 * (t.2.map fun w ↦ factor w p.1 p.2).prod +
                   (ts.map fun s ↦ s.1 * (s.2.map fun w ↦ factor w p.1 p.2).prod).sum)
               exact (contDiff_const.mul (hprod t.2).1).add ih.1, fun k ↦ ?_⟩
    obtain ⟨Ct, hCt⟩ := (hprod t.2).2 k; obtain ⟨Cts, hCts⟩ := ih.2 k
    refine ⟨‖t.1‖ * max Ct 0 + Cts, fun ξ X ↦ ?_⟩
    simp only [List.map_cons, List.sum_cons]
    let f₁ : E → ℂ := fun Z ↦ (t.2.map fun w ↦ factor w ξ Z).prod
    let f₂ : E → ℂ := fun Z ↦
      (ts.map fun s ↦ s.1 * (s.2.map fun w ↦ factor w ξ Z).prod).sum
    have hf₁ : ContDiff ℝ ∞ f₁ := (hprod t.2).1.comp (contDiff_const.prodMk contDiff_id)
    have hf₂ : ContDiff ℝ ∞ f₂ := ih.1.comp (contDiff_const.prodMk contDiff_id)
    change ‖iteratedFDeriv ℝ k (t.1 • f₁ + f₂) X‖ ≤ _
    rw [iteratedFDeriv_add_apply (f := t.1 • f₁) (g := f₂)
      ((hf₁.const_smul t.1).contDiffAt.of_le (by simp)) (hf₂.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hf₁.contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul]
    have h1 : ‖t.1‖ * ‖iteratedFDeriv ℝ k f₁ X‖ ≤
        ‖t.1‖ * max Ct 0 * (1 + ‖ξ‖) ^ k := by
      rw [mul_assoc]; gcongr; exact (hCt ξ X).trans (by gcongr; exact le_max_left _ _)
    linarith [hCts ξ X]

private noncomputable def weightLin (d : ℕ) (w : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ ∑ j : Fin d, (w j : ℝ) * ξ.ofLp j
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }

private lemma exists_symmKernel (n : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin n) → (Fin n × Fin n → ℝ) → ℂ,
      ContDiff ℝ ∞ K.uncurry ∧ HasPolyDerivBounds K ∧
      ∀ ξ Z, K ξ Z = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          Complex.exp (↑(2 * Real.pi *
            ⟪ξ, permActEuc σ ((EuclideanSpace.equiv (Fin n) ℝ).symm
              (selfAdjointEigenvalues (symPart Z)))⟫_ℝ) * Complex.I) := by
  obtain ⟨terms, hterms⟩ := exists_exp_sum_emb_decomp n
  let cAvg : ℂ := (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹
  let factor (w : Fin n → ℤ) (ξ : EuclideanSpace ℝ (Fin n)) (Z : Fin n × Fin n → ℝ) : ℂ :=
    opTraceCLM n (gExp ((2 * Real.pi * weightLin n w ξ) • Z))
  have hfac (w : Fin n → ℤ) :
      ContDiff ℝ ∞ (factor w).uncurry ∧ HasPolyDerivBounds (factor w) := by
    refine ⟨(opTraceCLM n).contDiff.comp <| (contDiff_gExp n).comp <|
      (contDiff_const.mul ((weightLin n w).contDiff.comp contDiff_fst)).smul contDiff_snd,
      fun k ↦ ?_⟩
    obtain ⟨C, _, hC⟩ := exists_norm_iteratedFDeriv_trace_gExp_smul_le n k
    let W : ℝ := 2 * Real.pi * ‖weightLin n w‖
    have hw_le (ξ : EuclideanSpace ℝ (Fin n)) :
        |2 * Real.pi * weightLin n w ξ| ≤ W * (1 + ‖ξ‖) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hw : |weightLin n w ξ| ≤ ‖weightLin n w‖ * ‖ξ‖ := by
        simpa [Real.norm_eq_abs] using (weightLin n w).le_opNorm ξ
      calc 2 * Real.pi * |weightLin n w ξ|
          ≤ 2 * Real.pi * (‖weightLin n w‖ * ‖ξ‖) := by gcongr
        _ ≤ W * (1 + ‖ξ‖) := by dsimp [W]; nlinarith [Real.pi_pos, norm_nonneg (weightLin n w)]
    refine ⟨C * W ^ k, fun ξ Z ↦ ?_⟩
    calc ‖iteratedFDeriv ℝ k (factor w ξ) Z‖
        ≤ C * |2 * Real.pi * weightLin n w ξ| ^ k := hC _ Z
      _ ≤ C * (W * (1 + ‖ξ‖)) ^ k := by gcongr; exact hw_le ξ
      _ = C * W ^ k * (1 + ‖ξ‖) ^ k := by rw [mul_pow]; ring
  have hbounds := exists_linearComb_listProd_bounds (terms.map fun t ↦ (cAvg * t.1, t.2)) factor
    (fun w ↦ (hfac w).1) (fun w ↦ (hfac w).2)
  refine ⟨_, hbounds.1, hbounds.2, fun ξ Z ↦ ?_⟩
  have hlhs : ((terms.map fun t ↦ (cAvg * t.1, t.2)).map fun t ↦
      t.1 * (t.2.map fun w ↦ factor w ξ Z).prod).sum =
      cAvg * (terms.map fun t ↦ t.1 * (t.2.map fun w ↦ factor w ξ Z).prod).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    exact congr_arg List.sum (List.map_congr_left fun _ _ ↦ by
      dsimp only [Function.comp_def]; rw [mul_assoc])
  rw [hlhs, sum_perm_fourierExp_eq_sum_emb]
  congr 1
  rw [hterms ξ.ofLp ((EuclideanSpace.equiv (Fin n) ℝ).symm
    (selfAdjointEigenvalues (symPart Z))).ofLp]
  refine congr_arg List.sum (List.map_congr_left fun t _ ↦ ?_)
  congr 1; refine congr_arg List.prod (List.map_congr_left fun w _ ↦ ?_)
  simp only [factor, opTrace_gExp_smul, weightLin, fourierExp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  change ↑(2 * Real.pi * (∑ j : Fin n, (w j : ℝ) * ξ.ofLp j) *
      selfAdjointEigenvalues (symPart Z) l) * Complex.I =
    ↑(2 * Real.pi * ((∑ j : Fin n, (w j : ℝ) * ξ.ofLp j) *
      selfAdjointEigenvalues (symPart Z) l)) * Complex.I
  ring_nf

end OperatorExponential

/-! ### Section 4: Fourier Inversion and $C^\infty$ Spectral Smoothness -/

section FourierTransfer

private lemma contDiff_re_integral_of_kernel_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {N : ℕ∞} {K : EuclideanSpace ℝ (Fin d) → E → ℂ}
    (hK_smooth : ContDiff ℝ ∞ K.uncurry) (hK_bound : HasPolyDerivBounds K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ_meas : AEStronglyMeasurable ψ)
    (hψ_int : ∀ k : ℕ, (k : ℕ∞) ≤ N →
      Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ k * ‖ψ ξ‖)) :
    ContDiff ℝ N (fun X ↦ (∫ ξ, ψ ξ * K ξ X).re) := by
  suffices hC : ContDiff ℝ N (fun X ↦ ∫ ξ, ψ ξ * K ξ X) from Complex.reCLM.contDiff.comp hC
  choose CK hCK using hK_bound
  have htaylor : HasFTaylorSeriesUpToOn (N : ℕ∞ω) (fun X : E ↦ ∫ ξ, ψ ξ * K ξ X)
      (fun X i ↦ ∫ ξ, ψ ξ • ftaylorSeries ℝ (K ξ) X i) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
      (bound := fun i ξ ↦ max (CK i) 0 * ((1 + ‖ξ‖) ^ i * ‖ψ ξ‖))
      (fun X _ i _ ↦ hψ_meas.smul
        (continuous_ftaylorSeries_right hK_smooth X i).aestronglyMeasurable)
      (Eventually.of_forall fun ξ X _ i _ ↦ by
        rw [norm_smul]
        calc ‖ψ ξ‖ * ‖ftaylorSeries ℝ (K ξ) X i‖
            ≤ ‖ψ ξ‖ * (max (CK i) 0 * (1 + ‖ξ‖) ^ i) := by
              gcongr; exact (hCK i ξ X).trans (by gcongr; exact le_max_left _ _)
          _ = max (CK i) 0 * ((1 + ‖ξ‖) ^ i * ‖ψ ξ‖) := by ring)
      (fun i hi ↦ (hψ_int i (by exact_mod_cast hi)).const_mul _)
      (Eventually.of_forall fun ξ ↦ ?_)
    have hKξ : ContDiff ℝ ∞ (K ξ) := hK_smooth.comp (contDiff_const.prodMk contDiff_id)
    have ht := (((contDiff_const (c := ψ ξ)).mul hKξ).ftaylorSeries.of_le
      (by simp : (N : ℕ∞ω) ≤ ∞)).hasFTaylorSeriesUpToOn (s := Set.univ)
    have hser : ftaylorSeries ℝ (fun Z ↦ ψ ξ * K ξ Z) =
        fun X i ↦ ψ ξ • ftaylorSeries ℝ (K ξ) X i := by
      ext X i m; change (iteratedFDeriv ℝ i (ψ ξ • K ξ) X) m = _
      rw [iteratedFDeriv_const_smul_apply (hKξ.contDiffAt.of_le (by simp))]; rfl
    rwa [hser] at ht
  exact contDiffOn_univ.mp htaylor.contDiffOn

private lemma integrable_pow_mul_fourier_of_compactSupport
    {d k : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_supp : HasCompactSupport g)
    (hg_diff : ContDiff ℝ
      (k + (volume : Measure (EuclideanSpace ℝ (Fin d))).integrablePower : ℕ) g) :
    let gC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
    Integrable gC ∧ Integrable (𝓕 gC) ∧ AEStronglyMeasurable (𝓕 gC) ∧
      ∀ j ≤ k, Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ j * ‖𝓕 gC ξ‖) := by
  intro gC
  let d₀ : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin d))).integrablePower
  have hgC_supp : HasCompactSupport gC := hg_supp.comp_left Complex.ofReal_zero
  have hgC_diff : ContDiff ℝ ((k + d₀ : ℕ) : ℕ∞) gC :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  have hgC_int : Integrable gC := hgC_diff.continuous.integrable_of_hasCompactSupport hgC_supp
  have hderiv_int (p q : ℕ) (hq : q ≤ k + d₀) :
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ‖v‖ ^ p * ‖iteratedFDeriv ℝ q gC v‖) :=
    ((continuous_norm.pow p).mul (hgC_diff.continuous_iteratedFDeriv (by exact_mod_cast hq)).norm
      ).integrable_of_hasCompactSupport ((hgC_supp.iteratedFDeriv q).norm.mul_left)
  have hbound (m : ℕ) (hm : m ≤ k + d₀) :
      ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ m * ‖𝓕 gC ξ‖ ≤ C :=
    ⟨(2 * Real.pi) ^ 0 * (2 * 0 + 2) ^ m *
      ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 gC v‖, fun ξ ↦ by
      simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero] using
        Real.pow_mul_norm_iteratedFDeriv_fourier_le (V := EuclideanSpace ℝ (Fin d)) (f := gC)
          (K := (⊤ : ℕ∞)) (N := ((k + d₀ : ℕ) : ℕ∞)) hgC_diff
          (fun p q _ hq ↦ hderiv_int p q (by exact_mod_cast hq))
          (k := 0) (n := m) (by simp) (by exact_mod_cast hm) ξ⟩
  have hf_cont : Continuous (𝓕 gC) :=
    (Real.contDiff_fourier (V := EuclideanSpace ℝ (Fin d)) (f := gC) (N := 0) fun m hm ↦ by
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hm)
      simpa using hgC_int.norm).continuous
  have hpow_int (j : ℕ) (hj : j ≤ k) :
      Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖𝓕 gC ξ‖) := by
    obtain ⟨C₁, hC₁⟩ := hbound 0 (Nat.zero_le _)
    obtain ⟨C₂, hC₂⟩ := hbound (j + d₀) (Nat.add_le_add_right hj d₀)
    exact integrable_of_le_of_pow_mul_le (fun ξ ↦ by simpa using hC₁ ξ) hC₂
      hf_cont.aestronglyMeasurable
  have hF_int : Integrable (𝓕 gC) :=
    (hpow_int 0 (Nat.zero_le k)).mono hf_cont.aestronglyMeasurable (Eventually.of_forall (by simp))
  refine ⟨hgC_int, hF_int, hf_cont.aestronglyMeasurable, fun j hj ↦ ?_⟩
  refine ((hF_int.norm.add (hpow_int j hj)).const_mul ((2 : ℝ) ^ j)).mono'
    (((continuous_const.add continuous_norm).pow j).mul hf_cont.norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖ξ‖) ^ j ≤ (2 : ℝ) ^ j * (1 + ‖ξ‖ ^ j) := by
    rcases le_total (1 : ℝ) ‖ξ‖ with h | h
    · calc (1 + ‖ξ‖) ^ j ≤ (2 * ‖ξ‖) ^ j := by gcongr; linarith
        _ = (2 : ℝ) ^ j * ‖ξ‖ ^ j := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ j * (1 + ‖ξ‖ ^ j) := by gcongr; linarith
    · calc (1 + ‖ξ‖) ^ j ≤ (2 : ℝ) ^ j := by gcongr; linarith
        _ ≤ (2 : ℝ) ^ j * (1 + ‖ξ‖ ^ j) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg ξ) j])
  calc (1 + ‖ξ‖) ^ j * ‖𝓕 gC ξ‖
      ≤ ((2 : ℝ) ^ j * (1 + ‖ξ‖ ^ j)) * ‖𝓕 gC ξ‖ := by gcongr
    _ = (2 : ℝ) ^ j * (‖𝓕 gC ξ‖ + ‖ξ‖ ^ j * ‖𝓕 gC ξ‖) := by ring

private noncomputable def toFlatSelfAdjointCLM (n : ℕ) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Fin n × Fin n → ℝ) where
  toFun A p := (A : Matrix (Fin n) (Fin n) ℝ) p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun p ↦
    (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtypeVal)

/-- **Compactly supported $C^\infty$ symmetric spectral smoothness**: for every $n \in \mathbb{N}$
and every $S_n$-invariant $h \in C^\infty_c(\mathbb{R}^n, \mathbb{R})$, the spectral composition
`h ∘ selfAdjointEigenvalues` belongs to $C^\infty(\mathcal{S}_n(\mathbb{R}), \mathbb{R})$. -/
theorem contDiff_top_comp_selfAdjointEigenvalues_of_hasCompactSupport {n : ℕ}
    {h : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x)
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) :
    ContDiff ℝ ∞ (h ∘ selfAdjointEigenvalues (n := n)) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let g : EuclideanSpace ℝ (Fin n) → ℝ := h ∘ e
  let φ : (Fin n × Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun Z ↦
    e.symm (selfAdjointEigenvalues (symPart Z))
  have hg_diff : ContDiff ℝ ∞ g := hh.comp e.contDiff
  have hg_supp : HasCompactSupport g := hsupp.comp_homeomorph e.toHomeomorph
  have hsym (x : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin n)) :
      g (permActEuc σ x) = g x := h_perm σ.symm (e x)
  obtain ⟨K, hK_smooth, hK_bound, hK_eq⟩ := exists_symmKernel n
  have hmat : ContDiff ℝ ∞ (g ∘ φ) := by
    rw [contDiff_infty]; intro k
    let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
    obtain ⟨hgC_int, hF_int, hF_meas, hF_pow⟩ :=
      integrable_pow_mul_fourier_of_compactSupport (k := k) hg_supp (hg_diff.of_le (by simp))
    have hgC_cont : Continuous gC := Complex.continuous_ofReal.comp hg_diff.continuous
    have hrep : g ∘ φ = fun Z ↦ (∫ ξ, 𝓕 gC ξ * K ξ Z).re := by
      ext Z
      have hinv (x : EuclideanSpace ℝ (Fin n)) : gC x =
          ∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) * 𝓕 gC ξ := by
        have h := congr_fun (hgC_cont.fourierInv_fourier_eq hgC_int hF_int) x
        rw [Real.fourierInv_eq'] at h; simpa [smul_eq_mul] using h.symm
      have havg : gC (φ Z) = ∫ ξ, 𝓕 gC ξ * K ξ Z := by
        have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        have h1 : gC (φ Z) = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin n), gC (permActEuc σ (φ Z)) := by
          rw [show ∑ σ : Equiv.Perm (Fin n), gC (permActEuc σ (φ Z)) =
            (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * gC (φ Z) by
            simp [gC, hsym], inv_mul_cancel_left₀ hcard]
        rw [h1]; simp_rw [hinv]
        have hint_σ (σ : Equiv.Perm (Fin n)) : Integrable (fun ξ ↦
            Complex.exp (↑(2 * Real.pi * ⟪ξ, permActEuc σ (φ Z)⟫_ℝ) * Complex.I) * 𝓕 gC ξ) :=
          hF_int.norm.mono'
            ((by fun_prop : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
              Complex.exp (↑(2 * Real.pi * ⟪ξ, permActEuc σ (φ Z)⟫_ℝ) * Complex.I))
              ).aestronglyMeasurable.mul hF_meas)
            (Eventually.of_forall fun ξ ↦ by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
        rw [← integral_finsetSum _ (fun σ _ ↦ hint_σ σ), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [φ]
        rw [hK_eq ξ Z, ← Finset.sum_mul]; ring
      change (gC (φ Z)).re = _; rw [havg]
    rw [hrep]
    exact contDiff_re_integral_of_kernel_bounds hK_smooth hK_bound hF_meas
      (fun j hj ↦ hF_pow j (by exact_mod_cast hj))
  have hcomp_eq : h ∘ selfAdjointEigenvalues (n := n) = (g ∘ φ) ∘ toFlatSelfAdjointCLM n := by
    ext A; simp only [Function.comp_apply, g, φ, toFlatSelfAdjointCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, e.apply_symm_apply]
    congr 2; exact Subtype.ext (coe_symPart_of_selfAdjoint A).symm
  rw [hcomp_eq]
  exact hmat.comp (toFlatSelfAdjointCLM n).contDiff

/-- **Global $C^\infty$ symmetric spectral smoothness**: for every $n \in \mathbb{N}$ and every
$S_n$-invariant $h \in C^\infty(\mathbb{R}^n, \mathbb{R})$, the spectral composition
`h ∘ selfAdjointEigenvalues` belongs to $C^\infty(\mathcal{S}_n(\mathbb{R}), \mathbb{R})$. -/
theorem contDiff_top_comp_selfAdjointEigenvalues {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x)
    (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (h ∘ selfAdjointEigenvalues (n := n)) := by
  rw [contDiff_iff_contDiffAt]; intro A₀
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  obtain ⟨gExt₀, hinv₀, hdiff₀, hsupp₀, heq₀⟩ :=
    exists_isometric_invariant_contDiff_hasCompactSupport_eq_nhds permActEuc
      (fun x ↦ by ext i; rfl) (fun _ _ x ↦ by ext i; rfl)
      (x₀ := e.symm (selfAdjointEigenvalues A₀)) (g := h ∘ e) (p := (⊤ : ℕ∞))
      ⟨Set.univ, Filter.univ_mem, (hh.comp e.contDiff).contDiffOn⟩
      (Eventually.of_forall fun x σ _ ↦ h_perm σ.symm (e x))
  let hExt : (Fin n → ℝ) → ℝ := gExt₀ ∘ e.symm
  have hhExt_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : hExt (x ∘ σ) = hExt x := by
    have hperm_eq : e.symm (x ∘ σ) = permActEuc σ.symm (e.symm x) := by
      ext i; simp [e, permActEuc_ofLp]
    dsimp only [hExt, Function.comp_apply]; rw [hperm_eq]; exact hinv₀ σ.symm (e.symm x)
  have hhExt_diff : ContDiff ℝ ∞ hExt := hdiff₀.comp e.symm.contDiff
  have hhExt_supp : HasCompactSupport hExt := hsupp₀.comp_homeomorph e.symm.toHomeomorph
  have hev_pi : hExt =ᶠ[𝓝 (selfAdjointEigenvalues A₀)] h :=
    Filter.Eventually.mono ((e.symm.continuous.tendsto (selfAdjointEigenvalues A₀)).eventually heq₀)
      fun x hx ↦ by simpa [hExt, Function.comp_apply, e.apply_symm_apply] using hx
  have hev : hExt ∘ selfAdjointEigenvalues =ᶠ[𝓝 A₀] h ∘ selfAdjointEigenvalues :=
    Filter.Eventually.mono ((continuous_selfAdjointEigenvalues.tendsto A₀).eventually hev_pi)
      fun _ hA ↦ hA
  exact (contDiff_top_comp_selfAdjointEigenvalues_of_hasCompactSupport hhExt_perm hhExt_diff
    hhExt_supp).contDiffAt.congr_of_eventuallyEq hev.symm

end FourierTransfer

end PaperLib.Matrix

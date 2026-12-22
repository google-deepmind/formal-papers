module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.Analysis.Matrix.PosDef

/-!
# Optimal Experimental Design: Discrete Designs and Information Matrices

This module develops foundational Layer 3 theory for approximate experimental designs with finite
support and Fisher information matrices (using `PaperLib.Analysis.Matrix.LogDet` for the
concavity and differential calculus of `log det` on positive-definite matrices):

1. **Elementary information matrices and finite-support approximate designs**:
   `ProbabilityTheory.DiscreteDesign` bundles a finitely supported probability distribution on an
   arbitrary space $\mathcal{X}$ with exact finite support, set-mass functional, Dirac designs,
   convex combinations, empirical designs $\xi_n = n^{-1} \sum_{i=1}^n \delta_{x_i}$, and a
   canonical probability-measure coercion `DiscreteDesign.toMeasure`.
2. **Design information matrices and spanning criterion**:
   The rank-one elementary information matrix `elemInfoMatrix` and design information matrix
   `infoMatrix` satisfy the Wynn rank-one update, the spanning criterion for positive definiteness,
   and compactness existence of a uniformly positive-definite empirical starting design.

## Main declarations

* `ProbabilityTheory.elemInfoMatrix`, `ProbabilityTheory.DiscreteDesign`,
  `ProbabilityTheory.DiscreteDesign.mass`, `ProbabilityTheory.DiscreteDesign.dirac`,
  `ProbabilityTheory.DiscreteDesign.mix`, `ProbabilityTheory.DiscreteDesign.empirical`,
  `ProbabilityTheory.DiscreteDesign.toMeasure`, `ProbabilityTheory.infoMatrix`.
* `ProbabilityTheory.infoMatrix_posDef_iff_span_eq_top`,
  `ProbabilityTheory.exists_empirical_infoMatrix_posDef_of_compact`.

## References

* Douglas P. Wiens, *A Note on Minimax Robustness of Designs Against Correlated or
  Heteroscedastic Responses*, arXiv:2310.00445 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Elementary Information Matrices and Finite-Support Approximate Designs -/

namespace ProbabilityTheory

section ElemInfoMatrix

variable {ι : Type*}

/-- The rank-one elementary Fisher information matrix `v vᵀ` of a regression vector `v : ι → ℝ`. -/
def elemInfoMatrix (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.vecMulVec v v

theorem elemInfoMatrix_def (v : ι → ℝ) : elemInfoMatrix v = Matrix.vecMulVec v v := rfl

@[simp, grind =]
theorem elemInfoMatrix_apply (v : ι → ℝ) (i j : ι) : elemInfoMatrix v i j = v i * v j := rfl

@[simp]
theorem elemInfoMatrix_zero : elemInfoMatrix (0 : ι → ℝ) = 0 := by ext i j; simp [elemInfoMatrix]

@[simp]
theorem elemInfoMatrix_smul (c : ℝ) (v : ι → ℝ) :
    elemInfoMatrix (c • v) = (c ^ 2) • elemInfoMatrix v := by
  ext i j; simp only [elemInfoMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
  ring

theorem elemInfoMatrix_transpose (v : ι → ℝ) : (elemInfoMatrix v)ᵀ = elemInfoMatrix v := by
  ext i j; simp [elemInfoMatrix_apply, mul_comm]

theorem elemInfoMatrix_isHermitian (v : ι → ℝ) : (elemInfoMatrix v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact elemInfoMatrix_transpose v

theorem elemInfoMatrix_posSemidef [Finite ι] (v : ι → ℝ) : (elemInfoMatrix v).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa [elemInfoMatrix] using Matrix.posSemidef_vecMulVec_self_star v

theorem elemInfoMatrix_mulVec [Fintype ι] (v w : ι → ℝ) :
    elemInfoMatrix v *ᵥ w = (v ⬝ᵥ w) • v := by
  ext i; simp [elemInfoMatrix, Matrix.vecMulVec_mulVec, smul_eq_mul, mul_comm]

theorem dotProduct_elemInfoMatrix_mulVec [Fintype ι] (v w : ι → ℝ) :
    w ⬝ᵥ (elemInfoMatrix v *ᵥ w) = (w ⬝ᵥ v) ^ 2 := by
  rw [elemInfoMatrix_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v w, pow_two]

theorem trace_mul_elemInfoMatrix [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    Matrix.trace (A * elemInfoMatrix v) = v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, elemInfoMatrix_apply, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end ElemInfoMatrix

/-- A finitely supported probability measure (approximate experimental design) on a design space
`X`, represented by its finitely supported nonnegative weight function summing to `1`. -/
@[ext]
structure DiscreteDesign (X : Type*) where
  /-- The finitely supported weight function assigning mass `weights x ≥ 0` to `x : X`. -/
  weights : X →₀ ℝ
  /-- Every point receives nonnegative weight. -/
  nonneg : ∀ x : X, 0 ≤ weights x
  /-- The total mass over the finite support equals `1`. -/
  sum_weights : weights.sum (fun _ w ↦ w) = 1

namespace DiscreteDesign

variable {X : Type*}

instance : FunLike (DiscreteDesign X) X ℝ where
  coe ξ := ξ.weights
  coe_injective ξ₁ ξ₂ h := by ext x; exact congrFun h x

theorem coe_eq_weights (ξ : DiscreteDesign X) : (ξ : X → ℝ) = ξ.weights := rfl

@[grind =] theorem apply_eq (ξ : DiscreteDesign X) (x : X) : ξ x = ξ.weights x := rfl

/-- The finite support of a discrete design `ξ`. -/
def support (ξ : DiscreteDesign X) : Finset X := ξ.weights.support

theorem support_def (ξ : DiscreteDesign X) : ξ.support = ξ.weights.support := rfl

@[simp, grind =] theorem mem_support_iff (ξ : DiscreteDesign X) {x : X} :
    x ∈ ξ.support ↔ ξ x ≠ 0 := Finsupp.mem_support_iff

theorem apply_nonneg (ξ : DiscreteDesign X) (x : X) : 0 ≤ ξ x := ξ.nonneg x

theorem apply_pos_of_mem_support (ξ : DiscreteDesign X) {x : X} (hx : x ∈ ξ.support) : 0 < ξ x :=
  lt_of_le_of_ne (ξ.apply_nonneg x) ((ξ.mem_support_iff.mp hx).symm)

theorem sum_support_eq_one (ξ : DiscreteDesign X) : ∑ x ∈ ξ.support, ξ x = 1 := ξ.sum_weights

theorem support_nonempty (ξ : DiscreteDesign X) : ξ.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := ξ.sum_support_eq_one; rw [h, Finset.sum_empty] at h1; norm_num at h1

theorem apply_le_one (ξ : DiscreteDesign X) (x : X) : ξ x ≤ 1 := by
  by_cases hx : x ∈ ξ.support
  · rw [← ξ.sum_support_eq_one]; exact Finset.single_le_sum (fun y _ ↦ ξ.apply_nonneg y) hx
  · have hx0 : ξ x = 0 := by simpa [mem_support_iff] using hx
    linarith

/-- The mass assigned by a discrete design `ξ` to an arbitrary subset `S ⊆ X`. -/
noncomputable def mass (ξ : DiscreteDesign X) (S : Set X) : ℝ := by
  classical exact ∑ x ∈ ξ.support, if x ∈ S then ξ x else 0

theorem mass_def (ξ : DiscreteDesign X) (S : Set X) :
    ξ.mass S = ∑ x ∈ ξ.support, @ite ℝ (x ∈ S) (Classical.propDecidable _) (ξ x) 0 := rfl

@[simp] theorem mass_empty (ξ : DiscreteDesign X) : ξ.mass ∅ = 0 := by classical simp [mass]

@[simp] theorem mass_univ (ξ : DiscreteDesign X) : ξ.mass Set.univ = 1 := by
  classical simpa [mass] using ξ.sum_support_eq_one

theorem mass_nonneg (ξ : DiscreteDesign X) (S : Set X) : 0 ≤ ξ.mass S := by
  classical
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ξ.apply_nonneg x; exact le_rfl]

theorem mass_le_one (ξ : DiscreteDesign X) (S : Set X) : ξ.mass S ≤ 1 := by
  classical
  rw [← ξ.sum_support_eq_one, mass]
  exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact ξ.apply_nonneg x]

theorem mass_mono (ξ : DiscreteDesign X) {S T : Set X} (hST : S ⊆ T) : ξ.mass S ≤ ξ.mass T := by
  classical
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp [hx, hST hx]
  · simp only [hx, ↓reduceIte]; split_ifs <;> [exact ξ.apply_nonneg x; exact le_rfl]

theorem mass_union_le (ξ : DiscreteDesign X) (S T : Set X) :
    ξ.mass (S ∪ T) ≤ ξ.mass S + ξ.mass T := by
  classical
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T
  · simp [hS, hT, ξ.apply_nonneg x]
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

theorem mass_compl (ξ : DiscreteDesign X) (S : Set X) : ξ.mass Sᶜ = 1 - ξ.mass S := by
  classical
  have hadd : ξ.mass S + ξ.mass Sᶜ = 1 := by
    rw [← ξ.sum_support_eq_one, mass, mass, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  linarith

theorem mass_biUnion_le {ι : Type*} (ξ : DiscreteDesign X) (s : Finset ι) (S : ι → Set X) :
    ξ.mass (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, ξ.mass (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (ξ.mass_union_le (S a) (⋃ i ∈ t, S i)).trans (add_le_add_right ih (ξ.mass (S a)))

/-- The one-point Dirac design `δ_x` concentrated at `x : X`. -/
noncomputable def dirac (x : X) : DiscreteDesign X where
  weights := Finsupp.single x 1
  nonneg y := by by_cases h : x = y <;> simp [h]
  sum_weights := by simp

theorem dirac_def (x : X) : (dirac x).weights = Finsupp.single x 1 := rfl

@[simp, grind =] theorem dirac_apply (x y : X) :
    dirac x y = @ite ℝ (x = y) (Classical.propDecidable _) 1 0 := by
  classical rw [apply_eq, dirac_def, Finsupp.single_apply]; exact if_congr eq_comm rfl rfl

theorem dirac_apply_self (x : X) : dirac x x = 1 := by
  rw [apply_eq, dirac_def, Finsupp.single_eq_same]

theorem dirac_apply_ne {x y : X} (h : x ≠ y) : dirac x y = 0 := by
  rw [apply_eq, dirac_def, Finsupp.single_eq_of_ne (Ne.symm h)]

@[simp] theorem dirac_support (x : X) : (dirac x).support = {x} := by simp [support, dirac]

@[simp] theorem dirac_mass (x : X) (S : Set X) :
    (dirac x).mass S = @ite ℝ (x ∈ S) (Classical.propDecidable _) 1 0 := by
  classical rw [mass, dirac_support, Finset.sum_singleton, dirac_apply_self]

/-- Convex combination `(1 - t) ξ₁ + t ξ₂` of two discrete designs for `t ∈ [0, 1]`. -/
noncomputable def mix (ξ₁ ξ₂ : DiscreteDesign X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DiscreteDesign X where
  weights := (1 - t) • ξ₁.weights + t • ξ₂.weights
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (ξ₁.nonneg x))
    (mul_nonneg ht0 (ξ₂.nonneg x))
  sum_weights := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, ξ₁.sum_weights, ξ₂.sum_weights]; ring

theorem mix_def (ξ₁ ξ₂ : DiscreteDesign X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (mix ξ₁ ξ₂ ht0 ht1).weights = (1 - t) • ξ₁.weights + t • ξ₂.weights := rfl

@[simp, grind =] theorem mix_apply (ξ₁ ξ₂ : DiscreteDesign X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (x : X) : mix ξ₁ ξ₂ ht0 ht1 x = (1 - t) * ξ₁ x + t * ξ₂ x := by
  rw [apply_eq, mix_def, add_apply, smul_apply, smul_apply]
  simp [smul_eq_mul, apply_eq]

theorem mix_mass (ξ₁ ξ₂ : DiscreteDesign X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (S : Set X) :
    (mix ξ₁ ξ₂ ht0 ht1).mass S = (1 - t) * ξ₁.mass S + t * ξ₂.mass S := by
  classical
  let U : Finset X := ξ₁.support ∪ ξ₂.support
  have hsub : (mix ξ₁ ξ₂ ht0 ht1).support ⊆ U := fun x hx ↦ by
    rw [mem_support_iff, mix_apply] at hx
    rw [Finset.mem_union, mem_support_iff, mem_support_iff]
    by_contra h; push Not at h; exact hx (by simp [h.1, h.2])
  have hsum_eq (η : DiscreteDesign X) (hη : η.support ⊆ U) :
      η.mass S = ∑ x ∈ U, if x ∈ S then η x else 0 :=
    Finset.sum_subset hη fun x _ hx ↦ by
      have hx0 : η x = 0 := by simpa [mem_support_iff] using hx
      simp [hx0]
  rw [hsum_eq _ hsub, hsum_eq ξ₁ Finset.subset_union_left, hsum_eq ξ₂ Finset.subset_union_right,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]; exact mix_apply ξ₁ ξ₂ ht0 ht1 x
  · simp [hx]

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → (X →₀ ℝ)) (x : X) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, ih, Finset.sum_insert hat]

private lemma finsupp_finset_sum_total {ι : Type*} (s : Finset ι) (g : ι → (X →₀ ℝ)) :
    (∑ i ∈ s, g i).sum (fun _ r ↦ r) = ∑ i ∈ s, (g i).sum (fun _ r ↦ r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finset.sum_insert hat, ih]

/-- Convex combination `∑ i ∈ s, w i • ξ i` of a finite family of discrete designs. -/
noncomputable def finsetComb {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ξ : ι → DiscreteDesign X)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) : DiscreteDesign X where
  weights := ∑ i ∈ s, w i • (ξ i).weights
  nonneg x := by
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) ((ξ i).nonneg x)
  sum_weights := by
    rw [finsupp_finset_sum_total]
    calc
      ∑ i ∈ s, (w i • (ξ i).weights).sum (fun _ r ↦ r) =
          ∑ i ∈ s, w i * ((ξ i).weights.sum (fun _ r ↦ r)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]; simp only [smul_eq_mul, ← Finsupp.mul_sum]
      _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i _ ↦ by rw [(ξ i).sum_weights, mul_one]
      _ = 1 := hw1

@[simp, grind =] theorem finsetComb_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ξ : ι → DiscreteDesign X) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (x : X) :
    finsetComb s w ξ hw0 hw1 x = ∑ i ∈ s, w i * ξ i x := by
  rw [apply_eq, finsetComb, finsupp_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, apply_eq]

/-- The uniform empirical design `n⁻¹ ∑_{i ∈ Fin n} δ_{x i}` on a nonempty tuple `x : Fin n → X`. -/
noncomputable def empiricalFin {n : ℕ} (hn : 0 < n) (x : Fin n → X) : DiscreteDesign X :=
  finsetComb Finset.univ (fun _ ↦ (n : ℝ)⁻¹) (fun i ↦ dirac (x i))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simp [Finset.card_univ, (Nat.cast_ne_zero.mpr hn.ne')])

theorem empiricalFin_apply {n : ℕ} (hn : 0 < n) (x : Fin n → X) (z : X) :
    empiricalFin hn x z = (n : ℝ)⁻¹ * ∑ i : Fin n, dirac (x i) z := by
  rw [empiricalFin, finsetComb_apply, ← Finset.mul_sum]

theorem empiricalFin_support [DecidableEq X] {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    (empiricalFin hn x).support = Finset.univ.image x := by
  ext z; rw [mem_support_iff, empiricalFin_apply, Finset.mem_image]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun hz ↦ ?_, fun ⟨i, _, hi⟩ ↦ ?_⟩
  · by_contra h; push Not at h; apply hz
    rw [Finset.sum_eq_zero fun i _ ↦ dirac_apply_ne (h i (Finset.mem_univ i)), mul_zero]
  · subst hi
    have h1 : (0 : ℝ) < dirac (x i) (x i) := by rw [dirac_apply_self]; exact zero_lt_one
    exact (mul_pos (inv_pos.mpr hn_pos) (lt_of_lt_of_le h1
      (Finset.single_le_sum (fun j _ ↦ (dirac (x j)).apply_nonneg (x i)) (Finset.mem_univ i)))).ne'

/-- The empirical design `n⁻¹ ∑_{i = 1}^n δ_{x i}` of the first `n ≥ 1` points of a sequence
`x : ℕ → X` (1-indexed via `Finset.Icc 1 n`). -/
noncomputable def empirical (n : ℕ) (hn : 0 < n) (x : ℕ → X) : DiscreteDesign X :=
  finsetComb (Finset.Icc 1 n) (fun _ ↦ (n : ℝ)⁻¹) (fun i ↦ dirac (x i))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simp [Nat.card_Icc, (Nat.cast_ne_zero.mpr hn.ne')])

theorem empirical_def (n : ℕ) (hn : 0 < n) (x : ℕ → X) :
    (empirical n hn x).weights = ∑ i ∈ Finset.Icc 1 n, (n : ℝ)⁻¹ • (dirac (x i)).weights := rfl

theorem empirical_apply (n : ℕ) (hn : 0 < n) (x : ℕ → X) (z : X) :
    empirical n hn x z = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, dirac (x i) z := by
  rw [empirical, finsetComb_apply, ← Finset.mul_sum]

theorem empirical_support [DecidableEq X] (n : ℕ) (hn : 0 < n) (x : ℕ → X) :
    (empirical n hn x).support = (Finset.Icc 1 n).image x := by
  ext z; rw [mem_support_iff, empirical_apply, Finset.mem_image]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun hz ↦ ?_, fun ⟨i, hi, hix⟩ ↦ ?_⟩
  · by_contra h; push Not at h; apply hz
    rw [Finset.sum_eq_zero fun i hi ↦ dirac_apply_ne (h i hi), mul_zero]
  · subst hix
    have h1 : (0 : ℝ) < dirac (x i) (x i) := by rw [dirac_apply_self]; exact zero_lt_one
    exact (mul_pos (inv_pos.mpr hn_pos) (lt_of_lt_of_le h1
      (Finset.single_le_sum (fun j _ ↦ (dirac (x j)).apply_nonneg (x i)) hi))).ne'

/-- One-step Wynn update identity for empirical designs:
`ξ_{n+1} = (n / (n + 1)) ξ_n + (1 / (n + 1)) δ_{x_{n+1}}`. -/
theorem empirical_succ (n : ℕ) (hn : 0 < n) (x : ℕ → X) :
    empirical (n + 1) (Nat.succ_pos n) x =
      mix (empirical n hn x) (dirac (x (n + 1)))
        (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))) := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  rw [empirical_apply, mix_apply, empirical_apply]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast; field_simp; ring

theorem empirical_succ_mass (n : ℕ) (hn : 0 < n) (x : ℕ → X) (S : Set X) :
    (empirical (n + 1) (Nat.succ_pos n) x).mass S =
      ((n : ℝ) / (n + 1 : ℝ)) * (empirical n hn x).mass S +
        (1 / (n + 1 : ℝ)) * (dirac (x (n + 1))).mass S := by
  rw [empirical_succ n hn x, mix_mass]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ) / ((n : ℝ) + 1) by push_cast; field_simp; ring,
    show ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) by push_cast; rw [one_div]]

theorem empirical_succ_mass_of_notMem (n : ℕ) (hn : 0 < n) (x : ℕ → X) {S : Set X}
    (hx : x (n + 1) ∉ S) :
    (empirical (n + 1) (Nat.succ_pos n) x).mass S =
      ((n : ℝ) / (n + 1 : ℝ)) * (empirical n hn x).mass S := by
  rw [empirical_succ_mass n hn x S, dirac_mass]; simp [hx]

theorem empirical_succ_mass_le (n : ℕ) (hn : 0 < n) (x : ℕ → X) (S : Set X) :
    (empirical (n + 1) (Nat.succ_pos n) x).mass S ≤
      (empirical n hn x).mass S + 1 / (n + 1 : ℝ) := by
  rw [empirical_succ_mass n hn x S]
  exact add_le_add
    (mul_le_of_le_one_left ((empirical n hn x).mass_nonneg S)
      ((div_le_one (by positivity)).mpr (by linarith)))
    (mul_le_of_le_one_right (by positivity) ((dirac (x (n + 1))).mass_le_one S))

/-- The canonical probability measure `∑ x ∈ ξ.support, ENNReal.ofReal (ξ x) • δ_x` associated to
a discrete design `ξ` on any measurable space `X`. -/
noncomputable def toMeasure [MeasurableSpace X] (ξ : DiscreteDesign X) : MeasureTheory.Measure X :=
  ∑ x ∈ ξ.support, ENNReal.ofReal (ξ x) • MeasureTheory.Measure.dirac x

theorem toMeasure_def [MeasurableSpace X] (ξ : DiscreteDesign X) :
    ξ.toMeasure = ∑ x ∈ ξ.support, ENNReal.ofReal (ξ x) • MeasureTheory.Measure.dirac x := rfl

private lemma measure_finset_sum_apply [MeasurableSpace X] {ι : Type*} (s : Finset ι)
    (μ : ι → MeasureTheory.Measure X) (S : Set X) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert hat]

theorem toMeasure_apply_eq [MeasurableSpace X] [MeasurableSingletonClass X]
    (ξ : DiscreteDesign X) (S : Set X) :
    ξ.toMeasure S = ENNReal.ofReal (ξ.mass S) := by
  classical
  rw [toMeasure, measure_finset_sum_apply]
  have hterm : ∀ x ∈ ξ.support,
      (ENNReal.ofReal (ξ x) • MeasureTheory.Measure.dirac x) S =
        ENNReal.ofReal (if x ∈ S then ξ x else 0) := fun x _ ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply]
    by_cases hx : x ∈ S <;> simp [hx]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · exact fun x _ ↦ by split_ifs <;> [exact ξ.apply_nonneg x; exact le_rfl]

instance isProbabilityMeasure_toMeasure [MeasurableSpace X] (ξ : DiscreteDesign X) :
    MeasureTheory.IsProbabilityMeasure ξ.toMeasure := by
  refine ⟨?_⟩
  rw [toMeasure, measure_finset_sum_apply]
  have hterm : ∀ x ∈ ξ.support,
      (ENNReal.ofReal (ξ x) • MeasureTheory.Measure.dirac x) Set.univ = ENNReal.ofReal (ξ x) :=
    fun x _ ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ ξ.apply_nonneg x),
    ξ.sum_support_eq_one, ENNReal.ofReal_one]

@[simp] theorem toMeasure_real_apply [MeasurableSpace X] [MeasurableSingletonClass X]
    (ξ : DiscreteDesign X) (S : Set X) : ξ.toMeasure.real S = ξ.mass S := by
  rw [MeasureTheory.measureReal_def, toMeasure_apply_eq, ENNReal.toReal_ofReal (ξ.mass_nonneg S)]

theorem integral_toMeasure [MeasurableSpace X] [MeasurableSingletonClass X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ξ : DiscreteDesign X) (g : X → E) :
    ∫ x, g x ∂ξ.toMeasure = ∑ x ∈ ξ.support, ξ x • g x := by
  rw [toMeasure, MeasureTheory.integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun x _ ↦ by
      rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
        ENNReal.toReal_ofReal (ξ.apply_nonneg x)]
  · exact fun x _ ↦
      (MeasureTheory.integrable_dirac (by simp : ‖g x‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top

end DiscreteDesign

/-! ### 2. Design Information Matrices and Spanning Criterion -/

section InfoMatrix

variable {X ι : Type*}

/-- The Fisher information matrix `∑_{x ∈ supp(ξ)} ξ(x) f(x) f(x)ᵀ` of a discrete design `ξ`
with respect to a regression-vector map `f : X → ι → ℝ`. -/
def infoMatrix (f : X → ι → ℝ) (ξ : DiscreteDesign X) : Matrix ι ι ℝ :=
  ∑ x ∈ ξ.support, ξ x • elemInfoMatrix (f x)

theorem infoMatrix_def (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    infoMatrix f ξ = ∑ x ∈ ξ.support, ξ x • elemInfoMatrix (f x) := rfl

theorem infoMatrix_eq_sum_of_support_subset (f : X → ι → ℝ) (ξ : DiscreteDesign X)
    {s : Finset X} (hs : ξ.support ⊆ s) :
    infoMatrix f ξ = ∑ x ∈ s, ξ x • elemInfoMatrix (f x) :=
  Finset.sum_subset hs fun x _ hx ↦ by
    have hx0 : ξ x = 0 := by simpa [DiscreteDesign.mem_support_iff] using hx
    simp [hx0]

@[simp] theorem infoMatrix_dirac (f : X → ι → ℝ) (x : X) :
    infoMatrix f (DiscreteDesign.dirac x) = elemInfoMatrix (f x) := by
  rw [infoMatrix, DiscreteDesign.dirac_support, Finset.sum_singleton,
    DiscreteDesign.dirac_apply_self, one_smul]

theorem infoMatrix_mix (f : X → ι → ℝ) (ξ₁ ξ₂ : DiscreteDesign X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    infoMatrix f (DiscreteDesign.mix ξ₁ ξ₂ ht0 ht1) =
      (1 - t) • infoMatrix f ξ₁ + t • infoMatrix f ξ₂ := by
  classical
  let U : Finset X := ξ₁.support ∪ ξ₂.support
  have hsub : (DiscreteDesign.mix ξ₁ ξ₂ ht0 ht1).support ⊆ U := fun x hx ↦ by
    rw [DiscreteDesign.mem_support_iff, DiscreteDesign.mix_apply] at hx
    rw [Finset.mem_union, DiscreteDesign.mem_support_iff, DiscreteDesign.mem_support_iff]
    by_contra h; push Not at h; exact hx (by simp [h.1, h.2])
  rw [infoMatrix_eq_sum_of_support_subset f _ hsub,
    infoMatrix_eq_sum_of_support_subset f ξ₁ Finset.subset_union_left,
    infoMatrix_eq_sum_of_support_subset f ξ₂ Finset.subset_union_right,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [DiscreteDesign.mix_apply, add_smul, smul_smul, smul_smul]

theorem infoMatrix_finsetComb {κ : Type*} (f : X → ι → ℝ) (s : Finset κ) (w : κ → ℝ)
    (ξ : κ → DiscreteDesign X) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    infoMatrix f (DiscreteDesign.finsetComb s w ξ hw0 hw1) =
      ∑ i ∈ s, w i • infoMatrix f (ξ i) := by
  classical
  let U : Finset X := s.biUnion fun i ↦ (ξ i).support
  have hsub : (DiscreteDesign.finsetComb s w ξ hw0 hw1).support ⊆ U := fun x hx ↦ by
    rw [DiscreteDesign.mem_support_iff, DiscreteDesign.finsetComb_apply] at hx
    by_contra hnot; apply hx
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h0 : ξ i x = 0 := by
      simpa [DiscreteDesign.mem_support_iff] using
        (fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩))
    simp [h0]
  rw [infoMatrix_eq_sum_of_support_subset f _ hsub]
  have hrhs : ∑ i ∈ s, w i • infoMatrix f (ξ i) =
      ∑ i ∈ s, ∑ x ∈ U, (w i * ξ i x) • elemInfoMatrix (f x) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [infoMatrix_eq_sum_of_support_subset f (ξ i)
        (Finset.subset_biUnion_of_mem (fun j ↦ (ξ j).support) hi), Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]
  rw [hrhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [DiscreteDesign.finsetComb_apply, Finset.sum_smul]

theorem infoMatrix_empiricalFin {n : ℕ} (hn : 0 < n) (f : X → ι → ℝ) (x : Fin n → X) :
    infoMatrix f (DiscreteDesign.empiricalFin hn x) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, elemInfoMatrix (f (x i)) := by
  rw [DiscreteDesign.empiricalFin, infoMatrix_finsetComb]; simp [Finset.smul_sum]

theorem infoMatrix_empirical (n : ℕ) (hn : 0 < n) (f : X → ι → ℝ) (x : ℕ → X) :
    infoMatrix f (DiscreteDesign.empirical n hn x) =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, elemInfoMatrix (f (x i)) := by
  rw [DiscreteDesign.empirical, infoMatrix_finsetComb]; simp [Finset.smul_sum]

/-- One-step Wynn rank-one update for empirical design information matrices:
`M(ξ_{n+1}) = (n / (n + 1)) M(ξ_n) + (1 / (n + 1)) f(x_{n+1}) f(x_{n+1})ᵀ`. -/
theorem infoMatrix_empirical_succ (n : ℕ) (hn : 0 < n) (f : X → ι → ℝ) (x : ℕ → X) :
    infoMatrix f (DiscreteDesign.empirical (n + 1) (Nat.succ_pos n) x) =
      ((n : ℝ) / (n + 1 : ℝ)) • infoMatrix f (DiscreteDesign.empirical n hn x) +
        (1 / (n + 1 : ℝ)) • elemInfoMatrix (f (x (n + 1))) := by
  rw [DiscreteDesign.empirical_succ n hn x, infoMatrix_mix, infoMatrix_dirac]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ) / ((n : ℝ) + 1) by push_cast; field_simp; ring,
    show ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) by push_cast; rw [one_div]]

theorem infoMatrix_posSemidef [Finite ι] (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (infoMatrix f ξ).PosSemidef :=
  Matrix.posSemidef_sum ξ.support fun x _ ↦
    (elemInfoMatrix_posSemidef (f x)).smul (ξ.apply_nonneg x)

theorem infoMatrix_isHermitian (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (infoMatrix f ξ).IsHermitian := by
  rw [infoMatrix, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Matrix.conjTranspose_smul, star_trivial, (elemInfoMatrix_isHermitian (f x)).eq]

theorem dotProduct_infoMatrix_mulVec [Fintype ι] (f : X → ι → ℝ) (ξ : DiscreteDesign X)
    (w : ι → ℝ) :
    w ⬝ᵥ (infoMatrix f ξ *ᵥ w) = ∑ x ∈ ξ.support, ξ x * (w ⬝ᵥ f x) ^ 2 := by
  rw [infoMatrix, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_elemInfoMatrix_mulVec]

theorem trace_mul_infoMatrix [Fintype ι] (A : Matrix ι ι ℝ) (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) :
    Matrix.trace (A * infoMatrix f ξ) = ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (A *ᵥ f x)) := by
  rw [infoMatrix, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_elemInfoMatrix]

theorem sum_quadForm_inv_infoMatrix_eq_card [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) (hpos : (infoMatrix f ξ).PosDef) :
    ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)) = Fintype.card ι := by
  rw [← trace_mul_infoMatrix, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'),
    Matrix.trace_one]

/-- **Spanning criterion for positive definiteness**: `infoMatrix f ξ` is positive definite if and
only if the regression vectors on `ξ.support` span `ι → ℝ`. -/
theorem infoMatrix_posDef_iff_span_eq_top [Finite ι] (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (infoMatrix f ξ).PosDef ↔ Submodule.span ℝ (f '' (ξ.support : Set X)) = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have horth : (∀ w : ι → ℝ, (∀ x ∈ ξ.support, w ⬝ᵥ f x = 0) → w = 0) ↔
      Submodule.span ℝ (f '' (ξ.support : Set X)) = ⊤ := by
    let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
    let S : Submodule ℝ (EuclideanSpace ℝ ι) :=
      Submodule.map e.symm.toLinearMap (Submodule.span ℝ (f '' (ξ.support : Set X)))
    have hS_iff : Submodule.span ℝ (f '' (ξ.support : Set X)) = ⊤ ↔ S = ⊤ :=
      ⟨fun htop ↦ by simp [S, htop], fun htop ↦ eq_top_iff.mpr fun v _ ↦ by
        obtain ⟨u, hu, huv⟩ := (htop ▸ Submodule.mem_top : e.symm v ∈ S)
        exact (e.symm.injective huv) ▸ hu⟩
    rw [hS_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    refine ⟨fun h w hw ↦ (WithLp.ofLp_injective 2) (h (WithLp.ofLp w) fun x hx ↦ ?_),
      fun h w hw ↦ e.symm.injective ((h (e.symm w) ?_).trans (map_zero e.symm).symm)⟩
    · have h0 := hw (e.symm (f x)) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩))
      simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h0
    · rw [Submodule.mem_orthogonal]
      rintro _ ⟨v, hv, rfl⟩
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [map_add, inner_add_left, ha, hb, add_zero]) (fun r a _ ha ↦ by
        rw [map_smul, inner_smul_left, ha, mul_zero]) hv
      rintro _ ⟨x, hx, rfl⟩
      simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hw x hx
  rw [← horth, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ w hw ↦ ?_, fun h ↦ ⟨infoMatrix_isHermitian f ξ, fun {w} hw ↦ ?_⟩⟩
  · by_contra hw0
    have hgt := hpos hw0
    simp only [star_trivial, dotProduct_infoMatrix_mulVec] at hgt
    have hzero : ∑ x ∈ ξ.support, ξ x * (w ⬝ᵥ f x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hw x hx]
    linarith
  · simp only [star_trivial, dotProduct_infoMatrix_mulVec]
    have hex : ∃ x ∈ ξ.support, w ⬝ᵥ f x ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (h w hall)
    obtain ⟨x₀, hx₀, hne⟩ := hex
    have hnn : ∀ x ∈ ξ.support, 0 ≤ ξ x * (w ⬝ᵥ f x) ^ 2 := fun x _ ↦
      mul_nonneg (ξ.apply_nonneg x) (sq_nonneg _)
    exact lt_of_lt_of_le (mul_pos (ξ.apply_pos_of_mem_support hx₀) (sq_pos_of_ne_zero hne))
      (Finset.single_le_sum hnn hx₀)

/-- Compactness existence of a uniformly positive-definite empirical starting design: if `Θ` is
compact, `f : Θ → X → (Fin p → ℝ)` is continuous in `θ` for each `x`, and `Set.range (f θ)` spans
`Fin p → ℝ` for every `θ`, then there exist `n_st > 0` and points `x : Fin n_st → X` whose
empirical design has positive-definite information matrix at every `θ : Θ`. -/
theorem exists_empirical_infoMatrix_posDef_of_compact {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {p : ℕ} [NeZero p] [Nonempty X] (f : Θ → X → (Fin p → ℝ))
    (hspan : ∀ θ : Θ, Submodule.span ℝ (Set.range (f θ)) = ⊤)
    (hcont : ∀ x : X, Continuous (fun θ : Θ ↦ f θ x)) :
    ∃ (n_st : ℕ) (hn : 0 < n_st) (x : Fin n_st → X),
      ∀ θ : Θ, (infoMatrix (f θ) (DiscreteDesign.empiricalFin hn x)).PosDef := by
  classical
  cases isEmpty_or_nonempty Θ with
  | inl hΘ => obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨1, one_pos, fun _ ↦ x₀, fun θ ↦ (hΘ.false θ).elim⟩
  | inr hΘ_ne =>
    have hcover : ∀ θ : Θ, ∃ z : Fin p → X,
        (Matrix.of fun i j : Fin p ↦ f θ (z i) j).det ≠ 0 := fun θ ↦ by
      obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range (f θ))
      have hs_top : Submodule.span ℝ (Set.range ((↑) : s → Fin p → ℝ)) = ⊤ := by
        simpa [Subtype.range_coe] using hs_span.trans (hspan θ)
      let b : Module.Basis s ℝ (Fin p → ℝ) := Module.Basis.mk hs_li (le_of_eq hs_top.symm)
      have _ : Finite s := Module.Finite.finite_basis b
      let _ : Fintype s := Fintype.ofFinite s
      have hcard : Fintype.card s = p := by
        simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm
      let e : Fin p ≃ s := (Fintype.equivFinOfCardEq hcard).symm
      choose z hz using fun i : Fin p ↦ hs_sub (e i).property
      refine ⟨z, ?_⟩
      let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ f θ (z i) j
      have hrow_li : LinearIndependent ℝ (fun i : Fin p ↦ f θ (z i)) := by
        rw [show (fun i : Fin p ↦ f θ (z i)) = (fun u : s ↦ (u : Fin p → ℝ)) ∘ e from
          funext fun i ↦ hz i]
        exact hs_li.comp e e.injective
      have hinj : Function.Injective Mᵀ.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        have hlc : ∑ i : Fin p, c i • f θ (z i) = 0 := by
          ext j
          have hcj : (Mᵀ *ᵥ c) j = 0 := congrFun hc j
          rw [show (Mᵀ *ᵥ c) j = ∑ i : Fin p, c i * f θ (z i) j by
            simp [M, Matrix.mulVec, dotProduct, mul_comm]] at hcj
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj
        exact funext (Fintype.linearIndependent_iff.mp hrow_li c hlc)
      have hdet_ne : Mᵀ.det ≠ 0 := fun h0 ↦ by
        obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        exact hc_ne (hinj ((hc_zero : Mᵀ.mulVecLin c = 0).trans (map_zero _).symm))
      simpa [Matrix.det_transpose] using hdet_ne
    choose z hz using hcover
    let U : Θ → Set Θ := fun θ ↦ {τ : Θ | (Matrix.of fun i j : Fin p ↦ f τ (z θ i) j).det ≠ 0}
    have hU_open : ∀ θ : Θ, IsOpen (U θ) := fun θ ↦
      isOpen_ne.preimage (continuous_id.matrix_det.comp
        (continuous_matrix fun i j ↦ (continuous_apply j).comp (hcont (z θ i))))
    obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun τ _ ↦ Set.mem_iUnion.mpr ⟨τ, hz τ⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨θ₀⟩ := hΘ_ne
      obtain ⟨θ, hθt, _⟩ := Set.mem_iUnion₂.mp (ht_cover (Set.mem_univ θ₀))
      exact ⟨θ, hθt⟩
    let r : ℕ := t.card
    let e_t : Fin r ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let e_prod : Fin (r * p) ≃ Fin r × Fin p := finProdFinEquiv.symm
    let x : Fin (r * p) → X := fun k ↦ z (e_t (e_prod k).1).val (e_prod k).2
    refine ⟨r * p, Nat.mul_pos (Finset.card_pos.mpr ht_ne) (NeZero.pos p), x, fun τ ↦ ?_⟩
    rw [infoMatrix_posDef_iff_span_eq_top, DiscreteDesign.empiricalFin_support]
    obtain ⟨θ, hθt, hτU⟩ := Set.mem_iUnion₂.mp (ht_cover (Set.mem_univ τ))
    let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ f τ (z θ i) j
    have hdet_ne : Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hτU
    have hinj : Function.Injective Mᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc; by_contra hc_ne
      exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hc⟩)
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) v
    have hv_eq : v = ∑ i : Fin p, c i • f τ (z θ i) := by
      ext j
      have hcj : (Mᵀ *ᵥ c) j = v j := congrFun hc j
      rw [show (Mᵀ *ᵥ c) j = ∑ i : Fin p, c i * f τ (z θ i) j by
        simp [M, Matrix.mulVec, dotProduct, mul_comm]] at hcj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj.symm
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨z θ i, ?_, rfl⟩
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨e_prod.symm (e_t.symm ⟨θ, hθt⟩, i), Finset.mem_univ _, by simp [x]⟩

end InfoMatrix

end ProbabilityTheory

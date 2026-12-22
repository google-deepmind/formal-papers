module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# Hadamard Factorization and Polynomial Hilbert-Jump Bound

This module proves the purely algebraic polynomial core of Piece B (the Hilbert-jump contradiction
preventing a constant-rank ideal-matrix stratum from meeting the boundary of a nonsingular-in-`y`
piece).

Main results:
- `Real.DegIdx`, `Real.degIdxToFinsupp`, `Real.truncPoly`, `Real.polyCoeffVec`,
  `Real.idealMatrix`: multi-indices of total degree `≤ N`, degree truncation, and the
  truncated ideal multiplication matrix.
- `Real.coeffL1`: submultiplicative `ℓ¹` coefficient norm on `MvPolynomial (Fin m) ℝ`, yielding
  immediate remainder bounds `|eval u W| ≤ coeffL1 W * ‖u‖ ^ (N + 1)` whenever `truncPoly N W = 0`
  and `‖u‖ ≤ 1`.
- `Real.hadamardFactor`: exact coordinatewise Hadamard factorization
  `f - C (eval u f) = ∑ j, (X j - C (u j)) * hadamardFactor u f j` with evaluation at `u` equal
  to `pderiv j f`.
- `Real.hadamard_cramer_det_bound`: uniform determinant bound
  `|det (J_P(u))| ≤ B_tot * ‖u‖ ^ N` for any degree-`≤ N` system `P` with bounded `ℓ¹` norm,
  small values at `u`, and a fixed bounded-below `r₀ × r₀` minor of `idealMatrix N P` whose
  `(r₀ + 1) × (r₀ + 1)` bordered minors all vanish.
-/

@[expose] public section

open scoped Matrix

namespace Real

/-! ### 1. Multi-Indices of Bounded Total Degree and Truncation -/

/-- Multi-indices in `ℕ ^ m` of total degree at most `N`. -/
abbrev DegIdx (m N : ℕ) : Type :=
  {α : Fin m → Fin (N + 1) // ∑ j : Fin m, (α j : ℕ) ≤ N}

/-- Embed a bounded-degree multi-index into `Fin m →₀ ℕ`. -/
noncomputable def degIdxToFinsupp {m N : ℕ} (α : DegIdx m N) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ (α.val j : ℕ))

lemma degIdxToFinsupp_def {m N : ℕ} (α : DegIdx m N) :
    degIdxToFinsupp α = Finsupp.equivFunOnFinite.symm (fun j ↦ (α.val j : ℕ)) := rfl

@[simp] lemma degIdxToFinsupp_apply {m N : ℕ} (α : DegIdx m N) (j : Fin m) :
    degIdxToFinsupp α j = (α.val j : ℕ) := rfl

lemma degIdxToFinsupp_injective {m N : ℕ} :
    Function.Injective (degIdxToFinsupp (m := m) (N := N)) := by
  intro α₁ α₂ h
  ext j
  have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) h
  simpa only [degIdxToFinsupp_apply] using hj

lemma sum_degIdxToFinsupp_le {m N : ℕ} (α : DegIdx m N) :
    ∑ j : Fin m, degIdxToFinsupp α j ≤ N := α.property

lemma exists_degIdxToFinsupp_of_sum_le {m N : ℕ} {β : Fin m →₀ ℕ}
    (hβ : ∑ j : Fin m, β j ≤ N) :
    ∃ α : DegIdx m N, degIdxToFinsupp α = β := by
  have hlt : ∀ j : Fin m, β j < N + 1 := fun j ↦
    Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hβ)
  refine ⟨⟨fun j ↦ ⟨β j, hlt j⟩, hβ⟩, ?_⟩
  ext j; rfl

/-- Degree-`≤ N` truncation of a multivariate polynomial in `Fin m` variables. -/
noncomputable def truncPoly {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  ∑ α : DegIdx m N, MvPolynomial.monomial (degIdxToFinsupp α) (f.coeff (degIdxToFinsupp α))

lemma truncPoly_def {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) :
    truncPoly N f =
      ∑ α : DegIdx m N,
        MvPolynomial.monomial (degIdxToFinsupp α) (f.coeff (degIdxToFinsupp α)) := rfl

lemma coeff_truncPoly {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) (β : Fin m →₀ ℕ) :
    (truncPoly N f).coeff β = if ∑ j : Fin m, β j ≤ N then f.coeff β else 0 := by
  classical
  rw [truncPoly_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hβ : ∑ j : Fin m, β j ≤ N
  · simp only [hβ, ↓reduceIte]
    obtain ⟨α₀, rfl⟩ := exists_degIdxToFinsupp_of_sum_le hβ
    rw [Finset.sum_eq_single α₀]
    · simp
    · intro α _ hne
      have hne' : degIdxToFinsupp α₀ ≠ degIdxToFinsupp α :=
        fun heq ↦ hne (degIdxToFinsupp_injective heq.symm)
      simp [hne']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hβ, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : β ≠ degIdxToFinsupp α := by
      intro heq
      apply hβ
      rw [heq]
      exact sum_degIdxToFinsupp_le α
    simp [hne]

lemma truncPoly_zero {m : ℕ} (N : ℕ) : truncPoly (m := m) N 0 = 0 := by
  ext β; simp [coeff_truncPoly]

lemma truncPoly_add {m : ℕ} (N : ℕ) (f g : MvPolynomial (Fin m) ℝ) :
    truncPoly N (f + g) = truncPoly N f + truncPoly N g := by
  ext β
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_truncPoly]
  split_ifs <;> ring

lemma truncPoly_sub {m : ℕ} (N : ℕ) (f g : MvPolynomial (Fin m) ℝ) :
    truncPoly N (f - g) = truncPoly N f - truncPoly N g := by
  ext β
  simp only [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_truncPoly]
  split_ifs <;> ring

lemma truncPoly_eq_zero_iff {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) :
    truncPoly N f = 0 ↔ ∀ β : Fin m →₀ ℕ, ∑ j : Fin m, β j ≤ N → f.coeff β = 0 := by
  constructor
  · intro h β hβ
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℝ ↦ p.coeff β) h
    simpa only [coeff_truncPoly, hβ, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
      zero_apply] using hc
  · intro h
    ext β
    simp only [coeff_truncPoly, AddMonoidAlgebra.coeff_zero, zero_apply]
    split_ifs with hβ
    · exact h β hβ
    · rfl

lemma truncPoly_mul_X_pow_succ {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) (k : Fin m) :
    truncPoly N (f * (MvPolynomial.X k) ^ (N + 1)) = 0 := by
  rw [truncPoly_eq_zero_iff]
  intro β hβ
  have hX : (MvPolynomial.X k : MvPolynomial (Fin m) ℝ) ^ (N + 1) =
      MvPolynomial.monomial (Finsupp.single k (N + 1)) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [hX, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hadd : p.1 + p.2 = β := Finset.mem_antidiagonal.mp hp
  by_cases hp2 : p.2 = Finsupp.single k (N + 1)
  · exfalso
    have hge : N + 1 ≤ β k := by
      rw [← hadd, add_apply, hp2, Finsupp.single_eq_same]
      exact Nat.le_add_left _ _
    have hle : β k ≤ ∑ j : Fin m, β j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    omega
  · simp only [MvPolynomial.coeff_monomial, hp2, ↓reduceIte, mul_zero]

/-- Vector of coefficients of `f` at multi-indices of total degree `≤ N`. -/
noncomputable def polyCoeffVec {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) : DegIdx m N → ℝ :=
  fun α ↦ f.coeff (degIdxToFinsupp α)

lemma polyCoeffVec_def {m : ℕ} (N : ℕ) (f : MvPolynomial (Fin m) ℝ) :
    polyCoeffVec N f = fun α ↦ f.coeff (degIdxToFinsupp α) := rfl

lemma truncPoly_eq_iff_polyCoeffVec_eq {m : ℕ} (N : ℕ) (f g : MvPolynomial (Fin m) ℝ) :
    truncPoly N f = truncPoly N g ↔ polyCoeffVec N f = polyCoeffVec N g := by
  constructor
  · intro h
    ext α
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℝ ↦ p.coeff (degIdxToFinsupp α)) h
    simpa only [coeff_truncPoly, sum_degIdxToFinsupp_le α, ↓reduceIte, polyCoeffVec_def] using hc
  · intro h
    ext β
    simp only [coeff_truncPoly]
    split_ifs with hβ
    · obtain ⟨α, rfl⟩ := exists_degIdxToFinsupp_of_sum_le hβ
      exact congrFun h α
    · rfl

/-- The truncated degree-`≤ N` ideal multiplication matrix for `P : Fin m → MvPolynomial (Fin m) ℝ`:
column `(γ, a)` records the degree-`≤ N` coefficients of `T^γ · P_a`. -/
noncomputable def idealMatrix {m : ℕ} (N : ℕ) (P : Fin m → MvPolynomial (Fin m) ℝ) :
    Matrix (DegIdx m N) (DegIdx m N × Fin m) ℝ :=
  Matrix.of fun α col ↦
    (MvPolynomial.monomial (degIdxToFinsupp col.1) 1 * P col.2).coeff (degIdxToFinsupp α)

lemma idealMatrix_def {m : ℕ} (N : ℕ) (P : Fin m → MvPolynomial (Fin m) ℝ) :
    idealMatrix N P = Matrix.of fun α col ↦
      (MvPolynomial.monomial (degIdxToFinsupp col.1) 1 * P col.2).coeff (degIdxToFinsupp α) := rfl

lemma idealMatrix_apply_eq {m : ℕ} (N : ℕ) (P : Fin m → MvPolynomial (Fin m) ℝ)
    (α γ : DegIdx m N) (a : Fin m) :
    idealMatrix N P α (γ, a) =
      if ∀ j : Fin m, (γ.val j : ℕ) ≤ (α.val j : ℕ) then
        (P a).coeff (degIdxToFinsupp α - degIdxToFinsupp γ)
      else 0 := by
  classical
  rw [idealMatrix_def, Matrix.of_apply, MvPolynomial.coeff_mul]
  by_cases hle : ∀ j : Fin m, (γ.val j : ℕ) ≤ (α.val j : ℕ)
  · simp only [hle]
    have hadd : degIdxToFinsupp γ + (degIdxToFinsupp α - degIdxToFinsupp γ) =
        degIdxToFinsupp α := by
      ext j
      simp only [add_apply, Finsupp.tsub_apply, degIdxToFinsupp_apply]
      exact Nat.add_sub_of_le (hle j)
    rw [Finset.sum_eq_single (degIdxToFinsupp γ, degIdxToFinsupp α - degIdxToFinsupp γ)]
    · simp
    · intro p hp hne
      by_cases hp1 : p.1 = degIdxToFinsupp γ
      · exfalso
        apply hne
        have hpadd : p.1 + p.2 = degIdxToFinsupp α := Finset.mem_antidiagonal.mp hp
        refine Prod.ext hp1 ?_
        ext j
        have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hpadd
        simp only [add_apply, hp1, Finsupp.tsub_apply] at hj ⊢
        omega
      · simp [MvPolynomial.coeff_monomial, hp1]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr hadd))
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpadd : p.1 + p.2 = degIdxToFinsupp α := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ degIdxToFinsupp γ := by
      intro heq
      apply hle
      intro j
      have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hpadd
      simp only [add_apply, heq, degIdxToFinsupp_apply] at hj
      omega
    simp [MvPolynomial.coeff_monomial, hp1]

lemma polyCoeffVec_sum_mul_eq_idealMatrix_mulVec {m : ℕ} (N : ℕ)
    (P q : Fin m → MvPolynomial (Fin m) ℝ) :
    polyCoeffVec N (∑ a : Fin m, q a * P a) =
      idealMatrix N P *ᵥ
        (fun col : DegIdx m N × Fin m ↦ (q col.2).coeff (degIdxToFinsupp col.1)) := by
  classical
  ext α
  simp only [polyCoeffVec_def, MvPolynomial.coeff_sum, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MvPolynomial.coeff_mul]
  have hterm : ∀ γ : DegIdx m N,
      idealMatrix N P α (γ, a) * (q a).coeff (degIdxToFinsupp γ) =
        if ∀ j : Fin m, (γ.val j : ℕ) ≤ (α.val j : ℕ) then
          (q a).coeff (degIdxToFinsupp γ) * (P a).coeff (degIdxToFinsupp α - degIdxToFinsupp γ)
        else 0 := fun γ ↦ by
    rw [idealMatrix_apply_eq]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij'
    (fun (γ : DegIdx m N) _ ↦ (degIdxToFinsupp γ, degIdxToFinsupp α - degIdxToFinsupp γ))
    (fun (p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ)) hp ↦
      (exists_degIdxToFinsupp_of_sum_le (m := m) (N := N) (β := p.1) (by
        have hadd := Finset.mem_antidiagonal.mp hp
        have hle : ∑ j : Fin m, p.1 j ≤ ∑ j : Fin m, degIdxToFinsupp α j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hadd
          simp only [add_apply] at hj
          omega
        exact hle.trans (sum_degIdxToFinsupp_le α))).choose)
    ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [Finset.mem_antidiagonal]
    ext j
    simp only [add_apply, Finsupp.tsub_apply, degIdxToFinsupp_apply]
    exact Nat.add_sub_of_le (hγ j)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hspec := (exists_degIdxToFinsupp_of_sum_le (m := m) (N := N) (β := p.1) (by
      have hadd := Finset.mem_antidiagonal.mp hp
      have hle : ∑ j : Fin m, p.1 j ≤ ∑ j : Fin m, degIdxToFinsupp α j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hadd
        simp only [add_apply] at hj
        omega
      exact hle.trans (sum_degIdxToFinsupp_le α))).choose_spec
    intro j
    have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) (Finset.mem_antidiagonal.mp hp)
    have hspj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hspec
    simp only [add_apply, degIdxToFinsupp_apply] at hj hspj
    omega
  · intro γ _
    apply degIdxToFinsupp_injective
    exact (exists_degIdxToFinsupp_of_sum_le
      (m := m) (N := N) (β := degIdxToFinsupp γ) (sum_degIdxToFinsupp_le γ)).choose_spec
  · intro p hp
    have hspec := (exists_degIdxToFinsupp_of_sum_le (m := m) (N := N) (β := p.1) (by
      have hadd := Finset.mem_antidiagonal.mp hp
      have hle : ∑ j : Fin m, p.1 j ≤ ∑ j : Fin m, degIdxToFinsupp α j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hadd
        simp only [add_apply] at hj
        omega
      exact hle.trans (sum_degIdxToFinsupp_le α))).choose_spec
    refine Prod.ext hspec ?_
    ext j
    have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) (Finset.mem_antidiagonal.mp hp)
    have hspj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hspec
    simp only [add_apply, Finsupp.tsub_apply] at hj hspj ⊢
    omega
  · intro γ _
    rfl

/-! ### 2. Submultiplicative `ℓ¹` Coefficient Norm on `MvPolynomial` -/

/-- The `ℓ¹` norm of the coefficients of a multivariate real polynomial. -/
noncomputable def coeffL1 {m : ℕ} (f : MvPolynomial (Fin m) ℝ) : ℝ :=
  ∑ β ∈ f.support, |f.coeff β|

lemma coeffL1_def {m : ℕ} (f : MvPolynomial (Fin m) ℝ) :
    coeffL1 f = ∑ β ∈ f.support, |f.coeff β| := rfl

lemma coeffL1_nonneg {m : ℕ} (f : MvPolynomial (Fin m) ℝ) : 0 ≤ coeffL1 f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma abs_coeff_le_coeffL1 {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (β : Fin m →₀ ℕ) :
    |f.coeff β| ≤ coeffL1 f := by
  by_cases hβ : β ∈ f.support
  · exact Finset.single_le_sum (f := fun γ ↦ |f.coeff γ|) (fun _ _ ↦ abs_nonneg _) hβ
  · have h0 : f.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
    rw [h0, abs_zero]
    exact coeffL1_nonneg f

lemma coeffL1_eq_sum_of_subset {m : ℕ} (f : MvPolynomial (Fin m) ℝ)
    {s : Finset (Fin m →₀ ℕ)} (hs : f.support ⊆ s) :
    coeffL1 f = ∑ β ∈ s, |f.coeff β| := by
  rw [coeffL1_def]
  refine Finset.sum_subset hs fun β _ hnot ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hnot, abs_zero]

@[simp] lemma coeffL1_zero {m : ℕ} : coeffL1 (0 : MvPolynomial (Fin m) ℝ) = 0 := by
  simp [coeffL1_def]

@[simp] lemma coeffL1_monomial {m : ℕ} (β : Fin m →₀ ℕ) (c : ℝ) :
    coeffL1 (MvPolynomial.monomial β c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [coeffL1_def, MvPolynomial.support_monomial, hc, ↓reduceIte,
      Finset.sum_singleton, MvPolynomial.coeff_monomial]

@[simp] lemma coeffL1_C {m : ℕ} (c : ℝ) :
    coeffL1 (MvPolynomial.C c : MvPolynomial (Fin m) ℝ) = |c| := by
  rw [MvPolynomial.C_apply, coeffL1_monomial]

@[simp] lemma coeffL1_one {m : ℕ} : coeffL1 (1 : MvPolynomial (Fin m) ℝ) = 1 := by
  have h1 : (1 : MvPolynomial (Fin m) ℝ) = MvPolynomial.C 1 := rfl
  rw [h1, coeffL1_C, abs_one]

@[simp] lemma coeffL1_X {m : ℕ} (j : Fin m) :
    coeffL1 (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) = 1 := by
  rw [MvPolynomial.X, coeffL1_monomial, abs_one]

@[simp] lemma coeffL1_neg {m : ℕ} (f : MvPolynomial (Fin m) ℝ) :
    coeffL1 (-f) = coeffL1 f := by
  rw [coeffL1_def, coeffL1_def]
  have hsupp : (-f).support = f.support := by
    ext β
    simp [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_neg]
  rw [hsupp]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_neg, neg_apply, abs_neg]

lemma coeffL1_add {m : ℕ} (f g : MvPolynomial (Fin m) ℝ) :
    coeffL1 (f + g) ≤ coeffL1 f + coeffL1 g := by
  classical
  let s := f.support ∪ g.support
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  have hfg : (f + g).support ⊆ s := MvPolynomial.support_add
  rw [coeffL1_eq_sum_of_subset (f + g) hfg, coeffL1_eq_sum_of_subset f hf,
    coeffL1_eq_sum_of_subset g hg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  exact abs_add_le _ _

lemma coeffL1_sub {m : ℕ} (f g : MvPolynomial (Fin m) ℝ) :
    coeffL1 (f - g) ≤ coeffL1 f + coeffL1 g := by
  rw [sub_eq_add_neg, ← coeffL1_neg g]
  exact coeffL1_add f (-g)

lemma coeffL1_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℝ) :
    coeffL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffL1_add _ _).trans (add_le_add le_rfl ih)

lemma coeffL1_mul {m : ℕ} (f g : MvPolynomial (Fin m) ℝ) :
    coeffL1 (f * g) ≤ coeffL1 f * coeffL1 g := by
  have hfg : f * g = ∑ α ∈ f.support, ∑ β ∈ g.support,
      MvPolynomial.monomial (α + β) (f.coeff α * g.coeff β) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hfg]
  calc coeffL1 (∑ α ∈ f.support, ∑ β ∈ g.support,
          MvPolynomial.monomial (α + β) (f.coeff α * g.coeff β))
      ≤ ∑ α ∈ f.support, coeffL1 (∑ β ∈ g.support,
          MvPolynomial.monomial (α + β) (f.coeff α * g.coeff β)) := coeffL1_sum _ _
    _ ≤ ∑ α ∈ f.support, ∑ β ∈ g.support,
          coeffL1 (MvPolynomial.monomial (α + β) (f.coeff α * g.coeff β)) :=
        Finset.sum_le_sum fun α _ ↦ coeffL1_sum _ _
    _ = ∑ α ∈ f.support, ∑ β ∈ g.support, |f.coeff α| * |g.coeff β| := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [coeffL1_monomial, abs_mul]
    _ = coeffL1 f * coeffL1 g := by
        rw [coeffL1_def, coeffL1_def, Finset.sum_mul_sum]

lemma coeffL1_pow {m : ℕ} (f : MvPolynomial (Fin m) ℝ) (k : ℕ) :
    coeffL1 (f ^ k) ≤ coeffL1 f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffL1_mul _ _).trans (mul_le_mul_of_nonneg_right ih (coeffL1_nonneg f))

lemma coeffL1_prod {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℝ) :
    coeffL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffL1_mul _ _).trans (mul_le_mul_of_nonneg_left ih (coeffL1_nonneg _))

lemma coeffL1_units_smul {m : ℕ} (ε : ℤˣ) (f : MvPolynomial (Fin m) ℝ) :
    coeffL1 (ε • f) = coeffL1 f := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp [Units.neg_smul]

lemma coeffL1_det_le {m k : ℕ} (A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℝ))
    {M : ℝ} (_hM : 0 ≤ M) (hA : ∀ i j : Fin k, coeffL1 (A i j) ≤ M) :
    coeffL1 A.det ≤ (k.factorial : ℝ) * M ^ k := by
  rw [Matrix.det_apply]
  calc coeffL1 (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), coeffL1 (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i) :=
        coeffL1_sum _ _
    _ = ∑ σ : Equiv.Perm (Fin k), coeffL1 (∏ i : Fin k, A (σ i) i) := by
        refine Finset.sum_congr rfl fun σ _ ↦ coeffL1_units_smul _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), M ^ k := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        calc coeffL1 (∏ i : Fin k, A (σ i) i)
            ≤ ∏ i : Fin k, coeffL1 (A (σ i) i) := coeffL1_prod _ _
          _ ≤ ∏ _i : Fin k, M :=
              Finset.prod_le_prod₀ (fun _ _ ↦ coeffL1_nonneg _) (fun i _ ↦ hA _ _)
          _ = M ^ k := by simp
    _ = (k.factorial : ℝ) * M ^ k := by
        simp [Fintype.card_perm]

lemma coeffL1_adjugate_le {m k : ℕ} (A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℝ))
    {M : ℝ} (hM : 1 ≤ M) (hA : ∀ i j : Fin k, coeffL1 (A i j) ≤ M) (i j : Fin k) :
    coeffL1 (A.adjugate i j) ≤ (k.factorial : ℝ) * M ^ k := by
  rw [Matrix.adjugate_apply]
  refine coeffL1_det_le _ (by linarith) fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp [Pi.single_eq_same, hM]
    · simp only [Pi.single_eq_of_ne hb, coeffL1_zero]; linarith
  · rw [Matrix.updateRow_ne ha]
    exact hA a b

lemma abs_det_le_of_entries_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j : Fin k, |A i j| ≤ M) :
    |A.det| ≤ (k.factorial : ℝ) * M ^ k := by
  let AC : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 0) ℝ) :=
    A.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 0) ℝ)
  have hdet : AC.det = MvPolynomial.C A.det :=
    (RingHom.map_det (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 0) ℝ) A).symm
  have hbound := coeffL1_det_le AC hM (fun i j ↦ by
    simp only [AC, Matrix.map_apply, coeffL1_C]
    exact hA i j)
  simpa only [hdet, coeffL1_C] using hbound

lemma abs_adjugate_le_of_entries_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {M : ℝ} (hM : 1 ≤ M) (hA : ∀ i j : Fin k, |A i j| ≤ M) (i j : Fin k) :
    |A.adjugate i j| ≤ (k.factorial : ℝ) * M ^ k := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_of_entries_le _ (by linarith) fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp [Pi.single_eq_same, hM]
    · simp only [Pi.single_eq_of_ne hb, abs_zero]; linarith
  · rw [Matrix.updateRow_ne ha]
    exact hA a b

lemma abs_eval_le_coeffL1 {m : ℕ} (f : MvPolynomial (Fin m) ℝ) {u : Fin m → ℝ}
    (hu : ‖u‖ ≤ 1) :
    |MvPolynomial.eval u f| ≤ coeffL1 f := by
  rw [MvPolynomial.eval_eq', coeffL1_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]
  have hj : |u j| ≤ 1 := (Real.norm_eq_abs (u j) ▸ norm_le_pi_norm u j).trans hu
  exact pow_le_one₀ (abs_nonneg _) hj

lemma abs_eval_le_coeffL1_mul_pow {m : ℕ} (N : ℕ) (W : MvPolynomial (Fin m) ℝ)
    (htrunc : truncPoly N W = 0) {u : Fin m → ℝ} (hu : ‖u‖ ≤ 1) :
    |MvPolynomial.eval u W| ≤ coeffL1 W * ‖u‖ ^ (N + 1) := by
  rw [MvPolynomial.eval_eq', coeffL1_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hdeg : N + 1 ≤ ∑ j : Fin m, β j := by
    by_contra hlt
    push Not at hlt
    have hle : ∑ j : Fin m, β j ≤ N := by omega
    have h0 := (truncPoly_eq_zero_iff N W).mp htrunc β hle
    exact (MvPolynomial.mem_support_iff.mp hβ) h0
  calc |∏ j : Fin m, u j ^ β j|
      = ∏ j : Fin m, |u j| ^ β j := by simp only [Finset.abs_prod, abs_pow]
    _ ≤ ∏ j : Fin m, ‖u‖ ^ β j := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (abs_nonneg _) _) fun j _ ↦ ?_
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs (u j) ▸ norm_le_pi_norm u j) _
    _ = ‖u‖ ^ (∑ j : Fin m, β j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ‖u‖ ^ (N + 1) := pow_le_pow_of_le_one (norm_nonneg u) hu hdeg

/-! ### 3. Coordinatewise Hadamard Factorization -/

lemma mul_geom_sum_sub {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    (x - y) * ∑ t ∈ Finset.range k, x ^ t * y ^ (k - 1 - t) = x ^ k - y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ t ∈ Finset.range k, x ^ t * y ^ (k - t) =
        y * ∑ t ∈ Finset.range k, x ^ t * y ^ (k - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := Finset.mem_range.mp ht
      have hexp : k - t = (k - 1 - t) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (x - y) y, mul_assoc, ih]
    ring

/-- Coordinatewise Hadamard quotient for a single monomial `T^β` at basepoint `u`. -/
noncomputable def monoHadamard {m : ℕ} (u : Fin m → ℝ) (β : Fin m →₀ ℕ) (j : Fin m) :
    MvPolynomial (Fin m) ℝ :=
  (∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
      else if j < i then MvPolynomial.X i ^ β i else 1) *
    (∑ t ∈ Finset.range (β j), MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (β j - 1 - t))

lemma monoHadamard_def {m : ℕ} (u : Fin m → ℝ) (β : Fin m →₀ ℕ) (j : Fin m) :
    monoHadamard u β j =
      (∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
          else if j < i then MvPolynomial.X i ^ β i else 1) *
        (∑ t ∈ Finset.range (β j),
          MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (β j - 1 - t)) := rfl

lemma sum_sub_mul_monoHadamard {m : ℕ} (u : Fin m → ℝ) (β : Fin m →₀ ℕ) :
    ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) * monoHadamard u β j =
      MvPolynomial.monomial β 1 -
        MvPolynomial.C (MvPolynomial.eval u (MvPolynomial.monomial β 1)) := by
  let H : Fin (m + 1) → MvPolynomial (Fin m) ℝ := fun k ↦
    ∏ i : Fin m, (if (i : ℕ) < (k : ℕ) then MvPolynomial.C (u i) else MvPolynomial.X i) ^ β i
  have hstep : ∀ j : Fin m,
      (MvPolynomial.X j - MvPolynomial.C (u j)) * monoHadamard u β j =
        H j.castSucc - H j.succ := by
    intro j
    rw [monoHadamard_def]
    have hmul : (MvPolynomial.X j - MvPolynomial.C (u j)) *
        ((∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
            else if j < i then MvPolynomial.X i ^ β i else 1) *
          (∑ t ∈ Finset.range (β j),
            MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (β j - 1 - t))) =
        (∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
            else if j < i then MvPolynomial.X i ^ β i else 1) *
          (MvPolynomial.X j ^ β j - MvPolynomial.C (u j) ^ β j) := by
      rw [← mul_assoc, mul_comm (MvPolynomial.X j - MvPolynomial.C (u j)), mul_assoc,
        mul_geom_sum_sub]
    rw [hmul, mul_sub]
    have hleft : (∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
          else if j < i then MvPolynomial.X i ^ β i else 1) * MvPolynomial.X j ^ β j =
        H j.castSucc := by
      dsimp only [H]
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      have hfac_j : (if (j : ℕ) < (j.castSucc : ℕ) then MvPolynomial.C (u j)
          else MvPolynomial.X j) ^ β j = MvPolynomial.X j ^ β j := by simp
      rw [hfac_j]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have h1 : (if j < j then MvPolynomial.C (u j) ^ β j
          else if j < j then MvPolynomial.X j ^ β j else (1 : MvPolynomial (Fin m) ℝ)) = 1 := by
        simp
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : (i : ℕ) < (j.castSucc : ℕ) := hlt
        simp only [hlt', hlt, ↓reduceIte]
      · have hnotlt : ¬ (i < j) := not_lt_of_gt hgt
        have hnotlt' : ¬ ((i : ℕ) < (j.castSucc : ℕ)) := not_lt_of_gt hgt
        simp only [hnotlt', hnotlt, hgt, ↓reduceIte]
    have hright : (∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
          else if j < i then MvPolynomial.X i ^ β i else 1) * MvPolynomial.C (u j) ^ β j =
        H j.succ := by
      dsimp only [H]
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      have hfac_j : (if (j : ℕ) < (j.succ : ℕ) then MvPolynomial.C (u j)
          else MvPolynomial.X j) ^ β j = MvPolynomial.C (u j) ^ β j := by simp
      rw [hfac_j]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have h1 : (if j < j then MvPolynomial.C (u j) ^ β j
          else if j < j then MvPolynomial.X j ^ β j else (1 : MvPolynomial (Fin m) ℝ)) = 1 := by
        simp
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : (i : ℕ) < (j.succ : ℕ) := by
          rw [Fin.val_succ]
          exact Nat.lt_succ_of_lt hlt
        simp only [hlt', hlt, ↓reduceIte]
      · have hnotlt : ¬ (i < j) := not_lt_of_gt hgt
        have hnotlt' : ¬ ((i : ℕ) < (j.succ : ℕ)) := by
          rw [Fin.val_succ]
          have : (j : ℕ) < (i : ℕ) := hgt
          omega
        simp only [hnotlt', hnotlt, hgt, ↓reduceIte]
    rw [hleft, hright]
  have htele : ∀ k : ℕ, (hk : k ≤ m) →
      ∑ j : Fin k, (H ⟨j.val, by omega⟩ - H ⟨j.val + 1, by omega⟩) =
        H 0 - H ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  have hsum_eq : ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) * monoHadamard u β j =
      H 0 - H (Fin.last m) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j]
    exact htele m le_rfl
  rw [hsum_eq]
  have hH0 : H 0 = MvPolynomial.monomial β 1 := by
    dsimp only [H]
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
    have h0 : β i = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0]
  have hHm : H (Fin.last m) = MvPolynomial.C (MvPolynomial.eval u (MvPolynomial.monomial β 1)) := by
    dsimp only [H]
    have hlt : ∀ i : Fin m, (i : ℕ) < (Fin.last m : ℕ) := fun i ↦ i.isLt
    simp only [hlt, ↓reduceIte]
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, map_prod]
    simp_rw [map_pow]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
    have h0 : β i = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0]
  rw [hH0, hHm]

lemma eval_monoHadamard {m : ℕ} (u : Fin m → ℝ) (β : Fin m →₀ ℕ) (j : Fin m) :
    MvPolynomial.eval u (monoHadamard u β j) =
      MvPolynomial.eval u (MvPolynomial.pderiv j (MvPolynomial.monomial β 1)) := by
  rw [monoHadamard_def, map_mul, map_prod, map_sum, MvPolynomial.pderiv_monomial, one_mul,
    MvPolynomial.eval_monomial]
  have hgeom : ∑ t ∈ Finset.range (β j),
      MvPolynomial.eval u (MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (β j - 1 - t)) =
      (β j : ℝ) * u j ^ (β j - 1) := by
    cases hbj : β j with
    | zero => simp
    | succ k =>
      have hterm : ∀ t ∈ Finset.range (k + 1),
          MvPolynomial.eval u (MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (k + 1 - 1 - t)) =
            u j ^ k := fun t ht ↦ by
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        simp only [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, ← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp
  rw [hgeom]
  have hprod : ∏ i : Fin m, MvPolynomial.eval u
      (if i < j then MvPolynomial.C (u i) ^ β i
        else if j < i then MvPolynomial.X i ^ β i else 1) =
      ∏ i ∈ Finset.univ.erase j, u i ^ β i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj1 : MvPolynomial.eval u
        (if j < j then MvPolynomial.C (u j) ^ β j
          else if j < j then MvPolynomial.X j ^ β j else (1 : MvPolynomial (Fin m) ℝ)) = 1 := by
      simp
    rw [hj1, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt]
    · have hnotlt : ¬ (i < j) := not_lt_of_gt hgt
      simp [hnotlt, hgt]
  rw [hprod]
  have hfp : (β - Finsupp.single j 1).prod (fun i k ↦ u i ^ k) =
      u j ^ (β j - 1) * ∏ i ∈ Finset.univ.erase j, u i ^ β i := by
    let γ : Fin m →₀ ℕ := β - Finsupp.single j 1
    change γ.prod (fun i k ↦ u i ^ k) = _
    rw [Finsupp.prod]
    have hsub : γ.support ⊆ Finset.univ := Finset.subset_univ _
    have hall : ∏ i ∈ γ.support, u i ^ γ i = ∏ i : Fin m, u i ^ γ i := by
      refine Finset.prod_subset hsub fun i _ hnot ↦ ?_
      have h0 : γ i = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [h0]
    rw [hall, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [γ, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [Finsupp.single_eq_of_ne hne]
  rw [hfp]
  ring

lemma coeffL1_monoHadamard_le {m : ℕ} {u : Fin m → ℝ} (hu : ‖u‖ ≤ 1)
    (β : Fin m →₀ ℕ) (j : Fin m) :
    coeffL1 (monoHadamard u β j) ≤ (β j : ℝ) := by
  rw [monoHadamard_def]
  have h1 : coeffL1 (∏ i : Fin m, if i < j then MvPolynomial.C (u i) ^ β i
      else if j < i then MvPolynomial.X i ^ β i else 1) ≤ 1 := by
    refine (coeffL1_prod _ _).trans ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ coeffL1_nonneg _) fun i _ ↦ ?_
    split_ifs
    · refine (coeffL1_pow _ _).trans ?_
      rw [coeffL1_C]
      exact pow_le_one₀ (abs_nonneg _) ((Real.norm_eq_abs (u i) ▸ norm_le_pi_norm u i).trans hu)
    · refine (coeffL1_pow _ _).trans ?_
      simp
    · simp
  have h2 : coeffL1 (∑ t ∈ Finset.range (β j),
      MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (β j - 1 - t)) ≤ (β j : ℝ) := by
    refine (coeffL1_sum _ _).trans ?_
    calc ∑ t ∈ Finset.range (β j),
            coeffL1 (MvPolynomial.X j ^ t * MvPolynomial.C (u j) ^ (β j - 1 - t))
        ≤ ∑ _t ∈ Finset.range (β j), (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          refine (coeffL1_mul _ _).trans ?_
          have ha : coeffL1 (MvPolynomial.X j ^ t : MvPolynomial (Fin m) ℝ) ≤ 1 := by
            refine (coeffL1_pow _ _).trans ?_; simp
          have hb :
              coeffL1 (MvPolynomial.C (u j) ^ (β j - 1 - t) : MvPolynomial (Fin m) ℝ) ≤ 1 := by
            refine (coeffL1_pow _ _).trans ?_
            rw [coeffL1_C]
            exact pow_le_one₀ (abs_nonneg _)
              ((Real.norm_eq_abs (u j) ▸ norm_le_pi_norm u j).trans hu)
          calc coeffL1 (MvPolynomial.X j ^ t : MvPolynomial (Fin m) ℝ) *
                  coeffL1 (MvPolynomial.C (u j) ^ (β j - 1 - t) : MvPolynomial (Fin m) ℝ)
              ≤ 1 * 1 := mul_le_mul ha hb (coeffL1_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (β j : ℝ) := by simp
  calc coeffL1 _ ≤ _ * _ := coeffL1_mul _ _
    _ ≤ 1 * (β j : ℝ) := mul_le_mul h1 h2 (coeffL1_nonneg _) zero_le_one
    _ = (β j : ℝ) := one_mul _

/-- Coordinatewise Hadamard quotient for an arbitrary polynomial `f` at basepoint `u`. -/
noncomputable def hadamardFactor {m : ℕ} (u : Fin m → ℝ) (f : MvPolynomial (Fin m) ℝ)
    (j : Fin m) : MvPolynomial (Fin m) ℝ :=
  ∑ β ∈ f.support, MvPolynomial.C (f.coeff β) * monoHadamard u β j

lemma hadamardFactor_def {m : ℕ} (u : Fin m → ℝ) (f : MvPolynomial (Fin m) ℝ) (j : Fin m) :
    hadamardFactor u f j = ∑ β ∈ f.support, MvPolynomial.C (f.coeff β) * monoHadamard u β j := rfl

lemma sum_sub_mul_hadamardFactor {m : ℕ} (u : Fin m → ℝ) (f : MvPolynomial (Fin m) ℝ) :
    ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) * hadamardFactor u f j =
      f - MvPolynomial.C (MvPolynomial.eval u f) := by
  simp_rw [hadamardFactor_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ β ∈ f.support,
      ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) *
          (MvPolynomial.C (f.coeff β) * monoHadamard u β j) =
        MvPolynomial.monomial β (f.coeff β) -
          MvPolynomial.C (MvPolynomial.eval u (MvPolynomial.monomial β (f.coeff β))) := by
    intro β _
    have hpull : ∀ j : Fin m,
        (MvPolynomial.X j - MvPolynomial.C (u j)) *
            (MvPolynomial.C (f.coeff β) * monoHadamard u β j) =
          MvPolynomial.C (f.coeff β) *
            ((MvPolynomial.X j - MvPolynomial.C (u j)) * monoHadamard u β j) := fun j ↦ by ring
    simp_rw [hpull, ← Finset.mul_sum, sum_sub_mul_monoHadamard, mul_sub]
    have h1 : (MvPolynomial.C (f.coeff β) : MvPolynomial (Fin m) ℝ) * MvPolynomial.monomial β 1 =
        MvPolynomial.monomial β (f.coeff β) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have h2 : (MvPolynomial.C (f.coeff β) : MvPolynomial (Fin m) ℝ) *
        MvPolynomial.C (MvPolynomial.eval u (MvPolynomial.monomial β 1)) =
        MvPolynomial.C (MvPolynomial.eval u (MvPolynomial.monomial β (f.coeff β))) := by
      rw [← map_mul, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← f.as_sum, ← map_sum, ← map_sum,
    ← f.as_sum]

lemma eval_hadamardFactor {m : ℕ} (u : Fin m → ℝ) (f : MvPolynomial (Fin m) ℝ) (j : Fin m) :
    MvPolynomial.eval u (hadamardFactor u f j) =
      MvPolynomial.eval u (MvPolynomial.pderiv j f) := by
  rw [hadamardFactor_def, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, eval_monoHadamard]
  have h1 : MvPolynomial.monomial β (f.coeff β) =
      MvPolynomial.C (f.coeff β) * MvPolynomial.monomial β 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, Derivation.leibniz]
  simp only [MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, MvPolynomial.eval_C]

lemma coeffL1_hadamardFactor_le {m : ℕ} (N : ℕ) {u : Fin m → ℝ} (hu : ‖u‖ ≤ 1)
    {f : MvPolynomial (Fin m) ℝ} (hf : truncPoly N f = f) (j : Fin m) :
    coeffL1 (hadamardFactor u f j) ≤ (N : ℝ) * coeffL1 f := by
  rw [hadamardFactor_def]
  conv_rhs => rw [coeffL1_def, Finset.mul_sum]
  refine (coeffL1_sum _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
  have hdeg : ∑ i : Fin m, β i ≤ N := by
    by_contra hgt
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℝ ↦ p.coeff β) hf
    simp only [coeff_truncPoly, hgt, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hβ) hc.symm
  have hbj : (β j : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hdeg
  calc coeffL1 (MvPolynomial.C (f.coeff β) * monoHadamard u β j)
      ≤ coeffL1 (MvPolynomial.C (f.coeff β)) * coeffL1 (monoHadamard u β j) := coeffL1_mul _ _
    _ = |f.coeff β| * coeffL1 (monoHadamard u β j) := by rw [coeffL1_C]
    _ ≤ |f.coeff β| * (β j : ℝ) :=
        mul_le_mul_of_nonneg_left (coeffL1_monoHadamard_le hu β j) (abs_nonneg _)
    _ ≤ |f.coeff β| * (N : ℝ) := mul_le_mul_of_nonneg_left hbj (abs_nonneg _)
    _ = (N : ℝ) * |f.coeff β| := mul_comm _ _

/-! ### 4. Main Polynomial Hilbert-Jump Bound -/

/-- Pure polynomial Hilbert-jump determinant bound: if `P : Fin m → MvPolynomial (Fin m) ℝ` has
degree `≤ N` and bounded `ℓ¹` norm, is `O(‖u‖^{N + 1})` at a nonzero point `u` with `‖u‖ ≤ 1`, and
`idealMatrix N P` has a fixed `r₀ × r₀` minor with determinant `≥ δ₀ > 0` whose bordered
bordered minors all vanish, then `|det(J_P(u))| ≤ B_tot * ‖u‖ ^ N` with `B_tot` independent of
`P` and `u`. -/
theorem hadamard_cramer_det_bound {m : ℕ} (hm : 0 < m) (N r₀ : ℕ)
    (rowEmb : Fin r₀ → DegIdx m N) (colEmb : Fin r₀ → DegIdx m N × Fin m)
    {B_P C_P δ₀ : ℝ} (hB_P : 0 ≤ B_P) (hC_P : 0 ≤ C_P) (hδ₀ : 0 < δ₀) :
    ∃ B_tot : ℝ, 0 ≤ B_tot ∧
      ∀ (P : Fin m → MvPolynomial (Fin m) ℝ) (u : Fin m → ℝ),
        (∀ a : Fin m, truncPoly N (P a) = P a) →
        (∀ a : Fin m, coeffL1 (P a) ≤ B_P) →
        u ≠ 0 → ‖u‖ ≤ 1 →
        (∀ a : Fin m, |MvPolynomial.eval u (P a)| ≤ C_P * ‖u‖ ^ (N + 1)) →
        δ₀ ≤ |((idealMatrix N P).submatrix rowEmb colEmb).det| →
        (∀ (row : DegIdx m N) (col : DegIdx m N × Fin m),
          ((idealMatrix N P).submatrix
            (Fin.snoc rowEmb row) (Fin.snoc colEmb col)).det = 0) →
        |(Matrix.of fun a j : Fin m ↦
            MvPolynomial.eval u (MvPolynomial.pderiv j (P a))).det| ≤ B_tot * ‖u‖ ^ N := by
  let M_Q : ℝ := max ((N : ℝ) * B_P) 1
  have hM_Q1 : 1 ≤ M_Q := le_max_right _ _
  have hM_Q0 : 0 ≤ M_Q := by linarith
  let C_Q : ℝ := (m.factorial : ℝ) * M_Q ^ m
  have hC_Q0 : 0 ≤ C_Q := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_Q0 _)
  let B_L : ℝ := (1 + (N + 1 : ℝ) * (m : ℝ) * C_P) * C_Q
  have hB_L0 : 0 ≤ B_L := by positivity
  let M_S : ℝ := max B_P 1
  have hM_S1 : 1 ≤ M_S := le_max_right _ _
  have hM_S0 : 0 ≤ M_S := by linarith
  let B_lam : ℝ := δ₀⁻¹ * (r₀ : ℝ) * ((r₀.factorial : ℝ) * M_S ^ r₀) * B_L
  have hB_lam0 : 0 ≤ B_lam := by positivity
  let B_tot : ℝ :=
    (B_L + (r₀ : ℝ) * B_lam * B_P) + (r₀ : ℝ) * B_lam * C_P +
      (N + 1 : ℝ) * (m : ℝ) * C_Q * C_P
  refine ⟨B_tot, by positivity, ?_⟩
  intro P u htruncP hBP hu0 hu1 hPu hdet_lb hminors
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin m ↦ ‖u j‖)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have huk_eq : |u k| = ‖u‖ := by
    have hle : ‖u k‖ ≤ ‖u‖ := norm_le_pi_norm u k
    have hge : ‖u‖ ≤ ‖u k‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg (u k))).mpr
      fun j ↦ hk_max j (Finset.mem_univ j)
    simpa only [Real.norm_eq_abs] using le_antisymm hle hge
  let Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℝ) :=
    Matrix.of fun a j ↦ hadamardFactor u (P a) j
  have hQ_bound : ∀ a j : Fin m, coeffL1 (Q a j) ≤ M_Q := fun a j ↦ by
    calc coeffL1 (Q a j) ≤ (N : ℝ) * coeffL1 (P a) :=
          coeffL1_hadamardFactor_le N hu1 (htruncP a) j
      _ ≤ (N : ℝ) * B_P := mul_le_mul_of_nonneg_left (hBP a) (Nat.cast_nonneg N)
      _ ≤ M_Q := le_max_left _ _
  have hQdet_L1 : coeffL1 Q.det ≤ C_Q := coeffL1_det_le Q hM_Q0 hQ_bound
  have hQadj_L1 : ∀ i j : Fin m, coeffL1 (Q.adjugate i j) ≤ C_Q :=
    coeffL1_adjugate_le Q hM_Q1 hQ_bound
  let G : MvPolynomial (Fin m) ℝ :=
    ∑ t ∈ Finset.range (N + 1), MvPolynomial.X k ^ t * MvPolynomial.C (u k) ^ (N - t)
  have hG_mul : (MvPolynomial.X k - MvPolynomial.C (u k)) * G =
      MvPolynomial.X k ^ (N + 1) - MvPolynomial.C (u k) ^ (N + 1) := by
    simpa only [G, Nat.add_sub_cancel] using
      mul_geom_sum_sub (MvPolynomial.X k : MvPolynomial (Fin m) ℝ) (MvPolynomial.C (u k)) (N + 1)
  have hG_L1 : coeffL1 G ≤ (N + 1 : ℝ) := by
    refine (coeffL1_sum _ _).trans ?_
    calc ∑ t ∈ Finset.range (N + 1),
            coeffL1 (MvPolynomial.X k ^ t * MvPolynomial.C (u k) ^ (N - t))
        ≤ ∑ _t ∈ Finset.range (N + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ (coeffL1_mul _ _).trans ?_
          have h1 : coeffL1 (MvPolynomial.X k ^ t : MvPolynomial (Fin m) ℝ) ≤ 1 := by
            refine (coeffL1_pow _ _).trans ?_; simp
          have h2 : coeffL1 (MvPolynomial.C (u k) ^ (N - t) : MvPolynomial (Fin m) ℝ) ≤ 1 := by
            refine (coeffL1_pow _ _).trans ?_
            rw [coeffL1_C, huk_eq]
            exact pow_le_one₀ (norm_nonneg u) hu1
          calc coeffL1 (MvPolynomial.X k ^ t : MvPolynomial (Fin m) ℝ) *
                  coeffL1 (MvPolynomial.C (u k) ^ (N - t) : MvPolynomial (Fin m) ℝ)
              ≤ 1 * 1 := mul_le_mul h1 h2 (coeffL1_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (N + 1 : ℝ) := by simp
  have hG_eval : |MvPolynomial.eval u G| = (N + 1 : ℝ) * ‖u‖ ^ N := by
    have hev : MvPolynomial.eval u G = (N + 1 : ℝ) * u k ^ N := by
      rw [map_sum]
      have hterm : ∀ t ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.X k ^ t * MvPolynomial.C (u k) ^ (N - t)) =
            u k ^ N := fun t ht ↦ by
        have htN : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        simp only [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, ← pow_add]
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp
    rw [hev, abs_mul, abs_pow, huk_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ))]
  let q : Fin m → MvPolynomial (Fin m) ℝ := fun a ↦ G * Q.adjugate k a
  let tailPoly : MvPolynomial (Fin m) ℝ :=
    G * ∑ a : Fin m, Q.adjugate k a * MvPolynomial.C (MvPolynomial.eval u (P a))
  let LHS_poly : MvPolynomial (Fin m) ℝ :=
    -MvPolynomial.C (u k) ^ (N + 1) * Q.det + tailPoly
  have hsum_qP : ∑ a : Fin m, q a * P a =
      Q.det * MvPolynomial.X k ^ (N + 1) + LHS_poly := by
    have hPa : ∀ a : Fin m, P a = MvPolynomial.C (MvPolynomial.eval u (P a)) +
        ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) * Q a j := fun a ↦ by
      have h := sum_sub_mul_hadamardFactor u (P a)
      dsimp only [Q, Matrix.of_apply]
      rw [h]
      ring
    have hexpand : ∑ a : Fin m, q a * P a =
        tailPoly + G * ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) *
          (∑ a : Fin m, Q.adjugate k a * Q a j) := by
      have h1 : ∑ a : Fin m, q a * P a = ∑ a : Fin m,
          q a * (MvPolynomial.C (MvPolynomial.eval u (P a)) +
            ∑ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (u j)) * Q a j) :=
        Finset.sum_congr rfl fun a _ ↦ by conv_lhs => rw [hPa a]
      rw [h1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [tailPoly, q, Finset.mul_sum, mul_assoc]
      · simp only [q, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hadj : ∀ j : Fin m, ∑ a : Fin m, Q.adjugate k a * Q a j =
        if k = j then Q.det else 0 := fun j ↦ by
      have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℝ) ↦ M k j)
        (Matrix.adjugate_mul Q)
      simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] using hmul
    rw [hexpand]
    simp_rw [hadj]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      calc tailPoly + G * ((MvPolynomial.X k - MvPolynomial.C (u k)) * Q.det)
          = tailPoly + ((MvPolynomial.X k - MvPolynomial.C (u k)) * G) * Q.det := by ring
        _ = tailPoly + (MvPolynomial.X k ^ (N + 1) - MvPolynomial.C (u k) ^ (N + 1)) * Q.det := by
            rw [hG_mul]
        _ = Q.det * MvPolynomial.X k ^ (N + 1) + LHS_poly := by
            dsimp only [LHS_poly]; ring
    · intro j _ hne
      simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ k))
  have hLHS_L1 : coeffL1 LHS_poly ≤ B_L * ‖u‖ ^ (N + 1) := by
    have h1 : coeffL1 (-MvPolynomial.C (u k) ^ (N + 1) * Q.det) ≤ C_Q * ‖u‖ ^ (N + 1) := by
      rw [neg_mul, coeffL1_neg]
      calc coeffL1 (MvPolynomial.C (u k) ^ (N + 1) * Q.det)
          ≤ coeffL1 (MvPolynomial.C (u k) ^ (N + 1)) * coeffL1 Q.det := coeffL1_mul _ _
        _ ≤ (coeffL1 (MvPolynomial.C (u k))) ^ (N + 1) * C_Q :=
            mul_le_mul (coeffL1_pow _ _) hQdet_L1 (coeffL1_nonneg _)
              (pow_nonneg (coeffL1_nonneg _) _)
        _ = C_Q * ‖u‖ ^ (N + 1) := by rw [coeffL1_C, huk_eq, mul_comm]
    have h2 : coeffL1 tailPoly ≤ (N + 1 : ℝ) * (m : ℝ) * C_P * C_Q * ‖u‖ ^ (N + 1) := by
      dsimp only [tailPoly]
      have hsum_L1 : coeffL1 (∑ a : Fin m, Q.adjugate k a *
          MvPolynomial.C (MvPolynomial.eval u (P a))) ≤
          (m : ℝ) * C_Q * (C_P * ‖u‖ ^ (N + 1)) := by
        refine (coeffL1_sum _ _).trans ?_
        calc ∑ a : Fin m, coeffL1 (Q.adjugate k a * MvPolynomial.C (MvPolynomial.eval u (P a)))
            ≤ ∑ _a : Fin m, C_Q * (C_P * ‖u‖ ^ (N + 1)) := by
              refine Finset.sum_le_sum fun a _ ↦ (coeffL1_mul _ _).trans ?_
              rw [coeffL1_C]
              exact mul_le_mul (hQadj_L1 k a) (hPu a) (abs_nonneg _) hC_Q0
          _ = (m : ℝ) * C_Q * (C_P * ‖u‖ ^ (N + 1)) := by simp [mul_assoc]
      calc coeffL1 (G * ∑ a : Fin m, Q.adjugate k a * MvPolynomial.C (MvPolynomial.eval u (P a)))
          ≤ coeffL1 G * coeffL1 (∑ a : Fin m, Q.adjugate k a *
              MvPolynomial.C (MvPolynomial.eval u (P a))) := coeffL1_mul _ _
        _ ≤ (N + 1 : ℝ) * ((m : ℝ) * C_Q * (C_P * ‖u‖ ^ (N + 1))) :=
            mul_le_mul hG_L1 hsum_L1 (coeffL1_nonneg _) (by positivity)
        _ = (N + 1 : ℝ) * (m : ℝ) * C_P * C_Q * ‖u‖ ^ (N + 1) := by ring
    calc coeffL1 LHS_poly
        ≤ coeffL1 (-MvPolynomial.C (u k) ^ (N + 1) * Q.det) + coeffL1 tailPoly := coeffL1_add _ _
      _ ≤ C_Q * ‖u‖ ^ (N + 1) + (N + 1 : ℝ) * (m : ℝ) * C_P * C_Q * ‖u‖ ^ (N + 1) :=
          add_le_add h1 h2
      _ = B_L * ‖u‖ ^ (N + 1) := by dsimp only [B_L]; ring
  have htrunc_LHS : truncPoly N LHS_poly = truncPoly N (∑ a : Fin m, q a * P a) := by
    rw [hsum_qP, truncPoly_add N (Q.det * MvPolynomial.X k ^ (N + 1)) LHS_poly,
      truncPoly_mul_X_pow_succ, zero_add]
  let M : Matrix (DegIdx m N) (DegIdx m N × Fin m) ℝ := idealMatrix N P
  let S : Matrix (Fin r₀) (Fin r₀) ℝ := M.submatrix rowEmb colEmb
  let v : DegIdx m N → ℝ := polyCoeffVec N LHS_poly
  let w : DegIdx m N × Fin m → ℝ := fun col ↦ (q col.2).coeff (degIdxToFinsupp col.1)
  have hMw : M *ᵥ w = v := by
    rw [← polyCoeffVec_sum_mul_eq_idealMatrix_mulVec]
    exact ((truncPoly_eq_iff_polyCoeffVec_eq N _ _).mp htrunc_LHS).symm
  have hS_det_ne : S.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_lb; linarith
  let lam : Fin r₀ → ℝ := S⁻¹ *ᵥ (v ∘ rowEmb)
  have hcramer : ∀ α : DegIdx m N, v α = ∑ i : Fin r₀, lam i * M α (colEmb i) := by
    intro α
    have hcol : ∀ col : DegIdx m N × Fin m,
        M α col * S.det =
          ∑ b : Fin r₀, ∑ a : Fin r₀, S.adjugate b a * (M (rowEmb a) col * M α (colEmb b)) := by
      intro col
      have hdet := Matrix.det_submatrix_snoc_snoc M rowEmb colEmb α col
      rw [hminors α col] at hdet
      exact sub_eq_zero.mp hdet.symm
    have hsum : v α * S.det =
        ∑ b : Fin r₀, (∑ a : Fin r₀, S.adjugate b a * v (rowEmb a)) * M α (colEmb b) := by
      have hv_apply : ∀ row : DegIdx m N, v row = ∑ col, M row col * w col := fun row ↦ by
        rw [← hMw]; rfl
      calc v α * S.det
          = (∑ col, M α col * w col) * S.det := by rw [hv_apply α]
        _ = ∑ col, (M α col * S.det) * w col := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ col, (∑ b : Fin r₀, ∑ a : Fin r₀,
              S.adjugate b a * (M (rowEmb a) col * M α (colEmb b))) * w col :=
            Finset.sum_congr rfl fun col _ ↦ by rw [hcol col]
        _ = ∑ col, ∑ b : Fin r₀, ∑ a : Fin r₀,
              S.adjugate b a * (M (rowEmb a) col * w col) * M α (colEmb b) := by
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ b : Fin r₀, ∑ a : Fin r₀, ∑ col,
              S.adjugate b a * (M (rowEmb a) col * w col) * M α (colEmb b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
        _ = ∑ b : Fin r₀, (∑ a : Fin r₀, S.adjugate b a * v (rowEmb a)) * M α (colEmb b) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hv_apply (rowEmb a), Finset.mul_sum, Finset.sum_mul]
    have hinv : S⁻¹ = S.det⁻¹ • S.adjugate := by
      rw [Matrix.inv_def S, Ring.inverse_eq_inv']
    have hlam_eq : ∀ b : Fin r₀, lam b = S.det⁻¹ * ∑ a : Fin r₀, S.adjugate b a * v (rowEmb a) :=
      fun b ↦ by
        simp only [lam, hinv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Function.comp_apply]
    have hmul : (v α * S.det) * S.det⁻¹ =
        (∑ b : Fin r₀, (∑ a : Fin r₀, S.adjugate b a * v (rowEmb a)) * M α (colEmb b)) *
          S.det⁻¹ :=
      congrArg (· * S.det⁻¹) hsum
    rw [mul_inv_cancel_right₀ hS_det_ne, Finset.sum_mul] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hlam_eq b]
    ring
  have hS_entry : ∀ i j : Fin r₀, |S i j| ≤ M_S := fun i j ↦ by
    dsimp only [S, M, Matrix.submatrix_apply]
    rw [idealMatrix_apply_eq]
    split_ifs
    · exact (abs_coeff_le_coeffL1 (P (colEmb j).2) _).trans ((hBP _).trans (le_max_left _ _))
    · rw [abs_zero]; exact hM_S0
  have hlam_bound : ∀ i : Fin r₀, |lam i| ≤ B_lam * ‖u‖ ^ (N + 1) := fun i ↦ by
    have hinv : S⁻¹ = S.det⁻¹ • S.adjugate := by
      rw [Matrix.inv_def S, Ring.inverse_eq_inv']
    have hlami : lam i = S.det⁻¹ * ∑ j : Fin r₀, S.adjugate i j * v (rowEmb j) := by
      simp only [lam, hinv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Function.comp_apply]
    rw [hlami, abs_mul, abs_inv]
    have hdet_inv : |S.det|⁻¹ ≤ δ₀⁻¹ := (inv_le_inv₀ (abs_pos.mpr hS_det_ne) hδ₀).mpr hdet_lb
    have hsum_le : |∑ j : Fin r₀, S.adjugate i j * v (rowEmb j)| ≤
        (r₀ : ℝ) * ((r₀.factorial : ℝ) * M_S ^ r₀) * (B_L * ‖u‖ ^ (N + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin r₀, |S.adjugate i j * v (rowEmb j)|
          ≤ ∑ _j : Fin r₀, ((r₀.factorial : ℝ) * M_S ^ r₀) * (B_L * ‖u‖ ^ (N + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hvj : |v (rowEmb j)| ≤ B_L * ‖u‖ ^ (N + 1) :=
              (abs_coeff_le_coeffL1 LHS_poly _).trans hLHS_L1
            exact mul_le_mul (abs_adjugate_le_of_entries_le S hM_S1 hS_entry i j) hvj
              (abs_nonneg _) (by positivity)
        _ = (r₀ : ℝ) * ((r₀.factorial : ℝ) * M_S ^ r₀) * (B_L * ‖u‖ ^ (N + 1)) := by
            simp [mul_assoc]
    calc |S.det|⁻¹ * |∑ j : Fin r₀, S.adjugate i j * v (rowEmb j)|
        ≤ δ₀⁻¹ * ((r₀ : ℝ) * ((r₀.factorial : ℝ) * M_S ^ r₀) * (B_L * ‖u‖ ^ (N + 1))) :=
          mul_le_mul hdet_inv hsum_le (abs_nonneg _) (by positivity)
      _ = B_lam * ‖u‖ ^ (N + 1) := by dsimp only [B_lam]; ring
  let RHS_poly : MvPolynomial (Fin m) ℝ :=
    ∑ i : Fin r₀, MvPolynomial.C (lam i) *
      (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) 1 * P (colEmb i).2)
  have htrunc_diff : truncPoly N (LHS_poly - RHS_poly) = 0 := by
    rw [truncPoly_sub, sub_eq_zero, truncPoly_eq_iff_polyCoeffVec_eq]
    ext α
    change v α = (RHS_poly).coeff (degIdxToFinsupp α)
    rw [hcramer α, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul]
    rfl
  have hRHS_L1 : coeffL1 RHS_poly ≤ (r₀ : ℝ) * B_lam * B_P * ‖u‖ ^ (N + 1) := by
    refine (coeffL1_sum _ _).trans ?_
    calc ∑ i : Fin r₀, coeffL1 (MvPolynomial.C (lam i) *
            (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) 1 * P (colEmb i).2))
        ≤ ∑ _i : Fin r₀, (B_lam * ‖u‖ ^ (N + 1)) * B_P := by
          refine Finset.sum_le_sum fun i _ ↦ (coeffL1_mul _ _).trans ?_
          rw [coeffL1_C]
          have hmp : coeffL1 (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) 1 *
              P (colEmb i).2) ≤ B_P := by
            refine (coeffL1_mul _ _).trans ?_
            rw [coeffL1_monomial, abs_one, one_mul]
            exact hBP _
          exact mul_le_mul (hlam_bound i) hmp (coeffL1_nonneg _) (by positivity)
      _ = (r₀ : ℝ) * B_lam * B_P * ‖u‖ ^ (N + 1) := by simp; ring
  have hpow_le : ‖u‖ ^ (N + 1) * ‖u‖ ^ (N + 1) ≤ ‖u‖ ^ (N + 1) * ‖u‖ ^ N := by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg u) _)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg u) _) hu1
  have hW_eval : |MvPolynomial.eval u (LHS_poly - RHS_poly)| ≤
      (B_L + (r₀ : ℝ) * B_lam * B_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) := by
    calc |MvPolynomial.eval u (LHS_poly - RHS_poly)|
        ≤ coeffL1 (LHS_poly - RHS_poly) * ‖u‖ ^ (N + 1) :=
          abs_eval_le_coeffL1_mul_pow N _ htrunc_diff hu1
      _ ≤ (coeffL1 LHS_poly + coeffL1 RHS_poly) * ‖u‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (coeffL1_sub _ _) (pow_nonneg (norm_nonneg u) _)
      _ ≤ (B_L * ‖u‖ ^ (N + 1) + (r₀ : ℝ) * B_lam * B_P * ‖u‖ ^ (N + 1)) * ‖u‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (add_le_add hLHS_L1 hRHS_L1) (pow_nonneg (norm_nonneg u) _)
      _ = (B_L + (r₀ : ℝ) * B_lam * B_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ (N + 1)) := by ring
      _ ≤ (B_L + (r₀ : ℝ) * B_lam * B_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hRHS_eval : |MvPolynomial.eval u RHS_poly| ≤
      ((r₀ : ℝ) * B_lam * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) := by
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin r₀, |MvPolynomial.eval u (MvPolynomial.C (lam i) *
            (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) 1 * P (colEmb i).2))|
        ≤ ∑ _i : Fin r₀, (B_lam * ‖u‖ ^ (N + 1)) * (C_P * ‖u‖ ^ (N + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_mul, map_mul, MvPolynomial.eval_C, abs_mul, abs_mul]
          have hmon : |MvPolynomial.eval u
              (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) (1 : ℝ))| ≤ 1 := by
            have := abs_eval_le_coeffL1
              (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) (1 : ℝ)) hu1
            simpa only [coeffL1_monomial, abs_one] using this
          have hprod : |MvPolynomial.eval u
              (MvPolynomial.monomial (degIdxToFinsupp (colEmb i).1) (1 : ℝ))| *
              |MvPolynomial.eval u (P (colEmb i).2)| ≤ C_P * ‖u‖ ^ (N + 1) := by
            calc _ ≤ 1 * (C_P * ‖u‖ ^ (N + 1)) :=
                  mul_le_mul hmon (hPu _) (abs_nonneg _) zero_le_one
              _ = C_P * ‖u‖ ^ (N + 1) := one_mul _
          exact mul_le_mul (hlam_bound i) hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (by positivity)
      _ = ((r₀ : ℝ) * B_lam * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ (N + 1)) := by simp; ring
      _ ≤ ((r₀ : ℝ) * B_lam * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have htail_eval : |MvPolynomial.eval u tailPoly| ≤
      ((N + 1 : ℝ) * (m : ℝ) * C_Q * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) := by
    dsimp only [tailPoly]
    rw [map_mul, abs_mul, hG_eval, map_sum]
    have hsum_ev : |∑ a : Fin m, MvPolynomial.eval u
        (Q.adjugate k a * MvPolynomial.C (MvPolynomial.eval u (P a)))| ≤
        (m : ℝ) * C_Q * (C_P * ‖u‖ ^ (N + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin m, |MvPolynomial.eval u
              (Q.adjugate k a * MvPolynomial.C (MvPolynomial.eval u (P a)))|
          ≤ ∑ _a : Fin m, C_Q * (C_P * ‖u‖ ^ (N + 1)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [map_mul, MvPolynomial.eval_C, abs_mul]
            exact mul_le_mul
              ((abs_eval_le_coeffL1 _ hu1).trans (hQadj_L1 k a))
              (hPu a) (abs_nonneg _) hC_Q0
        _ = (m : ℝ) * C_Q * (C_P * ‖u‖ ^ (N + 1)) := by simp [mul_assoc]
    calc (N + 1 : ℝ) * ‖u‖ ^ N * _
        ≤ (N + 1 : ℝ) * ‖u‖ ^ N * ((m : ℝ) * C_Q * (C_P * ‖u‖ ^ (N + 1))) :=
          mul_le_mul_of_nonneg_left hsum_ev (by positivity)
      _ = ((N + 1 : ℝ) * (m : ℝ) * C_Q * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) := by ring
  have heq_det : MvPolynomial.eval u Q.det =
      (Matrix.of fun a j : Fin m ↦ MvPolynomial.eval u (MvPolynomial.pderiv j (P a))).det := by
    rw [RingHom.map_det]
    congr 1
    ext a j
    simp only [Q, Matrix.of_apply]
    exact eval_hadamardFactor u (P a) j
  have hkey : -u k ^ (N + 1) * MvPolynomial.eval u Q.det =
      MvPolynomial.eval u (LHS_poly - RHS_poly) + MvPolynomial.eval u RHS_poly -
        MvPolynomial.eval u tailPoly := by
    simp only [LHS_poly, map_sub, map_add, map_mul, map_neg, map_pow, MvPolynomial.eval_C]
    ring
  have hmul_le : ‖u‖ ^ (N + 1) * |MvPolynomial.eval u Q.det| ≤
      ‖u‖ ^ (N + 1) * (B_tot * ‖u‖ ^ N) := by
    have hlhs : ‖u‖ ^ (N + 1) * |MvPolynomial.eval u Q.det| =
        |-u k ^ (N + 1) * MvPolynomial.eval u Q.det| := by
      rw [neg_mul, abs_neg, abs_mul, abs_pow, huk_eq]
    rw [hlhs, hkey]
    calc |MvPolynomial.eval u (LHS_poly - RHS_poly) + MvPolynomial.eval u RHS_poly -
            MvPolynomial.eval u tailPoly|
        ≤ |MvPolynomial.eval u (LHS_poly - RHS_poly) + MvPolynomial.eval u RHS_poly| +
            |MvPolynomial.eval u tailPoly| := abs_sub _ _
      _ ≤ |MvPolynomial.eval u (LHS_poly - RHS_poly)| + |MvPolynomial.eval u RHS_poly| +
            |MvPolynomial.eval u tailPoly| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (B_L + (r₀ : ℝ) * B_lam * B_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) +
            ((r₀ : ℝ) * B_lam * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) +
            ((N + 1 : ℝ) * (m : ℝ) * C_Q * C_P) * (‖u‖ ^ (N + 1) * ‖u‖ ^ N) :=
          add_le_add (add_le_add hW_eval hRHS_eval) htail_eval
      _ = ‖u‖ ^ (N + 1) * (B_tot * ‖u‖ ^ N) := by dsimp only [B_tot]; ring
  rw [← heq_det]
  exact le_of_mul_le_mul_left hmul_le (pow_pos hnorm_pos (N + 1))

end Real

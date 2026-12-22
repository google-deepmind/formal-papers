/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomial Scalar Functions and Polynomial Differential Forms

Basis-free theory of scalar polynomials $\mathcal{P}_r(V)$ and polynomial differential forms
$\mathcal{P}_r \Lambda^\ell(V)$ on a real normed vector space `V`, using `Mathlib`'s canonical
differential form carrier `V → V [⋀^Fin ℓ]→L[ℝ] ℝ` and exterior derivative `extDeriv`.

## Main declarations

* `ExteriorCalculus.homogPolyScalarAt`, `ExteriorCalculus.polyScalar`,
  `ExteriorCalculus.polyScalar_eq_iSup_homogPolyScalarAt`: homogeneous and total-degree scalar
  polynomial subspaces, translation invariance, multiplication, and finite-dimensionality.
* `ExteriorCalculus.fderiv_apply_sub_of_mem_homogPolyScalarAt`,
  `ExteriorCalculus.iteratedFDeriv_eq_zero_of_mem_polyScalar`,
  `ExteriorCalculus.eq_zero_of_eqOn_zero_of_isOpen_nonempty`,
  `ExteriorCalculus.eq_zero_of_ae_eq_zero_of_mem_polyScalar`: Euler's homogeneous function theorem,
  higher-derivative vanishing, and open-set / almost-everywhere identity theorems.
* `ExteriorCalculus.homogPolyFormAt`, `ExteriorCalculus.polyForm`,
  `ExteriorCalculus.mem_polyForm_iff`, `ExteriorCalculus.iSupIndep_homogPolyFormAt`:
  polynomial differential `ℓ`-forms, evaluation criterion, finite-dimensionality, higher-derivative
  vanishing, almost-everywhere vanishing, homogeneous direct-sum independence, and zero-dimensional
  degeneracies.
* `ExteriorCalculus.formHodgeStar_mem_polyForm`, `ExteriorCalculus.formHodgeStar_symm_mem_polyForm`:
  invariance of `polyForm` under `Orientation.formHodgeStar` and its inverse.
* `ExteriorCalculus.extDeriv_mem_homogPolyFormAt`, `ExteriorCalculus.extDeriv_mem_polyForm`,
  `ExteriorCalculus.extDeriv_extDeriv_of_mem_polyForm`, `ExteriorCalculus.extDerivPolyL`:
  exterior derivative on polynomial differential forms.

## References

* Francesco Bonaldi, Daniele A. Di Pietro, Jerome Droniou, Kaibo Hu, *An exterior calculus
  framework for polytopal methods*, arXiv:2303.11093 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ExteriorCalculus

/-! ### Auxiliary Algebra Helpers -/

private theorem mem_iSup_le_iff_exists_sum {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : ℕ → Submodule R M} {r : ℕ} {x : M} :
    x ∈ (⨆ p ≤ r, S p) ↔ ∃ c : Fin (r + 1) → M, (∀ p, c p ∈ S p.val) ∧ x = ∑ p, c p := by
  induction r generalizing x with
  | zero =>
    have hsup : (⨆ p ≤ 0, S p) = S 0 := le_antisymm
      (iSup₂_le fun p hp ↦ by rw [Nat.le_zero.mp hp])
      (le_iSup₂ (f := fun p (_ : p ≤ 0) ↦ S p) 0 le_rfl)
    rw [hsup]
    exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun p ↦ by simpa [Fin.eq_zero p] using hx, by simp⟩,
      fun ⟨c, hc, h⟩ ↦ by simpa [h] using hc 0⟩
  | succ r ih =>
    have hsup : (⨆ p ≤ r + 1, S p) = (⨆ p ≤ r, S p) ⊔ S (r + 1) := by
      refine le_antisymm (iSup₂_le fun p hp ↦ ?_)
        (sup_le (iSup₂_le fun p hp ↦ le_iSup₂ (f := fun k (_ : k ≤ r + 1) ↦ S k) p (by omega))
          (le_iSup₂ (f := fun k (_ : k ≤ r + 1) ↦ S k) (r + 1) le_rfl))
      rcases Nat.lt_or_eq_of_le hp with hlt | rfl
      · exact le_sup_of_le_left (le_iSup₂ (f := fun k (_ : k ≤ r) ↦ S k) p (Nat.lt_succ_iff.mp hlt))
      · exact le_sup_right
    rw [hsup, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := ih.mp hy
      refine ⟨Fin.snoc c z, fun p ↦ ?_, ?_⟩
      · cases p using Fin.lastCases with
        | last => simpa using hz
        | cast j => simpa using hc j
      · rw [Fin.sum_univ_castSucc (Fin.snoc c z)]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨∑ j : Fin (r + 1), c j.castSucc,
        ih.mpr ⟨fun j ↦ c j.castSucc, fun j ↦ hc j.castSucc, rfl⟩,
        c (Fin.last (r + 1)), by simpa using hc (Fin.last (r + 1)),
        (Fin.sum_univ_castSucc c).symm⟩

private theorem prod_erase_eq_prod_succAbove {α : Type*} [CommMonoid α] {p : ℕ}
    (g : Fin (p + 1) → α) (i : Fin (p + 1)) :
    ∏ j ∈ Finset.univ.erase i, g j = ∏ k : Fin p, g (i.succAbove k) := by
  symm
  refine Finset.prod_bij (fun k _ ↦ i.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ i.succAbove_right_injective h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
  exact ⟨k, Finset.mem_univ _, rfl⟩

/-! ### Section 1: Polynomial Scalar Functions -/

section PolyScalar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- Homogeneous scalar polynomials of degree `p` centered at `x₀`:
the linear span of products `x ↦ ∏ i : Fin p, L i (x - x₀)` of `p` continuous linear functionals. -/
def homogPolyScalarAt (x₀ : V) (p : ℕ) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ {f : V → ℝ | ∃ L : Fin p → (V →L[ℝ] ℝ), f = fun x ↦ ∏ i, L i (x - x₀)}

theorem homogPolyScalarAt_def (x₀ : V) (p : ℕ) :
    homogPolyScalarAt V x₀ p =
      Submodule.span ℝ
        {f : V → ℝ | ∃ L : Fin p → (V →L[ℝ] ℝ), f = fun x ↦ ∏ i, L i (x - x₀)} := rfl

/-- Any product of `p` continuous linear functionals applied to `x - x₀` belongs to
`homogPolyScalarAt V x₀ p`. -/
theorem prod_mem_homogPolyScalarAt (x₀ : V) {p : ℕ} (L : Fin p → (V →L[ℝ] ℝ)) :
    (fun x ↦ ∏ i, L i (x - x₀)) ∈ homogPolyScalarAt V x₀ p :=
  Submodule.subset_span ⟨L, rfl⟩

/-- Constant scalar functions lie in `homogPolyScalarAt V x₀ 0`. -/
theorem const_mem_homogPolyScalarAt_zero (x₀ : V) (c : ℝ) :
    (fun _ : V ↦ c) ∈ homogPolyScalarAt V x₀ 0 := by
  have h1 : (fun _ : V ↦ (1 : ℝ)) ∈ homogPolyScalarAt V x₀ 0 := by
    simpa using prod_mem_homogPolyScalarAt x₀ (Fin.elim0 : Fin 0 → (V →L[ℝ] ℝ))
  exact (show c • (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ c by ext; simp) ▸ Submodule.smul_mem _ c h1

/-- `homogPolyScalarAt V x₀ 0` consists precisely of constant scalar functions. -/
theorem mem_homogPolyScalarAt_zero_iff {x₀ : V} {f : V → ℝ} :
    f ∈ homogPolyScalarAt V x₀ 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ⟨0, rfl⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by simp [h₁, h₂]; rfl⟩)
      (fun a _ _ ⟨c, hc⟩ ↦ ⟨a * c, by simp [hc]; rfl⟩) hf
    rintro _ ⟨L, rfl⟩; exact ⟨1, by ext x; simp⟩
  · rintro ⟨c, rfl⟩; exact const_mem_homogPolyScalarAt_zero x₀ c

/-- Product of homogeneous scalar polynomials at the same basepoint `x₀`. -/
theorem mul_mem_homogPolyScalarAt {x₀ : V} {p q : ℕ} {f g : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) (hg : g ∈ homogPolyScalarAt V x₀ q) :
    (fun x ↦ f x * g x) ∈ homogPolyScalarAt V x₀ (p + q) := by
  refine Submodule.span_induction ?_
    (by rw [show (fun x ↦ (0 : V → ℝ) x * g x) = 0 by ext; simp]; exact Submodule.zero_mem _)
    (fun u w _ _ ihu ihw ↦
      (show (fun x ↦ (u + w) x * g x) = (fun x ↦ u x * g x) + (fun x ↦ w x * g x) by
        ext; simp [add_mul]) ▸ Submodule.add_mem _ ihu ihw)
    (fun c u _ ihu ↦
      (show (fun x ↦ (c • u) x * g x) = c • (fun x ↦ u x * g x) by ext; simp [mul_assoc]) ▸
        Submodule.smul_mem _ c ihu) hf
  rintro _ ⟨L₁, rfl⟩
  refine Submodule.span_induction ?_
    (by rw [show (fun x ↦ (∏ i, L₁ i (x - x₀)) * (0 : V → ℝ) x) = 0 by ext; simp]
        exact Submodule.zero_mem _)
    (fun u w _ _ ihu ihw ↦
      (show (fun x ↦ (∏ i, L₁ i (x - x₀)) * (u + w) x) =
          (fun x ↦ (∏ i, L₁ i (x - x₀)) * u x) + (fun x ↦ (∏ i, L₁ i (x - x₀)) * w x) by
        ext; simp [mul_add]) ▸ Submodule.add_mem _ ihu ihw)
    (fun c u _ ihu ↦
      (show (fun x ↦ (∏ i, L₁ i (x - x₀)) * (c • u) x) =
          c • (fun x ↦ (∏ i, L₁ i (x - x₀)) * u x) by ext; simp [mul_left_comm]) ▸
        Submodule.smul_mem _ c ihu) hg
  rintro _ ⟨L₂, rfl⟩
  rw [show (fun x ↦ (∏ i, L₁ i (x - x₀)) * (∏ j, L₂ j (x - x₀))) =
      fun x ↦ ∏ k : Fin (p + q), (Fin.append L₁ L₂) k (x - x₀) by
    ext x; rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]]
  exact prod_mem_homogPolyScalarAt x₀ (Fin.append L₁ L₂)

private theorem homogPolyScalarAt_le_iSup_other (x₀ x₁ : V) (p : ℕ) :
    homogPolyScalarAt V x₀ p ≤ ⨆ q ≤ p, homogPolyScalarAt V x₁ q := by
  induction p with
  | zero =>
    refine Submodule.span_le.mpr ?_; rintro _ ⟨L, rfl⟩
    exact le_iSup₂ (f := fun q (_ : q ≤ 0) ↦ homogPolyScalarAt V x₁ q) 0 le_rfl
      (by simpa using const_mem_homogPolyScalarAt_zero x₁ 1)
  | succ p ih =>
    refine Submodule.span_le.mpr ?_; rintro _ ⟨L, rfl⟩
    obtain ⟨c, hc, hsum⟩ := mem_iSup_le_iff_exists_sum.mp
      (ih (prod_mem_homogPolyScalarAt x₀ fun i ↦ L i.castSucc))
    rw [show (fun x ↦ ∏ i : Fin (p + 1), L i (x - x₀)) =
        (∑ j : Fin (p + 1), fun x ↦ c j x * L (Fin.last p) (x - x₁)) +
        (∑ j : Fin (p + 1), L (Fin.last p) (x₁ - x₀) • c j) by
      ext x; rw [Fin.prod_univ_castSucc, congrFun hsum x]
      have hlin : L (Fin.last p) (x - x₀) =
          L (Fin.last p) (x - x₁) + L (Fin.last p) (x₁ - x₀) := by rw [← map_add]; congr 1; abel
      rw [hlin, Finset.sum_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
        mul_add, Finset.sum_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
      (Submodule.sum_mem _ fun j _ ↦ ?_)
    · have h1 : (fun x ↦ L (Fin.last p) (x - x₁)) ∈ homogPolyScalarAt V x₁ 1 := by
        simpa using prod_mem_homogPolyScalarAt x₁ (fun _ : Fin 1 ↦ L (Fin.last p))
      exact le_iSup₂ (f := fun q (_ : q ≤ p + 1) ↦ homogPolyScalarAt V x₁ q)
        (j.val + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt))
        (mul_mem_homogPolyScalarAt (hc j) h1)
    · exact le_iSup₂ (f := fun q (_ : q ≤ p + 1) ↦ homogPolyScalarAt V x₁ q)
        j.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.isLt)) (Submodule.smul_mem _ _ (hc j))

variable (V) in
/-- Scalar polynomials of total degree at most `r` on `V`. -/
def polyScalar (r : ℕ) : Submodule ℝ (V → ℝ) := ⨆ p ≤ r, homogPolyScalarAt V 0 p

theorem polyScalar_def (r : ℕ) : polyScalar V r = ⨆ p ≤ r, homogPolyScalarAt V 0 p := rfl

/-- **Translation invariance of `polyScalar`**: `polyScalar V r` equals the span of
homogeneous polynomials of degree `≤ r` centered at any basepoint `x₀ : V`. -/
theorem polyScalar_eq_iSup_homogPolyScalarAt (x₀ : V) (r : ℕ) :
    polyScalar V r = ⨆ p ≤ r, homogPolyScalarAt V x₀ p := le_antisymm
  (iSup₂_le fun p hp ↦ (homogPolyScalarAt_le_iSup_other 0 x₀ p).trans
    (iSup₂_le fun q hq ↦ le_iSup₂ (f := fun k (_ : k ≤ r) ↦ homogPolyScalarAt V x₀ k)
      q (hq.trans hp)))
  (iSup₂_le fun p hp ↦ (homogPolyScalarAt_le_iSup_other x₀ 0 p).trans
    (iSup₂_le fun q hq ↦ le_iSup₂ (f := fun k (_ : k ≤ r) ↦ homogPolyScalarAt V 0 k)
      q (hq.trans hp)))

/-- `polyScalar V r` is monotone in `r`. -/
theorem polyScalar_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : polyScalar V r₁ ≤ polyScalar V r₂ :=
  iSup₂_le fun p hp ↦
    le_iSup₂ (f := fun k (_ : k ≤ r₂) ↦ homogPolyScalarAt V 0 k) p (hp.trans h)

/-- Homogeneous scalar polynomials of degree `p ≤ r` at any basepoint `x₀` lie in
`polyScalar V r`. -/
theorem homogPolyScalarAt_le_polyScalar (x₀ : V) {p r : ℕ} (h : p ≤ r) :
    homogPolyScalarAt V x₀ p ≤ polyScalar V r := by
  rw [polyScalar_eq_iSup_homogPolyScalarAt x₀ r]
  exact le_iSup₂ (f := fun k (_ : k ≤ r) ↦ homogPolyScalarAt V x₀ k) p h

/-- Homogeneous decomposition of any `f ∈ polyScalar V r` about any basepoint `x₀`. -/
theorem exists_homog_decomp_of_mem_polyScalar (x₀ : V) {r : ℕ} {f : V → ℝ}
    (hf : f ∈ polyScalar V r) :
    ∃ c : Fin (r + 1) → (V → ℝ), (∀ p, c p ∈ homogPolyScalarAt V x₀ p.val) ∧ f = ∑ p, c p := by
  rw [polyScalar_eq_iSup_homogPolyScalarAt x₀ r] at hf
  exact mem_iSup_le_iff_exists_sum.mp hf

/-- Constant scalar functions belong to `polyScalar V r`. -/
theorem const_mem_polyScalar (r : ℕ) (c : ℝ) : (fun _ : V ↦ c) ∈ polyScalar V r :=
  homogPolyScalarAt_le_polyScalar 0 (Nat.zero_le r) (const_mem_homogPolyScalarAt_zero 0 c)

/-- `polyScalar V 0` is the submodule of constant scalar functions. -/
theorem polyScalar_zero : polyScalar V 0 = homogPolyScalarAt V 0 0 :=
  le_antisymm (iSup₂_le fun p hp ↦ by rw [Nat.le_zero.mp hp])
    (homogPolyScalarAt_le_polyScalar 0 le_rfl)

theorem mem_polyScalar_zero_iff {f : V → ℝ} :
    f ∈ polyScalar V 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  rw [polyScalar_zero, mem_homogPolyScalarAt_zero_iff]

/-- Multiplication of scalar polynomials adds degrees. -/
theorem mul_mem_polyScalar {r₁ r₂ : ℕ} {f g : V → ℝ}
    (hf : f ∈ polyScalar V r₁) (hg : g ∈ polyScalar V r₂) :
    (fun x ↦ f x * g x) ∈ polyScalar V (r₁ + r₂) := by
  obtain ⟨c₁, hc₁, rfl⟩ := exists_homog_decomp_of_mem_polyScalar 0 hf
  obtain ⟨c₂, hc₂, rfl⟩ := exists_homog_decomp_of_mem_polyScalar 0 hg
  rw [show (fun x ↦ (∑ i, c₁ i) x * (∑ j, c₂ j) x) = ∑ i, ∑ j, fun x ↦ c₁ i x * c₂ j x by
    ext x; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    homogPolyScalarAt_le_polyScalar 0
      (Nat.add_le_add (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt))
      (mul_mem_homogPolyScalarAt (hc₁ i) (hc₂ j))

private theorem finiteDimensional_homogPolyScalarAt [FiniteDimensional ℝ V] (x₀ : V) (p : ℕ) :
    FiniteDimensional ℝ (homogPolyScalarAt V x₀ p) := by
  classical
  let b := Module.finBasis ℝ V
  let n := Module.finrank ℝ V
  let gen : (Fin p → Fin n) → (V → ℝ) :=
    fun idx x ↦ ∏ i, (b.coord (idx i)).toContinuousLinearMap (x - x₀)
  let S : Finset (V → ℝ) := Finset.univ.image gen
  have hle : homogPolyScalarAt V x₀ p ≤ Submodule.span ℝ (S : Set (V → ℝ)) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨L, rfl⟩
    rw [show (fun x ↦ ∏ i : Fin p, L i (x - x₀)) =
        ∑ idx : Fin p → Fin n, (∏ i, L i (b (idx i))) • gen idx by
      ext x
      have hcoord : ∀ i, L i (x - x₀) =
          ∑ k : Fin n, L i (b k) * (b.coord k).toContinuousLinearMap (x - x₀) := fun i ↦ by
        conv_lhs => rw [← b.sum_repr (x - x₀)]
        rw [_root_.map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      simp_rw [hcoord, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen,
        Finset.prod_mul_distrib]]
    exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _,
        rfl⟩)))
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (S : Set (V → ℝ))) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

instance instFiniteDimensionalPolyScalar [FiniteDimensional ℝ V] (r : ℕ) :
    FiniteDimensional ℝ (polyScalar V r) := by
  induction r with
  | zero => rw [polyScalar_zero]; exact finiteDimensional_homogPolyScalarAt 0 0
  | succ r ih =>
    rw [show polyScalar V (r + 1) = polyScalar V r ⊔ homogPolyScalarAt V 0 (r + 1) from
      le_antisymm (iSup₂_le fun p hp ↦ by
        rcases Nat.lt_or_eq_of_le hp with hlt | rfl
        · exact le_sup_of_le_left (homogPolyScalarAt_le_polyScalar 0 (Nat.lt_succ_iff.mp hlt))
        · exact le_sup_right)
        (sup_le (polyScalar_mono (Nat.le_succ r)) (homogPolyScalarAt_le_polyScalar 0 le_rfl))]
    have _ := finiteDimensional_homogPolyScalarAt (V := V) 0 (r + 1)
    exact Submodule.finiteDimensional_sup (polyScalar V r) (homogPolyScalarAt V 0 (r + 1))

/-! ### Section 2: Smoothness, Euler's Theorem, Higher Derivatives, and Identity Theorem -/

/-- Every homogeneous scalar polynomial is `C^∞`. -/
theorem contDiff_of_mem_homogPolyScalarAt {x₀ : V} {p : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) : ContDiff ℝ ⊤ f := by
  refine Submodule.span_induction ?_ contDiff_const
    (fun _ _ _ _ hu hw ↦ hu.add hw) (fun c _ _ hu ↦ contDiff_const.smul hu) hf
  rintro _ ⟨L, rfl⟩
  exact contDiff_prod fun i _ ↦ (L i).contDiff.comp (contDiff_id.sub contDiff_const)

/-- Every scalar polynomial is `C^∞`. -/
theorem contDiff_of_mem_polyScalar {r : ℕ} {f : V → ℝ} (hf : f ∈ polyScalar V r) :
    ContDiff ℝ ⊤ f := by
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyScalar 0 hf
  have hfun : (∑ p : Fin (r + 1), c p) = fun x ↦ ∑ p : Fin (r + 1), c p x := by ext x; simp
  rw [hfun]; exact ContDiff.sum fun p _ ↦ contDiff_of_mem_homogPolyScalarAt (hc p)

private theorem hasFDerivAt_prod_clm (x₀ : V) {p : ℕ} (L : Fin p → (V →L[ℝ] ℝ)) (x : V) :
    HasFDerivAt (fun y ↦ ∏ i, L i (y - x₀))
      (∑ i : Fin p, (∏ j ∈ Finset.univ.erase i, L j (x - x₀)) • L i) x := by
  have hterm : ∀ i : Fin p, HasFDerivAt (fun y ↦ L i (y - x₀)) (L i) x := fun i ↦ by
    have h := (L i).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    rwa [ContinuousLinearMap.comp_id] at h
  simpa using HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun i y ↦ L i (y - x₀)) (fun i _ ↦ hterm i)

/-- **Euler's homogeneous function theorem**: for `f ∈ homogPolyScalarAt V x₀ p`,
`fderiv ℝ f x (x - x₀) = p * f x`. -/
theorem fderiv_apply_sub_of_mem_homogPolyScalarAt {x₀ : V} {p : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) (x : V) :
    fderiv ℝ f x (x - x₀) = (p : ℝ) * f x := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u w hu hw ihu ihw ↦ by
      rw [fderiv_add ((contDiff_of_mem_homogPolyScalarAt hu).differentiable (by simp) x)
        ((contDiff_of_mem_homogPolyScalarAt hw).differentiable (by simp) x),
        add_apply, ihu, ihw, Pi.add_apply, mul_add])
    (fun c u hu ihu ↦ by
      rw [fderiv_const_smul ((contDiff_of_mem_homogPolyScalarAt hu).differentiable (by simp) x),
        smul_apply, ihu, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]) hf
  rintro _ ⟨L, rfl⟩
  rw [(hasFDerivAt_prod_clm x₀ L x).fderiv, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin p,
      ((∏ j ∈ Finset.univ.erase i, L j (x - x₀)) • L i) (x - x₀) = ∏ j, L j (x - x₀) := fun i ↦ by
    rw [smul_apply, smul_eq_mul, mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun j ↦ L j (x - x₀)) (Finset.mem_univ i)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The directional derivative of a degree-`0` homogeneous scalar polynomial vanishes. -/
theorem fderiv_eq_zero_of_mem_homogPolyScalarAt_zero {x₀ : V} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ 0) : fderiv ℝ f = 0 := by
  obtain ⟨c, rfl⟩ := mem_homogPolyScalarAt_zero_iff.mp hf; ext x v; simp

/-- **Derivative degree drop**: for `f ∈ homogPolyScalarAt V x₀ (p + 1)` and `v : V`,
`x ↦ fderiv ℝ f x v` lies in `homogPolyScalarAt V x₀ p`. -/
theorem fderiv_apply_mem_homogPolyScalarAt {x₀ : V} {p : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ (p + 1)) (v : V) :
    (fun x ↦ fderiv ℝ f x v) ∈ homogPolyScalarAt V x₀ p := by
  refine Submodule.span_induction
    (p := fun g _ ↦ (fun x ↦ fderiv ℝ g x v) ∈ homogPolyScalarAt V x₀ p) ?_
    (by rw [show (fun x ↦ fderiv ℝ (0 : V → ℝ) x v) = 0 by ext; simp]; exact Submodule.zero_mem _)
    (fun u w hu hw ihu ihw ↦ by
      rw [show (fun x ↦ fderiv ℝ (u + w) x v) =
          (fun x ↦ fderiv ℝ u x v) + (fun x ↦ fderiv ℝ w x v) by
        ext x; rw [fderiv_add ((contDiff_of_mem_homogPolyScalarAt hu).differentiable (by simp) x)
          ((contDiff_of_mem_homogPolyScalarAt hw).differentiable (by simp) x),
          add_apply, Pi.add_apply]]
      exact Submodule.add_mem _ ihu ihw)
    (fun c u hu ihu ↦ by
      rw [show (fun x ↦ fderiv ℝ (c • u) x v) = c • (fun x ↦ fderiv ℝ u x v) by
        ext x; rw [fderiv_const_smul ((contDiff_of_mem_homogPolyScalarAt hu).differentiable
          (by simp) x), smul_apply, Pi.smul_apply]]
      exact Submodule.smul_mem _ c ihu) hf
  rintro _ ⟨L, rfl⟩
  rw [show (fun x ↦ fderiv ℝ (fun y ↦ ∏ i, L i (y - x₀)) x v) =
      ∑ i : Fin (p + 1), L i v • (fun x ↦ ∏ k : Fin p, L (i.succAbove k) (x - x₀)) by
    ext x; rw [(hasFDerivAt_prod_clm x₀ L x).fderiv, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm,
      prod_erase_eq_prod_succAbove]]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (prod_mem_homogPolyScalarAt x₀ fun k ↦ L (i.succAbove k))

/-- **Higher-derivative vanishing (homogeneous)**: `iteratedFDeriv ℝ t f = 0` for
`f ∈ homogPolyScalarAt V x₀ p` and `t > p`. -/
theorem iteratedFDeriv_eq_zero_of_mem_homogPolyScalarAt {x₀ : V} {p t : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) (ht : p < t) : iteratedFDeriv ℝ t f = 0 := by
  induction p generalizing t f with
  | zero =>
    obtain ⟨c, rfl⟩ := mem_homogPolyScalarAt_zero_iff.mp hf
    exact iteratedFDeriv_const_of_ne (Nat.ne_of_gt ht) c
  | succ p ih =>
    cases t with
    | zero => omega
    | succ t =>
      ext x v
      rw [iteratedFDeriv_succ_apply_right]
      have h0 := ih (fderiv_apply_mem_homogPolyScalarAt hf (v (Fin.last t)))
        (Nat.lt_of_succ_lt_succ ht)
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last t))).iteratedFDeriv_comp_left
        (((contDiff_of_mem_homogPolyScalarAt hf).fderiv_right (by simp)).contDiffAt (x := x))
        (i := t) le_top
      simpa using congrArg
        (fun g : ContinuousMultilinearMap ℝ (fun _ : Fin t ↦ V) ℝ ↦ g (Fin.init v))
        (hcomp.symm.trans (congrFun h0 x))

/-- **Higher-derivative vanishing**: for `f ∈ polyScalar V r` and `t > r`,
`iteratedFDeriv ℝ t f = 0`. -/
theorem iteratedFDeriv_eq_zero_of_mem_polyScalar {r t : ℕ} {f : V → ℝ}
    (hf : f ∈ polyScalar V r) (ht : r < t) : iteratedFDeriv ℝ t f = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyScalar 0 hf
  have hsum : ∀ (s : Finset (Fin (r + 1))),
      iteratedFDeriv ℝ t (∑ p ∈ s, c p) = ∑ p ∈ s, iteratedFDeriv ℝ t (c p) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => ext x v; simp
    | @insert a s has ihs =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have hs : ContDiff ℝ ⊤ (∑ p ∈ s, c p) := by
        rw [show (∑ p ∈ s, c p) = fun x ↦ ∑ p ∈ s, c p x by ext; simp]
        exact ContDiff.sum fun p _ ↦ contDiff_of_mem_homogPolyScalarAt (hc p)
      ext x v
      rw [iteratedFDeriv_add ((contDiff_of_mem_homogPolyScalarAt (hc a)).of_le le_top)
        (hs.of_le le_top), Pi.add_apply, ihs, Pi.add_apply]
  rw [hsum]
  exact Finset.sum_eq_zero fun p _ ↦
    iteratedFDeriv_eq_zero_of_mem_homogPolyScalarAt (hc p)
      (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp p.isLt) ht)

/-- Homogeneous scaling of scalar polynomials: `f (x₀ + t • v) = t ^ p * f (x₀ + v)`. -/
theorem eval_add_smul_of_mem_homogPolyScalarAt {x₀ : V} {p : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) (v : V) (t : ℝ) :
    f (x₀ + t • v) = t ^ p * f (x₀ + v) := by
  refine Submodule.span_induction ?_ (by simp only [Pi.zero_apply, mul_zero])
    (fun _ _ _ _ ihu ihw ↦ by simp only [Pi.add_apply, ihu, ihw, mul_add])
    (fun a _ _ ihu ↦ by simp only [Pi.smul_apply, smul_eq_mul, ihu, mul_left_comm]) hf
  rintro _ ⟨L, rfl⟩
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Open-set identity theorem for scalar polynomials**: a polynomial vanishing on a nonempty open
set vanishes identically on `V`. -/
theorem eq_zero_of_eqOn_zero_of_isOpen_nonempty {r : ℕ} {f : V → ℝ} (hf : f ∈ polyScalar V r)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) (hzero : ∀ x ∈ U, f x = 0) : f = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyScalar x₀ hf
  ext x
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let P : Polynomial ℝ := ∑ p : Fin (r + 1), Polynomial.C (c p x) * Polynomial.X ^ p.val
  have heval : ∀ t : ℝ, P.eval t = ∑ p : Fin (r + 1), t ^ p.val * c p x := fun t ↦ by
    change Polynomial.evalRingHom t P = _; rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
  have hP0 : P = 0 := by
    by_contra hneP
    have hinf : Set.Infinite {t : ℝ | P.eval t = 0} := by
      let ε : ℝ := δ / (‖x - x₀‖ + 1)
      have hεpos : 0 < ε := div_pos hδpos (by positivity)
      refine (Set.Ioo_infinite hεpos).mono fun t ht ↦ ?_
      change P.eval t = 0; rw [heval]
      have hscale : (∑ p : Fin (r + 1), c p) (x₀ + t • (x - x₀)) =
          ∑ p : Fin (r + 1), t ^ p.val * c p x := by
        rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simpa [add_sub_cancel] using eval_add_smul_of_mem_homogPolyScalarAt (hc p) (x - x₀) t
      rw [← hscale]
      refine hzero _ (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      calc t * ‖x - x₀‖ ≤ ε * ‖x - x₀‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
        _ < ε * (‖x - x₀‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hεpos
        _ = δ := div_mul_cancel₀ δ (by positivity)
    exact hinf (P.roots.toFinset.finite_toSet.subset fun t ht ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hneP).mpr ht))
  have h1 := congrArg (fun Q : Polynomial ℝ ↦ Q.eval 1) hP0
  rw [heval, Polynomial.eval_zero] at h1; simpa using h1

end PolyScalar

/-! ### Section 3: Polynomial Differential Forms -/

section PolyForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- Homogeneous polynomial differential `ℓ`-forms of degree `p` centered at `x₀`. -/
def homogPolyFormAt (x₀ : V) (p ℓ : ℕ) : Submodule ℝ (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :=
  Submodule.span ℝ
    {ω | ∃ f ∈ homogPolyScalarAt V x₀ p, ∃ α : V [⋀^Fin ℓ]→L[ℝ] ℝ, ω = fun x ↦ f x • α}

theorem homogPolyFormAt_def (x₀ : V) (p ℓ : ℕ) :
    homogPolyFormAt V x₀ p ℓ = Submodule.span ℝ
      {ω | ∃ f ∈ homogPolyScalarAt V x₀ p, ∃ α : V [⋀^Fin ℓ]→L[ℝ] ℝ, ω = fun x ↦ f x • α} := rfl

theorem smul_mem_homogPolyFormAt {x₀ : V} {p ℓ : ℕ} {f : V → ℝ}
    (hf : f ∈ homogPolyScalarAt V x₀ p) (α : V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    (fun x ↦ f x • α) ∈ homogPolyFormAt V x₀ p ℓ :=
  Submodule.subset_span ⟨f, hf, α, rfl⟩

variable (V) in
/-- Polynomial differential `ℓ`-forms of total degree at most `r` on `V`. -/
def polyForm (r ℓ : ℕ) : Submodule ℝ (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :=
  Submodule.span ℝ
    {ω | ∃ f ∈ polyScalar V r, ∃ α : V [⋀^Fin ℓ]→L[ℝ] ℝ, ω = fun x ↦ f x • α}

theorem polyForm_def (r ℓ : ℕ) :
    polyForm V r ℓ = Submodule.span ℝ
      {ω | ∃ f ∈ polyScalar V r, ∃ α : V [⋀^Fin ℓ]→L[ℝ] ℝ, ω = fun x ↦ f x • α} := rfl

theorem smul_mem_polyForm {r ℓ : ℕ} {f : V → ℝ} (hf : f ∈ polyScalar V r)
    (α : V [⋀^Fin ℓ]→L[ℝ] ℝ) : (fun x ↦ f x • α) ∈ polyForm V r ℓ :=
  Submodule.subset_span ⟨f, hf, α, rfl⟩

/-- Constant differential forms belong to `polyForm V r ℓ`. -/
theorem const_mem_polyForm (r : ℕ) {ℓ : ℕ} (α : V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    (fun _ : V ↦ α) ∈ polyForm V r ℓ := by
  simpa using smul_mem_polyForm (const_mem_polyScalar r 1) α

/-- `polyForm V r ℓ` is monotone in `r`. -/
theorem polyForm_mono {r₁ r₂ ℓ : ℕ} (h : r₁ ≤ r₂) : polyForm V r₁ ℓ ≤ polyForm V r₂ ℓ :=
  Submodule.span_mono fun _ ⟨f, hf, α, hω⟩ ↦ ⟨f, polyScalar_mono h hf, α, hω⟩

/-- Homogeneous polynomial forms of degree `p ≤ r` at any basepoint `x₀` lie in `polyForm V r ℓ`. -/
theorem homogPolyFormAt_le_polyForm (x₀ : V) {p r ℓ : ℕ} (h : p ≤ r) :
    homogPolyFormAt V x₀ p ℓ ≤ polyForm V r ℓ :=
  Submodule.span_mono fun _ ⟨f, hf, α, hω⟩ ↦ ⟨f, homogPolyScalarAt_le_polyScalar x₀ h hf, α, hω⟩

/-- **Translation-invariant homogeneous decomposition of `polyForm`**:
`polyForm V r ℓ = ⨆ p ≤ r, homogPolyFormAt V x₀ p ℓ` for every `x₀ : V`. -/
theorem polyForm_eq_iSup_homogPolyFormAt (x₀ : V) (r ℓ : ℕ) :
    polyForm V r ℓ = ⨆ p ≤ r, homogPolyFormAt V x₀ p ℓ := by
  refine le_antisymm ?_ (iSup₂_le fun p hp ↦ homogPolyFormAt_le_polyForm x₀ hp)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, α, rfl⟩
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyScalar x₀ hf
  have hexp : (fun x ↦ (∑ p : Fin (r + 1), c p) x • α) =
      ∑ p : Fin (r + 1), fun x ↦ c p x • α := by ext x; simp [Finset.sum_smul]
  rw [hexp]
  exact Submodule.sum_mem _ fun p _ ↦
    le_iSup₂ (f := fun k (_ : k ≤ r) ↦ homogPolyFormAt V x₀ k ℓ)
      p.val (Nat.lt_succ_iff.mp p.isLt) (smul_mem_homogPolyFormAt (hc p) α)

/-- Homogeneous decomposition of any `ω ∈ polyForm V r ℓ` about any basepoint `x₀`. -/
theorem exists_homog_decomp_of_mem_polyForm (x₀ : V) {r ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r ℓ) :
    ∃ c : Fin (r + 1) → (V → V [⋀^Fin ℓ]→L[ℝ] ℝ),
      (∀ p, c p ∈ homogPolyFormAt V x₀ p.val ℓ) ∧ ω = ∑ p, c p := by
  rw [polyForm_eq_iSup_homogPolyFormAt x₀ r ℓ] at hω
  exact mem_iSup_le_iff_exists_sum.mp hω

/-- `polyForm V 0 ℓ` consists precisely of constant differential `ℓ`-forms. -/
theorem mem_polyForm_zero_iff {ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} :
    ω ∈ polyForm V 0 ℓ ↔ ∃ α : V [⋀^Fin ℓ]→L[ℝ] ℝ, ω = fun _ ↦ α := by
  constructor
  · intro hω
    refine Submodule.span_induction ?_ ⟨0, rfl⟩
      (fun _ _ _ _ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ ↦ ⟨α₁ + α₂, by simp [h₁, h₂]; rfl⟩)
      (fun c _ _ ⟨α, hα⟩ ↦ ⟨c • α, by simp [hα]; rfl⟩) hω
    rintro _ ⟨f, hf, α, rfl⟩
    obtain ⟨c, rfl⟩ := mem_polyScalar_zero_iff.mp hf
    exact ⟨c • α, rfl⟩
  · rintro ⟨α, rfl⟩; exact const_mem_polyForm 0 α

/-- **Evaluation criterion for `polyForm`**: when `V` is finite-dimensional, a differential form
`ω` lies in `polyForm V r ℓ` iff every constant-vector evaluation `x ↦ ω x v` is in
`polyScalar V r`. -/
theorem mem_polyForm_iff [FiniteDimensional ℝ V] {r ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} :
    ω ∈ polyForm V r ℓ ↔ ∀ v : Fin ℓ → V, (fun x ↦ ω x v) ∈ polyScalar V r := by
  constructor
  · intro hω v
    refine Submodule.span_induction ?_
      ((show (fun x ↦ (0 : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) x v) = 0 by ext; rfl) ▸ Submodule.zero_mem _)
      (fun _ _ _ _ hu hw ↦ Submodule.add_mem _ hu hw)
      (fun c _ _ hu ↦ Submodule.smul_mem _ c hu) hω
    rintro _ ⟨f, hf, α, rfl⟩
    exact (show (fun x ↦ (f x • α) v) = α v • f by ext x; simp [mul_comm]) ▸
      Submodule.smul_mem _ (α v) hf
  · intro hω
    let A := V [⋀^Fin ℓ]→L[ℝ] ℝ
    let b := Module.finBasis ℝ A
    let S : Submodule ℝ (Module.Dual ℝ A) :=
      Submodule.span ℝ {φ | ∃ v : Fin ℓ → V, φ = ContinuousAlternatingMap.apply ℝ V ℝ v}
    have hcoann : S.dualCoannihilator = ⊥ := eq_bot_iff.mpr fun α hα ↦ by
      rw [Submodule.mem_bot]; ext v
      exact (Submodule.mem_dualCoannihilator α).mp hα _ (Submodule.subset_span ⟨v, rfl⟩)
    have hS : S = ⊤ := by
      have h1 : S.dualCoannihilator.dualAnnihilator = S :=
        Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [hcoann, Submodule.dualAnnihilator_bot] at h1; exact h1.symm
    have hcoord_mem : ∀ i, (fun x ↦ b.coord i (ω x)) ∈ polyScalar V r := fun i ↦ by
      refine Submodule.span_induction (p := fun φ _ ↦ (fun x ↦ φ (ω x)) ∈ polyScalar V r) ?_
        ((show (fun x ↦ (0 : Module.Dual ℝ A) (ω x)) = 0 by ext; rfl) ▸ Submodule.zero_mem _)
        (fun _ _ _ _ hu hw ↦ Submodule.add_mem _ hu hw)
        (fun c _ _ hu ↦ Submodule.smul_mem _ c hu) (hS ▸ Submodule.mem_top : b.coord i ∈ S)
      rintro _ ⟨v, rfl⟩; exact hω v
    rw [show ω = ∑ i, fun x ↦ b.coord i (ω x) • b i by
      ext x v; rw [Finset.sum_apply, sum_apply]
      conv_lhs => rw [← b.sum_repr (ω x)]
      rw [sum_apply]; rfl]
    exact Submodule.sum_mem _ fun i _ ↦ smul_mem_polyForm (hcoord_mem i) (b i)

instance instFiniteDimensionalPolyForm [FiniteDimensional ℝ V] (r ℓ : ℕ) :
    FiniteDimensional ℝ (polyForm V r ℓ) := by
  classical
  let bF := Module.finBasis ℝ (polyScalar V r)
  let bA := Module.finBasis ℝ (V [⋀^Fin ℓ]→L[ℝ] ℝ)
  let gen : (Fin (Module.finrank ℝ (polyScalar V r)) ×
      Fin (Module.finrank ℝ (V [⋀^Fin ℓ]→L[ℝ] ℝ))) → (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :=
    fun p x ↦ (bF p.1).val x • bA p.2
  let S : Finset (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) := (Finset.univ ×ˢ Finset.univ).image gen
  have hle : polyForm V r ℓ ≤ Submodule.span ℝ (S : Set (V → V [⋀^Fin ℓ]→L[ℝ] ℝ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, α, rfl⟩
    rw [show (fun x ↦ f x • α) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ), (bF.coord p.1 ⟨f, hf⟩ * bA.coord p.2 α) • gen p by
      ext x v; rw [Finset.sum_apply, sum_apply]
      have hf' : f x = ∑ i, bF.coord i ⟨f, hf⟩ * (bF i).val x := by
        simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, Module.Basis.coord_apply] using
          congrArg (fun g : polyScalar V r ↦ g.val x) (bF.sum_repr ⟨f, hf⟩).symm
      have hα' : α v = ∑ j, bA.coord j α * bA j v := by
        simpa only [sum_apply, smul_apply,
          smul_eq_mul, Module.Basis.coord_apply] using
          congrArg (fun β : V [⋀^Fin ℓ]→L[ℝ] ℝ ↦ β v) (bA.sum_repr α).symm
      simp only [smul_apply, smul_eq_mul, hf', hα', Pi.smul_apply, gen]
      rw [Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    exact Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (S : Set (V → V [⋀^Fin ℓ]→L[ℝ] ℝ))) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

/-- Every polynomial differential form is `C^∞`. -/
theorem contDiff_of_mem_polyForm {r ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ polyForm V r ℓ) : ContDiff ℝ ⊤ ω := by
  refine Submodule.span_induction ?_ contDiff_const
    (fun _ _ _ _ hu hw ↦ hu.add hw) (fun c _ _ hu ↦ contDiff_const.smul hu) hω
  rintro _ ⟨f, hf, α, rfl⟩
  exact (contDiff_of_mem_polyScalar hf).smul contDiff_const

/-- Every homogeneous polynomial differential form is `C^∞`. -/
theorem contDiff_of_mem_homogPolyFormAt {x₀ : V} {p ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ homogPolyFormAt V x₀ p ℓ) : ContDiff ℝ ⊤ ω :=
  contDiff_of_mem_polyForm (homogPolyFormAt_le_polyForm x₀ le_rfl hω)

/-- **Higher-derivative vanishing for polynomial differential forms**:
for `ω ∈ polyForm V r ℓ` and `t > r`, `iteratedFDeriv ℝ t ω = 0`. -/
theorem iteratedFDeriv_eq_zero_of_mem_polyForm {r t ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ polyForm V r ℓ) (ht : r < t) : iteratedFDeriv ℝ t ω = 0 := by
  refine Submodule.span_induction ?_ (by ext x v; simp)
    (fun u w hu hw ihu ihw ↦ by
      ext x v; rw [iteratedFDeriv_add ((contDiff_of_mem_polyForm hu).of_le le_top)
        ((contDiff_of_mem_polyForm hw).of_le le_top), ihu, ihw, Pi.add_apply, Pi.zero_apply,
        add_zero])
    (fun c u hu ihu ↦ by
      ext x v; rw [iteratedFDeriv_const_smul_apply ((contDiff_of_mem_polyForm hu).contDiffAt.of_le
        le_top), ihu, Pi.zero_apply, smul_zero]) hω
  rintro _ ⟨f, hf, α, rfl⟩
  ext x v; rw [iteratedFDeriv_smul_const_apply ((contDiff_of_mem_polyScalar hf).contDiffAt.of_le
    le_top), iteratedFDeriv_eq_zero_of_mem_polyScalar hf ht]; simp

/-- Homogeneous scaling of `homogPolyFormAt V x₀ p ℓ`:
`ω (x₀ + t • v) = t ^ p • ω (x₀ + v)`. -/
theorem eval_add_smul_of_mem_homogPolyFormAt {x₀ : V} {p ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ homogPolyFormAt V x₀ p ℓ) (v : V) (t : ℝ) :
    ω (x₀ + t • v) = t ^ p • ω (x₀ + v) := by
  refine Submodule.span_induction ?_ (by simp only [Pi.zero_apply, smul_zero])
    (fun _ _ _ _ ihu ihw ↦ by simp only [Pi.add_apply, ihu, ihw, smul_add])
    (fun c _ _ ihu ↦ by rw [Pi.smul_apply, Pi.smul_apply, ihu, smul_comm]) hω
  rintro _ ⟨f, hf, α, rfl⟩
  dsimp only; rw [eval_add_smul_of_mem_homogPolyScalarAt hf v t, mul_smul]

/-- **Direct-sum independence of homogeneous polynomial forms**:
`iSupIndep (fun p ↦ homogPolyFormAt V x₀ p ℓ)`. -/
theorem iSupIndep_homogPolyFormAt (x₀ : V) (ℓ : ℕ) :
    iSupIndep (fun p ↦ homogPolyFormAt V x₀ p ℓ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum p hp
  ext x u
  let P : Polynomial ℝ := ∑ q ∈ s, Polynomial.C (f q x u) * Polynomial.X ^ q
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite {t : ℝ | P.eval t = 0} := by
      refine Set.infinite_univ.mono fun t _ ↦ ?_
      change Polynomial.evalRingHom t P = 0
      have hsum_t : (∑ q ∈ s, f q) (x₀ + t • (x - x₀)) u = 0 := by rw [hsum]; rfl
      rw [Finset.sum_apply, sum_apply] at hsum_t
      rw [_root_.map_sum, ← hsum_t]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hscl := eval_add_smul_of_mem_homogPolyFormAt (hf q hq) (x - x₀) t
      rw [add_sub_cancel] at hscl
      rw [hscl, smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact hinf (P.roots.toFinset.finite_toSet.subset fun t ht ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ht))
  have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Polynomial.lcoeff ℝ p Q) hP0
  rw [_root_.map_zero, _root_.map_sum] at hcoeff
  simpa [Polynomial.coeff_X_pow, hp] using hcoeff

/-- Post-composition with any linear map on alternating forms preserves `polyForm`. -/
theorem linearMap_comp_mem_polyForm {r k l : ℕ}
    (T : (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin l]→L[ℝ] ℝ))
    {ω : V → V [⋀^Fin k]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r k) :
    (fun x ↦ T (ω x)) ∈ polyForm V r l := by
  refine Submodule.span_induction ?_
    ((show (fun x ↦ T ((0 : V → V [⋀^Fin k]→L[ℝ] ℝ) x)) = 0 by ext; simp) ▸ Submodule.zero_mem _)
    (fun u w _ _ ihu ihw ↦
      (show (fun x ↦ T ((u + w) x)) = (fun x ↦ T (u x)) + (fun x ↦ T (w x)) by
        ext; simp [map_add]) ▸ Submodule.add_mem _ ihu ihw)
    (fun c u _ ihu ↦
      (show (fun x ↦ T ((c • u) x)) = c • (fun x ↦ T (u x)) by ext; simp [map_smul]) ▸
        Submodule.smul_mem _ c ihu) hω
  rintro _ ⟨f, hf, α, rfl⟩
  exact (show (fun x ↦ T (f x • α)) = fun x ↦ f x • T α by ext; simp [map_smul]) ▸
    smul_mem_polyForm hf (T α)

/-- In dimension `0`, every polynomial `0`-form is constant: `polyForm V r 0 = polyForm V 0 0`. -/
theorem polyForm_zero_of_finrank_zero [FiniteDimensional ℝ V]
    (h0 : Module.finrank ℝ V = 0) (r : ℕ) : polyForm V r 0 = polyForm V 0 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  refine le_antisymm ?_ (polyForm_mono (Nat.zero_le r))
  intro ω _
  exact mem_polyForm_zero_iff.mpr ⟨ω 0, funext fun x ↦ congrArg ω (Subsingleton.elim x 0)⟩

/-- In dimension `0`, every positive-degree polynomial form space vanishes:
`polyForm V r (ℓ + 1) = ⊥`. -/
theorem polyForm_succ_of_finrank_zero [FiniteDimensional ℝ V]
    (h0 : Module.finrank ℝ V = 0) (r ℓ : ℕ) : polyForm V r (ℓ + 1) = ⊥ := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  refine eq_bot_iff.mpr fun ω _ ↦ by
    rw [Submodule.mem_bot]
    ext x v
    rw [show v = 0 from funext fun _ ↦ Subsingleton.elim _ 0]
    exact (ω x).map_coord_zero (0 : Fin (ℓ + 1)) rfl

end PolyForm

/-! ### Section 4: Inner-Product Identity Theorems and Hodge Star Invariance -/

section InnerProductPoly

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Almost-everywhere identity theorem for scalar polynomials**: if `f ∈ polyScalar V r`
vanishes a.e. on a nonempty open set `U`, then `f = 0`. -/
theorem eq_zero_of_ae_eq_zero_of_mem_polyScalar [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {r : ℕ} {f : V → ℝ} (hf : f ∈ polyScalar V r)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hae : f =ᵐ[volume.restrict U] 0) : f = 0 :=
  eq_zero_of_eqOn_zero_of_isOpen_nonempty hf hU hne fun _ hx ↦
    MeasureTheory.Measure.eqOn_of_ae_eq hae (contDiff_of_mem_polyScalar hf).continuous.continuousOn
      continuousOn_const (hU.interior_eq.symm ▸ subset_closure) hx

/-- **Almost-everywhere identity theorem for polynomial differential forms**: if
`ω ∈ polyForm V r ℓ` vanishes a.e. on a nonempty open set `U`, then `ω = 0`. -/
theorem eq_zero_of_ae_eq_zero_of_mem_polyForm [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {r ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ polyForm V r ℓ) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hae : ω =ᵐ[volume.restrict U] 0) : ω = 0 := by
  have heqOn : Set.EqOn ω 0 U := MeasureTheory.Measure.eqOn_of_ae_eq hae
    (contDiff_of_mem_polyForm hω).continuous.continuousOn continuousOn_const
    (hU.interior_eq.symm ▸ subset_closure)
  ext x v
  exact congrFun (eq_zero_of_eqOn_zero_of_isOpen_nonempty ((mem_polyForm_iff.mp hω) v) hU hne
    fun y hy ↦ by rw [show ω y = 0 from heqOn hy]; rfl) x

/-- **Hodge star preserves `polyForm`**: for `k + l = finrank ℝ V`,
`ω ∈ polyForm V r k` implies `(x ↦ o.formHodgeStar hkl (ω x)) ∈ polyForm V r l`. -/
theorem formHodgeStar_mem_polyForm [FiniteDimensional ℝ V] {d : ℕ}
    [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))
    {r k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    {ω : V → V [⋀^Fin k]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r k) :
    (fun x ↦ o.formHodgeStar hkl (ω x)) ∈ polyForm V r l :=
  linearMap_comp_mem_polyForm (o.formHodgeStar hkl).toLinearMap hω

/-- **Inverse Hodge star preserves `polyForm`**: for `k + l = finrank ℝ V`,
`ω ∈ polyForm V r l` implies `(x ↦ (o.formHodgeStar hkl).symm (ω x)) ∈ polyForm V r k`. -/
theorem formHodgeStar_symm_mem_polyForm [FiniteDimensional ℝ V] {d : ℕ}
    [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))
    {r k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    {ω : V → V [⋀^Fin l]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r l) :
    (fun x ↦ (o.formHodgeStar hkl).symm (ω x)) ∈ polyForm V r k :=
  linearMap_comp_mem_polyForm (o.formHodgeStar hkl).symm.toLinearMap hω

end InnerProductPoly

/-! ### Section 5: Exterior Derivative on Polynomial Differential Forms -/

section ExtDerivPoly

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem extDeriv_zero_form {ℓ : ℕ} :
    extDeriv (0 : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) = 0 := by
  ext x v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Additivity of `extDeriv` over finite sums of differentiable forms. -/
theorem extDeriv_sum_of_differentiable {ι : Type*} {ℓ : ℕ} (s : Finset ι)
    (g : ι → (V → V [⋀^Fin ℓ]→L[ℝ] ℝ)) (hg : ∀ i ∈ s, Differentiable ℝ (g i)) :
    extDeriv (∑ i ∈ s, g i) = ∑ i ∈ s, extDeriv (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extDeriv_zero_form]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : Differentiable ℝ (g a) := hg a (Finset.mem_insert_self a s)
    have hs : Differentiable ℝ (∑ i ∈ s, g i) := by
      have hfun : (∑ i ∈ s, g i) = fun x ↦ ∑ i ∈ s, g i x := by ext x; simp
      rw [hfun]; exact Differentiable.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    ext x v
    rw [extDeriv_add (ha x) (hs x), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]; rfl

/-- Exterior derivative vanishes on `polyForm V 0 ℓ`. -/
theorem extDeriv_eq_zero_of_mem_polyForm_zero {ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ polyForm V 0 ℓ) : extDeriv ω = 0 := by
  obtain ⟨α, rfl⟩ := mem_polyForm_zero_iff.mp hω
  ext x v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Exterior derivative vanishes on constant (degree-`0` homogeneous) differential forms. -/
theorem extDeriv_eq_zero_of_mem_homogPolyFormAt_zero {x₀ : V} {ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ homogPolyFormAt V x₀ 0 ℓ) : extDeriv ω = 0 :=
  extDeriv_eq_zero_of_mem_polyForm_zero (homogPolyFormAt_le_polyForm x₀ le_rfl hω)

/-- The exterior derivative lowers homogeneous polynomial degree by `1`. -/
theorem extDeriv_mem_homogPolyFormAt {x₀ : V} {p ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ homogPolyFormAt V x₀ (p + 1) ℓ) :
    extDeriv ω ∈ homogPolyFormAt V x₀ p (ℓ + 1) := by
  refine Submodule.span_induction ?_
    (by rw [extDeriv_zero_form]; exact Submodule.zero_mem _)
    (fun u w hu hw ihu ihw ↦ by
      rw [show extDeriv (u + w) = extDeriv u + extDeriv w from funext fun x ↦
        extDeriv_add ((contDiff_of_mem_homogPolyFormAt hu).differentiable (by simp) x)
          ((contDiff_of_mem_homogPolyFormAt hw).differentiable (by simp) x)]
      exact Submodule.add_mem _ ihu ihw)
    (fun c u _ ihu ↦ by
      rw [show extDeriv (c • u) = c • extDeriv u from funext fun _ ↦ extDeriv_smul c u]
      exact Submodule.smul_mem _ c ihu) hω
  rintro _ ⟨f, hf, α, rfl⟩
  refine Submodule.span_induction (p := fun g _ ↦
      extDeriv (fun x ↦ g x • α) ∈ homogPolyFormAt V x₀ p (ℓ + 1)) ?_
    (by rw [show (fun x ↦ (0 : V → ℝ) x • α) = 0 by ext; simp, extDeriv_zero_form]
        exact Submodule.zero_mem _)
    (fun u w hu hw ihu ihw ↦ by
      rw [show (fun x ↦ (u + w) x • α) = (fun x ↦ u x • α) + (fun x ↦ w x • α) by
          ext; simp [add_smul],
        show extDeriv ((fun x ↦ u x • α) + (fun x ↦ w x • α)) =
          extDeriv (fun x ↦ u x • α) + extDeriv (fun x ↦ w x • α) from funext fun x ↦
          extDeriv_add ((contDiff_of_mem_homogPolyScalarAt hu).smul contDiff_const |>.differentiable
              (by simp) x)
            ((contDiff_of_mem_homogPolyScalarAt hw).smul contDiff_const |>.differentiable
              (by simp) x)]
      exact Submodule.add_mem _ ihu ihw)
    (fun c u _ ihu ↦ by
      rw [show (fun x ↦ (c • u) x • α) = c • (fun x ↦ u x • α) by ext; simp [mul_smul],
        show extDeriv (c • (fun x ↦ u x • α)) = c • extDeriv (fun x ↦ u x • α) from
          funext fun _ ↦ extDeriv_smul c _]
      exact Submodule.smul_mem _ c ihu) hf
  rintro _ ⟨L, rfl⟩
  have hclm : ∀ g : V →L[ℝ] (V [⋀^Fin ℓ]→L[ℝ] ℝ),
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ g =
        ContinuousAlternatingMap.alternatizeUncurryFin g := fun _ ↦ rfl
  rw [show extDeriv (fun x ↦ (∏ i : Fin (p + 1), L i (x - x₀)) • α) =
      ∑ i : Fin (p + 1), fun x ↦ (∏ k : Fin p, L (i.succAbove k) (x - x₀)) •
        ContinuousAlternatingMap.alternatizeUncurryFin ((L i).smulRight α) by
    ext x v
    have hfd : fderiv ℝ (fun y ↦ (∏ i, L i (y - x₀)) • α) x =
        ∑ i : Fin (p + 1), (∏ k : Fin p, L (i.succAbove k) (x - x₀)) • (L i).smulRight α := by
      rw [fderiv_smul_const (hasFDerivAt_prod_clm x₀ L x).differentiableAt,
        (hasFDerivAt_prod_clm x₀ L x).fderiv]
      ext u w
      simp only [ContinuousLinearMap.smulRight_apply, sum_apply,
        smul_apply, smul_eq_mul, prod_erase_eq_prod_succAbove]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [extDeriv, hfd, ← hclm, _root_.map_sum]
    simp only [hclm, ContinuousAlternatingMap.alternatizeUncurryFin_smul, Finset.sum_apply,
      sum_apply, smul_apply]]
  exact Submodule.sum_mem _ fun i _ ↦
    smul_mem_homogPolyFormAt (prod_mem_homogPolyScalarAt x₀ fun k ↦ L (i.succAbove k)) _

/-- The exterior derivative maps `polyForm V (r + 1) ℓ` into `polyForm V r (ℓ + 1)`. -/
theorem extDeriv_mem_polyForm {r ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ polyForm V (r + 1) ℓ) : extDeriv ω ∈ polyForm V r (ℓ + 1) := by
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyForm 0 hω
  rw [extDeriv_sum_of_differentiable Finset.univ c fun p _ ↦
    (contDiff_of_mem_homogPolyFormAt (hc p)).differentiable (by simp)]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rcases hval : p.val with _ | q
  · rw [extDeriv_eq_zero_of_mem_homogPolyFormAt_zero (hval ▸ hc p)]; exact Submodule.zero_mem _
  · exact homogPolyFormAt_le_polyForm 0 (by omega) (extDeriv_mem_homogPolyFormAt (hval ▸ hc p))

/-- `d(dω) = 0` for every polynomial differential form `ω`. -/
theorem extDeriv_extDeriv_of_mem_polyForm {r ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ polyForm V r ℓ) : extDeriv (extDeriv ω) = 0 :=
  funext fun x ↦ extDeriv_extDeriv_apply ((contDiff_of_mem_polyForm hω).contDiffAt (n := ⊤))
    (by simp)

variable (V) in
/-- The exterior derivative restricted to `polyForm V r ℓ` as a linear map into differential
`(ℓ + 1)`-forms. -/
def extDerivPolyL (r ℓ : ℕ) :
    polyForm V r ℓ →ₗ[ℝ] (V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) where
  toFun ω := extDeriv ω.val
  map_add' ω₁ ω₂ := funext fun x ↦
    extDeriv_add ((contDiff_of_mem_polyForm ω₁.property).differentiable (by simp) x)
      ((contDiff_of_mem_polyForm ω₂.property).differentiable (by simp) x)
  map_smul' c ω := funext fun _ ↦ extDeriv_smul c ω.val

@[simp]
theorem extDerivPolyL_apply (r ℓ : ℕ) (ω : polyForm V r ℓ) :
    extDerivPolyL V r ℓ ω = extDeriv ω.val := rfl

end ExtDerivPoly

end ExteriorCalculus

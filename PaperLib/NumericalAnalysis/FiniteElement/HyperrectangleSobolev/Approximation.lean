module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Polynomial Inverse Inequalities and Bramble–Hilbert Approximation on Hyperrectangles

Develops multivariate coordinate-degree (`coordPolySubmodule`) and total-degree
(`totalDegreePolySubmodule`) polynomial subspaces on `EuclideanSpace ℝ (Fin n)`, their canonical
embeddings into `W^{m, 2}(U)`, scale-invariant `H^k`–`L^2` polynomial inverse inequalities on
hyperrectangles, and uniform Deny–Lions / Bramble–Hilbert polynomial approximation estimates on
aspect-ratio-bounded open hyperrectangles.

## Main declarations
- `FiniteElement.monomialFun`, `FiniteElement.coordPolySubmodule`,
  `FiniteElement.totalDegreePolySubmodule`, `FiniteElement.smoothToWkp`,
  `FiniteElement.polyToWkp`, `FiniteElement.polyToWkpLM`
- `FiniteElement.polyToWkp_value_injective_zero_one`,
  `FiniteElement.exists_poly_inverse_ineq_unit_cube`,
  `FiniteElement.exists_poly_inverse_ineq_const`
- `FiniteElement.exists_unit_cube_poly_approx_const`,
  `FiniteElement.exists_box_poly_approx_const`,
  `FiniteElement.exists_box_coordPoly_approx_const`
- `FiniteElement.exists_box_sobolev_witness`,
  `FiniteElement.exists_not_hasBoundedAspectRatio_witness`

## References

* Shicheng Liu, Xiangyun Meng, Qilong Zhai, *Convergence analysis of a weak Galerkin finite
  element method on a Shishkin mesh for a singularly perturbed fourth-order problem in 2D*,
  arXiv:2306.15867 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

namespace FiniteElement

section Polynomials

variable {n : ℕ}

/-- Multivariate coordinate monomial `x ↦ ∏ i, (x i) ^ (α i)` on `EuclideanSpace ℝ (Fin n)`. -/
def monomialFun (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

theorem monomialFun_def (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    monomialFun α x = ∏ i : Fin n, (x i) ^ (α i) := by rfl

theorem contDiff_monomialFun (α : Fin n → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (monomialFun α) := by
  have h : monomialFun α = fun x ↦ ∏ i ∈ (Finset.univ : Finset (Fin n)),
      (EuclideanSpace.proj i x) ^ (α i) := rfl
  rw [h]
  exact contDiff_prod fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff (n := (⊤ : ℕ∞))).pow (α i)

/-- Subspace `𝒬_p` of tensor-product polynomials on `EuclideanSpace ℝ (Fin n)` of coordinate
  degree at most `p i` in variable `i`. -/
def coordPolySubmodule (p : Fin n → ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin n → ℕ, (∀ i, α i ≤ p i) ∧ f = monomialFun α}

theorem coordPolySubmodule_def (p : Fin n → ℕ) :
    coordPolySubmodule p =
      Submodule.span ℝ {f | ∃ α : Fin n → ℕ, (∀ i, α i ≤ p i) ∧ f = monomialFun α} := by rfl

theorem monomialFun_mem_coordPolySubmodule {p α : Fin n → ℕ} (hα : ∀ i, α i ≤ p i) :
    monomialFun α ∈ coordPolySubmodule p :=
  Submodule.subset_span ⟨α, hα, rfl⟩

/-- Subspace `𝒫_d` of multivariate polynomials on `EuclideanSpace ℝ (Fin n)` of total degree at
  most `d`. -/
def totalDegreePolySubmodule (n d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin n → ℕ, (∑ i : Fin n, α i) ≤ d ∧ f = monomialFun α}

theorem totalDegreePolySubmodule_def (n d : ℕ) :
    totalDegreePolySubmodule n d =
      Submodule.span ℝ {f | ∃ α : Fin n → ℕ, (∑ i : Fin n, α i) ≤ d ∧ f = monomialFun α} := by rfl

theorem monomialFun_mem_totalDegreePolySubmodule {d : ℕ} {α : Fin n → ℕ}
    (hα : (∑ i : Fin n, α i) ≤ d) : monomialFun α ∈ totalDegreePolySubmodule n d :=
  Submodule.subset_span ⟨α, hα, rfl⟩

/-- Inclusion `𝒫_d ≤ 𝒬_p` whenever `d ≤ p i` for every coordinate `i`. -/
theorem totalDegreePolySubmodule_le_coordPolySubmodule {d : ℕ} {p : Fin n → ℕ}
    (hdp : ∀ i, d ≤ p i) : totalDegreePolySubmodule n d ≤ coordPolySubmodule p := by
  rw [totalDegreePolySubmodule_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, hα, rfl⟩
  exact monomialFun_mem_coordPolySubmodule fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)).trans
      (hα.trans (hdp i))

theorem totalDegreePolySubmodule_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    totalDegreePolySubmodule n d₁ ≤ totalDegreePolySubmodule n d₂ := by
  rw [totalDegreePolySubmodule_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, hα, rfl⟩
  exact monomialFun_mem_totalDegreePolySubmodule (hα.trans hd)

instance finiteDimensional_coordPolySubmodule (p : Fin n → ℕ) :
    FiniteDimensional ℝ (coordPolySubmodule p) := by
  let S : Set (Fin n → ℕ) := {α | ∀ i, α i ≤ p i}
  have hSfin : S.Finite :=
    (Set.Finite.pi fun i ↦ Set.finite_Iic (p i)).subset fun α hα i _ ↦ hα i
  have hgen : {f : EuclideanSpace ℝ (Fin n) → ℝ |
      ∃ α : Fin n → ℕ, (∀ i, α i ≤ p i) ∧ f = monomialFun α} = monomialFun '' S := by
    ext f; simp [S, eq_comm]
  rw [coordPolySubmodule_def, hgen]
  exact FiniteDimensional.span_of_finite ℝ (hSfin.image monomialFun)

instance finiteDimensional_totalDegreePolySubmodule (n d : ℕ) :
    FiniteDimensional ℝ (totalDegreePolySubmodule n d) :=
  Submodule.finiteDimensional_of_le
    (totalDegreePolySubmodule_le_coordPolySubmodule (p := fun _ ↦ d) fun _ ↦ le_rfl)

theorem contDiff_of_mem_coordPolySubmodule {p : Fin n → ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    ContDiff ℝ (⊤ : ℕ∞) q := by
  rw [coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ contDiff_const
    (fun _ _ _ _ hf hg ↦ hf.add hg) (fun c _ _ hf ↦ hf.const_smul c) hq
  rintro _ ⟨α, _, rfl⟩
  exact contDiff_monomialFun α

theorem contDiff_of_mem_totalDegreePolySubmodule {d : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ totalDegreePolySubmodule n d) :
    ContDiff ℝ (⊤ : ℕ∞) q :=
  contDiff_of_mem_coordPolySubmodule
    (totalDegreePolySubmodule_le_coordPolySubmodule (p := fun _ ↦ d) (fun _ ↦ le_rfl) hq)

private theorem monomialFun_mul_affine_factor (j : Fin n) (a₀ a₁ : ℝ) (α : Fin n → ℕ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ (a₀ + a₁ * x j) * monomialFun α x) =
      a₀ • monomialFun α + a₁ • monomialFun (Function.update α j (α j + 1)) := by
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomialFun_def]
  have hprod : x j * ∏ i : Fin n, (x i) ^ (α i) =
      ∏ i : Fin n, (x i) ^ (Function.update α j (α j + 1) i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (x i) ^ (α i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (x i) ^ (Function.update α j (α j + 1) i)) (Finset.mem_univ j)]
    have herase : ∏ i ∈ Finset.univ.erase j, (x i) ^ (Function.update α j (α j + 1) i) =
        ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, herase, pow_succ', mul_assoc]
  calc (a₀ + a₁ * x j) * ∏ i, (x i) ^ (α i)
      = a₀ * ∏ i, (x i) ^ (α i) + a₁ * (x j * ∏ i, (x i) ^ (α i)) := by ring
    _ = a₀ * ∏ i, (x i) ^ (α i) +
        a₁ * ∏ i, (x i) ^ (Function.update α j (α j + 1) i) := by rw [hprod]

theorem comp_axisAffine_mem_coordPolySubmodule {p : Fin n → ℕ}
    (c s : Fin n → ℝ) {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      q (WithLp.toLp 2 (fun i ↦ c i + s i * x i))) ∈ coordPolySubmodule p := by
  have hcoord_mono : ∀ {r₁ r₂ : Fin n → ℕ}, (∀ i, r₁ i ≤ r₂ i) →
      coordPolySubmodule r₁ ≤ coordPolySubmodule r₂ := fun hr ↦
    Submodule.span_le.mpr fun _ ⟨α, hα, h⟩ ↦ h ▸ monomialFun_mem_coordPolySubmodule
      fun i ↦ (hα i).trans (hr i)
  have hmul_coord : ∀ (j : Fin n) (a₀ a₁ : ℝ) {r : Fin n → ℕ}
      {f : EuclideanSpace ℝ (Fin n) → ℝ}, f ∈ coordPolySubmodule r →
      (fun x ↦ (a₀ + a₁ * x j) * f x) ∈ coordPolySubmodule (Function.update r j (r j + 1)) := by
    intro j a₀ a₁ r f hf
    rw [coordPolySubmodule_def] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨α, hα, rfl⟩
      rw [monomialFun_mul_affine_factor]
      refine Submodule.add_mem _
        (Submodule.smul_mem _ a₀ (monomialFun_mem_coordPolySubmodule fun i ↦ ?_))
        (Submodule.smul_mem _ a₁ (monomialFun_mem_coordPolySubmodule fun i ↦ ?_))
      · by_cases hij : i = j
        · subst hij; simp [Nat.le_succ_of_le (hα i)]
        · simp [hij, hα i]
      · by_cases hij : i = j
        · subst hij; simp [hα i]
        · simp [hij, hα i]
    · have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦
          (a₀ + a₁ * x j) * (0 : EuclideanSpace ℝ (Fin n) → ℝ) x) = 0 := by ext x; simp
      rw [h0]; exact (coordPolySubmodule (Function.update r j (r j + 1))).zero_mem
    · intro g₁ g₂ _ _ h1 h2
      have : (fun x ↦ (a₀ + a₁ * x j) * (g₁ + g₂) x) =
          (fun x ↦ (a₀ + a₁ * x j) * g₁ x) + (fun x ↦ (a₀ + a₁ * x j) * g₂ x) := by
        ext x; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ h1 h2
    · intro t g _ hg
      have : (fun x ↦ (a₀ + a₁ * x j) * (t • g) x) = t • (fun x ↦ (a₀ + a₁ * x j) * g x) := by
        ext x; simp [mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ t hg
  have hmul_pow : ∀ (j : Fin n) (k : ℕ) {r : Fin n → ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
      f ∈ coordPolySubmodule r →
      (fun x ↦ (c j + s j * x j) ^ k * f x) ∈
        coordPolySubmodule (Function.update r j (r j + k)) := by
    intro j k
    induction k with
    | zero => intro r f hf; simpa [Function.update_eq_self] using hf
    | succ k ih =>
      intro r f hf
      have h1 := hmul_coord j (c j) (s j) (ih hf)
      have hupd : Function.update (Function.update r j (r j + k)) j
          (Function.update r j (r j + k) j + 1) = Function.update r j (r j + (k + 1)) := by
        ext i; by_cases hij : i = j <;> simp [hij, Nat.add_assoc]
      rw [hupd] at h1
      simpa only [pow_succ', mul_assoc] using h1
  rw [coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
    (fun t _ _ hg ↦ Submodule.smul_mem _ t hg) hq
  · rintro _ ⟨α, hα, rfl⟩
    have hfinset : ∀ (S : Finset (Fin n)),
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ S, (c i + s i * x i) ^ (α i)) ∈
          coordPolySubmodule (fun i ↦ if i ∈ S then α i else 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h1 : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) = monomialFun (fun _ ↦ 0) := by
          ext x; simp [monomialFun_def]
        simpa [h1] using monomialFun_mem_coordPolySubmodule (p := fun _ ↦ 0) (α := fun _ ↦ 0)
          (fun _ ↦ le_rfl)
      | insert j S hj ih =>
        have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
            ∏ i ∈ insert j S, (c i + s i * x i) ^ (α i)) =
            fun x ↦ (c j + s j * x j) ^ (α j) * ∏ i ∈ S, (c i + s i * x i) ^ (α i) := by
          ext x; rw [Finset.prod_insert hj]
        rw [hfun]
        refine hcoord_mono (fun i ↦ ?_) (hmul_pow j (α j) ih)
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
    have hle : coordPolySubmodule
        (fun i : Fin n ↦ if i ∈ (Finset.univ : Finset (Fin n)) then α i else 0) ≤
        coordPolySubmodule p :=
      hcoord_mono fun i ↦ by simp [hα i]
    exact hle (hfinset Finset.univ)
  · exact (coordPolySubmodule p).zero_mem

theorem comp_boxAffineMap_mem_coordPolySubmodule {p : Fin n → ℕ}
    (a b : Fin n → ℝ) {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    (fun x ↦ q (boxAffineMap a b x)) ∈ coordPolySubmodule p := by
  have heq : (fun x ↦ q (boxAffineMap a b x)) =
      fun x ↦ q (WithLp.toLp 2 (fun i ↦ a i + (b i - a i) * x i)) := by
    ext x; congr 1; ext i; simp
  rw [heq]; exact comp_axisAffine_mem_coordPolySubmodule a (fun i ↦ b i - a i) hq

theorem comp_axisAffine_mem_totalDegreePolySubmodule {d : ℕ}
    (c s : Fin n → ℝ) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : q ∈ totalDegreePolySubmodule n d) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      q (WithLp.toLp 2 (fun i ↦ c i + s i * x i))) ∈ totalDegreePolySubmodule n d := by
  have hmul_coord : ∀ (j : Fin n) (a₀ a₁ : ℝ) {r : ℕ}
      {f : EuclideanSpace ℝ (Fin n) → ℝ}, f ∈ totalDegreePolySubmodule n r →
      (fun x ↦ (a₀ + a₁ * x j) * f x) ∈ totalDegreePolySubmodule n (r + 1) := by
    intro j a₀ a₁ r f hf
    rw [totalDegreePolySubmodule_def] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨α, hα, rfl⟩
      rw [monomialFun_mul_affine_factor]
      have hsum_upd : ∑ i : Fin n, Function.update α j (α j + 1) i = (∑ i : Fin n, α i) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ (Function.update α j (α j + 1)) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
        have herase : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j + 1) i =
            ∑ i ∈ Finset.univ.erase j, α i :=
          Finset.sum_congr rfl fun i hi ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hi) (α j + 1) α
        rw [Function.update_self, herase]; omega
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a₀ (monomialFun_mem_totalDegreePolySubmodule (Nat.le_succ_of_le hα)))
        (Submodule.smul_mem _ a₁ (monomialFun_mem_totalDegreePolySubmodule (by omega)))
    · have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦
          (a₀ + a₁ * x j) * (0 : EuclideanSpace ℝ (Fin n) → ℝ) x) = 0 := by ext x; simp
      rw [h0]; exact (totalDegreePolySubmodule n (r + 1)).zero_mem
    · intro g₁ g₂ _ _ h1 h2
      have : (fun x ↦ (a₀ + a₁ * x j) * (g₁ + g₂) x) =
          (fun x ↦ (a₀ + a₁ * x j) * g₁ x) + (fun x ↦ (a₀ + a₁ * x j) * g₂ x) := by
        ext x; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ h1 h2
    · intro t g _ hg
      have : (fun x ↦ (a₀ + a₁ * x j) * (t • g) x) = t • (fun x ↦ (a₀ + a₁ * x j) * g x) := by
        ext x; simp [mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ t hg
  have hmul_pow : ∀ (j : Fin n) (k : ℕ) {r : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
      f ∈ totalDegreePolySubmodule n r →
      (fun x ↦ (c j + s j * x j) ^ k * f x) ∈ totalDegreePolySubmodule n (r + k) := by
    intro j k
    induction k with
    | zero => intro r f hf; simpa using hf
    | succ k ih =>
      intro r f hf
      simpa only [pow_succ', mul_assoc, Nat.add_assoc] using hmul_coord j (c j) (s j) (ih hf)
  rw [totalDegreePolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
    (fun t _ _ hg ↦ Submodule.smul_mem _ t hg) hq
  · rintro _ ⟨α, hα, rfl⟩
    have hfinset : ∀ (S : Finset (Fin n)),
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ S, (c i + s i * x i) ^ (α i)) ∈
          totalDegreePolySubmodule n (∑ i ∈ S, α i) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h1 : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) = monomialFun (fun _ ↦ 0) := by
          ext x; simp [monomialFun_def]
        simpa [h1] using monomialFun_mem_totalDegreePolySubmodule (d := 0) (α := fun _ ↦ 0)
          (by simp)
      | insert j S hj ih =>
        have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
            ∏ i ∈ insert j S, (c i + s i * x i) ^ (α i)) =
            fun x ↦ (c j + s j * x j) ^ (α j) * ∏ i ∈ S, (c i + s i * x i) ^ (α i) := by
          ext x; rw [Finset.prod_insert hj]
        rw [hfun, Finset.sum_insert hj, Nat.add_comm]
        exact hmul_pow j (α j) ih
    exact totalDegreePolySubmodule_mono hα (hfinset Finset.univ)
  · exact (totalDegreePolySubmodule n d).zero_mem

theorem comp_boxAffineMapInv_mem_totalDegreePolySubmodule {d : ℕ}
    {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : q ∈ totalDegreePolySubmodule n d) :
    (fun y ↦ q (boxAffineMapInv hab y)) ∈ totalDegreePolySubmodule n d := by
  have heq : (fun y ↦ q (boxAffineMapInv hab y)) =
      fun y ↦ q (WithLp.toLp 2 (fun i ↦ (-((b i - a i)⁻¹ * a i)) + (b i - a i)⁻¹ * y i)) := by
    ext y; congr 1; ext i; simp only [boxAffineMapInv_apply]; ring
  rw [heq]
  exact comp_axisAffine_mem_totalDegreePolySubmodule (fun i ↦ -((b i - a i)⁻¹ * a i))
    (fun i ↦ (b i - a i)⁻¹) hq

/-- Membership in `W^{m, 2}(U)` of every smooth function on `ℝ^n` restricted to a bounded open
  set `U`. -/
theorem exists_wkp_of_contDiff_of_isBounded {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ u : TauCeti.Wkp volume U 2 m,
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] f :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    ((hf.of_le (by simp)).contDiffOn) hUb.isCompact_closure subset_closure (subset_univ _)

/-- Canonical `W^{m, 2}(U)` element associated to a smooth function `f` on `ℝ^n` over a bounded
  open set `U`. -/
def smoothToWkp (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    TauCeti.Wkp volume U 2 m :=
  (exists_wkp_of_contDiff_of_isBounded hUb m hf).choose

theorem value_smoothToWkp_ae (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (TauCeti.Wkp.value m (smoothToWkp U hUb m f hf) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict U] f :=
  (exists_wkp_of_contDiff_of_isBounded hUb m hf).choose_spec

/-- Canonical `W^{m, 2}(U)` element associated to a coordinate polynomial `q ∈
  coordPolySubmodule p` on a bounded open set `U`. -/
def polyToWkp (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {p : Fin n → ℕ} (q : coordPolySubmodule p) : TauCeti.Wkp volume U 2 m :=
  smoothToWkp U hUb m q.val (contDiff_of_mem_coordPolySubmodule q.property)

theorem value_polyToWkp_ae (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {p : Fin n → ℕ} (q : coordPolySubmodule p) :
    (TauCeti.Wkp.value m (polyToWkp U hUb m q) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict U] q.val :=
  value_smoothToWkp_ae U hUb m q.val (contDiff_of_mem_coordPolySubmodule q.property)

@[simp, grind =]
theorem polyToWkp_add (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {p : Fin n → ℕ} (q₁ q₂ : coordPolySubmodule p) :
    polyToWkp U hUb m (q₁ + q₂) = polyToWkp U hUb m q₁ + polyToWkp U hUb m q₂ := by
  apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_add]
  filter_upwards [value_polyToWkp_ae U hUb m (q₁ + q₂), value_polyToWkp_ae U hUb m q₁,
    value_polyToWkp_ae U hUb m q₂,
    Lp.coeFn_add (TauCeti.Wkp.value m (polyToWkp U hUb m q₁))
      (TauCeti.Wkp.value m (polyToWkp U hUb m q₂))] with x h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2]; rfl

@[simp, grind =]
theorem polyToWkp_smul (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {p : Fin n → ℕ} (c : ℝ) (q : coordPolySubmodule p) :
    polyToWkp U hUb m (c • q) = c • polyToWkp U hUb m q := by
  apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_smul]
  filter_upwards [value_polyToWkp_ae U hUb m (c • q), value_polyToWkp_ae U hUb m q,
    Lp.coeFn_smul c (TauCeti.Wkp.value m (polyToWkp U hUb m q))] with x hcq hq hsmul
  rw [hcq, hsmul, Pi.smul_apply, hq]; rfl

/-- Linear map embedding `coordPolySubmodule p` into `W^{m, 2}(U)` on a bounded open set `U`. -/
def polyToWkpLM (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ) (p : Fin n → ℕ) :
    coordPolySubmodule p →ₗ[ℝ] TauCeti.Wkp volume U 2 m where
  toFun := polyToWkp U hUb m
  map_add' := polyToWkp_add U hUb m
  map_smul' := polyToWkp_smul U hUb m

@[simp, grind =]
theorem polyToWkpLM_apply (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    (p : Fin n → ℕ) (q : coordPolySubmodule p) :
    polyToWkpLM U hUb m p q = polyToWkp U hUb m q := by rfl

private theorem eq_zero_on_openBox_of_ae_zero {a b : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume.restrict (openBox a b : Set _), f x = 0) :
    ∀ x ∈ openBox a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hopen : IsOpen ((openBox a b : Set _) ∩ {y | f y ≠ 0}) :=
    (openBox a b).isOpen.inter (isOpen_ne.preimage hf)
  have hpos : 0 < volume ((openBox a b : Set _) ∩ {y | f y ≠ 0}) :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  rw [ae_restrict_iff' (openBox a b).isOpen.measurableSet] at hae
  have hmeas0 : volume {y | y ∈ (openBox a b : Set _) ∧ f y ≠ 0} = 0 := by
    simpa [ae_iff, not_imp] using hae
  exact hpos.ne' (measure_mono_null (fun _ hy ↦ hy) hmeas0)

private theorem eq_zero_of_eq_zero_on_openBox
    {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {p : Fin n → ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ coordPolySubmodule p)
    (hq0 : ∀ x ∈ openBox a b, q x = 0) : q = 0 := by
  induction n with
  | zero =>
    ext x; exact hq0 x (mem_openBox_iff.mpr fun i ↦ Fin.elim0 i)
  | succ n ih =>
    let tail : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i.succ)
    have hdecomp : ∀ {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, f ∈ coordPolySubmodule p →
        ∃ c : Fin (p 0 + 1) → (EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ j, c j ∈ coordPolySubmodule (fun i : Fin n ↦ p i.succ)) ∧
          ∀ x, f x = ∑ j : Fin (p 0 + 1), c j (tail x) * (x 0) ^ j.val := by
      intro f hf
      rw [coordPolySubmodule_def] at hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨α, hα, rfl⟩
        let j0 : Fin (p 0 + 1) := ⟨α 0, Nat.lt_succ_of_le (hα 0)⟩
        refine ⟨fun j ↦ if j = j0 then monomialFun (fun i : Fin n ↦ α i.succ) else 0,
          fun j ↦ by
            by_cases hj : j = j0
            · simpa [hj] using monomialFun_mem_coordPolySubmodule fun i ↦ hα i.succ
            · simp [hj],
          fun x ↦ ?_⟩
        rw [Finset.sum_eq_single j0]
        · simp only [↓reduceIte, monomialFun_def, Fin.prod_univ_succ, tail, mul_comm, j0]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, fun x ↦ by simp⟩
      · rintro _ _ _ _ ⟨c₁, hc₁, hf₁⟩ ⟨c₂, hc₂, hf₂⟩
        refine ⟨fun j ↦ c₁ j + c₂ j, fun j ↦ Submodule.add_mem _ (hc₁ j) (hc₂ j), fun x ↦ ?_⟩
        simp only [Pi.add_apply, hf₁ x, hf₂ x, add_mul, Finset.sum_add_distrib]
      · rintro r _ _ ⟨c, hc, hf⟩
        refine ⟨fun j ↦ r • c j, fun j ↦ Submodule.smul_mem _ r (hc j), fun x ↦ ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, hf x, Finset.mul_sum, mul_assoc]
    obtain ⟨c, hc, hq_eq⟩ := hdecomp hq
    have hc_zero : ∀ j : Fin (p 0 + 1), c j = 0 := by
      have hcy : ∀ y ∈ openBox (fun i : Fin n ↦ a i.succ) (fun i : Fin n ↦ b i.succ),
          ∀ j : Fin (p 0 + 1), c j y = 0 := by
        intro y hy
        let P : Polynomial ℝ := ∑ j : Fin (p 0 + 1), Polynomial.C (c j y) * Polynomial.X ^ j.val
        have hP_zero : ∀ t ∈ Ioo (a 0) (b 0), Polynomial.eval t P = 0 := by
          intro t ht
          let x : EuclideanSpace ℝ (Fin (n + 1)) :=
            WithLp.toLp 2 (Fin.cons t (fun i : Fin n ↦ y i))
          have hx : x ∈ openBox a b := mem_openBox_iff.mpr fun i ↦
            Fin.cases (by simpa [x] using ht)
              (fun k ↦ by simpa [x] using (mem_openBox_iff.mp hy) k) i
          have htail : tail x = y := by ext k; simp [tail, x]
          have hx0 : x 0 = t := by simp [x]
          have hval : Polynomial.eval t P = q x := by
            rw [hq_eq x, htail, hx0]
            simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
          rw [hval]; exact hq0 x hx
        have hP : P = 0 := by
          by_contra hne
          have hsub : Ioo (a 0) (b 0) ⊆ (P.roots.toFinset : Set ℝ) := fun t ht ↦ by
            simp [Polynomial.mem_roots hne, hP_zero t ht]
          exact (Set.Ioo_infinite (hab 0)) ((P.roots.toFinset.finite_toSet).subset hsub)
        intro j
        have hcoeff : P.coeff j.val = 0 := by rw [hP]; simp
        have hcalc : P.coeff j.val = c j y := by
          have hl : P.coeff j.val = ∑ k : Fin (p 0 + 1),
              (Polynomial.C (c k y) * Polynomial.X ^ k.val).coeff j.val := by
            simpa only [P, Polynomial.lcoeff_apply] using
              map_sum (Polynomial.lcoeff ℝ j.val)
                (fun k : Fin (p 0 + 1) ↦ Polynomial.C (c k y) * Polynomial.X ^ k.val) Finset.univ
          rw [hl, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
            intro h; exact absurd (Fin.ext h.symm) hkj
          · intro h; exact absurd (Finset.mem_univ j) h
        linarith
      intro j
      exact ih (fun i ↦ hab i.succ) (hc j) (fun y hy ↦ hcy y hy j)
    ext x; rw [hq_eq x]; simp [hc_zero]

/-- Injectivity of `L^2((0, 1)^n)` evaluation on `coordPolySubmodule p`. -/
theorem polyToWkp_value_injective_zero_one (k : ℕ) (p : Fin n → ℕ) :
    Function.Injective (fun q : coordPolySubmodule p ↦
      TauCeti.Wkp.value k (polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ))
        (isBounded_openBox 0 1) k q)) := by
  intro q₁ q₂ h
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  have h1 := value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) k q₁
  have h2 := value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) k q₂
  have h1' : (TauCeti.Wkp.value k (polyToWkp Q₀ (isBounded_openBox 0 1) k q₂) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Q₀] q₁.val := by
    simpa only [Q₀, h] using h1
  have hae : ∀ᵐ x ∂volume.restrict (Q₀ : Set _), (q₁.val - q₂.val) x = 0 :=
    (h1'.symm.trans h2).mono fun x hx ↦ sub_eq_zero.mpr hx
  have hmem : q₁.val - q₂.val ∈ coordPolySubmodule p := Submodule.sub_mem _ q₁.property q₂.property
  have hzero : q₁.val - q₂.val = 0 := eq_zero_of_eq_zero_on_openBox (a := 0) (b := 1)
    (fun _ ↦ zero_lt_one) hmem
    (eq_zero_on_openBox_of_ae_zero (contDiff_of_mem_coordPolySubmodule hmem).continuous hae)
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- Finite-dimensional polynomial `H^k`–`L^2` inverse inequality on the reference unit cube `(0,
  1)^n`. -/
theorem exists_poly_inverse_ineq_unit_cube (p : Fin n → ℕ) (k : ℕ) :
    ∃ C > 0, ∀ q : coordPolySubmodule p,
      sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) k k le_rfl
        (polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (isBounded_openBox 0 1) k q) ≤
        C * sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 0 k (Nat.zero_le k)
          (polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) (isBounded_openBox 0 1) k q) := by
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let T₀ : coordPolySubmodule p →ₗ[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := Q₀) (p := 2) k).toLinearMap.comp
      (polyToWkpLM Q₀ (isBounded_openBox 0 1) k p)
  have hT₀_inj : Function.Injective T₀ := fun q₁ q₂ h ↦
    polyToWkp_value_injective_zero_one k p (by simpa only [T₀, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, TauCeti.Wkp.valueL_apply, polyToWkpLM_apply] using h)
  let e : coordPolySubmodule p ≃ₗ[ℝ] LinearMap.range T₀ := LinearEquiv.ofInjective T₀ hT₀_inj
  have : FiniteDimensional ℝ (LinearMap.range T₀) := LinearMap.finiteDimensional_range T₀
  let L : LinearMap.range T₀ →L[ℝ] TauCeti.Wkp volume Q₀ 2 k :=
    ((polyToWkpLM Q₀ (isBounded_openBox 0 1) k p).comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, fun q ↦ ?_⟩
  let y : LinearMap.range T₀ := e q
  have hLy : L y = polyToWkp Q₀ (isBounded_openBox 0 1) k q := by simp [L, y]
  have hy_norm : ‖y‖ = sobolevSeminorm Q₀ 0 k (Nat.zero_le k)
      (polyToWkp Q₀ (isBounded_openBox 0 1) k q) := by
    simp [y, e, T₀, sobolevSeminorm_zero_order, TauCeti.Wkp.valueL_apply]
  calc sobolevSeminorm Q₀ k k le_rfl (polyToWkp Q₀ (isBounded_openBox 0 1) k q)
      ≤ ‖polyToWkp Q₀ (isBounded_openBox 0 1) k q‖ := sobolevSeminorm_le_norm Q₀ k k le_rfl _
    _ = ‖L y‖ := by rw [hLy]
    _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    _ ≤ (‖L‖ + 1) * ‖y‖ := by gcongr; linarith
    _ = (‖L‖ + 1) * sobolevSeminorm Q₀ 0 k (Nat.zero_le k)
          (polyToWkp Q₀ (isBounded_openBox 0 1) k q) := by rw [hy_norm]

/-- Scale-invariant polynomial `H^k`–`L^2` inverse inequality `|q|_{H^k(Q)} ≤ C h_Q^{-k}
  |q|_{H^0(Q)}` on aspect-ratio-bounded hyperrectangles. -/
theorem exists_poly_inverse_ineq_const (hn : 0 < n) (p : Fin n → ℕ) (k : ℕ) {γ : ℝ}
    (hγ1 : 1 ≤ γ) :
    ∃ C_inv > 0, ∀ (a b : Fin n → ℝ), HasBoundedAspectRatio a b γ →
      ∀ q : coordPolySubmodule p,
        sobolevSeminorm (openBox a b) k k le_rfl
          (polyToWkp (openBox a b) (isBounded_openBox a b) k q) ≤
          C_inv * (boxMeshSize a b) ^ (-(k : ℤ)) *
            sobolevSeminorm (openBox a b) 0 k (Nat.zero_le k)
              (polyToWkp (openBox a b) (isBounded_openBox a b) k q) := by
  obtain ⟨C₀, hC₀, hinv0⟩ := exists_poly_inverse_ineq_unit_cube p k
  have hγ_pos : 0 < γ := by linarith
  refine ⟨C₀ * γ ^ k, by positivity, fun a b hγ q ↦ ?_⟩
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q := openBox a b
  have hab : ∀ i, a i < b i := (hasBoundedAspectRatio_iff.mp hγ).2.1
  have hh_pos : 0 < boxMeshSize a b := boxMeshSize_pos hn hab
  have hJ : 0 < ∏ i : Fin n, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  let u := polyToWkp Q (isBounded_openBox a b) k q
  obtain ⟨w, hw_ae, hfwd, hrev⟩ := exists_pullback_openBox hn hγ k u
  let qhat : coordPolySubmodule p :=
    ⟨fun x ↦ q.val (boxAffineMap a b x), comp_boxAffineMap_mem_coordPolySubmodule a b q.property⟩
  have hfun : ∀ x, boxLinearEquiv hab x + WithLp.toLp 2 a = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hUV : (Q₀ : Set _) = (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) ⁻¹' (Q : Set _) := by
    have hEq : (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) = boxAffineMap a b := funext hfun
    rw [hEq, preimage_boxAffineMap_openBox hab]
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab) (WithLp.toLp 2 a) hUV
  have hw_eq : w = polyToWkp Q₀ (isBounded_openBox 0 1) k qhat := by
    apply TauCeti.Wkp.ext k; apply Lp.ext
    have hqmp' : (fun x ↦ TauCeti.Wkp.value k u (boxAffineMap a b x)) =ᵐ[
        volume.restrict (Q₀ : Set _)] qhat.val :=
      (hqmp.ae (value_polyToWkp_ae Q (isBounded_openBox a b) k q)).mono fun x hx ↦ by
        change TauCeti.Wkp.value k u (boxAffineMap a b x) = q.val (boxAffineMap a b x)
        rw [← hfun x]; exact hx
    exact hw_ae.trans (hqmp'.trans (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) k qhat).symm)
  have hstep2 := hinv0 qhat; rw [← hw_eq] at hstep2
  have hJ_cancel : (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
      (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hJ]; norm_num
  have hpow : (γ / boxMeshSize a b) ^ k = γ ^ k * (boxMeshSize a b) ^ (-(k : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
  have hfac_nn : 0 ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (pow_nonneg (div_nonneg hγ_pos.le hh_pos.le) k) (Real.rpow_nonneg hJ.le _)
  calc sobolevSeminorm Q k k le_rfl u
      ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm Q₀ k k le_rfl w := hrev k le_rfl
    _ ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
          (C₀ * sobolevSeminorm Q₀ 0 k (Nat.zero_le k) w) :=
        mul_le_mul_of_nonneg_left hstep2 hfac_nn
    _ ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
          (C₀ * ((boxMeshSize a b) ^ 0 * (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm Q 0 k (Nat.zero_le k) u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfwd 0 (Nat.zero_le k)) hC₀.le)
          hfac_nn
    _ = C₀ * γ ^ k * (boxMeshSize a b) ^ (-(k : ℤ)) *
          sobolevSeminorm Q 0 k (Nat.zero_le k) u := by
        rw [pow_zero, one_mul, hpow]
        have hassoc :
            γ ^ k * (boxMeshSize a b) ^ (-(k : ℤ)) * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
              (C₀ * ((∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) *
                sobolevSeminorm Q 0 k (Nat.zero_le k) u)) =
            C₀ * γ ^ k * (boxMeshSize a b) ^ (-(k : ℤ)) *
              ((∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
                (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2)) *
              sobolevSeminorm Q 0 k (Nat.zero_le k) u := by ring
        rw [hassoc, hJ_cancel, mul_one]

end Polynomials

section PolynomialApproximation

variable {n : ℕ}

private theorem multilinear_diag_mem_totalDegreePolySubmodule {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ A (fun _ ↦ x)) ∈ totalDegreePolySubmodule n m := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hexp : (fun x : EuclideanSpace ℝ (Fin n) ↦ A (fun _ ↦ x)) =
      ∑ idx : Fin m → Fin n, (A (fun j ↦ e (idx j))) •
        monomialFun (fun i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card) := by
    ext x
    have hx : (fun _ : Fin m ↦ x) = fun _ : Fin m ↦ ∑ i : Fin n, x i • e i := by
      funext _; exact (e.sum_repr x).symm
    have hsum := A.toMultilinearMap.map_sum (fun (_ : Fin m) (i : Fin n) ↦ x i • e i)
    rw [hx]
    change A.toMultilinearMap (fun _ : Fin m ↦ ∑ i : Fin n, x i • e i) = _
    rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMultilinearMap.coe_coe]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [A.map_smul_univ, mul_comm, monomialFun_def]
    congr 1
    calc ∏ j : Fin m, x (idx j)
        = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ idx j = i), x (idx j) :=
          (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∏ i : Fin n, (x i) ^ (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
              Finset.prod_const]
  rw [hexp]
  refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
  refine monomialFun_mem_totalDegreePolySubmodule ?_
  have hcard : ∑ i : Fin n, (Finset.univ.filter (fun j : Fin m ↦ idx j = i)).card = m := by
    simpa [Fintype.card_fin] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := idx))
  omega

private theorem iteratedFDeriv_comp_perm_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    ∀ {m : ℕ}, ContDiffOn ℝ m f U → ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, _, _, _, _, _ => by congr 1; ext i; exact Fin.elim0 i
  | 1, _, _, _, σ, _ => by congr 1; ext i; fin_cases i; simp [Subsingleton.elim (σ 0) 0]
  | m + 2, hf, x, hx, σ, v => by
    have htail : ∀ (τ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (m + 2) f x (Fin.cons (w 0) ((Fin.tail w) ∘ τ)) =
          iteratedFDeriv ℝ (m + 2) f x w := by
      intro τ w
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
          (m := m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
      have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y ((Fin.tail w) ∘ τ)) =ᶠ[nhds x]
          (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail w)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact iteratedFDeriv_comp_perm_of_contDiffOn hU
          (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hy τ (Fin.tail w)
      rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [hev.fderiv_eq]
    have hswap01 : ∀ (w : Fin (m + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro w
      let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ w i.succ.succ
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ iteratedFDeriv ℝ m f y u
      have hg_cd : ContDiffAt ℝ 2 g x :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ u
          ).contDiff.contDiffAt.comp x
          ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by norm_cast; omega))
      have hstep : ∀ (a b : EuclideanSpace ℝ (Fin n)),
          iteratedFDeriv ℝ (m + 2) f x (Fin.cons a (Fin.cons b u)) =
            fderiv ℝ (fderiv ℝ g) x a b := by
        intro a b
        have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
          (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
            (m := m + 1) (by exact_mod_cast Nat.lt_succ_self (m + 1))
        rw [hdiff1.iteratedFDeriv_succ_apply_left']
        simp only [Fin.cons_zero, Fin.tail_cons]
        have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.cons b u)) =ᶠ[nhds x]
            (fun y ↦ fderiv ℝ g y b) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          have hdiff0 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
            (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
              (m := m) (by exact_mod_cast (by omega : m < m + 2))
          rw [hdiff0.iteratedFDeriv_succ_apply_left']
          simp only [Fin.cons_zero, Fin.tail_cons, g]
        rw [hev.fderiv_eq, fderiv_clm_apply
          ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
          (differentiableAt_const b)]
        simp
      have hw : w = Fin.cons (w 0) (Fin.cons (w 1) u) := by
        ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
      have hw' : w ∘ Equiv.swap 0 1 = Fin.cons (w 1) (Fin.cons (w 0) u) := by
        ext i
        refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ ?_) j) i
        have h1 : k.succ.succ ≠ (1 : Fin (m + 2)) :=
          fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1, u]
      rw [hw', hstep (w 1) (w 0), (hg_cd.isSymmSndFDerivAt (by simp)) (w 1) (w 0),
        ← hstep (w 0) (w 1), ← hw]
    have hswap0 : ∀ (b' : Fin (m + 1)) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 b'.succ) =
          iteratedFDeriv ℝ (m + 2) f x w := by
      intro b' w
      have hsucc : ∀ (w' : Fin (m + 2) → EuclideanSpace ℝ (Fin n)),
          iteratedFDeriv ℝ (m + 2) f x
            (w' ∘ Equiv.swap (Fin.succ 0 : Fin (m + 2)) b'.succ) =
            iteratedFDeriv ℝ (m + 2) f x w' := by
        intro w'
        have heq : w' ∘ Equiv.swap (Fin.succ 0 : Fin (m + 2)) b'.succ =
            Fin.cons (w' 0) ((Fin.tail w') ∘ Equiv.swap (0 : Fin (m + 1)) b') := by
          funext i
          cases i using Fin.cases with
          | zero =>
            simp only [Function.comp_apply, Fin.cons_zero]
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero b').symm]
          | succ j =>
            change w' (Equiv.swap (Fin.succ 0) b'.succ j.succ) =
              w' (Equiv.swap (0 : Fin (m + 1)) b' j).succ
            rw [Function.Injective.map_swap (Fin.succ_injective (m + 1))]
        rw [heq]; exact htail (Equiv.swap 0 b') w'
      by_cases hb0 : b' = 0
      · subst hb0; exact hswap01 w
      · have h1_eq : (1 : Fin (m + 2)) = Fin.succ 0 := rfl
        have hne : (Fin.succ 0 : Fin (m + 2)) ≠ b'.succ :=
          fun h ↦ hb0 (Fin.succ_injective (m + 1) h).symm
        have hcomp : w ∘ Equiv.swap (0 : Fin (m + 2)) b'.succ =
            ((w ∘ Equiv.swap (Fin.succ 0) b'.succ) ∘ Equiv.swap 0 1) ∘
              Equiv.swap (Fin.succ 0) b'.succ := by
          funext i
          simp only [Function.comp_apply]
          by_cases h0 : i = 0
          · subst h0
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero b').symm,
              Equiv.swap_apply_left, h1_eq, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h1 : i = Fin.succ 0
            · subst h1
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0) hne,
                Equiv.swap_apply_left, h1_eq,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b') hne.symm,
                Equiv.swap_apply_right]
            · by_cases hb : i = b'.succ
              · subst hb
                rw [Equiv.swap_apply_right, Equiv.swap_apply_right, h1_eq, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero b').symm]
              · rw [Equiv.swap_apply_of_ne_of_ne h0 hb, Equiv.swap_apply_of_ne_of_ne h1 hb,
                  h1_eq, Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 hb]
        rw [hcomp, hsucc, hswap01, hsucc]
    have hswap : ∀ (a b : Fin (m + 2)) (w : Fin (m + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro a b w
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp
        | succ b' => exact hswap0 b' w
      | succ a' =>
        cases b using Fin.cases with
        | zero => rw [Equiv.swap_comm]; exact hswap0 a' w
        | succ b' =>
          have heq : w ∘ Equiv.swap a'.succ b'.succ =
              Fin.cons (w 0) ((Fin.tail w) ∘ Equiv.swap a' b') := by
            funext i
            cases i using Fin.cases with
            | zero =>
              simp only [Function.comp_apply, Fin.cons_zero]
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a').symm
                (Fin.succ_ne_zero b').symm]
            | succ j =>
              change w (Equiv.swap a'.succ b'.succ j.succ) = w (Equiv.swap a' b' j).succ
              rw [Function.Injective.map_swap (Fin.succ_injective (m + 1))]
          rw [heq]; exact htail (Equiv.swap a' b') w
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul ρ a b _ ih =>
      have hcomp : v ∘ (Equiv.swap a b * ρ) = (v ∘ Equiv.swap a b) ∘ ρ := rfl
      rw [hcomp, ih, hswap a b v]

private theorem iteratedFDeriv_homog_poly {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (hAsymm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin n)),
      A (v ∘ σ) = A v) :
    (∀ x, iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = A) ∧
    (∀ x, iteratedFDeriv ℝ (m + 1) (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = 0) := by
  have hdiag_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ A (fun _ ↦ y)) :=
    contDiff_of_mem_totalDegreePolySubmodule (multilinear_diag_mem_totalDegreePolySubmodule A)
  have hm : ∀ x, iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) x = A := by
    intro x
    ext v
    have hsmul : (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) =
        (m.factorial : ℝ)⁻¹ • (fun y ↦ A (fun _ ↦ y)) := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply ((hdiag_cd.of_le (by simp)).contDiffAt),
      smul_apply, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
    have hsum : ∑ σ : Equiv.Perm (Fin m), A (fun i ↦ v (σ i)) = (m.factorial : ℝ) * A v := by
      have hconst : ∀ σ : Equiv.Perm (Fin m), A (fun i ↦ v (σ i)) = A v := fun σ ↦ hAsymm σ v
      simp [hconst, Fintype.card_perm, Fintype.card_fin]
    rw [hsum, smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  refine ⟨hm, fun x ↦ ?_⟩
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
  have hfun : iteratedFDeriv ℝ m (fun y ↦ (m.factorial : ℝ)⁻¹ * A (fun _ ↦ y)) =
      Function.const _ A := funext hm
  rw [hfun, fderiv_const]; simp

private theorem iteratedFDeriv_eq_zero_of_mem_totalDegreePolySubmodule :
    ∀ {m : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}, q ∈ totalDegreePolySubmodule n m →
      ∀ x, iteratedFDeriv ℝ (m + 1) q x = 0 := by
  have hmon : ∀ {r : ℕ} {α : Fin n → ℕ}, (∑ i : Fin n, α i) ≤ r →
      ∀ x, iteratedFDeriv ℝ (r + 1) (monomialFun α) x = 0 := by
    intro r
    induction r with
    | zero =>
      intro α hα x
      have hα0 : ∀ i, α i = 0 := fun i ↦
        Nat.le_zero.mp ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j))
          (Finset.mem_univ i)).trans hα)
      have hconst : monomialFun α = fun _ ↦ (1 : ℝ) := by
        ext y; simp [monomialFun_def, hα0]
      rw [hconst, iteratedFDeriv_succ_const]; rfl
    | succ r ih =>
      intro α hα x
      have hfderiv_eq : fderiv ℝ (monomialFun α) =
          fun y ↦ ∑ j : Fin n,
            ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := by
        ext y v
        have hhas : HasFDerivAt (monomialFun α)
            (∑ j : Fin n,
              ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
                (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) y := by
          have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
            (g := fun j (z : EuclideanSpace ℝ (Fin n)) ↦ (z j) ^ (α j))
            (g' := fun j ↦ ((α j : ℝ) * (y j) ^ (α j - 1)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j))
            fun j _ ↦ by
              have hc := (hasDerivAt_pow (α j) (y j)).comp_hasFDerivAt y
                (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt
              exact hc
          have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (z j) ^ (α j)) =
              monomialFun α := rfl
          have hderiv :
              (∑ j : Fin n, (∏ k ∈ Finset.univ.erase j, (y k) ^ (α k)) •
                (((α j : ℝ) * (y j) ^ (α j - 1)) •
                  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j))) =
              ∑ j : Fin n, ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
                (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ext w
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [monomialFun_def,
              ← Finset.mul_prod_erase Finset.univ
                (fun k ↦ (y k) ^ (Function.update α j (α j - 1) k)) (Finset.mem_univ j),
              Function.update_self]
            have herase : ∏ k ∈ Finset.univ.erase j,
                (y k) ^ (Function.update α j (α j - 1) k) =
                ∏ k ∈ Finset.univ.erase j, (y k) ^ (α k) :=
              Finset.prod_congr rfl fun k hk ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            rw [herase]; ring
          rw [← hfn, ← hderiv]
          exact hprod
        rw [hhas.fderiv]
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq]
      let term : Fin n → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        fun j y ↦ ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)
      have hfun_sum : (fun y ↦ ∑ j : Fin n, term j y) = ∑ j : Fin n, term j := by ext y v; simp
      have hterm_cd : ∀ j ∈ (Finset.univ : Finset (Fin n)), ContDiffAt ℝ (r + 1) (term j) x :=
        fun j _ ↦ (((contDiff_const.mul (contDiff_monomialFun _)).smul
          contDiff_const).of_le (by simp)).contDiffAt
      have hsum_zero : iteratedFDeriv ℝ (r + 1) (fun y ↦ ∑ j : Fin n, term j y) x = 0 := by
        rw [hfun_sum, iteratedFDeriv_sum_apply hterm_cd]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : α j = 0
        · have h0 : term j = fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
            ext y v; simp [term, hj]
          rw [h0, iteratedFDeriv_succ_const]; rfl
        · have hdeg : (∑ i : Fin n, Function.update α j (α j - 1) i) ≤ r := by
            have hsum_eq : ∑ i : Fin n, Function.update α j (α j - 1) i + 1 =
                ∑ i : Fin n, α i := by
              rw [← Finset.add_sum_erase Finset.univ (Function.update α j (α j - 1))
                  (Finset.mem_univ j),
                ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
              have herase : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j - 1) i =
                  ∑ i ∈ Finset.univ.erase j, α i :=
                Finset.sum_congr rfl fun i hi ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
              rw [Function.update_self, herase]; omega
            omega
          have hL : term j =
              (((ContinuousLinearMap.id ℝ ℝ).smulRight
                ((α j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) ∘
                monomialFun (Function.update α j (α j - 1))) := by
            ext y v; simp only [term, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
          rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _
            ((contDiff_monomialFun _).of_le (by simp)).contDiffAt le_rfl, ih hdeg x]
          ext v; simp
      rw [hsum_zero]; simp
  intro m q hq
  rw [totalDegreePolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩ x; exact hmon hα x
  · intro x; change iteratedFDeriv ℝ (m + 1) (fun _ ↦ (0 : ℝ)) x = 0
    rw [iteratedFDeriv_succ_const]; rfl
  · intro p₁ p₂ hp₁ hp₂ ih₁ ih₂ x
    rw [iteratedFDeriv_add_apply
      ((contDiff_of_mem_totalDegreePolySubmodule hp₁).of_le (by simp)).contDiffAt
      ((contDiff_of_mem_totalDegreePolySubmodule hp₂).of_le (by simp)).contDiffAt,
      ih₁ x, ih₂ x, add_zero]
  · intro c p₁ hp₁ ih₁ x
    rw [iteratedFDeriv_const_smul_apply
      ((contDiff_of_mem_totalDegreePolySubmodule hp₁).of_le (by simp)).contDiffAt,
      ih₁ x, smul_zero]

private theorem exists_unit_cube_poly_approx_const_smooth (n : ℕ) :
    ∀ m : ℕ, ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiffOn ℝ m f (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) →
      (∀ i ≤ m, MemLp (iteratedFDeriv ℝ i f) 2
        (volume.restrict (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _))) →
      ∃ q : totalDegreePolySubmodule n (m - 1),
        ∀ k ≤ m,
          lpNorm (iteratedFDeriv ℝ k (fun x ↦ f x - q.val x)) 2
              (volume.restrict (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)) ≤
            C * lpNorm (iteratedFDeriv ℝ m f) 2
              (volume.restrict (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _))
  | 0 => ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨0, fun k hk ↦ by obtain rfl := Nat.le_zero.mp hk; simp⟩⟩
  | m + 1 => by
    obtain ⟨Cm, hCm, hIH⟩ := exists_unit_cube_poly_approx_const_smooth n m
    let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
    let Cpw : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      Metric.diam (Q₀ : Set (EuclideanSpace ℝ (Fin n))) ^
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) /
      volume.real (Q₀ : Set (EuclideanSpace ℝ (Fin n)))
    have hCpw_nn : 0 ≤ Cpw := by positivity
    let C : ℝ := max 1 (max (Cm * (Cpw + 1)) (Cpw + 1))
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f hf hmem ↦ ?_⟩
    have hQ₀_open : IsOpen (Q₀ : Set (EuclideanSpace ℝ (Fin n))) := Q₀.isOpen
    have hQ₀_conv : Convex ℝ (Q₀ : Set (EuclideanSpace ℝ (Fin n))) := convex_openBox 0 1
    have hQ₀_bdd : Bornology.IsBounded (Q₀ : Set (EuclideanSpace ℝ (Fin n))) :=
      isBounded_openBox 0 1
    have hQ₀_pos : volume (Q₀ : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
      (volume_openBox_pos (a := (0 : Fin n → ℝ)) (b := (1 : Fin n → ℝ)) fun _ ↦ zero_lt_one).ne'
    have hQ₀_fin : volume (Q₀ : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := volume_openBox_ne_top 0 1
    have : IsFiniteMeasure (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hQ₀_fin.lt_top⟩
    let Af : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
      ⨍ x in (Q₀ : Set _), iteratedFDeriv ℝ m f x ∂volume
    have hf_m : ContDiffOn ℝ m f Q₀ := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hAf_int : Integrable (iteratedFDeriv ℝ m f) (volume.restrict (Q₀ : Set _)) :=
      (hmem m (Nat.le_succ m)).integrable one_le_two
    have hAf_symm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin n)),
        Af (v ∘ σ) = Af v := by
      intro σ v
      simp only [Af, setAverage_eq, smul_apply, ContinuousMultilinearMap.integral_apply hAf_int]
      congr 1
      exact setIntegral_congr_fun hQ₀_open.measurableSet fun x hx ↦
        iteratedFDeriv_comp_perm_of_contDiffOn hQ₀_open hf_m hx σ v
    let qm_fun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (m.factorial : ℝ)⁻¹ * Af (fun _ ↦ y)
    have hqm_mem : qm_fun ∈ totalDegreePolySubmodule n m :=
      Submodule.smul_mem _ _ (multilinear_diag_mem_totalDegreePolySubmodule Af)
    have hqm_cd : ContDiff ℝ (⊤ : ℕ∞) qm_fun :=
      contDiff_of_mem_totalDegreePolySubmodule hqm_mem
    obtain ⟨hqm_dm, _⟩ := iteratedFDeriv_homog_poly Af hAf_symm
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - qm_fun x
    have hg_cd_m : ContDiffOn ℝ m g Q₀ :=
      hf_m.sub (hqm_cd.of_le (by simp)).contDiffOn
    have hg_mem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i g) 2 (volume.restrict (Q₀ : Set _)) := by
      intro i hi
      have hqm_mem_i : MemLp (iteratedFDeriv ℝ i qm_fun) 2 (volume.restrict (Q₀ : Set _)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact
          (hqm_cd.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
          hQ₀_bdd.isCompact_closure hQ₀_open.measurableSet subset_closure 2
      have hae : iteratedFDeriv ℝ i g =ᵐ[volume.restrict (Q₀ : Set _)]
          (fun x ↦ iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i qm_fun x) := by
        filter_upwards [ae_restrict_mem hQ₀_open.measurableSet] with x hx
        exact iteratedFDeriv_sub_apply
          ((hf_m.of_le (by exact_mod_cast hi)).contDiffAt (hQ₀_open.mem_nhds hx))
          ((hqm_cd.of_le (by simp)).contDiffAt)
      exact ((hmem i (hi.trans (Nat.le_succ m))).sub hqm_mem_i).ae_eq hae.symm
    have hDm_cd1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) Q₀ := fun x hx ↦
      ((hf.contDiffAt (hQ₀_open.mem_nhds hx)).iteratedFDeriv_right
        (by norm_cast; omega)).contDiffWithinAt
    have hPW := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := volume) hQ₀_conv
      hQ₀_bdd hDm_cd1 subset_rfl hQ₀_pos one_le_two (by norm_num)
    have hg_dm_ae : iteratedFDeriv ℝ m g =ᵐ[volume.restrict (Q₀ : Set _)]
        (fun x ↦ iteratedFDeriv ℝ m f x - Af) := by
      filter_upwards [ae_restrict_mem hQ₀_open.measurableSet] with x hx
      rw [show iteratedFDeriv ℝ m g x = iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m qm_fun x from
        iteratedFDeriv_sub_apply (hf_m.contDiffAt (hQ₀_open.mem_nhds hx))
          (hqm_cd.of_le (by simp)).contDiffAt, hqm_dm x]
    have hPW_norm : eLpNorm (fderiv ℝ (iteratedFDeriv ℝ m f)) 2 (volume.restrict (Q₀ : Set _)) =
        eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Q₀ : Set _)) :=
      eLpNorm_congr_norm_ae
        ((hDm_cd1.continuousOn_fderiv_of_isOpen hQ₀_open le_rfl).aestronglyMeasurable
          hQ₀_open.measurableSet)
        ((ContinuousOn.continuousOn_iteratedFDeriv hf hQ₀_open le_rfl).aestronglyMeasurable
          hQ₀_open.measurableSet)
        (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_iteratedFDeriv)
    have hlp_nn : 0 ≤ lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Q₀ : Set _)) :=
      ENNReal.toReal_nonneg
    have hgm_lp : lpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (Q₀ : Set _)) ≤
        (Cpw + 1) * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Q₀ : Set _)) := by
      have he : eLpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (Q₀ : Set _)) ≤
          ENNReal.ofReal Cpw *
            eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Q₀ : Set _)) := by
        rw [eLpNorm_congr_ae hg_dm_ae, ← hPW_norm]; exact hPW
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmem (m + 1) le_rfl).eLpNorm_ne_top) he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpw_nn] at htr
      exact htr.trans (mul_le_mul_of_nonneg_right (by linarith) hlp_nn)
    obtain ⟨qlow, hqlow⟩ := hIH g hg_cd_m hg_mem
    let q : totalDegreePolySubmodule n m :=
      ⟨fun x ↦ qm_fun x + qlow.val x,
        Submodule.add_mem _ hqm_mem (totalDegreePolySubmodule_mono (Nat.sub_le m 1) qlow.property)⟩
    refine ⟨q, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q.val := contDiff_of_mem_totalDegreePolySubmodule q.property
      have hae : iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x) =ᵐ[volume.restrict (Q₀ : Set _)]
          iteratedFDeriv ℝ (m + 1) f := by
        filter_upwards [ae_restrict_mem hQ₀_open.measurableSet] with x hx
        rw [show iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x) x =
            iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) q.val x from
          iteratedFDeriv_sub_apply (hf.contDiffAt (hQ₀_open.mem_nhds hx))
            (hq_cd.of_le (by simp)).contDiffAt,
          iteratedFDeriv_eq_zero_of_mem_totalDegreePolySubmodule q.property x, sub_zero]
      have hl : lpNorm (iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x)) 2
            (volume.restrict (Q₀ : Set _)) =
          lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Q₀ : Set _)) := by
        simp only [lpNorm]; rw [eLpNorm_congr_ae hae]
      rw [hl]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) _) hlp_nn
    · have heq_sub : (fun x ↦ f x - q.val x) = (fun x ↦ g x - qlow.val x) := by
        ext x; simp [q, g]; ring
      rw [heq_sub]
      calc lpNorm (iteratedFDeriv ℝ k (fun x ↦ g x - qlow.val x)) 2 (volume.restrict (Q₀ : Set _))
          ≤ Cm * lpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (Q₀ : Set _)) :=
            hqlow k (Nat.le_of_lt_succ hlt)
        _ ≤ Cm * ((Cpw + 1) * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2
              (volume.restrict (Q₀ : Set _))) :=
            mul_le_mul_of_nonneg_left hgm_lp hCm.le
        _ = (Cm * (Cpw + 1)) * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2
              (volume.restrict (Q₀ : Set _)) := by ring
        _ ≤ C * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Q₀ : Set _)) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hlp_nn

/-- Deny–Lions / Bramble–Hilbert polynomial approximation estimate on the reference unit cube
  `(0, 1)^n`. -/
theorem exists_unit_cube_poly_approx_const (n m : ℕ) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 2 m,
      ∃ q : totalDegreePolySubmodule n (m - 1),
        ∀ k (hkm : k ≤ m),
          sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) k m hkm
            (u - polyToWkp (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ))
              (isBounded_openBox 0 1) m
              ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
                (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) q.property⟩) ≤
          C * sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) m m le_rfl u := by
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  obtain ⟨C, hC, hsmooth⟩ := exists_unit_cube_poly_approx_const_smooth n m
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := Q₀) (p := 2) (by norm_num) m u
  have hq_step : ∀ j, ∃ q : totalDegreePolySubmodule n (m - 1),
      ∀ k (hkm : k ≤ m),
        sobolevSeminorm Q₀ k m hkm
          (v j - polyToWkp Q₀ (isBounded_openBox 0 1) m
            ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
              (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) q.property⟩) ≤
        C * sobolevSeminorm Q₀ m m le_rfl (v j) := by
    intro j
    have hfj : ContDiffOn ℝ m (f j) Q₀ := (hf j).of_le (by simp)
    have hmemj : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i (f j)) 2 (volume.restrict (Q₀ : Set _)) :=
      fun i hi ↦ TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m (v j) hfj (hvf j) i hi
    obtain ⟨qj, hqj⟩ := hsmooth (f j) hfj hmemj
    refine ⟨qj, fun k hkm ↦ ?_⟩
    let qj_wkp := polyToWkp Q₀ (isBounded_openBox 0 1) m
      ⟨qj.val, totalDegreePolySubmodule_le_coordPolySubmodule
        (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) qj.property⟩
    have hsub_cd : ContDiffOn ℝ m (fun x ↦ f j x - qj.val x) Q₀ :=
      hfj.sub ((contDiff_of_mem_totalDegreePolySubmodule qj.property).of_le (by simp)).contDiffOn
    have hsub_ae : (TauCeti.Wkp.value m (v j - qj_wkp) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Q₀ : Set _)] (fun x ↦ f j x - qj.val x) := by
      have hs : TauCeti.Wkp.value m (v j - qj_wkp) =
          TauCeti.Wkp.value m (v j) - TauCeti.Wkp.value m qj_wkp := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (v j) qj_wkp
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (v j)) (TauCeti.Wkp.value m qj_wkp),
        hvf j, value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) m
          ⟨qj.val, totalDegreePolySubmodule_le_coordPolySubmodule
            (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) qj.property⟩] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    rw [sobolevSeminorm_of_contDiffOn Q₀ k m hkm (v j - qj_wkp) hsub_cd hsub_ae,
      sobolevSeminorm_of_contDiffOn Q₀ m m le_rfl (v j) hfj (hvf j)]
    exact hqj k hkm
  choose qseq hqseq using hq_step
  let incl : totalDegreePolySubmodule n (m - 1) →ₗ[ℝ] coordPolySubmodule (fun _ : Fin n ↦ m - 1) :=
    Submodule.inclusion (totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl)
  let emb : totalDegreePolySubmodule n (m - 1) →ₗ[ℝ] TauCeti.Wkp volume Q₀ 2 m :=
    (polyToWkpLM Q₀ (isBounded_openBox 0 1) m (fun _ ↦ m - 1)).comp incl
  let valMap : totalDegreePolySubmodule n (m - 1) →ₗ[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := Q₀) (p := 2) m).toLinearMap.comp emb
  have hval_inj : Function.Injective valMap := by
    intro q₁ q₂ h
    have h1 : incl q₁ = incl q₂ := polyToWkp_value_injective_zero_one m (fun _ ↦ m - 1) (by
      simpa only [valMap, emb, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        TauCeti.Wkp.valueL_apply, polyToWkpLM_apply] using h)
    exact Subtype.ext (congrArg (fun z : coordPolySubmodule (fun _ : Fin n ↦ m - 1) ↦ z.val) h1)
  let eVal : totalDegreePolySubmodule n (m - 1) ≃ₗ[ℝ] LinearMap.range valMap :=
    LinearEquiv.ofInjective valMap hval_inj
  have : FiniteDimensional ℝ (LinearMap.range valMap) := LinearMap.finiteDimensional_range valMap
  let L : LinearMap.range valMap →L[ℝ] TauCeti.Wkp volume Q₀ 2 m :=
    (emb.comp eVal.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto v hvlim).subset_closedBall 0
  have hM : ∀ j, ‖v j‖ ≤ R := fun j ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨j, rfl⟩
  let B : ℝ := (1 + C) * max R 0
  have hy_mem : ∀ j, eVal (qseq j) ∈ Metric.closedBall (0 : LinearMap.range valMap) B := by
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_y : ‖eVal (qseq j)‖ =
        sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (emb (qseq j)) := by
      simp [eVal, valMap, sobolevSeminorm_zero_order, TauCeti.Wkp.valueL_apply]
    have htri : sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (emb (qseq j)) ≤
        sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j) +
        sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j - emb (qseq j)) := by
      have heq : emb (qseq j) = v j + -(v j - emb (qseq j)) := by abel
      calc sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (emb (qseq j))
          = sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j + -(v j - emb (qseq j))) :=
            congrArg _ heq
        _ ≤ sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j) +
              sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (-(v j - emb (qseq j))) :=
            sobolevSeminorm_add_le _ _ _ _ _ _
        _ = sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j) +
              sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j - emb (qseq j)) := by
            rw [sobolevSeminorm_neg]
    have hv_le : ‖v j‖ ≤ max R 0 := (hM j).trans (le_max_left _ _)
    rw [hnorm_y]
    calc sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (emb (qseq j))
        ≤ sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j) +
            sobolevSeminorm Q₀ 0 m (Nat.zero_le m) (v j - emb (qseq j)) := htri
      _ ≤ ‖v j‖ + C * sobolevSeminorm Q₀ m m le_rfl (v j) :=
          add_le_add (sobolevSeminorm_le_norm Q₀ 0 m (Nat.zero_le m) (v j))
            (hqseq j 0 (Nat.zero_le m))
      _ ≤ ‖v j‖ + C * ‖v j‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left (sobolevSeminorm_le_norm Q₀ m m le_rfl (v j))
            hC.le) _
      _ = (1 + C) * ‖v j‖ := by ring
      _ ≤ (1 + C) * max R 0 := by gcongr
  obtain ⟨y₀, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : LinearMap.range valMap) B).tendsto_subseq hy_mem
  let q₀ : totalDegreePolySubmodule n (m - 1) := eVal.symm y₀
  have hLq_lim : Filter.Tendsto (fun j ↦ emb (qseq (φ j))) Filter.atTop (nhds (emb q₀)) := by
    have hL : Filter.Tendsto (fun j ↦ L (eVal (qseq (φ j)))) Filter.atTop (nhds (L y₀)) :=
      (L.continuous.tendsto y₀).comp hy_lim
    have hfun : (fun j ↦ L (eVal (qseq (φ j)))) = fun j ↦ emb (qseq (φ j)) := by
      ext j; simp [L]
    have hpt : L y₀ = emb q₀ := by simp [L, q₀]
    rwa [hfun, hpt] at hL
  refine ⟨q₀, fun k hkm ↦ ?_⟩
  have hdiff_lim : Filter.Tendsto (fun j ↦ v (φ j) - emb (qseq (φ j))) Filter.atTop
      (nhds (u - emb q₀)) :=
    (hvlim.comp hφ_mono.tendsto_atTop).sub hLq_lim
  have htL := ((continuous_sobolevSeminorm Q₀ k m hkm).tendsto (u - emb q₀)).comp hdiff_lim
  have htR : Filter.Tendsto (fun j ↦ C * sobolevSeminorm Q₀ m m le_rfl (v (φ j))) Filter.atTop
      (nhds (C * sobolevSeminorm Q₀ m m le_rfl u)) :=
    tendsto_const_nhds.mul
      (((continuous_sobolevSeminorm Q₀ m m le_rfl).tendsto u).comp
        (hvlim.comp hφ_mono.tendsto_atTop))
  exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall fun j ↦ hqseq (φ j) k hkm)

/-- Uniform Bramble–Hilbert total-degree polynomial approximation estimate `|u - q|_{H^k(Q)} ≤ C
  γ^m h_Q^{m - k} |u|_{H^m(Q)}` on hyperrectangles. -/
theorem exists_box_poly_approx_const (hn : 0 < n) (m : ℕ) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin n → ℝ), HasBoundedAspectRatio a b γ →
      ∀ u : TauCeti.Wkp volume (openBox a b) 2 m,
        ∃ q : totalDegreePolySubmodule n (m - 1),
          ∀ k (hkm : k ≤ m),
            sobolevSeminorm (openBox a b) k m hkm
              (u - polyToWkp (openBox a b) (isBounded_openBox a b) m
                ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
                  (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) q.property⟩) ≤
            C * (boxMeshSize a b) ^ (m - k) *
              sobolevSeminorm (openBox a b) m m le_rfl u := by
  obtain ⟨C₀, hC₀, hcube⟩ := exists_unit_cube_poly_approx_const n m
  have hγ_pos : 0 < γ := by linarith
  refine ⟨C₀ * γ ^ m, by positivity, fun a b hγ u ↦ ?_⟩
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q := openBox a b
  have hab : ∀ i, a i < b i := (hasBoundedAspectRatio_iff.mp hγ).2.1
  have hh_pos : 0 < boxMeshSize a b := boxMeshSize_pos hn hab
  have hJ : 0 < ∏ i : Fin n, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  obtain ⟨w, hw_ae, hfwd, _⟩ := exists_pullback_openBox hn hγ m u
  obtain ⟨qhat, hqhat⟩ := hcube w
  let q : totalDegreePolySubmodule n (m - 1) :=
    ⟨fun y ↦ qhat.val (boxAffineMapInv hab y),
      comp_boxAffineMapInv_mem_totalDegreePolySubmodule hab qhat.property⟩
  let q_wkp := polyToWkp Q (isBounded_openBox a b) m
    ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
      (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) q.property⟩
  let qhat_wkp := polyToWkp Q₀ (isBounded_openBox 0 1) m
    ⟨qhat.val, totalDegreePolySubmodule_le_coordPolySubmodule
      (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) qhat.property⟩
  obtain ⟨wdiff, hwdiff_ae, _, hrev_diff⟩ := exists_pullback_openBox hn hγ m (u - q_wkp)
  have hfun : ∀ x, boxLinearEquiv hab x + WithLp.toLp 2 a = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hUV : (Q₀ : Set _) = (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) ⁻¹' (Q : Set _) := by
    have hEq : (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) = boxAffineMap a b := funext hfun
    rw [hEq, preimage_boxAffineMap_openBox hab]
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab) (WithLp.toLp 2 a) hUV
  have hwdiff_eq : wdiff = w - qhat_wkp := by
    apply TauCeti.Wkp.ext m; apply Lp.ext
    have hval_subQ : TauCeti.Wkp.value m (u - q_wkp) =
        TauCeti.Wkp.value m u - TauCeti.Wkp.value m q_wkp := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) u q_wkp
    have hval_sub0 : TauCeti.Wkp.value m (w - qhat_wkp) =
        TauCeti.Wkp.value m w - TauCeti.Wkp.value m qhat_wkp := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) w qhat_wkp
    rw [hval_sub0]
    have hq_ae : (fun x ↦ TauCeti.Wkp.value m q_wkp (boxAffineMap a b x)) =ᵐ[
        volume.restrict (Q₀ : Set _)] qhat.val := by
      filter_upwards [hqmp.ae (value_polyToWkp_ae Q (isBounded_openBox a b) m
        ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
          (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) q.property⟩)] with x hx
      rw [← hfun x]
      have hx' : TauCeti.Wkp.value m q_wkp (boxLinearEquiv hab x + WithLp.toLp 2 a) =
          q.val (boxLinearEquiv hab x + WithLp.toLp 2 a) := hx
      rw [hx', hfun x]; simp [q]
    have hsub_aeQ : (fun x ↦ TauCeti.Wkp.value m (u - q_wkp) (boxAffineMap a b x)) =ᵐ[
        volume.restrict (Q₀ : Set _)]
        (fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x) -
          TauCeti.Wkp.value m q_wkp (boxAffineMap a b x)) := by
      have hae0 : (TauCeti.Wkp.value m (u - q_wkp) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (Q : Set _)]
          (fun y ↦ TauCeti.Wkp.value m u y - TauCeti.Wkp.value m q_wkp y) := by
        rw [hval_subQ]
        filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m u) (TauCeti.Wkp.value m q_wkp)] with y hy
        exact hy
      filter_upwards [hqmp.ae hae0] with x hx
      rw [← hfun x]; exact hx
    filter_upwards [hwdiff_ae, hsub_aeQ, hw_ae, hq_ae,
      value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) m
        ⟨qhat.val, totalDegreePolySubmodule_le_coordPolySubmodule
          (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) qhat.property⟩,
      Lp.coeFn_sub (TauCeti.Wkp.value m w) (TauCeti.Wkp.value m qhat_wkp)]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h6, Pi.sub_apply, h3, h4, h5]
  refine ⟨q, fun k hkm ↦ ?_⟩
  have hstep1 := hrev_diff k hkm
  rw [hwdiff_eq] at hstep1
  have hfac_nn : 0 ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (pow_nonneg (div_nonneg hγ_pos.le hh_pos.le) k) (Real.rpow_nonneg hJ.le _)
  have hJ_cancel : (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
      (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hJ]; norm_num
  have hγ_le : γ ^ k ≤ γ ^ m := pow_le_pow_right₀ hγ1 hkm
  have hh_pow : (boxMeshSize a b) ^ m / (boxMeshSize a b) ^ k = (boxMeshSize a b) ^ (m - k) := by
    rw [div_eq_iff (pow_ne_zero k hh_pos.ne'), ← pow_add, Nat.sub_add_cancel hkm]
  calc sobolevSeminorm Q k m hkm (u - q_wkp)
      ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm Q₀ k m hkm (w - qhat_wkp) := hstep1
    _ ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
          (C₀ * sobolevSeminorm Q₀ m m le_rfl w) :=
        mul_le_mul_of_nonneg_left (hqhat k hkm) hfac_nn
    _ ≤ (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
          (C₀ * ((boxMeshSize a b) ^ m * (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm Q m m le_rfl u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfwd m le_rfl) hC₀.le) hfac_nn
    _ = C₀ * γ ^ k * (boxMeshSize a b) ^ (m - k) * sobolevSeminorm Q m m le_rfl u := by
        rw [div_pow, ← hh_pow]
        have h1 : γ ^ k / (boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
            (C₀ * ((boxMeshSize a b) ^ m * (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) *
              sobolevSeminorm Q m m le_rfl u)) =
            C₀ * γ ^ k * ((boxMeshSize a b) ^ m / (boxMeshSize a b) ^ k) *
              ((∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
                (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2)) *
              sobolevSeminorm Q m m le_rfl u := by ring
        rw [h1, hJ_cancel, mul_one]
    _ ≤ C₀ * γ ^ m * (boxMeshSize a b) ^ (m - k) * sobolevSeminorm Q m m le_rfl u := by
        gcongr; exact sobolevSeminorm_nonneg _ _ _ _ _

/-- Uniform coordinate-degree polynomial approximation estimate in `coordPolySubmodule p` when
  `m ≤ p i + 1` for all `i`. -/
theorem exists_box_coordPoly_approx_const (hn : 0 < n) (p : Fin n → ℕ) (m : ℕ)
    (hmp : ∀ i, m ≤ p i + 1) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin n → ℝ), HasBoundedAspectRatio a b γ →
      ∀ u : TauCeti.Wkp volume (openBox a b) 2 m,
        ∃ q : coordPolySubmodule p,
          ∀ k (hkm : k ≤ m),
            sobolevSeminorm (openBox a b) k m hkm
              (u - polyToWkp (openBox a b) (isBounded_openBox a b) m q) ≤
            C * (boxMeshSize a b) ^ (m - k) *
              sobolevSeminorm (openBox a b) m m le_rfl u := by
  obtain ⟨C, hC, hbox⟩ := exists_box_poly_approx_const hn m hγ1
  refine ⟨C, hC, fun a b hγ u ↦ ?_⟩
  obtain ⟨q, hq⟩ := hbox a b hγ u
  let qp : coordPolySubmodule p :=
    ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
      (fun i ↦ by have := hmp i; omega) q.property⟩
  refine ⟨qp, fun k hkm ↦ ?_⟩
  have heq : polyToWkp (openBox a b) (isBounded_openBox a b) m qp =
      polyToWkp (openBox a b) (isBounded_openBox a b) m
        ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule
          (p := fun _ ↦ m - 1) (fun _ ↦ le_rfl) q.property⟩ := by
    apply TauCeti.Wkp.ext m; apply Lp.ext
    exact (value_polyToWkp_ae _ _ _ _).trans (value_polyToWkp_ae _ _ _ _).symm
  rw [heq]; exact hq k hkm

end PolynomialApproximation

section Witnesses

/-- Non-vacuity witness on `(0, 1)^2` with strictly positive `L^2` norm and `H^1` seminorm. -/
theorem exists_box_sobolev_witness :
    ∃ (u : TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 1),
      HasBoundedAspectRatio (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) 1 ∧
      boxMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) = 1 ∧
      0 < sobolevSeminorm (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 0 1 (Nat.zero_le 1) u ∧
      0 < sobolevSeminorm (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 1 1 le_rfl u := by
  let Q₀ := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
  let α : Fin 2 → ℕ := ![1, 0]
  let q : coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    ⟨monomialFun α, monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide⟩
  let u := polyToWkp Q₀ (isBounded_openBox 0 1) 1 q
  refine ⟨u, hasBoundedAspectRatio_zero_one le_rfl, boxMeshSize_zero_one (by decide), ?_, ?_⟩
  · refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have hv0 : TauCeti.Wkp.value 1 u = 0 :=
      norm_eq_zero.mp (by rwa [sobolevSeminorm_zero_order] at h0)
    have hq0 : q = 0 := polyToWkp_value_injective_zero_one 1 (fun _ : Fin 2 ↦ 1) (by
      change TauCeti.Wkp.value 1 u =
        TauCeti.Wkp.value 1 (polyToWkp Q₀ (isBounded_openBox 0 1) 1 0)
      rw [hv0]
      have hzero : polyToWkp Q₀ (isBounded_openBox 0 1) 1
          (0 : coordPolySubmodule (fun _ : Fin 2 ↦ 1)) = 0 :=
        map_zero (polyToWkpLM Q₀ (isBounded_openBox 0 1) 1 (fun _ : Fin 2 ↦ 1))
      rw [hzero]; simp [← TauCeti.Wkp.valueL_apply])
    have heval : q.val (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) = 0 := by
      rw [hq0]; rfl
    simp [q, monomialFun_def, α] at heval
  · refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have hq_cd : ContDiffOn ℝ 1 q.val Q₀ :=
      ((contDiff_of_mem_coordPolySubmodule q.property).of_le (by simp)).contDiffOn
    have hlp : lpNorm (iteratedFDeriv ℝ 1 q.val) 2 (volume.restrict (Q₀ : Set _)) = 0 := by
      rw [← sobolevSeminorm_of_contDiffOn Q₀ 1 1 le_rfl u hq_cd
        (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) 1 q)]
      exact h0
    have hq_eq : q.val = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by
      ext x; simp [q, monomialFun_def, α, Fin.prod_univ_two]
    have hmem1 : MemLp (iteratedFDeriv ℝ 1 q.val) 2 (volume.restrict (Q₀ : Set _)) :=
      TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 1 u hq_cd
        (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) 1 q) 1 le_rfl
    have he0 : eLpNorm (iteratedFDeriv ℝ 1 q.val) 2 (volume.restrict (Q₀ : Set _)) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hlp |>.resolve_right hmem1.eLpNorm_ne_top
    have hae0 : iteratedFDeriv ℝ 1 q.val =ᵐ[volume.restrict (Q₀ : Set _)] 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp he0
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖iteratedFDeriv ℝ 1 q.val x‖) :=
      ((contDiff_of_mem_coordPolySubmodule q.property).continuous_iteratedFDeriv
        (m := 1) (by simp)).norm
    have hnorm0 : ∀ x ∈ Q₀, ‖iteratedFDeriv ℝ 1 q.val x‖ = 0 :=
      eq_zero_on_openBox_of_ae_zero hcont (hae0.mono fun x hx ↦ by simp [hx])
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    have hx₀ : x₀ ∈ Q₀ := mem_openBox_iff.mpr fun _ ↦ by norm_num [x₀]
    have hd0 : iteratedFDeriv ℝ 1 q.val x₀ = 0 := norm_eq_zero.mp (hnorm0 x₀ hx₀)
    let v₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    have hval : iteratedFDeriv ℝ 1 q.val x₀ v₁ = 0 := by rw [hd0]; simp
    have hproj : iteratedFDeriv ℝ 1 q.val x₀ v₁ = 1 := by
      rw [iteratedFDeriv_one_apply, hq_eq]
      have hfd : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) x₀ =
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.fderiv
      rw [hfd]; rfl
    linarith

/-- Negative witness exhibiting a nonempty open rectangle failing `HasBoundedAspectRatio` for
  any `γ > 0`. -/
theorem exists_not_hasBoundedAspectRatio_witness (γ : ℝ) (hγ : 0 < γ) :
    ∃ a b : Fin 2 → ℝ, (∀ i, a i < b i) ∧ ¬ HasBoundedAspectRatio a b γ := by
  refine ⟨0, ![2 * γ, 1], fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp [hγ]
  · rw [hasBoundedAspectRatio_iff] at h
    have h1 := le_boxMeshSize (0 : Fin 2 → ℝ) ![2 * γ, 1] 0
    have h2 := h.2.2 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_one] at h1 h2
    linarith

end Witnesses

end FiniteElement

end

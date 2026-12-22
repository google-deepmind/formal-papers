module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Fixed-Complexity Dense Model Theorem via Hypergraph Densification

This module implements the fixed-complexity dense model half of Conlon–Fox–Zhao (2014) transference
on `ZMod N`, using **only** the linear forms condition with fixed complexity `(2 * d, 2 ^ d, 1)`
depending solely on `d` (independent of the density `δ` and approximation tolerance `ε`).

## Main declarations

* `Dynamics.HasGenLinearFormsCond`: general linear forms condition for pairwise linearly
  independent integer linear forms on `ZMod N`.
* `Dynamics.exists_hypergraph_dense_model`: Hahn–Banach + Weierstrass dense model on the
  multiplicatively closed hypergraph test class `prodTestSet`.
* `Dynamics.exists_zmod_dense_model`: single dense model `g : ZMod N → [0, 1]` obtained by
  averaging over `ker(∑ y_i)` and scaling by coordinatewise units.
-/

@[expose] public section

namespace Dynamics

open scoped BigOperators Pointwise Polynomial

/-! ### Section 1: General Linear Forms Condition and Convex Majorant Mixtures -/

/-- Normalized uniform average of a real-valued function on `ZMod N`. -/
noncomputable def zmodAvgGF {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, f x) / (N : ℝ)

lemma zmodAvgGF_def {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    zmodAvgGF f = (∑ x : ZMod N, f x) / (N : ℝ) := rfl

@[simp]
lemma zmodAvgGF_zero {N : ℕ} [NeZero N] : zmodAvgGF (0 : ZMod N → ℝ) = 0 := by
  simp [zmodAvgGF]

/-- Normalized `k`-AP counting functional on `ZMod N`:
`N⁻² ∑_{a, d} ∏_{i < k} f (a + i * d)`. -/
noncomputable def zmodAPCountGF {N : ℕ} [NeZero N] (k : ℕ) (f : ZMod N → ℝ) : ℝ :=
  (∑ a : ZMod N, ∑ d : ZMod N, ∏ i : Fin k, f (a + (i.val : ZMod N) * d)) / ((N : ℝ) ^ 2)

lemma zmodAPCountGF_def {N : ℕ} [NeZero N] (k : ℕ) (f : ZMod N → ℝ) :
    zmodAPCountGF k f =
      (∑ a : ZMod N, ∑ d : ZMod N, ∏ i : Fin k, f (a + (i.val : ZMod N) * d)) / ((N : ℝ) ^ 2) :=
  rfl

/-- General linear forms condition on `ZMod N`: every collection of at most `T` nonzero pairwise
linearly independent integer linear forms in `D` variables with coefficients bounded by `L` has
correlation within `η` of `1`. -/
def HasGenLinearFormsCond {N : ℕ} [NeZero N] (D T L : ℕ) (η : ℝ) (ν : ZMod N → ℝ) : Prop :=
  ∀ (t : ℕ), t ≤ T → ∀ (c : Fin t → Fin D → ℤ),
    (∀ i, ∃ a, c i a ≠ 0) →
    (∀ i a, |c i a| ≤ L) →
    (∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) →
    |(∑ x : Fin D → ZMod N,
        ∏ i : Fin t, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) /
        ((N : ℝ) ^ D) - 1| ≤ η

theorem HasGenLinearFormsCond.mono {N D₁ D₂ T₁ T₂ L₁ L₂ : ℕ} [NeZero N] {η₁ η₂ : ℝ}
    {ν : ZMod N → ℝ} (h : HasGenLinearFormsCond D₂ T₂ L₂ η₁ ν)
    (hD : D₁ ≤ D₂) (hT : T₁ ≤ T₂) (hL : L₁ ≤ L₂) (hη : η₁ ≤ η₂) :
    HasGenLinearFormsCond D₁ T₁ L₁ η₂ ν := by
  intro t ht c hnz hcL hlin
  let c' : Fin t → Fin D₂ → ℤ := fun i a ↦
    if ha : a.val < D₁ then c i ⟨a.val, ha⟩ else 0
  have hc'nz : ∀ i, ∃ a : Fin D₂, c' i a ≠ 0 := by
    intro i
    obtain ⟨a, ha⟩ := hnz i
    exact ⟨⟨a.val, lt_of_lt_of_le a.isLt hD⟩, by simp [c', a.isLt, ha]⟩
  have hc'L : ∀ i a, |c' i a| ≤ L₂ := by
    intro i a
    dsimp [c']
    split_ifs with ha
    · exact le_trans (hcL i ⟨a.val, ha⟩) (Nat.cast_le.mpr hL)
    · simp
  have hc'lin : ∀ i j, i ≠ j → ∃ a b : Fin D₂, c' i a * c' j b ≠ c' i b * c' j a := by
    intro i j hij
    obtain ⟨a, b, hab⟩ := hlin i j hij
    exact ⟨⟨a.val, lt_of_lt_of_le a.isLt hD⟩, ⟨b.val, lt_of_lt_of_le b.isLt hD⟩, by
      simpa [c', a.isLt, b.isLt] using hab⟩
  have hmain := h t (ht.trans hT) c' hc'nz hc'L hc'lin
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let e : (Fin D₂ → ZMod N) ≃ ((Fin D₁ → ZMod N) × (Fin (D₂ - D₁) → ZMod N)) :=
    { toFun := fun x ↦ (fun a ↦ x ⟨a.val, lt_of_lt_of_le a.isLt hD⟩,
        fun b ↦ x ⟨D₁ + b.val, by omega⟩)
      invFun := fun p a ↦
        if ha : a.val < D₁ then p.1 ⟨a.val, ha⟩ else p.2 ⟨a.val - D₁, by omega⟩
      left_inv := fun x ↦ by
        ext a
        by_cases ha : a.val < D₁
        · simp [ha]
        · have heq : D₁ + (a.val - D₁) = a.val := by omega
          simp [ha, heq]
      right_inv := fun p ↦ by
        ext a
        · simp [a.isLt]
        · have hnot : ¬ (D₁ + a.val < D₁) := by omega
          have hsub : D₁ + a.val - D₁ = a.val := by omega
          simp [hnot, hsub] }
  have hsum_eq :
      (∑ x : Fin D₂ → ZMod N, ∏ i : Fin t, ν (∑ a : Fin D₂, (c' i a : ZMod N) * x a)) =
      (N : ℝ) ^ (D₂ - D₁) *
        (∑ y : Fin D₁ → ZMod N, ∏ i : Fin t, ν (∑ a : Fin D₁, (c i a : ZMod N) * y a)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ (y : Fin D₁ → ZMod N) (z : Fin (D₂ - D₁) → ZMod N) (i : Fin t),
        (∑ a : Fin D₂, (c' i a : ZMod N) * e.symm (y, z) a) =
        ∑ a : Fin D₁, (c i a : ZMod N) * y a := by
      intro y z i
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
        (fun a : Fin D₁ ↦ (⟨a.val, lt_of_lt_of_le a.isLt hD⟩ : Fin D₂))))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [c', e, a.isLt]
        · intro a₁ _ a₂ _ h12
          exact Fin.ext (congrArg (Fin.val : Fin D₂ → ℕ) h12)
      · intro a _ hnot
        have hge : ¬ a.val < D₁ := by
          intro hlt
          exact hnot (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
        simp [c', hge]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  have hdiv_eq :
      (∑ x : Fin D₂ → ZMod N, ∏ i : Fin t, ν (∑ a : Fin D₂, (c' i a : ZMod N) * x a)) /
        ((N : ℝ) ^ D₂) =
      (∑ y : Fin D₁ → ZMod N, ∏ i : Fin t, ν (∑ a : Fin D₁, (c i a : ZMod N) * y a)) /
        ((N : ℝ) ^ D₁) := by
    rw [hsum_eq]
    have hpow : (N : ℝ) ^ D₂ = (N : ℝ) ^ (D₂ - D₁) * (N : ℝ) ^ D₁ := by
      rw [← pow_add, Nat.sub_add_cancel hD]
    rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hNpos.ne')]
  rw [← hdiv_eq]
  exact hmain.trans hη

/-- Given a finite family of linear forms satisfying the hypothesis of `HasGenLinearFormsCond`,
any convex combination of `ν` and `1` at each form (parametrized by weights `w i ∈ [0, 1]`)
has product average within `η` of `1`. -/
theorem abs_expect_prod_mix_sub_one_le {N D T L : ℕ} [NeZero N] {η : ℝ} {ν : ZMod N → ℝ}
    (hν : HasGenLinearFormsCond D T L η ν) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ T) (c : ι → Fin D → ℤ)
    (hnz : ∀ i, ∃ a, c i a ≠ 0) (hcL : ∀ i a, |c i a| ≤ L)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    |(∑ x : Fin D → ZMod N,
        ∏ i : ι, (w i * ν (∑ a : Fin D, (c i a : ZMod N) * x a) + (1 - w i))) /
        ((N : ℝ) ^ D) - 1| ≤ η := by
  classical
  -- Expand the product over `i : ι` into a sum over subsets `S : Finset ι`.
  have hexp : ∀ x : Fin D → ZMod N,
      (∏ i : ι, (w i * ν (∑ a : Fin D, (c i a : ZMod N) * x a) + (1 - w i))) =
      ∑ S : Finset ι,
        ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) *
        (∏ i ∈ S, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) := by
    intro x
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hcoeff_nonneg : ∀ S : Finset ι,
      0 ≤ (∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i)) := fun S ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hw i).1)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hw i).2)
  have hcoeff_sum :
      (∑ S : Finset ι, (∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) = 1 := by
    have h1 := Finset.prod_add (fun i : ι ↦ w i) (fun i : ι ↦ 1 - w i) Finset.univ
    have hlhs : (∏ i : ι, (w i + (1 - w i))) = 1 := by simp
    rw [hlhs] at h1
    exact h1.symm
  have hsub_bound : ∀ S : Finset ι,
      |(∑ x : Fin D → ZMod N, ∏ i ∈ S, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) /
          ((N : ℝ) ^ D) - 1| ≤ η := by
    intro S
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let cS : Fin S.card → Fin D → ℤ := fun j a ↦ c (eS j).val a
    have hprod_eq : ∀ x : Fin D → ZMod N,
        (∏ i ∈ S, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) =
        ∏ j : Fin S.card, ν (∑ a : Fin D, (cS j a : ZMod N) * x a) := fun x ↦ by
      rw [← Finset.prod_attach S]
      exact (Fintype.prod_equiv eS _ _ fun _ ↦ rfl).symm
    simp_rw [hprod_eq]
    exact hν S.card ((Finset.card_le_univ S).trans hcard) cS (fun j ↦ hnz (eS j).val)
      (fun j a ↦ hcL (eS j).val a)
      (fun j₁ j₂ hne ↦ hlin (eS j₁).val (eS j₂).val fun heq ↦ hne (eS.injective (Subtype.ext heq)))
  have hrew :
      (∑ x : Fin D → ZMod N,
        ∏ i : ι, (w i * ν (∑ a : Fin D, (c i a : ZMod N) * x a) + (1 - w i))) /
        ((N : ℝ) ^ D) - 1 =
      ∑ S : Finset ι,
        ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) *
        ((∑ x : Fin D → ZMod N, ∏ i ∈ S, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) /
          ((N : ℝ) ^ D) - 1) := by
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_div]
    conv_lhs => arg 2; rw [← hcoeff_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    ring
  rw [hrew]
  calc
    |∑ S : Finset ι, _|
      ≤ ∑ S : Finset ι, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset ι, ((∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, (1 - w i))) * η := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hcoeff_nonneg S)]
        exact mul_le_mul_of_nonneg_left (hsub_bound S) (hcoeff_nonneg S)
    _ = η := by rw [← Finset.sum_mul, hcoeff_sum, one_mul]

/-- Finite weighted Cauchy–Schwarz inequality: `(∑ w * a)^2 ≤ (∑ w) * (∑ w * a^2)`. -/
theorem sq_sum_mul_le {α : Type*} (s : Finset α) (w a : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (a i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (a i) ^ 2) - (∑ i ∈ s, w i * a i) ^ 2) := by
    have hterm : ∀ i j, w i * w j * (a i - a j) ^ 2 =
        (w i * (a i) ^ 2) * w j - 2 * ((w i * a i) * (w j * a j)) + w i * (w j * (a j) ^ 2) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-! ### Section 2: Hypergraph Box Norm and Multiplicatively Closed Test Class -/

/-- Normalized average over `(Fin d → ZMod N)`. -/
noncomputable def boxAvg {N d : ℕ} [NeZero N] (F : (Fin d → ZMod N) → ℝ) : ℝ :=
  (∑ y : Fin d → ZMod N, F y) / ((N : ℝ) ^ d)

lemma boxAvg_def {N d : ℕ} [NeZero N] (F : (Fin d → ZMod N) → ℝ) :
    boxAvg F = (∑ y : Fin d → ZMod N, F y) / ((N : ℝ) ^ d) := rfl

/-- The octahedral / Gowers box norm raised to the `2 ^ d`-th power on `(Fin d → ZMod N)`. -/
noncomputable def boxNormPow {N d : ℕ} [NeZero N] (F : (Fin d → ZMod N) → ℝ) : ℝ :=
  (∑ y : Fin d → Bool → ZMod N,
    ∏ ω : Fin d → Bool, F (fun i ↦ y i (ω i))) / ((N : ℝ) ^ (2 * d))

/-- A function `u : (Fin d → ZMod N) → ℝ` omits coordinate `i` if changing coordinate `i` does
not alter its value. -/
def OmitsCoord {N d : ℕ} (i : Fin d) (u : (Fin d → ZMod N) → ℝ) : Prop :=
  ∀ y y' : Fin d → ZMod N, (∀ j, j ≠ i → y j = y' j) → u y = u y'

/-- The hypergraph test class `ℱ_d`: products `∏_{i < d} u_i` where each `u_i` omits coordinate
`i` and satisfies `|u_i| ≤ 1`. Crucial property: `prodTestSet` is closed under multiplication! -/
def prodTestSet (N d : ℕ) : Set ((Fin d → ZMod N) → ℝ) :=
  {φ | ∃ u : Fin d → (Fin d → ZMod N) → ℝ,
    (∀ i, OmitsCoord i (u i)) ∧
    (∀ i y, |u i y| ≤ 1) ∧
    (∀ y, φ y = ∏ i : Fin d, u i y)}

private theorem one_mem_prodTestSet (N d : ℕ) :
    (fun _ : Fin d → ZMod N ↦ (1 : ℝ)) ∈ prodTestSet N d :=
  ⟨fun _ _ ↦ 1, fun _ _ _ _ ↦ rfl, fun _ _ ↦ by norm_num, fun _ ↦ by simp⟩

private theorem zero_mem_prodTestSet (N d : ℕ) (hd : 1 ≤ d) :
    (0 : (Fin d → ZMod N) → ℝ) ∈ prodTestSet N d := by
  refine ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ rfl, fun _ _ ↦ by norm_num, fun y ↦ ?_⟩
  have hne : d ≠ 0 := by omega
  simp [zero_pow hne]

private theorem neg_mem_prodTestSet {N d : ℕ} (hd : 1 ≤ d) {φ : (Fin d → ZMod N) → ℝ}
    (hφ : φ ∈ prodTestSet N d) : -φ ∈ prodTestSet N d := by
  rcases hφ with ⟨u, homit, hbd, heq⟩
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨fun i y ↦ if i = i0 then -(u i y) else u i y, ?_, ?_, ?_⟩
  · intro i y y' hy; dsimp only; split_ifs <;> simp [homit i y y' hy]
  · intro i y; dsimp only; split_ifs <;> simp [hbd i y]
  · intro y
    simp only [Pi.neg_apply, heq y]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hrest :
        (∏ i ∈ Finset.univ.erase i0, (if i = i0 then -(u i y) else u i y)) =
        ∏ i ∈ Finset.univ.erase i0, u i y :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    simp [hrest]

private theorem mul_mem_prodTestSet {N d : ℕ} {φ₁ φ₂ : (Fin d → ZMod N) → ℝ}
    (h₁ : φ₁ ∈ prodTestSet N d) (h₂ : φ₂ ∈ prodTestSet N d) :
    (fun y ↦ φ₁ y * φ₂ y) ∈ prodTestSet N d := by
  rcases h₁ with ⟨u₁, ho₁, hb₁, he₁⟩
  rcases h₂ with ⟨u₂, ho₂, hb₂, he₂⟩
  refine ⟨fun i y ↦ u₁ i y * u₂ i y, ?_, ?_, ?_⟩
  · intro i y y' hy; dsimp only; rw [ho₁ i y y' hy, ho₂ i y y' hy]
  · intro i y; dsimp only; rw [abs_mul]
    calc |u₁ i y| * |u₂ i y| ≤ 1 * 1 := mul_le_mul (hb₁ i y) (hb₂ i y) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro y; dsimp only; rw [he₁ y, he₂ y, ← Finset.prod_mul_distrib]

private theorem abs_le_one_of_mem_prodTestSet {N d : ℕ} {φ : (Fin d → ZMod N) → ℝ}
    (hφ : φ ∈ prodTestSet N d) (y : Fin d → ZMod N) : |φ y| ≤ 1 := by
  rcases hφ with ⟨u, _, hbd, heq⟩
  rw [heq y, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hbd i y)

private theorem translate_mem_prodTestSet {N d : ℕ} {φ : (Fin d → ZMod N) → ℝ}
    (hφ : φ ∈ prodTestSet N d) (v : Fin d → ZMod N) :
    (fun y ↦ φ (y + v)) ∈ prodTestSet N d := by
  rcases hφ with ⟨u, homit, hbd, heq⟩
  refine ⟨fun i y ↦ u i (y + v), ?_, fun i y ↦ hbd i (y + v), fun y ↦ heq (y + v)⟩
  intro i y y' hy
  refine homit i (y + v) (y' + v) fun j hj ↦ ?_
  simp [hy j hj]

private theorem coordEquiv_mem_prodTestSet {N d : ℕ} {φ : (Fin d → ZMod N) → ℝ}
    (hφ : φ ∈ prodTestSet N d) (e : Fin d → ZMod N → ZMod N) :
    (fun y ↦ φ (fun i ↦ e i (y i))) ∈ prodTestSet N d := by
  rcases hφ with ⟨u, homit, hbd, heq⟩
  refine ⟨fun i y ↦ u i (fun j ↦ e j (y j)), ?_, fun i y ↦ hbd i _, fun y ↦ heq _⟩
  intro i y y' hy
  refine homit i _ _ fun j hj ↦ by rw [hy j hj]

/-- Active cube vertices at stage `ℓ ≤ d`: `ω j = false` for all `j ≥ ℓ`. -/
private def boxCubes (d ℓ : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun ω : Fin d → Bool ↦ ∀ j : Fin d, ℓ ≤ j.val → ω j = false

/-- Evaluation vector for stage `ℓ` of the unweighted box-norm Cauchy–Schwarz induction. -/
private def boxEval {N d : ℕ} (ℓ : ℕ) (y : Fin d → Bool → ZMod N) (ω : Fin d → Bool) :
    Fin d → ZMod N :=
  fun i ↦ if i.val < ℓ then y i (ω i) else y i false

private noncomputable def boxCSStage {N d : ℕ} [NeZero N] (F : (Fin d → ZMod N) → ℝ)
    (u : Fin d → (Fin d → ZMod N) → ℝ) (ℓ : ℕ) : ℝ :=
  (∑ y : Fin d → Bool → ZMod N,
    (∏ ω ∈ boxCubes d ℓ, F (boxEval ℓ y ω)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ℓ ≤ j.val),
      ∏ ω ∈ boxCubes d ℓ, u j (boxEval ℓ y ω))) / ((N : ℝ) ^ (2 * d))

/-- Unweighted `d`-step Cauchy–Schwarz box-norm inequality:
`|boxAvg (F * φ)| ^ (2 ^ d) ≤ boxNormPow F` for every `φ ∈ prodTestSet N d`. -/
theorem abs_boxAvg_mul_pow_le_boxNormPow {N d : ℕ} [NeZero N] (hd : 1 ≤ d)
    (F : (Fin d → ZMod N) → ℝ) {φ : (Fin d → ZMod N) → ℝ} (hφ : φ ∈ prodTestSet N d) :
    |boxAvg (fun y ↦ F y * φ y)| ^ (2 ^ d) ≤ boxNormPow F := by
  rcases hφ with ⟨u, homit, hbd, heq⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  -- Step 1: `boxCSStage F u 0 = boxAvg (F * φ)`.
  have hstage0 : boxCSStage F u 0 = boxAvg (fun y ↦ F y * φ y) := by
    unfold boxCSStage boxAvg
    have hc0 : boxCubes d 0 = {fun _ ↦ false} := by
      ext ω
      simp only [boxCubes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.zero_le, forall_const]
      constructor
      · intro h; ext j; exact h j
      · intro h j; rw [h]
    have hf0 : Finset.univ.filter (fun j : Fin d ↦ 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [hc0, hf0]
    simp only [Finset.prod_singleton]
    let e : (Fin d → Bool → ZMod N) ≃ ((Fin d → ZMod N) × (Fin d → ZMod N)) :=
      { toFun := fun y ↦ (fun i ↦ y i false, fun i ↦ y i true)
        invFun := fun p i b ↦ bif b then p.2 i else p.1 i
        left_inv := fun y ↦ by ext i b; cases b <;> rfl
        right_inv := fun p ↦ by ext i <;> rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcongr : ∀ p₁ p₂ : Fin d → ZMod N,
        F (boxEval 0 (e.symm (p₁, p₂)) (fun _ ↦ false)) *
          (∏ j : Fin d, u j (boxEval 0 (e.symm (p₁, p₂)) (fun _ ↦ false))) =
        F p₁ * φ p₁ := by
      intro p₁ p₂
      have hev : boxEval 0 (e.symm (p₁, p₂)) (fun _ ↦ false) = p₁ := by
        ext i; simp [boxEval, e]
      rw [hev, heq p₁]
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    have hpow : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ d * (N : ℝ) ^ d := by
      rw [← pow_add, two_mul]
    rw [hpow]
    have hne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ hNpos.ne'
    field_simp [hne]
  -- Step 2: `boxCSStage F u d = boxNormPow F`.
  have hstaged : boxCSStage F u d = boxNormPow F := by
    unfold boxCSStage boxNormPow
    have hcd : boxCubes d d = Finset.univ := by
      ext ω
      simp only [boxCubes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro j hj; omega
    have hfd : Finset.univ.filter (fun j : Fin d ↦ d ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact j.isLt
    simp only [hcd, hfd, Finset.prod_empty, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
    have hev : boxEval d y ω = fun i ↦ y i (ω i) := by
      ext i; simp [boxEval, i.isLt]
    rw [hev]
  -- Step 3: Inductive CS step `(boxCSStage F u ℓ) ^ 2 ≤ boxCSStage F u (ℓ + 1)`.
  have hstep : ∀ ℓ : ℕ, ℓ < d → (boxCSStage F u ℓ) ^ 2 ≤ boxCSStage F u (ℓ + 1) := by
    intro ℓ hℓ
    let j0 : Fin d := ⟨ℓ, hℓ⟩
    -- Separate coordinate `j0` from `Fin d → Bool → ZMod N`.
    let eCoord : (Fin d → Bool → ZMod N) ≃
        ((({i : Fin d // i ≠ j0} → Bool → ZMod N) × ZMod N) × ZMod N) :=
      { toFun := fun y ↦ ((fun i ↦ y i.val, y j0 true), y j0 false)
        invFun := fun p i b ↦
          if h : i = j0 then (bif b then p.1.2 else p.2) else p.1.1 ⟨i, h⟩ b
        left_inv := fun y ↦ by
          ext i b
          by_cases h : i = j0
          · subst h; cases b <;> simp
          · simp [h]
        right_inv := fun ⟨⟨rest, t⟩, f⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ (by simp)) (by simp)
          ext i b; simp [i.property] }
    let S := ({i : Fin d // i ≠ j0} → Bool → ZMod N) × ZMod N
    have hcardS : (Fintype.card S : ℝ) = (N : ℝ) ^ (2 * d - 1) := by
      have hcard_sub : Fintype.card {i : Fin d // i ≠ j0} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp only [S, Fintype.card_prod, Fintype.card_fun, hcard_sub, Fintype.card_bool, ZMod.card]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have hexp : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
      rw [← pow_mul, ← pow_succ, hexp]
    -- Define the inner sum over `x = y j0 false` for a fixed `s : S`.
    let U0 : S → ℝ := fun s ↦
      ∏ ω ∈ boxCubes d ℓ, u j0 (boxEval ℓ (eCoord.symm (s, 0)) ω)
    let A : S → ZMod N → ℝ := fun s x ↦
      (∏ ω ∈ boxCubes d ℓ, F (boxEval ℓ (eCoord.symm (s, x)) ω)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val),
        ∏ ω ∈ boxCubes d ℓ, u j (boxEval ℓ (eCoord.symm (s, x)) ω))
    have hU0_eq : ∀ s x,
        (∏ ω ∈ boxCubes d ℓ, u j0 (boxEval ℓ (eCoord.symm (s, x)) ω)) = U0 s := by
      intro s x
      refine Finset.prod_congr rfl fun ω _ ↦ homit j0 _ _ fun i hi ↦ ?_
      simp [boxEval, eCoord, hi]
    have hU0_bd : ∀ s, |U0 s| ≤ 1 := by
      intro s
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hbd j0 _)
    have hfilter_split :
        Finset.univ.filter (fun j : Fin d ↦ ℓ ≤ j.val) =
        insert j0 (Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]
      omega
    have hj0_not_mem : j0 ∉ Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val) := by
      simp [j0]
    have hstage_eq :
        boxCSStage F u ℓ =
        (∑ s : S, U0 s * (∑ x : ZMod N, A s x)) / ((N : ℝ) ^ (2 * d)) := by
      unfold boxCSStage
      congr 1
      rw [← Equiv.sum_comp eCoord.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hfilter_split, Finset.prod_insert hj0_not_mem, hU0_eq s x]
      dsimp only [A]
      ring
    -- Apply triangle inequality (`|U0 s| ≤ 1`) and Cauchy–Schwarz over `s : S`.
    have hcs1 :
        (boxCSStage F u ℓ) ^ 2 ≤
        (∑ s : S, (∑ x : ZMod N, A s x) ^ 2) / ((N : ℝ) ^ (2 * d + 1)) := by
      rw [hstage_eq, div_pow]
      have habs :
          (∑ s : S, U0 s * (∑ x : ZMod N, A s x)) ^ 2 ≤
          (∑ s : S, |∑ x : ZMod N, A s x|) ^ 2 := by
        have h1 : |∑ s : S, U0 s * (∑ x : ZMod N, A s x)| ≤
            ∑ s : S, |∑ x : ZMod N, A s x| := by
          calc |∑ s : S, U0 s * (∑ x : ZMod N, A s x)|
            ≤ ∑ s : S, |U0 s * (∑ x : ZMod N, A s x)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ s : S, |∑ x : ZMod N, A s x| := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [abs_mul]
                simpa using mul_le_mul_of_nonneg_right (hU0_bd s) (abs_nonneg _)
        rw [← sq_abs (∑ s : S, U0 s * (∑ x : ZMod N, A s x))]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hcs := sq_sum_mul_le Finset.univ (fun _ : S ↦ (1 : ℝ))
        (fun s : S ↦ |∑ x : ZMod N, A s x|) (fun _ _ ↦ zero_le_one)
      simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs] at hcs
      have hle : (∑ s : S, U0 s * (∑ x : ZMod N, A s x)) ^ 2 ≤
          (N : ℝ) ^ (2 * d - 1) * ∑ s : S, (∑ x : ZMod N, A s x) ^ 2 := by
        rw [← hcardS]
        exact habs.trans hcs
      have hdiv : ((N : ℝ) ^ (2 * d - 1) * ∑ s : S, (∑ x : ZMod N, A s x) ^ 2) /
          ((N : ℝ) ^ (2 * d)) ^ 2 =
          (∑ s : S, (∑ x : ZMod N, A s x) ^ 2) / ((N : ℝ) ^ (2 * d + 1)) := by
        have hne : (N : ℝ) ≠ 0 := hNpos.ne'
        have hexp : 2 * d - 1 + (2 * d + 1) = 2 * (2 * d) := by omega
        rw [← pow_mul, mul_comm (2 * d) 2]
        field_simp [hne]
        rw [mul_right_comm, ← pow_add, hexp, mul_comm]
      calc (∑ s : S, U0 s * (∑ x : ZMod N, A s x)) ^ 2 / ((N : ℝ) ^ (2 * d)) ^ 2
        ≤ ((N : ℝ) ^ (2 * d - 1) * ∑ s : S, (∑ x : ZMod N, A s x) ^ 2) /
            ((N : ℝ) ^ (2 * d)) ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
        _ = (∑ s : S, (∑ x : ZMod N, A s x) ^ 2) / ((N : ℝ) ^ (2 * d + 1)) := hdiv
    -- Now rewrite `(∑ s, (∑ x, A s x)^2) / N^(2d+1)` as `boxCSStage F u (ℓ + 1)`.
    -- Notice `A (rest, t) x` is independent of `t`!
    have hA_indep : ∀ (rest : {i : Fin d // i ≠ j0} → Bool → ZMod N) (t₁ t₂ x : ZMod N),
        A (rest, t₁) x = A (rest, t₂) x := by
      intro rest t₁ t₂ x
      have hev : ∀ ω ∈ boxCubes d ℓ,
          boxEval ℓ (eCoord.symm ((rest, t₁), x)) ω =
          boxEval ℓ (eCoord.symm ((rest, t₂), x)) ω := by
        intro ω _
        ext i
        by_cases h : i = j0
        · subst h; simp [boxEval, eCoord, j0]
        · simp [boxEval, eCoord, h]
      dsimp only [A]
      congr 1
      · exact Finset.prod_congr rfl fun ω hω ↦ by rw [hev ω hω]
      · exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun ω hω ↦ by rw [hev ω hω]
    have hrhs_eq :
        (∑ s : S, (∑ x : ZMod N, A s x) ^ 2) / ((N : ℝ) ^ (2 * d + 1)) =
        boxCSStage F u (ℓ + 1) := by
      -- Map `(rest, x₁, x₀)` via `eCoord.symm ((rest, x₁), x₀)`!
      let eSplit : (Fin d → Bool → ZMod N) ≃
          ({i : Fin d // i ≠ j0} → Bool → ZMod N) × ZMod N × ZMod N :=
        { toFun := fun y ↦ (fun i ↦ y i.val, y j0 true, y j0 false)
          invFun := fun p i b ↦
            if h : i = j0 then (bif b then p.2.1 else p.2.2) else p.1 ⟨i, h⟩ b
          left_inv := fun y ↦ by
            ext i b
            by_cases h : i = j0
            · subst h; cases b <;> simp
            · simp [h]
          right_inv := fun ⟨rest, t, f⟩ ↦ by
            refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
            ext i b; simp [i.property] }
      -- Split `boxCubes d (ℓ + 1)` into `ω j0 = false` and `ω j0 = true`.
      have hcube_split : ∀ (g : (Fin d → Bool) → ℝ),
          (∏ ω ∈ boxCubes d (ℓ + 1), g ω) =
          (∏ ω ∈ boxCubes d ℓ, g ω) *
          (∏ ω ∈ boxCubes d ℓ, g (Function.update ω j0 true)) := by
        intro g
        let s0 := (boxCubes d (ℓ + 1)).filter fun ω ↦ ω j0 = false
        let s1 := (boxCubes d (ℓ + 1)).filter fun ω ↦ ω j0 = true
        have hunion : boxCubes d (ℓ + 1) = s0 ∪ s1 := by
          ext ω
          simp only [s0, s1, Finset.mem_union, Finset.mem_filter]
          cases h : ω j0 <;> simp
        have hdisj : Disjoint s0 s1 := by
          rw [Finset.disjoint_iff_ne]
          intro ω₁ h₁ ω₂ h₂ heq
          simp only [s0, s1, Finset.mem_filter] at h₁ h₂
          rw [heq] at h₁
          simp [h₁.2] at h₂
        have hs0_eq : s0 = boxCubes d ℓ := by
          ext ω
          simp only [s0, boxCubes, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩ j hj
            by_cases hjeq : j = j0
            · rw [hjeq]; exact h2
            · exact h1 j (by have : j.val ≠ ℓ := fun h ↦ hjeq (Fin.ext h); omega)
          · intro h
            exact ⟨fun j hj ↦ h j (by omega), h j0 (le_refl ℓ)⟩
        have hs1_eq : s1 = (boxCubes d ℓ).image (fun ω ↦ Function.update ω j0 true) := by
          ext ω
          simp only [s1, boxCubes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨Function.update ω j0 false, ?_, ?_⟩
            · intro j hj
              by_cases hjeq : j = j0
              · subst hjeq; simp
              · rw [Function.update_of_ne hjeq]
                exact h1 j (by have : j.val ≠ ℓ := fun h ↦ hjeq (Fin.ext h); omega)
            · ext j
              by_cases hjeq : j = j0
              · subst hjeq; simp [h2]
              · simp [Function.update_of_ne hjeq]
          · rintro ⟨ω', hω', rfl⟩
            refine ⟨fun j hj ↦ ?_, by simp⟩
            have hne : j ≠ j0 := fun h ↦ by rw [h] at hj; exact absurd hj (by simp [j0])
            rw [Function.update_of_ne hne]
            exact hω' j (by omega)
        have hinj : Set.InjOn (fun ω : Fin d → Bool ↦ Function.update ω j0 true)
            (boxCubes d ℓ : Set (Fin d → Bool)) := by
          intro ω₁ h₁ ω₂ h₂ heq
          simp only [Finset.mem_coe, boxCubes, Finset.mem_filter, Finset.mem_univ,
            true_and] at h₁ h₂
          ext j
          by_cases hjeq : j = j0
          · rw [hjeq, h₁ j0 (le_refl ℓ), h₂ j0 (le_refl ℓ)]
          · have := congrFun heq j
            simpa [Function.update_of_ne hjeq] using this
        rw [hunion, Finset.prod_union hdisj, hs0_eq, hs1_eq, Finset.prod_image hinj]
      -- Identify `boxEval (ℓ + 1)` with `boxEval ℓ` on `false` and `true` branches.
      have heval_false : ∀ (rest : {i : Fin d // i ≠ j0} → Bool → ZMod N) (x₁ x₀ : ZMod N)
          (ω : Fin d → Bool), ω ∈ boxCubes d ℓ →
          boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) ω =
          boxEval ℓ (eCoord.symm ((rest, x₁), x₀)) ω := by
        intro rest x₁ x₀ ω hω
        simp only [boxCubes, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        ext i
        by_cases h : i = j0
        · subst h
          have hω0 : ω j0 = false := hω j0 (le_refl ℓ)
          simp [boxEval, eSplit, eCoord, j0, hω0]
        · have hne : i.val ≠ ℓ := fun hval ↦ h (Fin.ext hval)
          have hiff : (i.val < ℓ + 1) ↔ (i.val < ℓ) := by omega
          simp [boxEval, eSplit, eCoord, h, hiff]
      have heval_true : ∀ (rest : {i : Fin d // i ≠ j0} → Bool → ZMod N) (x₁ x₀ : ZMod N)
          (ω : Fin d → Bool), ω ∈ boxCubes d ℓ →
          boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) (Function.update ω j0 true) =
          boxEval ℓ (eCoord.symm ((rest, x₀), x₁)) ω := by
        intro rest x₁ x₀ ω hω
        ext i
        by_cases h : i = j0
        · subst h; simp [boxEval, eSplit, eCoord, j0]
        · have hne : i.val ≠ ℓ := fun hval ↦ h (Fin.ext hval)
          have hiff : (i.val < ℓ + 1) ↔ (i.val < ℓ) := by omega
          simp [boxEval, eSplit, eCoord, h, hiff]
      -- Now compare both sides!
      have hnum_lhs :
          (∑ s : S, (∑ x : ZMod N, A s x) ^ 2) =
          (N : ℝ) * ∑ rest : {i : Fin d // i ≠ j0} → Bool → ZMod N,
            ∑ x₁ : ZMod N, ∑ x₀ : ZMod N, A (rest, x₁) x₀ * A (rest, x₀) x₁ := by
        rw [Fintype.sum_prod_type]
        have hconst : ∀ rest,
            (∑ t : ZMod N, (∑ x : ZMod N, A (rest, t) x) ^ 2) =
            (N : ℝ) * (∑ x : ZMod N, A (rest, 0) x) ^ 2 := by
          intro rest
          have hcongr : ∀ t : ZMod N,
              (∑ x : ZMod N, A (rest, t) x) ^ 2 = (∑ x : ZMod N, A (rest, 0) x) ^ 2 := by
            intro t; congr 2; ext x; exact hA_indep rest t 0 x
          simp_rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        simp_rw [hconst, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [hA_indep rest 0 x₁ x₀, hA_indep rest 0 x₀ x₁, mul_comm]
      have hnum_rhs :
          (∑ y : Fin d → Bool → ZMod N,
            (∏ ω ∈ boxCubes d (ℓ + 1), F (boxEval (ℓ + 1) y ω)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val),
              ∏ ω ∈ boxCubes d (ℓ + 1), u j (boxEval (ℓ + 1) y ω))) =
          ∑ rest : {i : Fin d // i ≠ j0} → Bool → ZMod N,
            ∑ x₁ : ZMod N, ∑ x₀ : ZMod N, A (rest, x₁) x₀ * A (rest, x₀) x₁ := by
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [hcube_split (fun ω ↦ F (boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) ω))]
        have hprod_u :
            (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val),
              ∏ ω ∈ boxCubes d (ℓ + 1), u j (boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) ω)) =
            (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val),
              ∏ ω ∈ boxCubes d ℓ, u j (boxEval ℓ (eCoord.symm ((rest, x₁), x₀)) ω)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ℓ + 1 ≤ j.val),
              ∏ ω ∈ boxCubes d ℓ, u j (boxEval ℓ (eCoord.symm ((rest, x₀), x₁)) ω)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hcube_split (fun ω ↦ u j (boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) ω))]
          congr 1
          · exact Finset.prod_congr rfl fun ω hω ↦ by rw [heval_false rest x₁ x₀ ω hω]
          · exact Finset.prod_congr rfl fun ω hω ↦ by rw [heval_true rest x₁ x₀ ω hω]
        have hF0 :
            (∏ ω ∈ boxCubes d ℓ, F (boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) ω)) =
            ∏ ω ∈ boxCubes d ℓ, F (boxEval ℓ (eCoord.symm ((rest, x₁), x₀)) ω) :=
          Finset.prod_congr rfl fun ω hω ↦ by rw [heval_false rest x₁ x₀ ω hω]
        have hF1 :
            (∏ ω ∈ boxCubes d ℓ,
              F (boxEval (ℓ + 1) (eSplit.symm (rest, x₁, x₀)) (Function.update ω j0 true))) =
            ∏ ω ∈ boxCubes d ℓ, F (boxEval ℓ (eCoord.symm ((rest, x₀), x₁)) ω) :=
          Finset.prod_congr rfl fun ω hω ↦ by rw [heval_true rest x₁ x₀ ω hω]
        rw [hF0, hF1, hprod_u]
        dsimp only [A]
        ring
      unfold boxCSStage
      rw [hnum_lhs, hnum_rhs, pow_succ]
      have hne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hne2 : (N : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ hne
      field_simp [hne, hne2]
    exact hcs1.trans_eq hrhs_eq
  -- Combine all `d ≥ 1` steps by induction starting at `ℓ = 1`.
  have h1 : |boxCSStage F u 0| ^ (2 ^ 1) ≤ boxCSStage F u 1 := by
    simpa [sq_abs] using hstep 0 hd
  have hind : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d →
      |boxCSStage F u 0| ^ (2 ^ ℓ) ≤ boxCSStage F u ℓ := by
    intro ℓ h1ℓ hℓd
    induction ℓ with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact h1
      · have hprev := ih (by omega) (by omega)
        have hnn : 0 ≤ |boxCSStage F u 0| ^ (2 ^ m) := by positivity
        calc |boxCSStage F u 0| ^ (2 ^ (m + 1))
          = (|boxCSStage F u 0| ^ (2 ^ m)) ^ 2 := by rw [← pow_mul, pow_succ]
          _ ≤ (boxCSStage F u m) ^ 2 := pow_le_pow_left₀ hnn hprev 2
          _ ≤ boxCSStage F u (m + 1) := hstep m (by omega)
  rw [← hstage0, ← hstaged]
  exact hind d hd le_rfl

/-- Box-norm bound for `ν (∑ y_i) - 1` from `HasGenLinearFormsCond`: uses ONLY `2 ^ d` linear forms
in `2 * d` variables with coefficients in `{0, 1}`! -/
theorem boxNormPow_sum_sub_one_le {N d D T L : ℕ} [NeZero N] {η : ℝ} {ν : ZMod N → ℝ}
    (hd : 1 ≤ d) (hD : 2 * d ≤ D) (hT : 2 ^ d ≤ T) (hL : 1 ≤ L)
    (hν : HasGenLinearFormsCond D T L η ν) :
    boxNormPow (fun y : Fin d → ZMod N ↦ ν (∑ i : Fin d, y i) - 1) ≤
      (2 : ℝ) ^ (2 ^ d) * η := by
  have hν' : HasGenLinearFormsCond (2 * d) (2 ^ d) 1 η ν :=
    hν.mono hD hT hL le_rfl
  unfold boxNormPow
  -- Reindex `Fin d → Bool → ZMod N` as `Fin (2 * d) → ZMod N`.
  let eVar : (Fin d × Bool) ≃ Fin (2 * d) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + (if p.2 then 1 else 0),
        by rcases p with ⟨i, b⟩; dsimp only; split_ifs <;> omega⟩
      invFun := fun a ↦ (⟨a.val / 2, by omega⟩, a.val % 2 = 1)
      left_inv := fun ⟨i, b⟩ ↦ by
        cases b
        · simp [Nat.mul_div_right _ (by omega : 0 < 2)]
        · ext
          · simp; omega
          · simp
      right_inv := fun a ↦ by
        ext
        by_cases h : a.val % 2 = 1 <;> simp [h] <;> omega }
  -- Expand `∏ ω, (ν (...) - 1)` over subsets `S : Finset (Fin d → Bool)`.
  have hexp : ∀ y : Fin d → Bool → ZMod N,
      (∏ ω : Fin d → Bool, (ν (∑ i : Fin d, y i (ω i)) - 1)) =
      ∑ S : Finset (Fin d → Bool),
        (-1 : ℝ) ^ (2 ^ d - S.card) *
        ∏ ω ∈ S, ν (∑ i : Fin d, y i (ω i)) := by
    intro y
    have hsub := Finset.prod_add (fun ω : Fin d → Bool ↦ ν (∑ i : Fin d, y i (ω i)))
      (fun _ : Fin d → Bool ↦ (-1 : ℝ)) Finset.univ
    simp_rw [sub_eq_add_neg]
    rw [hsub]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
  have hcancel :
      (∑ S : Finset (Fin d → Bool), (-1 : ℝ) ^ (2 ^ d - S.card)) = 0 := by
    have h0 := Finset.prod_add (fun _ : Fin d → Bool ↦ (1 : ℝ))
      (fun _ : Fin d → Bool ↦ (-1 : ℝ)) Finset.univ
    have hlhs : (∏ _ω : Fin d → Bool, ((1 : ℝ) + (-1 : ℝ))) = 0 := by
      rw [Finset.prod_const, Finset.card_univ]
      simp
    rw [hlhs] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hS_bound : ∀ S : Finset (Fin d → Bool),
      |(∑ y : Fin d → Bool → ZMod N, ∏ ω ∈ S, ν (∑ i : Fin d, y i (ω i))) /
          ((N : ℝ) ^ (2 * d)) - 1| ≤ η := by
    intro S
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let c : Fin S.card → Fin (2 * d) → ℤ := fun j a ↦
      let p := eVar.symm a
      if (eS j).val p.1 = p.2 then 1 else 0
    have ht : S.card ≤ 2 ^ d := by
      calc S.card ≤ Fintype.card (Fin d → Bool) := Finset.card_le_univ S
        _ = 2 ^ d := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hnz : ∀ j, ∃ a, c j a ≠ 0 := by
      intro j
      let i0 : Fin d := ⟨0, hd⟩
      refine ⟨eVar (i0, (eS j).val i0), ?_⟩
      simp [c]
    have hcL : ∀ j a, |c j a| ≤ (1 : ℕ) := by
      intro j a; dsimp [c]; split_ifs <;> norm_num
    have hlin : ∀ j₁ j₂, j₁ ≠ j₂ → ∃ a b, c j₁ a * c j₂ b ≠ c j₁ b * c j₂ a := by
      intro j₁ j₂ hne
      have hfun_ne : (eS j₁).val ≠ (eS j₂).val := fun h ↦ hne (eS.injective (Subtype.ext h))
      obtain ⟨i, hi⟩ : ∃ i : Fin d, (eS j₁).val i ≠ (eS j₂).val i := by
        by_contra hall
        push Not at hall
        exact hfun_ne (funext hall)
      refine ⟨eVar (i, (eS j₁).val i), eVar (i, (eS j₂).val i), ?_⟩
      simp [c, hi, hi.symm]
    have hmain := hν' S.card ht c hnz hcL hlin
    let eY : (Fin d → Bool → ZMod N) ≃ (Fin (2 * d) → ZMod N) :=
      { toFun := fun y a ↦ y (eVar.symm a).1 (eVar.symm a).2
        invFun := fun x i b ↦ x (eVar (i, b))
        left_inv := fun y ↦ by ext i b; simp
        right_inv := fun x ↦ by ext a; simp }
    have hsum_eq :
        (∑ y : Fin d → Bool → ZMod N, ∏ ω ∈ S, ν (∑ i : Fin d, y i (ω i))) =
        ∑ x : Fin (2 * d) → ZMod N,
          ∏ j : Fin S.card, ν (∑ a : Fin (2 * d), (c j a : ZMod N) * x a) := by
      rw [← Equiv.sum_comp eY.symm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp eS]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      rw [← Equiv.sum_comp eVar, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool]
      cases h : (eS j).val i <;> simp [c, eY, h]
    rw [hsum_eq]
    exact hmain
  have hrew :
      (∑ y : Fin d → Bool → ZMod N,
        ∏ ω : Fin d → Bool, (ν (∑ i : Fin d, y i (ω i)) - 1)) / ((N : ℝ) ^ (2 * d)) =
      ∑ S : Finset (Fin d → Bool),
        (-1 : ℝ) ^ (2 ^ d - S.card) *
        ((∑ y : Fin d → Bool → ZMod N, ∏ ω ∈ S, ν (∑ i : Fin d, y i (ω i))) /
          ((N : ℝ) ^ (2 * d)) - 1) := by
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_div]
    have hzero : (∑ S : Finset (Fin d → Bool), (-1 : ℝ) ^ (2 ^ d - S.card) * 1) = 0 := by
      simpa using hcancel
    rw [← sub_zero ((∑ S : Finset (Fin d → Bool), _) : ℝ), ← hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc, ← mul_sub]
  rw [hrew]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc
    ∑ S : Finset (Fin d → Bool),
        |(-1 : ℝ) ^ (2 ^ d - S.card) *
          ((∑ y : Fin d → Bool → ZMod N, ∏ ω ∈ S, ν (∑ i : Fin d, y i (ω i))) /
            ((N : ℝ) ^ (2 * d)) - 1)|
      ≤ ∑ _S : Finset (Fin d → Bool), η := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hS_bound S
    _ = (2 : ℝ) ^ (2 ^ d) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Section 3: Fixed-Complexity Dense Model Theorem via Multiplicative Closure -/

private theorem strongDual_eq_boxAvg {N d : ℕ} [NeZero N]
    (L : StrongDual ℝ ((Fin d → ZMod N) → ℝ)) :
    ∃ ψ : (Fin d → ZMod N) → ℝ, ∀ w, L w = boxAvg (fun y ↦ ψ y * w y) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpow_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ hNpos.ne'
  refine ⟨fun y ↦ ((N : ℝ) ^ d) * L (Pi.single y 1), fun w ↦ ?_⟩
  have hw : w = ∑ y : Fin d → ZMod N, w y • Pi.single y (1 : ℝ) := by
    ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, boxAvg]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  field_simp [hpow_ne]

private theorem isClosed_add_compact_closed {E : Type*} [NormedAddCommGroup E]
    {K B : Set E} (hK : IsCompact K) (hB : IsClosed B) : IsClosed (K + B) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  choose k hk b hb hkb using fun n ↦ Set.mem_add.mp (hu n)
  obtain ⟨k₀, hk₀, φ, hφ, hkφ⟩ := hK.tendsto_subseq hk
  have hbφ : Filter.Tendsto (b ∘ φ) Filter.atTop (nhds (x - k₀)) := by
    have h1 : b ∘ φ = fun n ↦ u (φ n) - k (φ n) := by
      ext n; exact eq_sub_of_add_eq' (hkb (φ n))
    rw [h1]
    exact (hux.comp hφ.tendsto_atTop).sub hkφ
  have hx_sub : x - k₀ ∈ B := hB.mem_of_tendsto hbφ (Filter.Eventually.of_forall fun n ↦ hb (φ n))
  exact ⟨k₀, hk₀, x - k₀, hx_sub, add_sub_cancel k₀ x⟩

/-- Because `prodTestSet N d` is closed under multiplication, every power `ψ ^ r` of a function
in `convexHull ℝ (prodTestSet N d)` also lies in `convexHull ℝ (prodTestSet N d)`. -/
private theorem pow_mem_convexHull_prodTestSet {N d : ℕ} {ψ : (Fin d → ZMod N) → ℝ}
    (hψ : ψ ∈ convexHull ℝ (prodTestSet N d)) :
    ∀ r : ℕ, (fun y ↦ (ψ y) ^ r) ∈ convexHull ℝ (prodTestSet N d) := by
  have hmul : ∀ {f g : (Fin d → ZMod N) → ℝ},
      f ∈ convexHull ℝ (prodTestSet N d) →
      g ∈ convexHull ℝ (prodTestSet N d) →
      (fun y ↦ f y * g y) ∈ convexHull ℝ (prodTestSet N d) := by
    intro f g hf hg
    rw [convexHull_eq] at hf hg ⊢
    rcases hf with ⟨ι₁, t₁, w₁, z₁, hw₁, hw₁sum, hz₁, rfl⟩
    rcases hg with ⟨ι₂, t₂, w₂, z₂, hw₂, hw₂sum, hz₂, rfl⟩
    refine ⟨ι₁ × ι₂, t₁ ×ˢ t₂, fun p ↦ w₁ p.1 * w₂ p.2, fun p y ↦ z₁ p.1 y * z₂ p.2 y,
      fun p hp ↦ mul_nonneg (hw₁ p.1 (Finset.mem_product.mp hp).1)
        (hw₂ p.2 (Finset.mem_product.mp hp).2), ?_, ?_, ?_⟩
    · rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, hw₂sum, mul_one, hw₁sum]
    · intro p hp
      exact mul_mem_prodTestSet (hz₁ p.1 (Finset.mem_product.mp hp).1)
        (hz₂ p.2 (Finset.mem_product.mp hp).2)
    · ext y
      simp only [Finset.centerMass_eq_of_sum_1 _ _ hw₁sum, Finset.centerMass_eq_of_sum_1 _ _ hw₂sum]
      have hsum1 : ∑ p ∈ t₁ ×ˢ t₂, w₁ p.1 * w₂ p.2 = 1 := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, hw₂sum, mul_one, hw₁sum]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  intro r
  induction r with
  | zero =>
    simpa only [pow_zero] using subset_convexHull ℝ (prodTestSet N d) (one_mem_prodTestSet N d)
  | succ r ih =>
    simpa only [pow_succ'] using hmul hψ ih

/-- **Fixed-Complexity Hypergraph Dense Model Theorem**:
If `ν` satisfies `HasGenLinearFormsCond (2 * d) (2 ^ d) 1 η ν` with `η` small depending ONLY on
`(d, ε)` (while `2 * d`, `2 ^ d`, `1` depend ONLY on `d`!), then every `0 ≤ h ≤ ν ∘ Σ` has a
dense model `0 ≤ G ≤ 1` with `|boxAvg ((h - G) * φ)| ≤ ε` for all `φ ∈ prodTestSet N d`. -/
theorem exists_hypergraph_dense_model (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {N : ℕ} [NeZero N] {ν : ZMod N → ℝ},
        (∀ x, 0 ≤ ν x) →
        HasGenLinearFormsCond (2 * d) (2 ^ d) 1 η ν →
        ∀ {h : (Fin d → ZMod N) → ℝ},
          (∀ y, 0 ≤ h y ∧ h y ≤ ν (∑ i : Fin d, y i)) →
          ∃ G : (Fin d → ZMod N) → ℝ,
            (∀ y, 0 ≤ G y ∧ G y ≤ 1) ∧
            ∀ φ ∈ prodTestSet N d, |boxAvg (fun y ↦ (h y - G y) * φ y)| ≤ ε := by
  -- Approximate `max t 0` uniformly on `[-1, 1]` within `ε / 8` by a real polynomial `P`.
  let fpos : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ max (x : ℝ) 0, by fun_prop⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 fpos (ε / 8) (by positivity)
  let CP : ℝ := ∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r|
  have hCP_nn : 0 ≤ CP := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let η : ℝ := min 1 ((ε / (8 * (CP + 1))) ^ (2 ^ d))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  refine ⟨η, hη_pos, ?_⟩
  intro N _ ν hν0 hν h hh
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hNpos d
  -- First record `boxAvg (ν ∘ ∑) ≤ 2` from the single-form case of `hν`.
  have hν_avg_le : boxAvg (fun y : Fin d → ZMod N ↦ ν (∑ i : Fin d, y i)) ≤ 2 := by
    have h1 := (hν.mono (by omega : d ≤ 2 * d) Nat.one_le_two_pow le_rfl le_rfl)
      1 le_rfl (fun _ _ ↦ (1 : ℤ))
      (fun _ ↦ ⟨⟨0, hd⟩, one_ne_zero⟩)
      (fun _ _ ↦ by norm_num)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    have heq :
        (∑ x : Fin d → ZMod N,
          ∏ _i : Fin 1, ν (∑ a : Fin d, ((1 : ℤ) : ZMod N) * x a)) / ((N : ℝ) ^ d) =
        boxAvg (fun y : Fin d → ZMod N ↦ ν (∑ i : Fin d, y i)) := by
      unfold boxAvg; simp
    rw [heq] at h1
    linarith [(abs_le.mp h1).2]
  -- Uniform correlation bound for all `φ ∈ prodTestSet N d`.
  have hbox_err : ∀ φ ∈ prodTestSet N d,
      |boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * φ y)| ≤ ε / (4 * (CP + 1)) := by
    intro φ hφ
    have hpow := (abs_boxAvg_mul_pow_le_boxNormPow hd
      (fun y : Fin d → ZMod N ↦ ν (∑ i : Fin d, y i) - 1) hφ).trans
      (boxNormPow_sum_sub_one_le hd le_rfl le_rfl le_rfl hν)
    have hη_bd : η ≤ (ε / (8 * (CP + 1))) ^ (2 ^ d) := min_le_right _ _
    have hmul_bd : (2 : ℝ) ^ (2 ^ d) * η ≤ (ε / (4 * (CP + 1))) ^ (2 ^ d) := by
      calc (2 : ℝ) ^ (2 ^ d) * η
        ≤ (2 : ℝ) ^ (2 ^ d) * (ε / (8 * (CP + 1))) ^ (2 ^ d) :=
            mul_le_mul_of_nonneg_left hη_bd (by positivity)
        _ = (2 * (ε / (8 * (CP + 1)))) ^ (2 ^ d) := by rw [← mul_pow]
        _ = (ε / (4 * (CP + 1))) ^ (2 ^ d) := by
            congr 1; have hne : CP + 1 ≠ 0 := by linarith
            field_simp [hne]; ring
    have hle_pow := hpow.trans hmul_bd
    by_contra hgt
    push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt (by positivity) (by positivity : 2 ^ d ≠ 0)
    linarith
  -- Extend to all `ψ ∈ convexHull ℝ (prodTestSet N d)` and all powers `ψ ^ r`.
  have hconv_err : ∀ {ψ : (Fin d → ZMod N) → ℝ},
      ψ ∈ convexHull ℝ (prodTestSet N d) →
      |boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * ψ y)| ≤ ε / (4 * (CP + 1)) := by
    intro ψ hψ
    rw [convexHull_eq] at hψ
    rcases hψ with ⟨ι, t, w, z, hw, hwsum, hz, rfl⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
    have hrew :
        boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * (∑ j ∈ t, w j • z j) y) =
        ∑ j ∈ t, w j * boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * z j y) := by
      unfold boxAvg
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_div_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hrew]
    calc
      |∑ j ∈ t, w j * _| ≤ ∑ j ∈ t, |w j * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ t, w j * (ε / (4 * (CP + 1))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw j hj)]
          exact mul_le_mul_of_nonneg_left (hbox_err (z j) (hz j hj)) (hw j hj)
      _ = ε / (4 * (CP + 1)) := by rw [← Finset.sum_mul, hwsum, one_mul]
  -- Apply Hahn–Banach separation on `K + B` in `(Fin d → ZMod N) → ℝ`.
  let K : Set ((Fin d → ZMod N) → ℝ) := {G | ∀ y, 0 ≤ G y ∧ G y ≤ 1}
  let B : Set ((Fin d → ZMod N) → ℝ) :=
    {u | ∀ φ ∈ prodTestSet N d, |boxAvg (fun y ↦ u y * φ y)| ≤ ε}
  by_contra hnot
  have hh_not_mem : h ∉ K + B := by
    rintro ⟨G, hG, u, hu, hGu⟩
    apply hnot
    refine ⟨G, hG, fun φ hφ ↦ ?_⟩
    have hu_eq : h - G = u := by
      ext y; exact sub_eq_of_eq_add' (congrFun hGu y).symm
    simpa [← hu_eq] using hu φ hφ
  have hK_conv : Convex ℝ K := by
    intro G₁ hG₁ G₂ hG₂ a b ha hb hab y
    constructor
    · exact add_nonneg (mul_nonneg ha (hG₁ y).1) (mul_nonneg hb (hG₂ y).1)
    · calc a * G₁ y + b * G₂ y ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hG₁ y).2 ha)
            (mul_le_mul_of_nonneg_left (hG₂ y).2 hb)
        _ = 1 := by linarith
  have hB_conv : Convex ℝ B := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab φ hφ
    have hlin : boxAvg (fun y ↦ (a • u₁ + b • u₂) y * φ y) =
        a * boxAvg (fun y ↦ u₁ y * φ y) + b * boxAvg (fun y ↦ u₂ y * φ y) := by
      unfold boxAvg
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    rw [hlin]
    calc |a * _ + b * _|
      ≤ |a * _| + |b * _| := abs_add_le _ _
      _ = a * |_| + b * |_| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left (hu₁ φ hφ) ha)
          (mul_le_mul_of_nonneg_left (hu₂ φ hφ) hb)
      _ = (a + b) * ε := by ring
      _ = ε := by rw [hab, one_mul]
  have hK_compact : IsCompact K := by
    have hK_pi : K = Set.pi Set.univ (fun _ : Fin d → ZMod N ↦ Set.Icc (0 : ℝ) 1) := by
      ext G; simp [K, Set.mem_Icc, Pi.le_def, forall_and]
    rw [hK_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_closed : IsClosed B := by
    have hB_eq : B = ⋂ φ ∈ prodTestSet N d,
        {u : (Fin d → ZMod N) → ℝ | |boxAvg (fun y ↦ u y * φ y)| ≤ ε} := by
      ext u; simp [B]
    rw [hB_eq]
    refine isClosed_biInter fun φ _ ↦ isClosed_le ?_ continuous_const
    unfold boxAvg
    fun_prop
  obtain ⟨L, csep, hL_KB, hL_h⟩ := geometric_hahn_banach_closed_point
    (hK_conv.add hB_conv) (isClosed_add_compact_closed hK_compact hB_closed) hh_not_mem
  obtain ⟨ψ, hψ_eq⟩ := strongDual_eq_boxAvg L
  have h0B : (0 : (Fin d → ZMod N) → ℝ) ∈ B := fun _ _ ↦ by
    unfold boxAvg; simp [hε.le]
  let G0 : (Fin d → ZMod N) → ℝ := fun y ↦ if 0 ≤ ψ y then 1 else 0
  have hG0_K : G0 ∈ K := fun y ↦ by dsimp [G0]; split_ifs <;> norm_num
  have hLG0 : L G0 < csep := by
    simpa using hL_KB (G0 + 0) (Set.add_mem_add hG0_K h0B)
  let cB : ℝ := csep - L G0
  have hcB_pos : 0 < cB := sub_pos.mpr hLG0
  have hG0_eq : L G0 = boxAvg (fun y ↦ max (ψ y) 0) := by
    rw [hψ_eq G0]
    unfold boxAvg
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [G0]
    split_ifs with hpos
    · rw [mul_one, max_eq_left hpos]
    · rw [mul_zero, max_eq_right (le_of_not_ge hpos)]
  -- Scale by `ε / cB` so BOTH `ψ₀ ∈ closure C` AND `boxAvg (max ψ₀ 0) + ε < boxAvg (ψ₀ * h)`!
  let C : Set ((Fin d → ZMod N) → ℝ) := convexHull ℝ (prodTestSet N d)
  have hclC_conv : Convex ℝ (closure C) := (convex_convexHull ℝ _).closure
  let ψ₀ : (Fin d → ZMod N) → ℝ := (ε / cB) • ψ
  have hψ₀_mem : ψ₀ ∈ closure C := by
    by_contra hnotC
    obtain ⟨L', c', hL'_C, hL'_ψ₀⟩ := geometric_hahn_banach_closed_point
      hclC_conv isClosed_closure hnotC
    obtain ⟨w, hw_eq⟩ := strongDual_eq_boxAvg L'
    have hc'_pos : 0 < c' := by
      have h0 := hL'_C 0 (subset_closure (subset_convexHull ℝ _ (zero_mem_prodTestSet N d hd)))
      simpa [map_zero] using h0
    let u : (Fin d → ZMod N) → ℝ := (ε / c') • w
    have hu_B : u ∈ B := by
      intro φ hφ
      have hφ_le : L' φ < c' := hL'_C φ (subset_closure (subset_convexHull ℝ _ hφ))
      have hnφ_le : L' (-φ) < c' :=
        hL'_C (-φ) (subset_closure (subset_convexHull ℝ _ (neg_mem_prodTestSet hd hφ)))
      rw [map_neg] at hnφ_le
      have habs_L' : |L' φ| ≤ c' := abs_le.mpr ⟨by linarith, hφ_le.le⟩
      have hu_rew : boxAvg (fun y ↦ u y * φ y) = (ε / c') * L' φ := by
        rw [hw_eq φ]
        unfold boxAvg
        simp only [u, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
      rw [hu_rew, abs_mul, abs_of_pos (div_pos hε hc'_pos)]
      calc (ε / c') * |L' φ| ≤ (ε / c') * c' :=
            mul_le_mul_of_nonneg_left habs_L' (div_pos hε hc'_pos).le
        _ = ε := div_mul_cancel₀ ε hc'_pos.ne'
    have hLG0u : L (G0 + u) < csep := hL_KB (G0 + u) (Set.add_mem_add hG0_K hu_B)
    rw [map_add] at hLG0u
    have hLu : L u < cB := by dsimp [cB]; linarith
    have hLu_eq : L u = (cB / c') * L' ψ₀ := by
      rw [hψ_eq u, hw_eq ψ₀]
      unfold boxAvg
      simp only [u, ψ₀, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ y : Fin d → ZMod N, ψ y * ((ε / c') * w y)) =
          (cB / c') * ∑ y : Fin d → ZMod N, w y * ((ε / cB) * ψ y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        field_simp [hcB_pos.ne', hc'_pos.ne']
      rw [hsum, mul_div_assoc]
    have hgt : cB < L u := by
      rw [hLu_eq]
      have := mul_lt_mul_of_pos_left hL'_ψ₀ (div_pos hcB_pos hc'_pos)
      rwa [div_mul_cancel₀ cB hc'_pos.ne'] at this
    linarith
  -- Strict `+ ε` gap for `ψ₀`:
  have hsep0 : boxAvg (fun y ↦ max (ψ₀ y) 0) + ε < boxAvg (fun y ↦ ψ₀ y * h y) := by
    have hscale : 0 < ε / cB := div_pos hε hcB_pos
    have hmax_eq : boxAvg (fun y ↦ max (ψ₀ y) 0) = (ε / cB) * L G0 := by
      have hmax : ∀ y, max (ψ₀ y) 0 = (ε / cB) * max (ψ y) 0 := by
        intro y
        simp only [ψ₀, Pi.smul_apply, smul_eq_mul]
        rw [mul_max_of_nonneg _ _ hscale.le, mul_zero]
      rw [hG0_eq]; unfold boxAvg
      simp_rw [hmax, ← Finset.mul_sum, mul_div_assoc]
    have hh_eq : boxAvg (fun y ↦ ψ₀ y * h y) = (ε / cB) * L h := by
      rw [hψ_eq h]; unfold boxAvg
      simp only [ψ₀, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
    rw [hmax_eq, hh_eq]
    have hgap : cB < L h - L G0 := by dsimp [cB]; linarith
    have hmul := mul_lt_mul_of_pos_left hgap hscale
    rw [div_mul_cancel₀ ε hcB_pos.ne', mul_sub] at hmul
    linarith
  -- Pick `ψ₁ ∈ C` close enough to `ψ₀` to preserve a `7 * ε / 8` gap.
  have hh_avg_nn : 0 ≤ boxAvg h :=
    div_nonneg (Finset.sum_nonneg fun y _ ↦ (hh y).1) hNpow_pos.le
  let M : ℝ := 1 + boxAvg h
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let δcl : ℝ := (ε / 8) / M
  have hδcl_pos : 0 < δcl := by positivity
  obtain ⟨ψ₁, hψ₁_C, hψ₁_dist⟩ := Metric.mem_closure_iff.mp hψ₀_mem δcl hδcl_pos
  have hψ₁_pt : ∀ y, |ψ₁ y - ψ₀ y| < δcl := by
    intro y
    calc |ψ₁ y - ψ₀ y| = dist (ψ₁ y) (ψ₀ y) := (Real.dist_eq _ _).symm
      _ ≤ dist ψ₁ ψ₀ := dist_le_pi_dist ψ₁ ψ₀ y
      _ = dist ψ₀ ψ₁ := dist_comm _ _
      _ < δcl := hψ₁_dist
  have hmax_close :
      boxAvg (fun y ↦ max (ψ₁ y) 0) ≤ boxAvg (fun y ↦ max (ψ₀ y) 0) + δcl := by
    have hpt : ∀ y, max (ψ₁ y) 0 ≤ max (ψ₀ y) 0 + δcl := by
      intro y
      have h1 : ψ₁ y ≤ ψ₀ y + δcl := by linarith [(abs_lt.mp (hψ₁_pt y)).2]
      exact max_le (by linarith [le_max_left (ψ₀ y) 0])
        (by linarith [le_max_right (ψ₀ y) 0])
    unfold boxAvg
    calc (∑ y : Fin d → ZMod N, max (ψ₁ y) 0) / ((N : ℝ) ^ d)
      ≤ (∑ y : Fin d → ZMod N, (max (ψ₀ y) 0 + δcl)) / ((N : ℝ) ^ d) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hpt y) hNpow_pos.le
      _ = (∑ y : Fin d → ZMod N, max (ψ₀ y) 0) / ((N : ℝ) ^ d) + δcl := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, add_div,
            mul_div_cancel_left₀ _ hNpow_pos.ne']
  have hh_close :
      boxAvg (fun y ↦ ψ₀ y * h y) ≤ boxAvg (fun y ↦ ψ₁ y * h y) + δcl * boxAvg h := by
    have hpt : ∀ y, ψ₀ y * h y ≤ ψ₁ y * h y + δcl * h y := by
      intro y
      have h1 : ψ₀ y - ψ₁ y ≤ δcl := by linarith [(abs_lt.mp (hψ₁_pt y)).1]
      have hmul := mul_le_mul_of_nonneg_right h1 (hh y).1
      linarith
    unfold boxAvg
    calc (∑ y : Fin d → ZMod N, ψ₀ y * h y) / ((N : ℝ) ^ d)
      ≤ (∑ y : Fin d → ZMod N, (ψ₁ y * h y + δcl * h y)) / ((N : ℝ) ^ d) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hpt y) hNpow_pos.le
      _ = (∑ y : Fin d → ZMod N, ψ₁ y * h y) / ((N : ℝ) ^ d) +
          δcl * ((∑ y : Fin d → ZMod N, h y) / ((N : ℝ) ^ d)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  have hδM : δcl + δcl * boxAvg h = ε / 8 := by
    have : δcl + δcl * boxAvg h = δcl * M := by dsimp [M]; ring
    rw [this]
    exact div_mul_cancel₀ (ε / 8) hM_pos.ne'
  have hsep1 : boxAvg (fun y ↦ max (ψ₁ y) 0) + 7 * ε / 8 < boxAvg (fun y ↦ ψ₁ y * h y) := by
    linarith
  -- Step 4: Every `ψ₁ ∈ C` satisfies `|ψ₁ y| ≤ 1`, and `ψ₁ * h ≤ (ν ∘ ∑) * max ψ₁ 0`.
  have hψ₁_bd : ∀ y, |ψ₁ y| ≤ 1 := by
    intro y
    have hψ₁' : ψ₁ ∈ convexHull ℝ (prodTestSet N d) := hψ₁_C
    rw [convexHull_eq] at hψ₁'
    rcases hψ₁' with ⟨ι, t, w, z, hw, hwsum, hz, heq⟩
    rw [← heq, Finset.centerMass_eq_of_sum_1 _ _ hwsum, Finset.sum_apply]
    calc |∑ j ∈ t, (w j • z j) y|
      ≤ ∑ j ∈ t, |(w j • z j) y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ t, w j * 1 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hw j hj)]
          exact mul_le_mul_of_nonneg_left (abs_le_one_of_mem_prodTestSet (hz j hj) y) (hw j hj)
      _ = 1 := by simp [hwsum]
  have hgap_ν :
      7 * ε / 8 < boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * max (ψ₁ y) 0) := by
    have hle : boxAvg (fun y ↦ ψ₁ y * h y) ≤
        boxAvg (fun y ↦ ν (∑ i : Fin d, y i) * max (ψ₁ y) 0) := by
      unfold boxAvg
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) hNpow_pos.le
      calc ψ₁ y * h y ≤ max (ψ₁ y) 0 * h y :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hh y).1
        _ ≤ max (ψ₁ y) 0 * ν (∑ i : Fin d, y i) :=
            mul_le_mul_of_nonneg_left (hh y).2 (le_max_right _ _)
        _ = ν (∑ i : Fin d, y i) * max (ψ₁ y) 0 := mul_comm _ _
    have hsub :
        boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * max (ψ₁ y) 0) =
        boxAvg (fun y ↦ ν (∑ i : Fin d, y i) * max (ψ₁ y) 0) -
          boxAvg (fun y ↦ max (ψ₁ y) 0) := by
      unfold boxAvg
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, sub_div]
    linarith
  -- Step 5: Split `max (ψ₁ y) 0` via the polynomial approximation `P` and derive contradiction!
  have herr_approx :
      |boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * (max (ψ₁ y) 0 - P.eval (ψ₁ y)))| ≤
      3 * ε / 8 := by
    have hpt : ∀ y, |(ν (∑ i : Fin d, y i) - 1) * (max (ψ₁ y) 0 - P.eval (ψ₁ y))| ≤
        (ν (∑ i : Fin d, y i) + 1) * (ε / 8) := by
      intro y
      rw [abs_mul]
      have hν_abs : |ν (∑ i : Fin d, y i) - 1| ≤ ν (∑ i : Fin d, y i) + 1 := by
        have hnn := hν0 (∑ i : Fin d, y i)
        rw [abs_le]; constructor <;> linarith
      have hy_mem : ψ₁ y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hψ₁_bd y)
      have hP_y : |max (ψ₁ y) 0 - P.eval (ψ₁ y)| ≤ ε / 8 := by
        have h1 : ‖(P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - fpos) ⟨ψ₁ y, hy_mem⟩‖ ≤
            ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - fpos‖ :=
          ContinuousMap.norm_coe_le_norm _ _
        have h2 : |P.eval (ψ₁ y) - max (ψ₁ y) 0| ≤ ε / 8 := by
          simpa [Real.norm_eq_abs, fpos] using h1.trans hP.le
        rwa [abs_sub_comm] at h2
      exact mul_le_mul hν_abs hP_y (abs_nonneg _) (by linarith [hν0 (∑ i : Fin d, y i)])
    have hsum :
        |boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * (max (ψ₁ y) 0 - P.eval (ψ₁ y)))| ≤
        (boxAvg (fun y ↦ ν (∑ i : Fin d, y i)) + 1) * (ε / 8) := by
      unfold boxAvg
      rw [abs_div, abs_of_pos hNpow_pos]
      calc |∑ y : Fin d → ZMod N, _| / ((N : ℝ) ^ d)
        ≤ (∑ y : Fin d → ZMod N, |_|) / ((N : ℝ) ^ d) :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpow_pos.le
        _ ≤ (∑ y : Fin d → ZMod N, (ν (∑ i : Fin d, y i) + 1) * (ε / 8)) / ((N : ℝ) ^ d) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hpt y) hNpow_pos.le
        _ = ((∑ y : Fin d → ZMod N, ν (∑ i : Fin d, y i)) / ((N : ℝ) ^ d) + 1) * (ε / 8) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
              mul_div_right_comm, add_div, div_self hNpow_pos.ne']
    calc |boxAvg _| ≤ (boxAvg (fun y ↦ ν (∑ i : Fin d, y i)) + 1) * (ε / 8) := hsum
      _ ≤ (2 + 1) * (ε / 8) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 3 * ε / 8 := by ring
  have herr_poly :
      |boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * P.eval (ψ₁ y))| ≤ ε / 4 := by
    have heval : ∀ y,
        P.eval (ψ₁ y) = ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * (ψ₁ y) ^ r := by
      intro y
      rw [Polynomial.eval_eq_sum_range]
    have hrew :
        boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * P.eval (ψ₁ y)) =
        ∑ r ∈ Finset.range (P.natDegree + 1),
          P.coeff r * boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * (ψ₁ y) ^ r) := by
      unfold boxAvg
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_div_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hrew]
    calc |∑ r ∈ Finset.range (P.natDegree + 1), _|
      ≤ ∑ r ∈ Finset.range (P.natDegree + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * (ε / (4 * (CP + 1))) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hconv_err (pow_mem_convexHull_prodTestSet hψ₁_C r)) (abs_nonneg _)
      _ = CP * (ε / (4 * (CP + 1))) := by rw [← Finset.sum_mul]
      _ ≤ (CP + 1) * (ε / (4 * (CP + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by
          have hne : CP + 1 ≠ 0 := by linarith
          field_simp [hne]
  have hsplit :
      boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * max (ψ₁ y) 0) =
      boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * (max (ψ₁ y) 0 - P.eval (ψ₁ y))) +
        boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * P.eval (ψ₁ y)) := by
    unfold boxAvg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  linarith [le_abs_self (boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) *
    (max (ψ₁ y) 0 - P.eval (ψ₁ y)))),
    le_abs_self (boxAvg (fun y ↦ (ν (∑ i : Fin d, y i) - 1) * P.eval (ψ₁ y)))]

/-- Averaging `F (∑ i, y i)` over `(Fin d → ZMod N)` equals `zmodAvgGF F` for every `d ≥ 1`. -/
theorem boxAvg_comp_sum {N d : ℕ} [NeZero N] (hd : 1 ≤ d) (F : ZMod N → ℝ) :
    boxAvg (fun y : Fin d → ZMod N ↦ F (∑ i : Fin d, y i)) = zmodAvgGF F := by
  let i0 : Fin d := ⟨0, hd⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let e : (Fin d → ZMod N) ≃ (ZMod N × ({i : Fin d // i ≠ i0} → ZMod N)) :=
    { toFun := fun y ↦ (∑ i : Fin d, y i, fun i ↦ y i.val)
      invFun := fun p j ↦
        if h : j = i0 then p.1 - ∑ i : {i : Fin d // i ≠ i0}, p.2 i else p.2 ⟨j, h⟩
      left_inv := fun y ↦ by
        ext j
        by_cases h : j = i0
        · subst h
          simp only [↓reduceDIte]
          have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i0)
          have hsub : (∑ i : {i : Fin d // i ≠ i0}, y i.val) =
              ∑ i ∈ Finset.univ.erase i0, y i :=
            (Finset.sum_subtype (Finset.univ.erase i0) (by intro x; simp) y).symm
          rw [hsub, ← hsplit, add_sub_cancel_right]
        · simp [h]
      right_inv := fun ⟨z, rest⟩ ↦ by
        refine Prod.ext ?_ (by ext i; simp [i.property])
        dsimp only
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin d ↦ if h : j = i0 then z - ∑ i : {i : Fin d // i ≠ i0}, rest i
            else rest ⟨j, h⟩) (Finset.mem_univ i0)
        rw [← hsplit]
        simp only [↓reduceDIte]
        have hsub : (∑ j ∈ Finset.univ.erase i0,
            if h : j = i0 then z - ∑ i : {i : Fin d // i ≠ i0}, rest i else rest ⟨j, h⟩) =
            ∑ i : {i : Fin d // i ≠ i0}, rest i := by
          rw [Finset.sum_subtype (Finset.univ.erase i0) (p := fun j : Fin d ↦ j ≠ i0)
            (by intro x; simp)
            (fun j ↦ if h : j = i0 then z - ∑ i : {i : Fin d // i ≠ i0}, rest i
              else rest ⟨j, h⟩)]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [i.property]
        rw [hsub, sub_add_cancel] }
  unfold boxAvg zmodAvgGF
  have hsum :
      (∑ y : Fin d → ZMod N, F (∑ i : Fin d, y i)) =
      (N : ℝ) ^ (d - 1) * ∑ z : ZMod N, F z := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcongr : ∀ z : ZMod N,
        (∑ rest : {i : Fin d // i ≠ i0} → ZMod N,
          F (∑ i : Fin d, e.symm (z, rest) i)) = (N : ℝ) ^ (d - 1) * F z := by
      intro z
      have harg : ∀ rest, (∑ i : Fin d, e.symm (z, rest) i) = z := fun rest ↦
        congrArg Prod.fst (e.apply_symm_apply (z, rest))
      simp_rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hcongr, ← Finset.mul_sum]
  rw [hsum]
  have hpow : (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * (N : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hNpos.ne')]

/-- **Fixed-Complexity Dense Model Theorem on `ZMod N`**:
Averaging the hypergraph dense model over `ker(∑ y_i)` produces a SINGLE `g : ZMod N → [0, 1]`
whose pullbacks along ANY unit-scaled linear sum `y ↦ ∑ i, a i * y i` approximate `f` uniformly
against the entire multiplicatively closed test class `prodTestSet N d` — using ONLY
`HasGenLinearFormsCond (2 * d) (2 ^ d) 1 η ν`! -/
theorem exists_zmod_dense_model (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {N : ℕ} [NeZero N] {ν : ZMod N → ℝ},
        (∀ x, 0 ≤ ν x) →
        HasGenLinearFormsCond (2 * d) (2 ^ d) 1 η ν →
        ∀ {f : ZMod N → ℝ},
          (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
          ∃ g : ZMod N → ℝ,
            (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
            |zmodAvgGF f - zmodAvgGF g| ≤ ε ∧
            ∀ (a : Fin d → ZMod N), (∀ i, IsUnit (a i)) →
              ∀ φ ∈ prodTestSet N d,
                |boxAvg (fun y ↦
                  (f (∑ i : Fin d, a i * y i) - g (∑ i : Fin d, a i * y i)) * φ y)| ≤ ε := by
  obtain ⟨η, hη_pos, hdense⟩ := exists_hypergraph_dense_model d hd hε
  refine ⟨η, hη_pos, ?_⟩
  intro N _ ν hν0 hν f hf
  obtain ⟨G, hG, hG_approx⟩ := hdense hν0 hν (h := fun y ↦ f (∑ i : Fin d, y i))
    (fun y ↦ hf (∑ i : Fin d, y i))
  let i0 : Fin d := ⟨0, hd⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hNpos d
  let kerVec : (Fin d → ZMod N) → (Fin d → ZMod N) := fun v ↦
    Function.update v i0 (- ∑ i ∈ Finset.univ.erase i0, v i)
  have hker_sum : ∀ v : Fin d → ZMod N, ∑ i : Fin d, kerVec v i = 0 := by
    intro v
    rw [← Finset.add_sum_erase Finset.univ (kerVec v) (Finset.mem_univ i0)]
    have hrest : (∑ i ∈ Finset.univ.erase i0, kerVec v i) =
        ∑ i ∈ Finset.univ.erase i0, v i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hrest]; dsimp only [kerVec]; rw [Function.update_self, neg_add_cancel]
  let g : ZMod N → ℝ := fun z ↦
    boxAvg (fun v : Fin d → ZMod N ↦
      G (Function.update v i0 (z - ∑ i ∈ Finset.univ.erase i0, v i)))
  have hg_bd : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z ↦ by
    unfold g boxAvg
    refine ⟨div_nonneg (Finset.sum_nonneg fun v _ ↦ (hG _).1) hNpow_pos.le, ?_⟩
    calc (∑ v : Fin d → ZMod N, G _) / ((N : ℝ) ^ d)
      ≤ (∑ _v : Fin d → ZMod N, (1 : ℝ)) / ((N : ℝ) ^ d) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ (hG _).2) hNpow_pos.le
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, div_self hNpow_pos.ne']
  have hg_sum_eq : ∀ y : Fin d → ZMod N,
      g (∑ i : Fin d, y i) = boxAvg (fun v : Fin d → ZMod N ↦ G (y + kerVec v)) := by
    intro y
    unfold g boxAvg
    congr 1
    conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight y)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only
    apply congrArg G
    ext j
    by_cases hj : j = i0
    · subst hj
      simp only [Pi.add_apply, kerVec, Equiv.subRight_apply, Function.update_self, Pi.sub_apply]
      rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i0)]
      abel
    · simp [kerVec, hj]
  have hcorr_one : ∀ φ ∈ prodTestSet N d,
      |boxAvg (fun y ↦ (f (∑ i : Fin d, y i) - g (∑ i : Fin d, y i)) * φ y)| ≤ ε := by
    intro φ hφ
    have havg_swap :
        boxAvg (fun y ↦ (f (∑ i : Fin d, y i) - g (∑ i : Fin d, y i)) * φ y) =
        boxAvg (fun v ↦ boxAvg (fun y ↦ (f (∑ i : Fin d, y i) - G (y + kerVec v)) * φ y)) := by
      have hpt : ∀ y,
          (f (∑ i : Fin d, y i) - g (∑ i : Fin d, y i)) * φ y =
          boxAvg (fun v ↦ (f (∑ i : Fin d, y i) - G (y + kerVec v)) * φ y) := by
        intro y
        rw [hg_sum_eq y]; unfold boxAvg
        rw [sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
        have hconst : f (∑ i : Fin d, y i) * φ y =
            (∑ _v : Fin d → ZMod N, f (∑ i : Fin d, y i) * φ y) / ((N : ℝ) ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hNpow_pos.ne']
        conv_lhs => arg 1; rw [hconst]
        rw [← sub_div, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ by ring
      unfold boxAvg
      simp_rw [hpt, boxAvg]
      rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
    rw [havg_swap]
    have hinner : ∀ v : Fin d → ZMod N,
        |boxAvg (fun y ↦ (f (∑ i : Fin d, y i) - G (y + kerVec v)) * φ y)| ≤ ε := by
      intro v
      let eTrans : (Fin d → ZMod N) ≃ (Fin d → ZMod N) := Equiv.addRight (kerVec v)
      have heq :
          boxAvg (fun y ↦ (f (∑ i : Fin d, y i) - G (y + kerVec v)) * φ y) =
          boxAvg (fun y' ↦ (f (∑ i : Fin d, y' i) - G y') * φ (y' + (- kerVec v))) := by
        unfold boxAvg; congr 1
        rw [← Equiv.sum_comp eTrans.symm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        have hsum_y : (∑ i : Fin d, (eTrans.symm y') i) = ∑ i : Fin d, y' i := by
          simp [eTrans, Finset.sum_add_distrib, hker_sum v]
        have hadd_y : eTrans.symm y' + kerVec v = y' := by simp [eTrans]
        have harg : eTrans.symm y' = y' + (- kerVec v) := by simp [eTrans]
        rw [hsum_y, hadd_y, harg]
      rw [heq]
      exact hG_approx _ (translate_mem_prodTestSet hφ (- kerVec v))
    unfold boxAvg
    rw [abs_div, abs_of_pos hNpow_pos]
    calc |∑ v : Fin d → ZMod N, _| / ((N : ℝ) ^ d)
      ≤ (∑ v : Fin d → ZMod N, |_|) / ((N : ℝ) ^ d) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpow_pos.le
      _ ≤ (∑ _v : Fin d → ZMod N, ε) / ((N : ℝ) ^ d) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ hinner v) hNpow_pos.le
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hNpow_pos.ne']
  refine ⟨g, hg_bd, ?_, ?_⟩
  · have havg_diff : zmodAvgGF f - zmodAvgGF g =
        boxAvg (fun y : Fin d → ZMod N ↦
          (f (∑ i : Fin d, y i) - g (∑ i : Fin d, y i)) * (1 : ℝ)) := by
      rw [← boxAvg_comp_sum hd f, ← boxAvg_comp_sum hd g]
      unfold boxAvg; simp_rw [mul_one, ← sub_div, ← Finset.sum_sub_distrib]
    rw [havg_diff]; exact hcorr_one _ (one_mem_prodTestSet N d)
  · intro a ha φ hφ
    choose u hu using ha
    let eScale : (Fin d → ZMod N) ≃ (Fin d → ZMod N) :=
      { toFun := fun y i ↦ (u i : ZMod N) * y i
        invFun := fun z i ↦ ((u i)⁻¹ : ZMod N) * z i
        left_inv := fun y ↦ by ext i; simp [← mul_assoc]
        right_inv := fun z ↦ by ext i; simp [← mul_assoc] }
    have hrew :
        boxAvg (fun y ↦ (f (∑ i : Fin d, a i * y i) - g (∑ i : Fin d, a i * y i)) * φ y) =
        boxAvg (fun z ↦ (f (∑ i : Fin d, z i) - g (∑ i : Fin d, z i)) *
          φ (fun i ↦ ((u i)⁻¹ : ZMod N) * z i)) := by
      unfold boxAvg; congr 1
      rw [← Equiv.sum_comp eScale.symm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have harg : (∑ i : Fin d, a i * eScale.symm z i) = ∑ i : Fin d, z i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hu i]; simp [eScale, ← mul_assoc]
      rw [harg]; rfl
    rw [hrew]
    exact hcorr_one _ (coordEquiv_mem_prodTestSet hφ (fun i x ↦ ((u i)⁻¹ : ZMod N) * x))

end Dynamics

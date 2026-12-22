module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Geometry.Convex.BoxPoincare
import PaperLib.Geometry.Convex.CubicHermiteGrid
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Smooth Grid Poincaré Inequalities for Strongly Log-Concave Potentials

This module establishes:
1. The discrete Efron–Stein product variance tensorization inequality `efronStein_fin_pi` on
   `Fin m → Fin N`.
2. The discrete-from-continuous Poincaré transfer theorem `discreteGridPoincare_of_boxPoincare` on
   regular grids `Fin m → Fin N`, built from the `C^1` cubic Hermite interpolation of
   `PaperLib.Geometry.Convex.CubicHermiteGrid`.
3. Its specialization `discreteGridPoincare_of_strongConvexOn` to strongly convex potentials via
   `PaperLib.Geometry.Convex.BoxPoincare`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators Topology RealInnerProductSpace
open Filter MeasureTheory

namespace MeasureTheory

/-! ### Auxiliary Helpers -/

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma isCompact_box {m : ℕ} (L : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L} := by
  have hpi : {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L} =
      (EuclideanSpace.equiv (Fin m) ℝ) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc (-L) L) := by
    ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]
  rw [hpi]
  exact (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma strongConvexOn_continuous {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : StrongConvexOn Set.univ κ V) :
    Continuous V := by
  have hconv : ConvexOn ℝ Set.univ V := ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h := hV.2 hx hy ha hb hab
    have hnn : 0 ≤ κ / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
    simp only [smul_eq_mul] at h ⊢; linarith⟩
  exact continuousOn_univ.mp (hconv.continuousOn isOpen_univ)

/-! ### 1. Efron–Stein Product Variance Tensorization -/

private lemma fin_variance_eq_half_double_sum {α : Type*} [Fintype α]
    (q : α → ℝ) (hq_sum : ∑ a : α, q a = 1) (g : α → ℝ) :
    let μ : ℝ := ∑ a : α, q a * g a
    ∑ a : α, q a * (g a - μ) ^ 2 =
      (1 / 2 : ℝ) * ∑ a : α, q a * ∑ b : α, q b * (g a - g b) ^ 2 := by
  intro μ
  have h1 : ∑ a : α, q a * (g a - μ) ^ 2 = (∑ a : α, q a * g a ^ 2) - μ ^ 2 := by
    simp_rw [show ∀ a, q a * (g a - μ) ^ 2 = q a * g a ^ 2 - 2 * μ * (q a * g a) + μ ^ 2 * q a
      from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hq_sum]
    change (∑ a : α, q a * g a ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _; ring
  have h2 : ∑ a : α, q a * ∑ b : α, q b * (g a - g b) ^ 2 =
      2 * ((∑ a : α, q a * g a ^ 2) - μ ^ 2) := by
    have hexp : ∀ a : α, q a * ∑ b : α, q b * (g a - g b) ^ 2 =
        q a * g a ^ 2 * (∑ b : α, q b) - 2 * (q a * g a) * (∑ b : α, q b * g b) +
          q a * (∑ b : α, q b * g b ^ 2) := fun a ↦ by
      simp_rw [show ∀ b, q b * (g a - g b) ^ 2 =
          g a ^ 2 * q b - 2 * g a * (q b * g b) + q b * g b ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, mul_one,
      ← Finset.sum_mul, ← Finset.mul_sum, hq_sum]
    change (∑ a : α, q a * g a ^ 2) - 2 * μ * μ + 1 * (∑ b : α, q b * g b ^ 2) = _; ring
  rw [h1, h2]; ring

private lemma sq_sum_le_sum_sq {α : Type*} [Fintype α]
    (q : α → ℝ) (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a : α, q a = 1) (h : α → ℝ) :
    (∑ a : α, q a * h a) ^ 2 ≤ ∑ a : α, q a * h a ^ 2 := by
  set μ : ℝ := ∑ a : α, q a * h a
  have hnn : 0 ≤ ∑ a : α, q a * (h a - μ) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hq_nn a) (sq_nonneg _)
  have hexp : ∑ a : α, q a * (h a - μ) ^ 2 = (∑ a : α, q a * h a ^ 2) - μ ^ 2 := by
    simp_rw [show ∀ a, q a * (h a - μ) ^ 2 = q a * h a ^ 2 - 2 * μ * (q a * h a) + μ ^ 2 * q a
      from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hq_sum]
    change (∑ a : α, q a * h a ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _; ring
  linarith

/-- Efron–Stein product variance tensorization inequality on `Fin m → Fin N`. -/
theorem efronStein_fin_pi {m N : ℕ} (p : Fin m → Fin N → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a : Fin N, p i a = 1)
    (f : (Fin m → Fin N) → ℝ) :
    let Φ : (Fin m → Fin N) → ℝ := fun k ↦ ∏ i, p i (k i)
    let μ : ℝ := ∑ k, Φ k * f k
    ∑ k, Φ k * (f k - μ) ^ 2 ≤
      ∑ i : Fin m, (1 / 2 : ℝ) * ∑ k, Φ k * ∑ a : Fin N, p i a *
        (f k - f (Function.update k i a)) ^ 2 := by
  induction m with
  | zero =>
    intro Φ μ
    have hμ : μ = f default := by simp [μ, Φ, Fintype.sum_unique]
    simp [Φ, hμ]
  | succ m ih =>
    intro Φ μ
    let q : Fin N → ℝ := p 0
    let p' : Fin m → Fin N → ℝ := fun i ↦ p i.succ
    let Φ' : (Fin m → Fin N) → ℝ := fun k' ↦ ∏ i : Fin m, p' i (k' i)
    have hΦ'_nn : ∀ k', 0 ≤ Φ' k' := fun k' ↦ Finset.prod_nonneg fun i _ ↦ hp_nn i.succ (k' i)
    have hΦ'_sum : ∑ k' : Fin m → Fin N, Φ' k' = 1 := by
      rw [show (∑ k' : Fin m → Fin N, Φ' k') = ∏ i : Fin m, ∑ a : Fin N, p' i a from
        (Fintype.prod_sum p').symm]
      exact Finset.prod_eq_one fun i _ ↦ hp_sum i.succ
    let g : Fin N → ℝ := fun a ↦ ∑ k' : Fin m → Fin N, Φ' k' * f (Fin.cons a k')
    have hcons : ∀ (F : (Fin (m + 1) → Fin N) → ℝ),
        ∑ k : Fin (m + 1) → Fin N, F k =
          ∑ a : Fin N, ∑ k' : Fin m → Fin N, F (Fin.cons a k') := fun F ↦ by
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin N)).sum_comp, Fintype.sum_prod_type]; rfl
    have hΦ_cons : ∀ a k', Φ (Fin.cons a k') = q a * Φ' k' := fun a k' ↦ by
      simp [Φ, q, Φ', p', Fin.prod_univ_succ]
    have hμ_eq : μ = ∑ a : Fin N, q a * g a := by
      simp only [μ, g]; rw [hcons]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by rw [hΦ_cons, mul_assoc]
    have hltv : ∑ k, Φ k * (f k - μ) ^ 2 =
        (∑ a : Fin N, q a * ∑ k', Φ' k' * (f (Fin.cons a k') - g a) ^ 2) +
        (∑ a : Fin N, q a * (g a - μ) ^ 2) := by
      rw [hcons]
      have hinner : ∀ a : Fin N,
          ∑ k', Φ (Fin.cons a k') * (f (Fin.cons a k') - μ) ^ 2 =
            q a * (∑ k', Φ' k' * (f (Fin.cons a k') - g a) ^ 2) + q a * (g a - μ) ^ 2 := by
        intro a
        have hcross : ∑ k', Φ' k' * (f (Fin.cons a k') - g a) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hΦ'_sum, one_mul]; simp [g]
        simp_rw [show ∀ k', Φ (Fin.cons a k') * (f (Fin.cons a k') - μ) ^ 2 =
            q a * (Φ' k' * (f (Fin.cons a k') - g a) ^ 2) +
            (2 * q a * (g a - μ)) * (Φ' k' * (f (Fin.cons a k') - g a)) +
            (q a * (g a - μ) ^ 2) * Φ' k' from fun k' ↦ by rw [hΦ_cons]; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, hΦ'_sum, mul_one]
      simp_rw [hinner, Finset.sum_add_distrib]
    have hterm1 : ∑ a : Fin N, q a * ∑ k', Φ' k' * (f (Fin.cons a k') - g a) ^ 2 ≤
        ∑ i : Fin m, (1 / 2 : ℝ) * ∑ k, Φ k * ∑ b : Fin N, p i.succ b *
          (f k - f (Function.update k i.succ b)) ^ 2 := by
      calc ∑ a : Fin N, q a * ∑ k', Φ' k' * (f (Fin.cons a k') - g a) ^ 2
          ≤ ∑ a : Fin N, q a * ∑ i : Fin m, (1 / 2 : ℝ) * ∑ k', Φ' k' * ∑ b : Fin N, p' i b *
              (f (Fin.cons a k') - f (Fin.cons a (Function.update k' i b))) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (ih p' (fun i ↦ hp_nn i.succ) (fun i ↦ hp_sum i.succ) (fun k' ↦ f (Fin.cons a k')))
              (hp_nn 0 a)
        _ = ∑ i : Fin m, (1 / 2 : ℝ) * ∑ k, Φ k * ∑ b : Fin N, p i.succ b *
              (f k - f (Function.update k i.succ b)) ^ 2 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hcons]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k' _ ↦
              Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hΦ_cons]
            have hupd : Function.update (Fin.cons (α := fun _ ↦ Fin N) a k') i.succ b =
                Fin.cons a (Function.update k' i b) := by
              ext j
              refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm])
                (fun j' ↦ ?_) j
              by_cases hj : j' = i
              · subst hj; simp
              · simp [Function.update_of_ne hj,
                Function.update_of_ne (Fin.succ_injective _ |>.ne hj)]
            rw [hupd]; change q a * (1 / 2 * (Φ' k' * (p i.succ b * _))) = _; ring
    have hterm2 : ∑ a : Fin N, q a * (g a - μ) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ k, Φ k * ∑ b : Fin N, p 0 b * (f k - f (Function.update k 0 b)) ^ 2 := by
      rw [hμ_eq, fin_variance_eq_half_double_sum q (hp_sum 0) g]
      have hcs : ∀ a b : Fin N,
          (g a - g b) ^ 2 ≤ ∑ k', Φ' k' * (f (Fin.cons a k') - f (Fin.cons b k')) ^ 2 :=
            fun a b ↦ by
        rw [show g a - g b = ∑ k', Φ' k' * (f (Fin.cons a k') - f (Fin.cons b k')) by
          simp only [g, mul_sub, Finset.sum_sub_distrib]]
        exact sq_sum_le_sum_sq Φ' hΦ'_nn hΦ'_sum _
      calc (1 / 2 : ℝ) * ∑ a : Fin N, q a * ∑ b : Fin N, q b * (g a - g b) ^ 2
          ≤ (1 / 2 : ℝ) * ∑ a : Fin N, q a * ∑ b : Fin N, q b *
              ∑ k', Φ' k' * (f (Fin.cons a k') - f (Fin.cons b k')) ^ 2 := by
            gcongr with a _ b _
            · exact hp_nn 0 a
            · exact hp_nn 0 b
            · exact hcs a b
        _ = (1 / 2 : ℝ) * ∑ k, Φ k * ∑ b : Fin N, p 0 b *
              (f k - f (Function.update k 0 b)) ^ 2 := by
            congr 1; rw [hcons]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            rw [hΦ_cons]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hupd : Function.update (Fin.cons (α := fun _ ↦ Fin N) a k') 0 b =
                Fin.cons (α := fun _ ↦ Fin N) b k' := by
              ext j; exact Fin.cases (by simp) (fun j' ↦ by simp) j
            rw [hupd]; change q a * (q b * (Φ' k' * _)) = _; ring
    rw [hltv, Fin.sum_univ_succ]; linarith

/-! ### 2. Discrete-from-Continuous Grid Poincaré Transfer -/

/-- Weighted variance of a function `f` on the finite grid `Fin m → Fin N` with respect to
weights `w`. -/
def discreteGridVar {m N : ℕ} (w : (Fin m → Fin N) → ℝ) (f : (Fin m → Fin N) → ℝ) : ℝ :=
  let Z := ∑ k, w k
  Z⁻¹ * ∑ k, w k * (f k - Z⁻¹ * ∑ k', w k' * f k') ^ 2

/-- Definitional equation for `discreteGridVar`. -/
theorem discreteGridVar_def {m N : ℕ} (w : (Fin m → Fin N) → ℝ) (f : (Fin m → Fin N) → ℝ) :
    discreteGridVar w f =
      (∑ k, w k)⁻¹ * ∑ k, w k * (f k - (∑ k, w k)⁻¹ * ∑ k', w k' * f k') ^ 2 := by rfl

/-- The discrete grid variance minimizes the weighted mean squared deviation over all constants. -/
theorem discreteGridVar_le_sum_sq_sub {m N : ℕ} {w : (Fin m → Fin N) → ℝ}
    (hZ : 0 < ∑ k, w k) (f : (Fin m → Fin N) → ℝ) (c : ℝ) :
    discreteGridVar w f ≤ (∑ k, w k)⁻¹ * ∑ k, w k * (f k - c) ^ 2 := by
  rw [discreteGridVar_def]
  set Z : ℝ := ∑ k, w k
  set μ : ℝ := Z⁻¹ * ∑ k, w k * f k
  have hcross : ∑ k, w k * (f k - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ k, w k * f k) - Z * (Z⁻¹ * ∑ k, w k * f k) = 0
    field_simp [hZ.ne']; ring
  have hid : ∑ k, w k * (f k - c) ^ 2 = (∑ k, w k * (f k - μ) ^ 2) + Z * (μ - c) ^ 2 := by
    simp_rw [show ∀ k, w k * (f k - c) ^ 2 =
        w k * (f k - μ) ^ 2 + 2 * (μ - c) * (w k * (f k - μ)) + (μ - c) ^ 2 * w k from
      fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    change _ + (μ - c) ^ 2 * Z = _; ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hZ.le (sq_nonneg (μ - c))])
    (inv_nonneg.mpr hZ.le)

/-- Normalized nearest-neighbor Dirichlet energy of `f` on `Fin m → Fin N` with respect to
weights `w`. -/
def discreteGridDirichlet {m N : ℕ} (w : (Fin m → Fin N) → ℝ) (f : (Fin m → Fin N) → ℝ) : ℝ :=
  (∑ k, w k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
    if h : (k i : ℕ) + 1 < N then
      w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
    else 0

/-- Definitional equation for `discreteGridDirichlet`. -/
theorem discreteGridDirichlet_def {m N : ℕ} (w : (Fin m → Fin N) → ℝ)
    (f : (Fin m → Fin N) → ℝ) :
    discreteGridDirichlet w f =
      (∑ k, w k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
        if h : (k i : ℕ) + 1 < N then
          w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
        else 0 := by rfl

private abbrev GridOscBound {m N : ℕ} (L C_osc : ℝ) (w : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ (k : Fin m → Fin N) (x : EuclideanSpace ℝ (Fin m)),
    (∀ i, x i ∈ Set.Icc (-L) L) →
    (∀ i, |x i - (-L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))| ≤ 2 * L / (N : ℝ)) →
    C_osc⁻¹ * w (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) ≤ w x ∧
      w x ≤ C_osc * w (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))

private def gridEdgeTerm {m N : ℕ} (L : ℝ) (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : (Fin m → Fin N) → ℝ) (i : Fin m) (k : Fin m → Fin N)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let δ := 2 * L / (N : ℝ)
  let w_g := w (WithLp.toLp 2 fun j ↦ -L + ((k j : ℝ) + 1 / 2) * δ)
  if h : (k i : ℕ) + 1 < N then
    w_g * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2 *
      ((Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
          (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)).indicator (fun _ ↦ (1 : ℝ)) (x i) *
        ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j))
  else 0

private lemma gridEdgeTerm_nonneg {m N : ℕ} {L : ℝ} (hL : 0 < L)
    {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw_pos : ∀ x, 0 < w x)
    (f : (Fin m → Fin N) → ℝ) (i : Fin m) (k : Fin m → Fin N) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ gridEdgeTerm L w f i k x := by
  unfold gridEdgeTerm; split_ifs with h
  · exact mul_nonneg (mul_nonneg (hw_pos _).le (sq_nonneg _))
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Finset.prod_nonneg fun j _ ↦ centeredGridHat_nonneg hL _ _))
  · exact le_rfl

private lemma setIntegral_box_prod {m : ℕ} (L : ℝ) (g : Fin m → ℝ → ℝ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L},
        (∏ i : Fin m, g i (x i)) =
      ∏ i : Fin m, ∫ t in Set.Icc (-L) L, g i t := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}
  rw [← integral_indicator (isCompact_box L).measurableSet]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin m) ↦
      B.indicator (fun x ↦ ∏ i : Fin m, g i (x i)) x)]
  have hind : ∀ y : Fin m → ℝ,
      B.indicator (fun x ↦ ∏ i : Fin m, g i (x i))
        ((MeasurableEquiv.toLp 2 (Fin m → ℝ)) y) =
        ∏ i : Fin m, (Set.Icc (-L) L).indicator (g i) (y i) := fun y ↦ by
    by_cases hy : ∀ i : Fin m, y i ∈ Set.Icc (-L) L
    · rw [Set.indicator_of_mem (show MeasurableEquiv.toLp 2 (Fin m → ℝ) y ∈ B from hy)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Set.indicator_of_mem (hy i)]; rfl
    · rw [Set.indicator_of_notMem (show MeasurableEquiv.toLp 2 (Fin m → ℝ) y ∉ B from hy)]
      push Not at hy; rcases hy with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [show (fun y : Fin m → ℝ ↦
      B.indicator (fun x ↦ ∏ i : Fin m, g i (x i))
        ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm y)) =
      fun y : Fin m → ℝ ↦ ∏ i : Fin m, (Set.Icc (-L) L).indicator (g i) (y i) from
    funext hind]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator measurableSet_Icc

private lemma setIntegral_Icc_centeredGridHat {L : ℝ} (hL : 0 < L) {N : ℕ} (j : Fin N) :
    ∫ t in Set.Icc (-L) L, centeredGridHat L N j t = 2 * L / (N : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral_centeredGridHat hL j

private lemma exists_slab_index {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs1 : -L + (1 / 2 : ℝ) * (2 * L / (N : ℝ)) < s)
    (hs2 : s < -L + (((N - 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) :
    ∃ r : ℕ, r + 1 < N ∧
      -L + ((r : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ s ∧
      s < -L + (((r + 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) := by
  set δ : ℝ := 2 * L / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  set a0 : ℝ := -L + (1 / 2 : ℝ) * δ
  set r : ℕ := ⌊(s - a0) / δ⌋₊
  have hpos : 0 < (s - a0) / δ := div_pos (by linarith) hδ
  have hr_lt : r < N - 1 := (Nat.floor_lt hpos.le).mpr (by
    rw [div_lt_iff₀ hδ]; simp only [a0]; linarith)
  refine ⟨r, by omega, ?_, ?_⟩
  · have := Nat.floor_le hpos.le; rw [le_div_iff₀ hδ] at this
    simp only [r, a0] at this ⊢; linarith
  · have := Nat.lt_floor_add_one ((s - a0) / δ); rw [div_lt_iff₀ hδ] at this
    push_cast; simp only [r, a0] at this ⊢; linarith

private lemma sum_swap_coord {m N : ℕ} (i : Fin m) (rf r1f : Fin N)
    (G : (Fin m → Fin N) → ℝ) :
    ∑ k : Fin m → Fin N, (if k i = r1f then G k else 0) =
      ∑ k : Fin m → Fin N, (if k i = rf then G (Function.update k i r1f) else 0) := by
  let σ : Equiv.Perm (Fin m → Fin N) :=
    Equiv.piCongrRight fun j ↦ if j = i then Equiv.swap rf r1f else Equiv.refl _
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hσi : σ k i = Equiv.swap rf r1f (k i) := by simp [σ]
  have hiff : (σ k i = r1f) ↔ (k i = rf) := by
    rw [hσi]; constructor
    · intro h; exact (Equiv.swap_apply_eq_iff.mp h).trans (by simp)
    · intro h; rw [h]; simp
  by_cases hkr : k i = rf
  · have hσeq : σ k = Function.update k i r1f := by
      ext j; by_cases hji : j = i
      · subst hji; rw [hσi, hkr, Equiv.swap_apply_left, Function.update_self]
      · simp [σ, hji]
    simp [hiff.mpr hkr, hkr, hσeq]
  · simp [mt hiff.mp hkr, hkr]

private lemma prod_hat_erase_sum_eq_one {m N : ℕ} (L : ℝ) (hN : 0 < N)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) (r : Fin N) :
    ∑ k : Fin m → Fin N,
      (if k i = r then ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) else 0) = 1 := by
  let e : (Fin m → Fin N) ≃ Fin N × ({j : Fin m // j ≠ i} → Fin N) :=
    Equiv.piSplitAt i (fun _ : Fin m ↦ Fin N)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ a : Fin N,
      ∑ k' : {j : Fin m // j ≠ i} → Fin N,
        (if e.symm (a, k') i = r then
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (e.symm (a, k') j) (x j) else 0) =
      if a = r then
        ∑ k' : {j : Fin m // j ≠ i} → Fin N,
          ∏ j : {j : Fin m // j ≠ i}, centeredGridHat L N (k' j) (x j.val)
      else 0 := fun a ↦ by
    by_cases har : a = r
    · subst har; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have hev : e.symm (a, k') i = a := by simp [e]
      simp only [hev, ↓reduceIte]
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
        fun j hj ↦ by simp [e, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hj).1]
    · simp only [har, ↓reduceIte]
      exact Finset.sum_eq_zero fun k' _ ↦ by simp [e, har]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Fintype.prod_sum
    (fun (j : {j : Fin m // j ≠ i}) (a : Fin N) ↦ centeredGridHat L N a (x j.val))]
  exact Finset.prod_eq_one fun j _ ↦ sum_centeredGridHat_eq_one L hN (x j.val)

private lemma slab_weight_sum_le {m N : ℕ} {L C_osc : ℝ} (hL : 0 < L) (hCosc : 0 ≤ C_osc)
    {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hosc : GridOscBound (N := N) L C_osc w) (f : (Fin m → Fin N) → ℝ) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ j : Fin m, x j ∈ Set.Icc (-L) L)
    {r : ℕ} (hr1 : r + 1 < N)
    (hxr1 : -L + ((r : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ x i)
    (hxr2 : x i < -L + (((r + 1 : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) :
    let rf : Fin N := ⟨r, by omega⟩
    let r1f : Fin N := ⟨r + 1, hr1⟩
    ∑ k : Fin m → Fin N,
      (if k i = rf then
        w x * ((∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
          (f (Function.update k i r1f) - f k) ^ 2) else 0) ≤
    C_osc * ∑ k : Fin m → Fin N, gridEdgeTerm L w f i k x := by
  intro rf r1f
  set δ : ℝ := 2 * L / (N : ℝ)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkr : k i = rf
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkr h]
    have hlt : (k i : ℕ) + 1 < N := by rw [hkr]; exact hr1
    have hmem : x i ∈ Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
        (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ) := by
      rw [hkr]; exact ⟨hxr1, hxr2⟩
    have hr1eq : (⟨(k i : ℕ) + 1, hlt⟩ : Fin N) = r1f := by ext; simp [hkr, rf, r1f]
    have hedge : gridEdgeTerm L w f i k x =
        w (WithLp.toLp 2 fun j ↦ -L + ((k j : ℝ) + 1 / 2) * δ) *
          (f (Function.update k i r1f) - f k) ^ 2 *
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) := by
      unfold gridEdgeTerm
      dsimp only
      split_ifs
      rw [Set.indicator_of_mem hmem, one_mul, hr1eq]
    rw [hedge]
    by_cases hp0 : ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) = 0
    · simp [hp0]
    · have hdist : ∀ j : Fin m, |x j - (-L + ((k j : ℝ) + 1 / 2) * δ)| ≤ δ := fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [hkr, abs_le]; push_cast at hxr2; constructor <;> simp [rf] <;> linarith
        · exact abs_sub_center_le_of_centeredGridHat_ne_zero hL (k j) (hx j) fun h0 ↦
            hp0 (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) h0)
      have hw_le := (hosc k x hx hdist).2
      have hnn : 0 ≤ (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
          (f (Function.update k i r1f) - f k) ^ 2 :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ centeredGridHat_nonneg hL _ _) (sq_nonneg _)
      calc w x * ((∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
            (f (Function.update k i r1f) - f k) ^ 2)
          ≤ (C_osc * w (WithLp.toLp 2 fun j ↦ -L + ((k j : ℝ) + 1 / 2) * δ)) *
              ((∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
                (f (Function.update k i r1f) - f k) ^ 2) := mul_le_mul_of_nonneg_right hw_le hnn
        _ = C_osc * (w (WithLp.toLp 2 fun j ↦ -L + ((k j : ℝ) + 1 / 2) * δ) *
              (f (Function.update k i r1f) - f k) ^ 2 *
              ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkr]
    exact mul_nonneg hCosc (gridEdgeTerm_nonneg hL hw_pos f i k x)

private lemma pointwise_partial_sq_le {m N : ℕ} (hN : 2 ≤ N) {L C_osc : ℝ}
    (hL : 0 < L) (hCosc : 0 ≤ C_osc) {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hosc : GridOscBound (N := N) L C_osc w) (f : (Fin m → Fin N) → ℝ) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ j : Fin m, x j ∈ Set.Icc (-L) L) :
    w x * (smoothGridPartial L f i x) ^ 2 ≤
      C_osc * (9 / (4 * (2 * L / (N : ℝ)) ^ 2)) *
        ∑ k : Fin m → Fin N, gridEdgeTerm L w f i k x := by
  set δ : ℝ := 2 * L / (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hδ : 0 < δ := div_pos (by linarith) (Nat.cast_pos.mpr hN_pos)
  by_cases houter : x i ≤ -L + (1 / 2 : ℝ) * δ ∨ -L + (((N - 1 : ℕ) : ℝ) + 1 / 2) * δ ≤ x i
  · have hp0 : smoothGridPartial L f i x = 0 := by
      rw [smoothGridPartial_def]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [deriv_centeredGridHat_eq_zero_outer hL hN_pos houter (k i)]; simp
    rw [hp0, sq, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hCosc (by positivity))
      (Finset.sum_nonneg fun k _ ↦ gridEdgeTerm_nonneg hL hw_pos f i k x)
  · push Not at houter
    rcases exists_slab_index hL hN_pos houter.1 houter.2 with ⟨r, hr1, hxr1, hxr2⟩
    set rf : Fin N := ⟨r, by omega⟩
    set r1f : Fin N := ⟨r + 1, hr1⟩
    set S' : ℝ := deriv (centeredGridHat L N r1f) (x i)
    have hrne : rf ≠ r1f := by simp [rf, r1f, Fin.ext_iff]
    have hpartial_eq : smoothGridPartial L f i x =
        S' * ∑ k : Fin m → Fin N,
          (if k i = rf then ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) else 0) *
            (f (Function.update k i r1f) - f k) := by
      rw [smoothGridPartial_def, Finset.mul_sum]
      have hrew : ∀ k, (deriv (centeredGridHat L N (k i)) (x i) *
            ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k =
          (if k i = r1f then S' * (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k
            else 0) -
          (if k i = rf then S' * (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k
            else 0) := fun k ↦ by
        rw [deriv_centeredGridHat_on_slab hL hN_pos hr1 hxr1 hxr2.le (k i)]
        have h1 : ((k i : ℕ) = r) ↔ (k i = rf) := by simp [rf, Fin.ext_iff]
        have h2 : ((k i : ℕ) = r + 1) ↔ (k i = r1f) := by simp [r1f, Fin.ext_iff]
        simp only [h1, h2]
        by_cases hk1 : k i = rf
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd (hk1.symm.trans h) hrne,
            ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]; simp only [S', r1f]; ring
        · by_cases hk2 : k i = r1f
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
              ite_eq_left_iff.mpr fun h ↦ absurd hk2 h,
              ite_eq_left_iff.mpr fun h ↦ absurd hk2 h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hk1]; simp only [S', r1f]; ring
          · simp [hk1, hk2]
      simp_rw [hrew, Finset.sum_sub_distrib]
      rw [sum_swap_coord i rf r1f (fun k ↦
        S' * (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) * f k),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hprod_upd :
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (Function.update k i r1f j) (x j) =
            ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hprod_upd]
      by_cases hkr : k i = rf
      · simp [hkr]; ring
      · simp [hkr]
    set qk : (Fin m → Fin N) → ℝ := fun k ↦
      if k i = rf then ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) else 0
    have hqk_nn : ∀ k, 0 ≤ qk k := fun k ↦ by
      simp only [qk]; split_ifs
      · exact Finset.prod_nonneg fun j _ ↦ centeredGridHat_nonneg hL _ _
      · exact le_rfl
    have hS'_sq : S' ^ 2 ≤ 9 / (4 * δ ^ 2) := by
      have habs : |S'| ≤ (3 / 2 : ℝ) * (1 / δ) := abs_deriv_centeredGridHat_le hL r1f (x i)
      have hsq := pow_le_pow_left₀ (abs_nonneg S') habs 2; rw [sq_abs] at hsq
      calc S' ^ 2 ≤ ((3 / 2 : ℝ) * (1 / δ)) ^ 2 := hsq
        _ = 9 / (4 * δ ^ 2) := by ring
    have hcs : (smoothGridPartial L f i x) ^ 2 ≤
        (9 / (4 * δ ^ 2)) * ∑ k, qk k * (f (Function.update k i r1f) - f k) ^ 2 := by
      rw [hpartial_eq, mul_pow]
      exact (mul_le_mul_of_nonneg_left
        (sq_sum_le_sum_sq qk hqk_nn (prod_hat_erase_sum_eq_one L hN_pos i x rf) _)
        (sq_nonneg S')).trans (mul_le_mul_of_nonneg_right hS'_sq
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hqk_nn k) (sq_nonneg _)))
    calc w x * (smoothGridPartial L f i x) ^ 2
        ≤ w x * ((9 / (4 * δ ^ 2)) * ∑ k, qk k * (f (Function.update k i r1f) - f k) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (hw_pos x).le
      _ = (9 / (4 * δ ^ 2)) * ∑ k,
            (if k i = rf then
              w x * ((∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
                (f (Function.update k i r1f) - f k) ^ 2) else 0) := by
          rw [← mul_assoc, mul_comm (w x), mul_assoc, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp only [qk]; split_ifs <;> ring
      _ ≤ (9 / (4 * δ ^ 2)) * (C_osc * ∑ k, gridEdgeTerm L w f i k x) :=
          mul_le_mul_of_nonneg_left
            (slab_weight_sum_le hL hCosc hw_pos hosc f i hx hr1 hxr1 hxr2) (by positivity)
      _ = C_osc * (9 / (4 * δ ^ 2)) * ∑ k, gridEdgeTerm L w f i k x := by ring

private lemma pointwise_efronStein_term_le {m N : ℕ} (hN : 2 ≤ N) {L C_osc : ℝ}
    (hL : 0 < L) (hCosc : 0 ≤ C_osc) {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hosc : GridOscBound (N := N) L C_osc w) (f : (Fin m → Fin N) → ℝ) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ j : Fin m, x j ∈ Set.Icc (-L) L) :
    w x * ((1 / 2 : ℝ) * ∑ k : Fin m → Fin N,
        (∏ j : Fin m, centeredGridHat L N (k j) (x j)) *
          ∑ b : Fin N, centeredGridHat L N b (x i) * (f k - f (Function.update k i b)) ^ 2) ≤
      C_osc * (1 / 4 : ℝ) * ∑ k : Fin m → Fin N, gridEdgeTerm L w f i k x := by
  set δ : ℝ := 2 * L / (N : ℝ)
  have hN_pos : 0 < N := by omega
  by_cases houter : x i ≤ -L + (1 / 2 : ℝ) * δ ∨ -L + (((N - 1 : ℕ) : ℝ) + 1 / 2) * δ ≤ x i
  · have hsum0 : ∑ k : Fin m → Fin N,
        (∏ j : Fin m, centeredGridHat L N (k j) (x j)) *
          ∑ b : Fin N, centeredGridHat L N b (x i) * (f k - f (Function.update k i b)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rcases houter with hle | hge
        · have hhat := (centeredGridHat_outer_eq_ite hL hN_pos).1 hle
          by_cases hk0 : (k i : ℕ) = 0
          · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
            rw [hhat b]; split_ifs with hb0
            · rw [show b = k i by ext; rw [hb0, hk0], Function.update_eq_self]; ring
            · ring
          · exact mul_eq_zero_of_left
              (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hhat (k i)]; simp [hk0])) _
        · have hhat := (centeredGridHat_outer_eq_ite hL hN_pos).2 hge
          by_cases hkN : (k i : ℕ) + 1 = N
          · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
            rw [hhat b]; split_ifs with hbN
            · rw [show b = k i by ext; omega, Function.update_eq_self]; ring
            · ring
          · exact mul_eq_zero_of_left
              (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hhat (k i)]; simp [hkN])) _
    rw [hsum0, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hCosc (by positivity))
      (Finset.sum_nonneg fun k _ ↦ gridEdgeTerm_nonneg hL hw_pos f i k x)
  · push Not at houter
    rcases exists_slab_index hL hN_pos houter.1 houter.2 with ⟨r, hr1, hxr1, hxr2⟩
    set rf : Fin N := ⟨r, by omega⟩
    set r1f : Fin N := ⟨r + 1, hr1⟩
    set t : ℝ := centeredGridHat L N r1f (x i)
    have hrne : rf ≠ r1f := by simp [rf, r1f, Fin.ext_iff]
    have hhat_slab : ∀ j : Fin N,
        centeredGridHat L N j (x i) = if j = rf then 1 - t else if j = r1f then t else 0 :=
      fun j ↦ by
        rw [centeredGridHat_on_slab hL hN_pos hr1 hxr1 hxr2.le j]
        simp only [show ((j : ℕ) = r) ↔ (j = rf) by simp [rf, Fin.ext_iff],
          show ((j : ℕ) = r + 1) ↔ (j = r1f) by simp [r1f, Fin.ext_iff], t, r1f]
    have hinner : ∀ k : Fin m → Fin N,
        (∏ j : Fin m, centeredGridHat L N (k j) (x j)) *
          ∑ b : Fin N, centeredGridHat L N b (x i) * (f k - f (Function.update k i b)) ^ 2 =
        (if k i = rf then t * (1 - t) *
          (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
          (f (Function.update k i r1f) - f k) ^ 2 else 0) +
        (if k i = r1f then t * (1 - t) *
          (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
          (f k - f (Function.update k i rf)) ^ 2 else 0) := fun k ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hhat_slab (k i)]
      have hsum_b : ∑ b : Fin N, centeredGridHat L N b (x i) *
            (f k - f (Function.update k i b)) ^ 2 =
          (1 - t) * (f k - f (Function.update k i rf)) ^ 2 +
          t * (f k - f (Function.update k i r1f)) ^ 2 := by
        simp_rw [hhat_slab]
        have : ∀ b : Fin N, (if b = rf then 1 - t else if b = r1f then t else 0) *
              (f k - f (Function.update k i b)) ^ 2 =
            (if b = rf then (1 - t) * (f k - f (Function.update k i rf)) ^ 2 else 0) +
            (if b = r1f then t * (f k - f (Function.update k i r1f)) ^ 2 else 0) := fun b ↦ by
          by_cases h1 : b = rf
          · subst h1; simp [hrne]
          · by_cases h2 : b = r1f
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [this, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_b]
      by_cases h1 : k i = rf
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd (h1.symm.trans h) hrne, ← h1, Function.update_eq_self]
        ring
      · by_cases h2 : k i = r1f
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            ← h2, Function.update_eq_self]
          ring
        · simp [h1, h2]
    have hsum_eq : (1 / 2 : ℝ) * ∑ k : Fin m → Fin N,
          (∏ j : Fin m, centeredGridHat L N (k j) (x j)) *
            ∑ b : Fin N, centeredGridHat L N b (x i) * (f k - f (Function.update k i b)) ^ 2 =
        t * (1 - t) * ∑ k : Fin m → Fin N,
          if k i = rf then (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
            (f (Function.update k i r1f) - f k) ^ 2 else 0 := by
      simp_rw [hinner, Finset.sum_add_distrib]
      rw [sum_swap_coord i rf r1f (fun k ↦
        t * (1 - t) * (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
          (f k - f (Function.update k i rf)) ^ 2)]
      have hsame : ∀ k : Fin m → Fin N,
          (if k i = rf then t * (1 - t) *
            (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (Function.update k i r1f j) (x j)) *
            (f (Function.update k i r1f) - f (Function.update (Function.update k i r1f) i rf)) ^ 2
          else 0) =
          (if k i = rf then t * (1 - t) *
            (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
            (f (Function.update k i r1f) - f k) ^ 2 else 0) := fun k ↦ by
        by_cases hkr : k i = rf
        · simp only [hkr, ↓reduceIte]
          have hprod :
              ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (Function.update k i r1f j) (x j) =
                ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hprod, Function.update_idem, ← hkr, Function.update_eq_self]
        · simp [hkr]
      simp_rw [hsame]
      rw [← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hsum_eq]
    have ht_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hsum_nn : 0 ≤ ∑ k : Fin m → Fin N,
        if k i = rf then (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
          (f (Function.update k i r1f) - f k) ^ 2 else 0 := Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ centeredGridHat_nonneg hL _ _) (sq_nonneg _)
      · exact le_rfl
    calc w x * (t * (1 - t) * ∑ k, if k i = rf then
            (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
              (f (Function.update k i r1f) - f k) ^ 2 else 0)
        ≤ w x * ((1 / 4 : ℝ) * ∑ k, if k i = rf then
            (∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
              (f (Function.update k i r1f) - f k) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le hsum_nn) (hw_pos x).le
      _ = (1 / 4 : ℝ) * ∑ k, if k i = rf then
            w x * ((∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) *
              (f (Function.update k i r1f) - f k) ^ 2) else 0 := by
          rw [← mul_assoc, mul_comm (w x), mul_assoc, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      _ ≤ (1 / 4 : ℝ) * (C_osc * ∑ k, gridEdgeTerm L w f i k x) :=
          mul_le_mul_of_nonneg_left
            (slab_weight_sum_le hL hCosc hw_pos hosc f i hx hr1 hxr1 hxr2) (by positivity)
      _ = C_osc * (1 / 4 : ℝ) * ∑ k, gridEdgeTerm L w f i k x := by ring

private lemma setIntegral_slab_prod {m N : ℕ} {L : ℝ} (hL : 0 < L)
    (i : Fin m) (k : Fin m → Fin N) (h : (k i : ℕ) + 1 < N) :
    let δ := 2 * L / (N : ℝ)
    ∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, x j ∈ Set.Icc (-L) L},
        ((Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
            (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)).indicator (fun _ ↦ (1 : ℝ)) (x i) *
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) = δ ^ m := by
  intro δ
  have hN_pos : 0 < N := by omega
  have hδ : 0 < δ := div_pos (by linarith) (Nat.cast_pos.mpr hN_pos)
  have hNδ : (N : ℝ) * δ = 2 * L := mul_div_cancel₀ (2 * L) (Nat.cast_ne_zero.mpr hN_pos.ne')
  let g : Fin m → ℝ → ℝ := fun j t ↦
    if j = i then
      (Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
        (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)).indicator (fun _ ↦ (1 : ℝ)) t
    else centeredGridHat L N (k j) t
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin m),
      (Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
          (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)).indicator (fun _ ↦ (1 : ℝ)) (x i) *
        ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j) =
      ∏ j : Fin m, g j (x j) from fun x ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (x j)) (Finset.mem_univ i)]
    congr 1
    · simp [g]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [g, (Finset.mem_erase.mp hj).1]]
  rw [setIntegral_box_prod L g]
  have hfac : ∀ j : Fin m, ∫ t in Set.Icc (-L) L, g j t = δ := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [g, ↓reduceIte]
      set a : ℝ := -L + ((k j : ℝ) + 1 / 2) * δ
      set b : ℝ := -L + ((((k j : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ
      have hab : a ≤ b := by simp only [a, b]; push_cast; nlinarith
      have hsub : Set.Ico a b ⊆ Set.Icc (-L) L := fun t ht ↦ by
        have h1 : (0 : ℝ) ≤ (k j : ℝ) := Nat.cast_nonneg _
        have h2 : (((k j : ℕ) + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt h
        exact ⟨by simp only [a] at ht; nlinarith [ht.1], by simp only [b] at ht; nlinarith [ht.2]⟩
      rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hab]
      simp only [a, b]; push_cast; ring
    · simp only [g, hji, ↓reduceIte]; exact setIntegral_Icc_centeredGridHat hL (k j)
  simp [hfac]

/-- Discrete-from-continuous Poincaré transfer theorem on a regular grid `Fin m → Fin N`:
if the continuous density `w` satisfies an unnormalized Poincaré inequality with constant `C_P`
on `[-L, L]^m` and varies by at most a multiplicative factor `C_osc` across each cell neighborhood
of radius `δ = 2 * L / N`, then the discrete grid measure `w_g` satisfies a discrete Poincaré
inequality with constant `C_osc ^ 2 * (9 * C_P / (4 * δ ^ 2) + 1 / 4)`. -/
theorem discreteGridPoincare_of_boxPoincare {m N : ℕ} (hN : 2 ≤ N)
    {L C_P C_osc : ℝ} (hL : 0 < L) (hCP : 0 < C_P) (hCosc : 1 ≤ C_osc)
    {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hosc : ∀ (k : Fin m → Fin N) (x : EuclideanSpace ℝ (Fin m)),
      (∀ i, x i ∈ Set.Icc (-L) L) →
      (∀ i, |x i - (-L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))| ≤ 2 * L / (N : ℝ)) →
      C_osc⁻¹ * w (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) ≤ w x ∧
        w x ≤ C_osc * w (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ))))
    (hPoinc : ∀ F : EuclideanSpace ℝ (Fin m) → ℝ,
      Differentiable ℝ F → Continuous (gradient F) →
      (∃ M, ∀ x, |F x| ≤ M) → (∃ M, ∀ x, ‖gradient F x‖ ≤ M) →
      let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}
      let Z := ∫ x in B, w x
      (∫ x in B, w x * F x ^ 2) * Z - (∫ x in B, w x * F x) ^ 2 ≤
        C_P * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z)
    (f : (Fin m → Fin N) → ℝ) :
    let w_g : (Fin m → Fin N) → ℝ := fun k ↦
      w (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))
    discreteGridVar w_g f ≤
      C_osc ^ 2 * (9 * C_P / (4 * (2 * L / (N : ℝ)) ^ 2) + 1 / 4) *
        discreteGridDirichlet w_g f := by
  intro w_g
  set δ : ℝ := 2 * L / (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hδ : 0 < δ := div_pos (by linarith) (Nat.cast_pos.mpr hN_pos)
  have hδm : 0 < δ ^ m := pow_pos hδ m
  have hCosc_pos : 0 < C_osc := lt_of_lt_of_le zero_lt_one hCosc
  let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}
  have hBc := isCompact_box (m := m) L
  have hBm := hBc.measurableSet
  let Φ : (Fin m → Fin N) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun k x ↦ ∏ i : Fin m, centeredGridHat L N (k i) (x i)
  have hΦ_cont : ∀ k, Continuous (Φ k) := fun k ↦
    continuous_prod_finset Finset.univ fun i _ ↦
      (differentiable_centeredGridHat L N (k i)).continuous.comp (EuclideanSpace.proj i).continuous
  have hΦ_nn : ∀ k x, 0 ≤ Φ k x := fun k x ↦
    Finset.prod_nonneg fun i _ ↦ centeredGridHat_nonneg hL (k i) (x i)
  have hΦ_sum : ∀ x, ∑ k : Fin m → Fin N, Φ k x = 1 := fun x ↦ by
    simpa [Φ, sum_centeredGridHat_eq_one L hN_pos] using
      (Fintype.prod_sum (fun i j ↦ centeredGridHat L N j (x i))).symm
  have hΦ_int : ∀ k, ∫ x in B, Φ k x = δ ^ m := fun k ↦ by
    rw [show (∫ x in B, Φ k x) = ∏ i : Fin m, ∫ t in Set.Icc (-L) L, centeredGridHat L N (k i) t
      from setIntegral_box_prod L (fun i t ↦ centeredGridHat L N (k i) t)]
    simp only [setIntegral_Icc_centeredGridHat hL, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  set F : EuclideanSpace ℝ (Fin m) → ℝ := smoothGridInterp L f
  have hF_diff : Differentiable ℝ F := differentiable_smoothGridInterp L f
  have hF_cont : Continuous F := hF_diff.continuous
  have hgrad_cont : Continuous (gradient F) := continuous_gradient_smoothGridInterp L f
  have hZg_pos : 0 < ∑ k : Fin m → Fin N, w_g k :=
    Finset.sum_pos (fun k _ ↦ hw_pos _) ⟨fun _ ↦ ⟨0, hN_pos⟩, Finset.mem_univ _⟩
  set Z_B : ℝ := ∫ x in B, w x
  have hosc_Φ : ∀ k x, x ∈ B → w_g k * Φ k x ≤ C_osc * (w x * Φ k x) := by
    intro k x hx
    by_cases h0 : Φ k x = 0
    · rw [h0, mul_zero, mul_zero, mul_zero]
    · have hdist : ∀ i : Fin m, |x i - (-L + ((k i : ℝ) + 1 / 2) * δ)| ≤ δ := fun i ↦
        abs_sub_center_le_of_centeredGridHat_ne_zero hL (k i) (hx i)
          (fun hi0 ↦ h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi0))
      have hlow := mul_le_mul_of_nonneg_left (hosc k x hx hdist).1 hCosc_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hCosc_pos.ne', one_mul] at hlow
      calc w_g k * Φ k x ≤ (C_osc * w x) * Φ k x := mul_le_mul_of_nonneg_right hlow (hΦ_nn k x)
        _ = C_osc * (w x * Φ k x) := by ring
  have hZB_pos : 0 < Z_B := by
    have hsum_w : Z_B = ∑ k, ∫ x in B, w x * Φ k x := by
      have hpw : (fun x ↦ w x) = fun x ↦ ∑ k, w x * Φ k x :=
        funext fun x ↦ by rw [← Finset.mul_sum, hΦ_sum x, mul_one]
      change ∫ x in B, w x = _
      rw [hpw]
      exact integral_sum_finset Finset.univ (f := fun k x ↦ w x * Φ k x) fun k _ ↦
        (hw_cont.mul (hΦ_cont k)).continuousOn.integrableOn_compact hBc
    have hlow : δ ^ m * (∑ k, w_g k) ≤ C_osc * Z_B := by
      calc δ ^ m * (∑ k, w_g k)
          = ∑ k, ∫ x in B, w_g k * Φ k x := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hΦ_int k]; ring
        _ ≤ ∑ k, ∫ x in B, C_osc * (w x * Φ k x) := Finset.sum_le_sum fun k _ ↦
              setIntegral_mono_on
                ((continuous_const.mul (hΦ_cont k)).continuousOn.integrableOn_compact hBc)
                ((continuous_const.mul
                  (hw_cont.mul (hΦ_cont k))).continuousOn.integrableOn_compact hBc)
                hBm (fun x hx ↦ hosc_Φ k x hx)
        _ = C_osc * Z_B := by simp_rw [integral_const_mul, ← Finset.mul_sum, ← hsum_w]
    nlinarith [mul_pos hδm hZg_pos]
  set μ_B : ℝ := Z_B⁻¹ * ∫ x in B, w x * F x
  have hstep1 : δ ^ m * ∑ k, w_g k * (f k - μ_B) ^ 2 ≤
      C_osc * ∫ x in B, w x * ∑ k, Φ k x * (f k - μ_B) ^ 2 := by
    calc δ ^ m * ∑ k, w_g k * (f k - μ_B) ^ 2
        = ∑ k, ∫ x in B, (w_g k * Φ k x) * (f k - μ_B) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show (fun x ↦ (w_g k * Φ k x) * (f k - μ_B) ^ 2) =
                fun x ↦ (w_g k * (f k - μ_B) ^ 2) * Φ k x by ext x; ring,
              integral_const_mul, hΦ_int k]; ring
      _ ≤ ∑ k, ∫ x in B, (C_osc * (w x * Φ k x)) * (f k - μ_B) ^ 2 := Finset.sum_le_sum fun k _ ↦
            setIntegral_mono_on
              (((continuous_const.mul (hΦ_cont k)).mul
                continuous_const).continuousOn.integrableOn_compact hBc)
              (((continuous_const.mul (hw_cont.mul (hΦ_cont k))).mul
                continuous_const).continuousOn.integrableOn_compact hBc)
              hBm fun x hx ↦ mul_le_mul_of_nonneg_right (hosc_Φ k x hx) (sq_nonneg _)
      _ = ∫ x in B, ∑ k, (C_osc * (w x * Φ k x)) * (f k - μ_B) ^ 2 :=
            (integral_sum_finset Finset.univ
              (f := fun k x ↦ (C_osc * (w x * Φ k x)) * (f k - μ_B) ^ 2) fun k _ ↦
                ((continuous_const.mul (hw_cont.mul (hΦ_cont k))).mul
                  continuous_const).continuousOn.integrableOn_compact hBc).symm
      _ = C_osc * ∫ x in B, w x * ∑ k, Φ k x * (f k - μ_B) ^ 2 := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun hBm fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdecomp : ∫ x in B, w x * ∑ k, Φ k x * (f k - μ_B) ^ 2 =
      (∫ x in B, w x * (F x - μ_B) ^ 2) + (∫ x in B, w x * ∑ k, Φ k x * (f k - F x) ^ 2) := by
    have hpw : ∀ x, w x * ∑ k, Φ k x * (f k - μ_B) ^ 2 =
        w x * (F x - μ_B) ^ 2 + w x * ∑ k, Φ k x * (f k - F x) ^ 2 := fun x ↦ by
      have hcross : ∑ k, Φ k x * (f k - F x) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hΦ_sum x, one_mul]
        simp [F, smoothGridInterp_def, Φ]
      have hbv : ∑ k, Φ k x * (f k - μ_B) ^ 2 =
          (F x - μ_B) ^ 2 + ∑ k, Φ k x * (f k - F x) ^ 2 := by
        simp_rw [show ∀ k, Φ k x * (f k - μ_B) ^ 2 =
            Φ k x * (f k - F x) ^ 2 + 2 * (F x - μ_B) * (Φ k x * (f k - F x)) +
              (F x - μ_B) ^ 2 * Φ k x from fun _ ↦ by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, hΦ_sum x, mul_one]
        ring
      rw [hbv, mul_add]
    simp_rw [hpw]
    exact integral_add
      ((hw_cont.mul ((hF_cont.sub continuous_const).pow 2)).continuousOn.integrableOn_compact hBc)
      ((hw_cont.mul (continuous_sum_finset _ fun k _ ↦
        (hΦ_cont k).mul ((continuous_const.sub hF_cont).pow 2))).continuousOn.integrableOn_compact
        hBc)
  have hedge_intOn : ∀ i k, IntegrableOn (gridEdgeTerm L w f i k) B volume := fun i k ↦ by
    unfold gridEdgeTerm; split_ifs with h
    · have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
          (Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
            (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)).indicator (fun _ ↦ (1 : ℝ)) (x i) *
          ∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)) :=
        ((measurable_const.indicator measurableSet_Ico).comp
          (EuclideanSpace.proj i).continuous.measurable).mul
          (continuous_prod_finset _ fun j _ ↦
            (differentiable_centeredGridHat L N (k j)).continuous.comp
              (EuclideanSpace.proj j).continuous).measurable
      refine Integrable.const_mul (IntegrableOn.of_bound hBc.measure_lt_top
        hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)) _
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |(Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
          (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)).indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤
          1 := by
        by_cases hx : x i ∈ Set.Ico (-L + ((k i : ℝ) + 1 / 2) * δ)
            (-L + ((((k i : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) * δ)
        · rw [Set.indicator_of_mem hx]; norm_num
        · rw [Set.indicator_of_notMem hx]; norm_num
      have h2 : |∏ j ∈ Finset.univ.erase i, centeredGridHat L N (k j) (x j)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact finset_prod_le_one_real (Finset.univ.erase i) (fun _ _ ↦ abs_nonneg _)
          fun j _ ↦ abs_centeredGridHat_le_one L N (k j) (x j)
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · exact integrableOn_zero
  have hedge_integral : ∑ i : Fin m, ∑ k : Fin m → Fin N, ∫ x in B, gridEdgeTerm L w f i k x =
      δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f) := by
    rw [discreteGridDirichlet_def, ← mul_assoc ((∑ k, w_g k)),
      mul_inv_cancel₀ hZg_pos.ne', one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold gridEdgeTerm; split_ifs with h
    · rw [integral_const_mul, setIntegral_slab_prod hL i k h]; ring
    · simp
  have hterm1 : ∫ x in B, w x * (F x - μ_B) ^ 2 ≤
      C_P * C_osc * (9 / (4 * δ ^ 2)) *
        (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f)) := by
    have hvarB : ∫ x in B, w x * (F x - μ_B) ^ 2 =
        (∫ x in B, w x * F x ^ 2) - Z_B⁻¹ * (∫ x in B, w x * F x) ^ 2 := by
      simp_rw [show ∀ x, w x * (F x - μ_B) ^ 2 =
          w x * F x ^ 2 - 2 * μ_B * (w x * F x) + μ_B ^ 2 * w x from fun _ ↦ by ring]
      have h1 : IntegrableOn (fun x ↦ w x * F x ^ 2) B volume :=
        (hw_cont.mul (hF_cont.pow 2)).continuousOn.integrableOn_compact hBc
      have h2 : IntegrableOn (fun x ↦ w x * F x) B volume :=
        (hw_cont.mul hF_cont).continuousOn.integrableOn_compact hBc
      have h3 : IntegrableOn w B volume := hw_cont.continuousOn.integrableOn_compact hBc
      have h12 : IntegrableOn (fun x ↦ w x * F x ^ 2 - 2 * μ_B * (w x * F x)) B volume :=
        h1.sub (h2.const_mul _)
      rw [integral_add h12 (h3.const_mul _),
        integral_sub h1 (h2.const_mul _), integral_const_mul, integral_const_mul]
      change (∫ x in B, w x * F x ^ 2) - 2 * μ_B * (∫ x in B, w x * F x) + μ_B ^ 2 * Z_B = _
      simp only [μ_B]; field_simp [hZB_pos.ne']; ring
    have hvarB_le : ∫ x in B, w x * (F x - μ_B) ^ 2 ≤ C_P * ∫ x in B, w x * ‖gradient F x‖ ^ 2 := by
      rw [hvarB]
      have hP : (∫ x in B, w x * F x ^ 2) * Z_B - (∫ x in B, w x * F x) ^ 2 ≤
          C_P * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z_B :=
        hPoinc F hF_diff hgrad_cont (exists_bound_smoothGridInterp L f)
          (exists_bound_gradient_smoothGridInterp L f)
      have hmul := mul_le_mul_of_nonneg_right hP (inv_nonneg.mpr hZB_pos.le)
      have hL_eq : ((∫ x in B, w x * F x ^ 2) * Z_B - (∫ x in B, w x * F x) ^ 2) * Z_B⁻¹ =
          (∫ x in B, w x * F x ^ 2) - Z_B⁻¹ * (∫ x in B, w x * F x) ^ 2 := by
        field_simp [hZB_pos.ne']
      have hR_eq : C_P * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z_B * Z_B⁻¹ =
          C_P * ∫ x in B, w x * ‖gradient F x‖ ^ 2 := by field_simp [hZB_pos.ne']
      linarith
    have hgrad_le : ∫ x in B, w x * ‖gradient F x‖ ^ 2 ≤
        C_osc * (9 / (4 * δ ^ 2)) * (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f)) := by
      simp_rw [show ∀ x, w x * ‖gradient F x‖ ^ 2 =
          ∑ i : Fin m, w x * (smoothGridPartial L f i x) ^ 2 from fun x ↦ by
        rw [← Finset.mul_sum]; congr 1
        rw [gradient_smoothGridInterp, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]]
      rw [integral_sum_finset Finset.univ (f := fun i x ↦ w x * (smoothGridPartial L f i x) ^ 2)
          fun i _ ↦ (hw_cont.mul
            ((continuous_smoothGridPartial L f i).pow 2)).continuousOn.integrableOn_compact hBc,
        ← hedge_integral, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← integral_sum_finset Finset.univ (f := fun k x ↦ gridEdgeTerm L w f i k x)
          fun k _ ↦ hedge_intOn i k, ← integral_const_mul]
      exact setIntegral_mono_on
        ((hw_cont.mul
          ((continuous_smoothGridPartial L f i).pow 2)).continuousOn.integrableOn_compact hBc)
        ((integrable_sum_finset Finset.univ (f := fun k x ↦ gridEdgeTerm L w f i k x)
          fun k _ ↦ hedge_intOn i k).const_mul _)
        hBm fun x hx ↦ pointwise_partial_sq_le hN hL hCosc_pos.le hw_pos hosc f i hx
    calc ∫ x in B, w x * (F x - μ_B) ^ 2 ≤ C_P * ∫ x in B, w x * ‖gradient F x‖ ^ 2 := hvarB_le
      _ ≤ C_P * (C_osc * (9 / (4 * δ ^ 2)) *
            (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f))) :=
          mul_le_mul_of_nonneg_left hgrad_le hCP.le
      _ = _ := by ring
  have hterm2 : ∫ x in B, w x * ∑ k, Φ k x * (f k - F x) ^ 2 ≤
      C_osc * (1 / 4 : ℝ) * (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f)) := by
    have hes_pw : ∀ x ∈ B, w x * ∑ k, Φ k x * (f k - F x) ^ 2 ≤
          ∑ i : Fin m, C_osc * (1 / 4 : ℝ) * ∑ k, gridEdgeTerm L w f i k x := fun x hx ↦ by
      have hes := efronStein_fin_pi (fun i j ↦ centeredGridHat L N j (x i))
        (fun i j ↦ centeredGridHat_nonneg hL j (x i))
        (fun i ↦ sum_centeredGridHat_eq_one L hN_pos (x i)) f
      have h1 : w x * ∑ k, Φ k x * (f k - F x) ^ 2 ≤
          ∑ i : Fin m, w x * ((1 / 2 : ℝ) * ∑ k, Φ k x *
            ∑ b : Fin N, centeredGridHat L N b (x i) * (f k - f (Function.update k i b)) ^ 2) := by
        rw [← Finset.mul_sum, show F x = ∑ k, Φ k x * f k from smoothGridInterp_def L f x]
        exact mul_le_mul_of_nonneg_left hes (hw_pos x).le
      exact h1.trans (Finset.sum_le_sum fun i _ ↦
        pointwise_efronStein_term_le hN hL hCosc_pos.le hw_pos hosc f i hx)
    have hRHS_int : IntegrableOn
        (fun x ↦ ∑ i : Fin m, C_osc * (1 / 4 : ℝ) * ∑ k, gridEdgeTerm L w f i k x) B volume :=
      integrable_sum_finset Finset.univ
        (f := fun i x ↦ C_osc * (1 / 4 : ℝ) * ∑ k, gridEdgeTerm L w f i k x)
        fun i _ ↦ (integrable_sum_finset Finset.univ (f := fun k x ↦ gridEdgeTerm L w f i k x)
          fun k _ ↦ hedge_intOn i k).const_mul _
    calc ∫ x in B, w x * ∑ k, Φ k x * (f k - F x) ^ 2
        ≤ ∫ x in B, ∑ i : Fin m, C_osc * (1 / 4 : ℝ) * ∑ k, gridEdgeTerm L w f i k x :=
          setIntegral_mono_on
            ((hw_cont.mul (continuous_sum_finset _ fun k _ ↦
              (hΦ_cont k).mul
                ((continuous_const.sub hF_cont).pow 2))).continuousOn.integrableOn_compact hBc)
            hRHS_int hBm hes_pw
      _ = ∑ i : Fin m, C_osc * (1 / 4 : ℝ) * ∑ k, ∫ x in B, gridEdgeTerm L w f i k x := by
            rw [integral_sum_finset Finset.univ
              (f := fun i x ↦ C_osc * (1 / 4 : ℝ) * ∑ k, gridEdgeTerm L w f i k x)
              fun i _ ↦ (integrable_sum_finset Finset.univ (f := fun k x ↦ gridEdgeTerm L w f i k x)
                fun k _ ↦ hedge_intOn i k).const_mul _]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [integral_const_mul, integral_sum_finset Finset.univ
                (f := fun k x ↦ gridEdgeTerm L w f i k x) fun k _ ↦ hedge_intOn i k]
      _ = C_osc * (1 / 4 : ℝ) * (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f)) := by
            rw [← Finset.mul_sum, hedge_integral]
  have hcomb : δ ^ m * ∑ k, w_g k * (f k - μ_B) ^ 2 ≤
      C_osc * (C_P * C_osc * (9 / (4 * δ ^ 2)) + C_osc * (1 / 4 : ℝ)) *
        (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f)) := by
    have hsum12 : ∫ x in B, w x * ∑ k, Φ k x * (f k - μ_B) ^ 2 ≤
        (C_P * C_osc * (9 / (4 * δ ^ 2)) + C_osc * (1 / 4 : ℝ)) *
          (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f)) := by rw [hdecomp]; linarith
    calc δ ^ m * ∑ k, w_g k * (f k - μ_B) ^ 2
        ≤ C_osc * ∫ x in B, w x * ∑ k, Φ k x * (f k - μ_B) ^ 2 := hstep1
      _ ≤ C_osc * ((C_P * C_osc * (9 / (4 * δ ^ 2)) + C_osc * (1 / 4 : ℝ)) *
            (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f))) :=
          mul_le_mul_of_nonneg_left hsum12 hCosc_pos.le
      _ = _ := by ring
  have hcancel : (∑ k, w_g k)⁻¹ * ∑ k, w_g k * (f k - μ_B) ^ 2 ≤
      C_osc ^ 2 * (9 * C_P / (4 * δ ^ 2) + 1 / 4) * discreteGridDirichlet w_g f := by
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (inv_nonneg.mpr hZg_pos.le) (inv_nonneg.mpr hδm.le))
    have hL_eq : (∑ k, w_g k)⁻¹ * (δ ^ m)⁻¹ * (δ ^ m * ∑ k, w_g k * (f k - μ_B) ^ 2) =
        (∑ k, w_g k)⁻¹ * ∑ k, w_g k * (f k - μ_B) ^ 2 := by field_simp [hδm.ne', hZg_pos.ne']
    have hR_eq : (∑ k, w_g k)⁻¹ * (δ ^ m)⁻¹ *
          (C_osc * (C_P * C_osc * (9 / (4 * δ ^ 2)) + C_osc * (1 / 4 : ℝ)) *
            (δ ^ m * ((∑ k, w_g k) * discreteGridDirichlet w_g f))) =
        C_osc ^ 2 * (9 * C_P / (4 * δ ^ 2) + 1 / 4) * discreteGridDirichlet w_g f := by
      field_simp [hδm.ne', hZg_pos.ne']
    linarith
  exact (discreteGridVar_le_sum_sq_sub hZg_pos f μ_B).trans hcancel

/-- Discrete grid Poincaré inequality for a `κ`-strongly convex potential `V` on `[-L, L]^m`,
combining `box_poincare_of_strongConvexOn` and `discreteGridPoincare_of_boxPoincare`. -/
theorem discreteGridPoincare_of_strongConvexOn {m N : ℕ} (hN : 2 ≤ N)
    {L κ C_osc : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hCosc : 1 ≤ C_osc)
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : StrongConvexOn Set.univ κ V)
    (hosc : ∀ (k : Fin m → Fin N) (x : EuclideanSpace ℝ (Fin m)),
      (∀ i, x i ∈ Set.Icc (-L) L) →
      (∀ i, |x i - (-L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))| ≤ 2 * L / (N : ℝ)) →
      C_osc⁻¹ * Real.exp (-V (WithLp.toLp 2 fun i ↦
          -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))) ≤ Real.exp (-V x) ∧
        Real.exp (-V x) ≤ C_osc * Real.exp (-V (WithLp.toLp 2 fun i ↦
          -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))))
    (f : (Fin m → Fin N) → ℝ) :
    let w_g : (Fin m → Fin N) → ℝ := fun k ↦
      Real.exp (-V (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ))))
    discreteGridVar w_g f ≤
      C_osc ^ 2 * (9 * κ⁻¹ / (4 * (2 * L / (N : ℝ)) ^ 2) + 1 / 4) *
        discreteGridDirichlet w_g f :=
  discreteGridPoincare_of_boxPoincare hN hL (inv_pos.mpr hκ) hCosc
    (w := fun x ↦ Real.exp (-V x))
    (Real.continuous_exp.comp (strongConvexOn_continuous hκ.le hV).neg)
    (fun _ ↦ Real.exp_pos _)
    hosc
    (fun _ hF _ hF_bdd hgrad_bdd ↦ box_poincare_of_strongConvexOn hκ hV hF hF_bdd hgrad_bdd)
    f

end MeasureTheory

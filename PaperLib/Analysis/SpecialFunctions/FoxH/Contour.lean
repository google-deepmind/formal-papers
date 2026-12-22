module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Mellin--Barnes Fox $H$-Function, Vertical Stirling Decay, and Contour Independence

This module constructs the Mellin--Barnes Fox $H$-function $H_{p,q}^{m,l}[z]$ and establishes its
vertical-strip holomorphy, uniform vertical Stirling decay, moment integrability, Cauchy contour
independence, and sector-angle sharpness benchmarks:

1. **Pole-separation strip, angular index, and canonical abscissa**:
   `Real.foxHStrip`, `Real.foxHOmega`, and `Real.foxHAbscissa`, together with openness, convexity,
   canonical midpoint/margin membership when nonempty, unbounded-below witnesses when $l = 0$,
   unbounded-above witnesses when $m = 0$, and block-preserving permutation invariance.
2. **Mellin--Barnes kernel and vertical-line contour integral**:
   `Complex.foxHTheta`, `Complex.foxHContour`, and `Complex.foxHAuto`, global reciprocal-Gamma
   factorization, holomorphy of `Complex.foxHTheta` on $\{s : \mathrm{Re}(s) \in \mathcal{I}\}$,
   and block-preserving permutation invariance.
3. **Uniform vertical Stirling decay, moment integrability, and contour independence**:
   `Complex.exists_foxHTheta_vertical_decay`, `Complex.exists_foxHTheta_global_exp_bound`,
   `Complex.exists_integrable_bound_foxHTheta_strip`,
   `Complex.integrable_foxHTheta_mul_cpow_mul_pow`, `Complex.foxHContour_eq_of_mem_foxHStrip`,
   and `Complex.foxH_eq_foxHContour`, plus explicit positive/negative strip and sector witnesses.

## Main declarations

* `Real.foxHStrip`, `Real.foxHStrip_def`, `Real.mem_foxHStrip_iff`, `Real.isOpen_foxHStrip`,
  `Real.convex_foxHStrip`, `Real.Icc_subset_foxHStrip`, `Real.uIcc_subset_foxHStrip`
* `Real.exists_lt_mem_foxHStrip_of_zero_left`, `Real.foxHStrip_nonempty_of_zero_left`,
  `Real.exists_gt_mem_foxHStrip_of_zero_right`, `Real.foxHStrip_nonempty_of_zero_right`
* `Real.foxHOmega`, `Real.foxHOmega_def`, `Real.foxHOmega_zero_left`, `Real.foxHOmega_swap`,
  `Real.foxHOmega_const_mul`
* `Real.foxHAbscissa`, `Real.foxHAbscissa_def`, `Real.foxHAbscissa_mem_foxHStrip`
* `Complex.foxHTheta`, `Complex.foxHTheta_def`, `Complex.foxHTheta_eq_prod_mul_inv`,
  `Complex.foxHContour`, `Complex.foxHContour_def`, `Complex.foxHAuto`, `Complex.foxHAuto_def`
* `Real.foxHStrip_comp_perm`, `Real.foxHOmega_comp_perm`, `Real.foxHAbscissa_comp_perm`,
  `Complex.foxHTheta_comp_perm`, `Complex.foxHContour_comp_perm`, `Complex.foxH_comp_perm`
* `Complex.differentiableAt_foxHTheta`, `Complex.differentiableOn_foxHTheta`,
  `Complex.continuousOn_foxHTheta`
* `Complex.exists_foxHTheta_vertical_decay`, `Complex.exists_foxHTheta_global_exp_bound`,
  `Complex.exists_integrable_bound_foxHTheta_strip`,
  `Complex.integrable_foxHTheta_mul_cpow_mul_pow`, `Complex.integrable_foxHTheta_mul_cpow`
* `Complex.foxHContour_eq_of_mem_foxHStrip`, `Complex.foxH_eq_foxHContour`
* `Real.foxHStrip_benchmark_nonempty`, `Real.foxHStrip_benchmark_empty`,
  `Complex.foxH_benchmark_one_ne_zero`, `Complex.not_integrable_foxHTheta_exp_neg_one`
-/

public section

open Filter Set MeasureTheory
open scoped Real Topology Interval ComplexConjugate

namespace Real

/-- Pole-separation interval $\mathcal{I} \subseteq \mathbb{R}$ for $H_{p,q}^{m,l}$, separating the
left poles of $\Gamma(1 - a_i + \alpha_i s)$ ($i < l$) from the right poles of
$\Gamma(b_j - \beta_j s)$ ($j < m$). -/
def foxHStrip (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) : Set ℝ :=
  {γ : ℝ | (∀ i : Fin p, i.val < l → (a i).re - 1 < α i * γ) ∧
    (∀ j : Fin q, j.val < m → β j * γ < (b j).re)}

/-- Definitional unfolding of `Real.foxHStrip`. -/
theorem foxHStrip_def (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHStrip m l p q a α b β =
      {γ : ℝ | (∀ i : Fin p, i.val < l → (a i).re - 1 < α i * γ) ∧
        (∀ j : Fin q, j.val < m → β j * γ < (b j).re)} := by rfl

@[simp, grind =]
theorem mem_foxHStrip_iff {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {γ : ℝ} :
    γ ∈ foxHStrip m l p q a α b β ↔
      (∀ i : Fin p, i.val < l → (a i).re - 1 < α i * γ) ∧
        (∀ j : Fin q, j.val < m → β j * γ < (b j).re) := by rfl

/-- When both $m = 0$ and $l = 0$, the pole-separation strip equals `Set.univ`. -/
@[simp, grind =]
theorem foxHStrip_zero_zero (p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHStrip 0 0 p q a α b β = Set.univ := by ext γ; simp

/-- The pole-separation set `Real.foxHStrip` is open in $\mathbb{R}$. -/
theorem isOpen_foxHStrip (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    IsOpen (foxHStrip m l p q a α b β) := by
  have heq : foxHStrip m l p q a α b β =
      (⋂ i : Fin p, if i.val < l then {γ : ℝ | (a i).re - 1 < α i * γ} else Set.univ) ∩
      (⋂ j : Fin q, if j.val < m then {γ : ℝ | β j * γ < (b j).re} else Set.univ) := by
    ext γ; simp only [foxHStrip_def, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by split_ifs with hi; exacts [h1 i hi, trivial],
        fun j ↦ by split_ifs with hj; exacts [h2 j hj, trivial]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ by simpa [hi] using h1 i, fun j hj ↦ by simpa [hj] using h2 j⟩⟩
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_iInter_of_finite fun j ↦ ?_)
  · split_ifs; exacts [isOpen_lt continuous_const (continuous_const.mul continuous_id), isOpen_univ]
  · split_ifs; exacts [isOpen_lt (continuous_const.mul continuous_id) continuous_const, isOpen_univ]

/-- The pole-separation set `Real.foxHStrip` is convex in $\mathbb{R}$. -/
theorem convex_foxHStrip (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    Convex ℝ (foxHStrip m l p q a α b β) := by
  intro γ₁ hγ₁ γ₂ hγ₂ u v hu hv huv
  rw [mem_foxHStrip_iff] at hγ₁ hγ₂ ⊢
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simpa
  · refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · calc (a i).re - 1 = u * ((a i).re - 1) + v * ((a i).re - 1) := by
            rw [← add_mul, huv, one_mul]
        _ < u * (α i * γ₁) + v * (α i * γ₂) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hγ₁.1 i hi) hu_pos)
              (mul_le_mul_of_nonneg_left (hγ₂.1 i hi).le hv)
        _ = α i * (u • γ₁ + v • γ₂) := by simp [smul_eq_mul]; ring
    · calc β j * (u • γ₁ + v • γ₂) = u * (β j * γ₁) + v * (β j * γ₂) := by
            simp [smul_eq_mul]; ring
        _ < u * (b j).re + v * (b j).re :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hγ₁.2 j hj) hu_pos)
              (mul_le_mul_of_nonneg_left (hγ₂.2 j hj).le hv)
        _ = (b j).re := by rw [← add_mul, huv, one_mul]

/-- Any closed interval whose endpoints lie in `Real.foxHStrip` is contained in
`Real.foxHStrip`. -/
theorem Icc_subset_foxHStrip {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ foxHStrip m l p q a α b β) (hγ₂ : γ₂ ∈ foxHStrip m l p q a α b β) :
    Set.Icc γ₁ γ₂ ⊆ foxHStrip m l p q a α b β := by
  rcases lt_or_ge γ₂ γ₁ with hlt | hle
  · rw [Set.Icc_eq_empty_of_lt hlt]; exact Set.empty_subset _
  · rw [← segment_eq_Icc hle]; exact (convex_foxHStrip m l p q a α b β).segment_subset hγ₁ hγ₂

/-- Any unordered closed interval `[[γ₁, γ₂]]` with endpoints in `Real.foxHStrip` is contained in
`Real.foxHStrip`. -/
theorem uIcc_subset_foxHStrip {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ foxHStrip m l p q a α b β) (hγ₂ : γ₂ ∈ foxHStrip m l p q a α b β) :
    [[γ₁, γ₂]] ⊆ foxHStrip m l p q a α b β := by
  have hmin : min γ₁ γ₂ ∈ foxHStrip m l p q a α b β := by
    rcases min_choice γ₁ γ₂ with h | h <;> rwa [h]
  have hmax : max γ₁ γ₂ ∈ foxHStrip m l p q a α b β := by
    rcases max_choice γ₁ γ₂ with h | h <;> rwa [h]
  exact Icc_subset_foxHStrip hmin hmax

/-- Angular decay index $\omega = \sum_{i < l} \alpha_i - \sum_{i \ge l} \alpha_i +
\sum_{j < m} \beta_j - \sum_{j \ge m} \beta_j$ governing sectorial decay of the Fox $H$-kernel. -/
def foxHOmega (m l p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l), α i) -
  (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val), α i) +
  (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), β j) -
  (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), β j)

/-- Definitional unfolding of `Real.foxHOmega`. -/
theorem foxHOmega_def (m l p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    foxHOmega m l p q α β =
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l), α i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val), α i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), β j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), β j) := by rfl

/-- When $l = 0$, $\omega = \sum_{j < m} \beta_j - \sum_{j \ge m} \beta_j - \sum_i \alpha_i$. -/
theorem foxHOmega_zero_left (m p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    foxHOmega m 0 p q α β =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), β j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), β j) - ∑ i : Fin p, α i := by
  rw [foxHOmega_def]
  simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_le, Finset.filter_true]
  ring

/-- Symmetry of `Real.foxHOmega` under exchanging $(m, q, \beta)$ with $(l, p, \alpha)$. -/
theorem foxHOmega_swap (m l p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    foxHOmega l m q p β α = foxHOmega m l p q α β := by rw [foxHOmega_def, foxHOmega_def]; ring

/-- Homogeneous scaling of `Real.foxHOmega` under multiplying all $\alpha_i, \beta_j$ by $k$. -/
theorem foxHOmega_const_mul (m l p q : ℕ) (k : ℝ) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    foxHOmega m l p q (fun i ↦ k * α i) (fun j ↦ k * β j) = k * foxHOmega m l p q α β := by
  simp only [foxHOmega_def, ← Finset.mul_sum]; ring

/-- Constructive canonical midpoint/margin abscissa $\gamma_0$ for `Real.foxHStrip`. -/
noncomputable def foxHAbscissa (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) : ℝ :=
  let Lset : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ i.val < l)
  let Uset : Finset (Fin q) := Finset.univ.filter (fun j : Fin q ↦ j.val < m)
  if hL : Lset.Nonempty then
    if hU : Uset.Nonempty then
      (Lset.sup' hL (fun i ↦ ((a i).re - 1) / α i) +
        Uset.inf' hU (fun j ↦ (b j).re / β j)) / 2
    else
      Lset.sup' hL (fun i ↦ ((a i).re - 1) / α i) + 1
  else
    if hU : Uset.Nonempty then
      Uset.inf' hU (fun j ↦ (b j).re / β j) - 1
    else
      0

/-- Definitional unfolding of `Real.foxHAbscissa`. -/
theorem foxHAbscissa_def (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHAbscissa m l p q a α b β =
      let Lset : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ i.val < l)
      let Uset : Finset (Fin q) := Finset.univ.filter (fun j : Fin q ↦ j.val < m)
      if hL : Lset.Nonempty then
        if hU : Uset.Nonempty then
          (Lset.sup' hL (fun i ↦ ((a i).re - 1) / α i) +
            Uset.inf' hU (fun j ↦ (b j).re / β j)) / 2
        else
          Lset.sup' hL (fun i ↦ ((a i).re - 1) / α i) + 1
      else
        if hU : Uset.Nonempty then
          Uset.inf' hU (fun j ↦ (b j).re / β j) - 1
        else
          0 := by rfl

/-- When $m = 0$ and $l = 0$, the canonical abscissa is $0$. -/
@[simp, grind =]
theorem foxHAbscissa_zero_zero (p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHAbscissa 0 0 p q a α b β = 0 := by simp [foxHAbscissa_def]

/-- Whenever $\alpha_i > 0$, $\beta_j > 0$, and `Real.foxHStrip` is nonempty, `Real.foxHAbscissa`
belongs to `Real.foxHStrip`. -/
theorem foxHAbscissa_mem_foxHStrip {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hne : (foxHStrip m l p q a α b β).Nonempty) :
    foxHAbscissa m l p q a α b β ∈ foxHStrip m l p q a α b β := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  rw [mem_foxHStrip_iff] at hγ₀ ⊢
  rw [foxHAbscissa_def]; dsimp only
  split_ifs with hL hU hU'
  · set L₀ := (Finset.univ.filter (fun i : Fin p ↦ i.val < l)).sup' hL
      (fun i ↦ ((a i).re - 1) / α i)
    set U₀ := (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).inf' hU (fun j ↦ (b j).re / β j)
    have hL_lt : L₀ < γ₀ := (Finset.sup'_lt_iff hL).mpr fun i hi ↦
      (div_lt_iff₀ (hα i)).mpr (by linarith [hγ₀.1 i (Finset.mem_filter.mp hi).2])
    have hU_gt : γ₀ < U₀ := (Finset.lt_inf'_iff hU).mpr fun j hj ↦
      (lt_div_iff₀ (hβ j)).mpr (by linarith [hγ₀.2 j (Finset.mem_filter.mp hj).2])
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have him : i ∈ Finset.univ.filter (fun k : Fin p ↦ k.val < l) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : ((a i).re - 1) / α i ≤ L₀ := Finset.le_sup' (f := fun k ↦ ((a k).re - 1) / α k) him
      have hlt : ((a i).re - 1) / α i < (L₀ + U₀) / 2 := lt_of_le_of_lt hle (by linarith)
      have hmul := (div_lt_iff₀ (hα i)).mp hlt; linarith
    · have hjm : j ∈ Finset.univ.filter (fun k : Fin q ↦ k.val < m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hge : U₀ ≤ (b j).re / β j := Finset.inf'_le (f := fun k ↦ (b k).re / β k) hjm
      have hlt : (L₀ + U₀) / 2 < (b j).re / β j := lt_of_lt_of_le (by linarith) hge
      have hmul := (lt_div_iff₀ (hβ j)).mp hlt; linarith
  · set L₀ := (Finset.univ.filter (fun i : Fin p ↦ i.val < l)).sup' hL
      (fun i ↦ ((a i).re - 1) / α i)
    refine ⟨fun i hi ↦ ?_, fun j hj ↦
      absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hU⟩
    have him : i ∈ Finset.univ.filter (fun k : Fin p ↦ k.val < l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hle : ((a i).re - 1) / α i ≤ L₀ := Finset.le_sup' (f := fun k ↦ ((a k).re - 1) / α k) him
    have hmul := (div_lt_iff₀ (hα i)).mp (lt_of_le_of_lt hle (lt_add_one L₀)); linarith
  · set U₀ := (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).inf' hU' (fun j ↦ (b j).re / β j)
    refine ⟨fun i hi ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hL, fun j hj ↦ ?_⟩
    have hjm : j ∈ Finset.univ.filter (fun k : Fin q ↦ k.val < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hge : U₀ ≤ (b j).re / β j := Finset.inf'_le (f := fun k ↦ (b k).re / β k) hjm
    have hmul := (lt_div_iff₀ (hβ j)).mp (lt_of_lt_of_le (sub_one_lt U₀) hge); linarith
  · exact ⟨fun i hi ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hL,
      fun j hj ↦ absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hU'⟩

/-- When $l = 0$ and $\beta_j > 0$, `Real.foxHStrip` contains elements below any bound $B$. -/
theorem exists_lt_mem_foxHStrip_of_zero_left {m p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hβ : ∀ j, 0 < β j) (B : ℝ) :
    ∃ γ ∈ foxHStrip m 0 p q a α b β, γ < B := by
  let Uset : Finset (Fin q) := Finset.univ.filter (fun j : Fin q ↦ j.val < m)
  by_cases hU : Uset.Nonempty
  · let u₀ : ℝ := Uset.inf' hU (fun j ↦ (b j).re / β j)
    refine ⟨min B u₀ - 1, ?_, by linarith [min_le_left B u₀]⟩
    rw [mem_foxHStrip_iff]
    refine ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun j hj ↦ ?_⟩
    have hjm : j ∈ Uset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hge : u₀ ≤ (b j).re / β j := Finset.inf'_le (f := fun k ↦ (b k).re / β k) hjm
    have hlt : min B u₀ - 1 < (b j).re / β j :=
      lt_of_lt_of_le (by linarith [min_le_right B u₀]) hge
    have hmul := (lt_div_iff₀ (hβ j)).mp hlt; linarith
  · exact ⟨B - 1, ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun j hj ↦ absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hU⟩, by linarith⟩

/-- When $l = 0$ and $\beta_j > 0$, `Real.foxHStrip` is nonempty. -/
theorem foxHStrip_nonempty_of_zero_left {m p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hβ : ∀ j, 0 < β j) :
    (foxHStrip m 0 p q a α b β).Nonempty :=
  let ⟨γ, hγ, _⟩ := exists_lt_mem_foxHStrip_of_zero_left a α b hβ 0; ⟨γ, hγ⟩

/-- When $m = 0$ and $\alpha_i > 0$, `Real.foxHStrip` contains elements above any bound $B$. -/
theorem exists_gt_mem_foxHStrip_of_zero_right {l p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (b : Fin q → ℂ) (β : Fin q → ℝ) (hα : ∀ i, 0 < α i) (B : ℝ) :
    ∃ γ ∈ foxHStrip 0 l p q a α b β, B < γ := by
  let Lset : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ i.val < l)
  by_cases hL : Lset.Nonempty
  · let l₀ : ℝ := Lset.sup' hL (fun i ↦ ((a i).re - 1) / α i)
    refine ⟨max B l₀ + 1, ?_, by linarith [le_max_left B l₀]⟩
    rw [mem_foxHStrip_iff]
    refine ⟨fun i hi ↦ ?_, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    have him : i ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hle : ((a i).re - 1) / α i ≤ l₀ := Finset.le_sup' (f := fun k ↦ ((a k).re - 1) / α k) him
    have hlt : ((a i).re - 1) / α i < max B l₀ + 1 :=
      lt_of_le_of_lt hle (by linarith [le_max_right B l₀])
    have hmul := (div_lt_iff₀ (hα i)).mp hlt; linarith
  · exact ⟨B + 1, ⟨fun i hi ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hL,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩, by linarith⟩

/-- When $m = 0$ and $\alpha_i > 0$, `Real.foxHStrip` is nonempty. -/
theorem foxHStrip_nonempty_of_zero_right {l p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (b : Fin q → ℂ) (β : Fin q → ℝ) (hα : ∀ i, 0 < α i) :
    (foxHStrip 0 l p q a α b β).Nonempty :=
  let ⟨γ, hγ, _⟩ := exists_gt_mem_foxHStrip_of_zero_right a b β hα 0; ⟨γ, hγ⟩

private lemma finset_sup'_comp_perm {n r : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i : Fin n, (σ i).val < r ↔ i.val < r)
    (hS : (Finset.univ.filter (fun i : Fin n ↦ i.val < r)).Nonempty) (g : Fin n → ℝ) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < r)).sup' hS (g ∘ σ) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < r)).sup' hS g := by
  refine le_antisymm (Finset.sup'_le hS _ fun i hi ↦ ?_) (Finset.sup'_le hS _ fun i hi ↦ ?_)
  · exact Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hσ i).mpr (Finset.mem_filter.mp hi).2⟩)
  · refine (Finset.le_sup'_iff hS).mpr ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by simp⟩
    have h := hσ (σ.symm i); rw [Equiv.apply_symm_apply] at h
    exact h.mp (Finset.mem_filter.mp hi).2

private lemma finset_inf'_comp_perm {n r : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i : Fin n, (σ i).val < r ↔ i.val < r)
    (hS : (Finset.univ.filter (fun i : Fin n ↦ i.val < r)).Nonempty) (g : Fin n → ℝ) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < r)).inf' hS (g ∘ σ) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < r)).inf' hS g := by
  refine le_antisymm (Finset.le_inf' hS _ fun i hi ↦ ?_) (Finset.le_inf' hS _ fun i hi ↦ ?_)
  · refine (Finset.inf'_le_iff hS).mpr ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by simp⟩
    have h := hσ (σ.symm i); rw [Equiv.apply_symm_apply] at h
    exact h.mp (Finset.mem_filter.mp hi).2
  · exact Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hσ i).mpr (Finset.mem_filter.mp hi).2⟩)

/-- Invariance of `Real.foxHStrip` under block-preserving permutations of $\mathrm{Fin}\, p$ and
$\mathrm{Fin}\, q$. -/
theorem foxHStrip_comp_perm {m l p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ)
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l) (hσq : ∀ j : Fin q, (σq j).val < m ↔
      j.val < m) :
    foxHStrip m l p q (a ∘ σp) (α ∘ σp) (b ∘ σq) (β ∘ σq) = foxHStrip m l p q a α b β := by
  ext γ; simp only [mem_foxHStrip_iff, Function.comp_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 (σp i) ((hσp i).mpr hi), fun j hj ↦ h2 (σq j) ((hσq j).mpr hj)⟩⟩
  · have e := hσp (σp.symm i); rw [Equiv.apply_symm_apply] at e
    simpa using h1 (σp.symm i) (e.mp hi)
  · have e := hσq (σq.symm j); rw [Equiv.apply_symm_apply] at e
    simpa using h2 (σq.symm j) (e.mp hj)

/-- Invariance of `Real.foxHOmega` under block-preserving permutations of $\mathrm{Fin}\, p$ and
$\mathrm{Fin}\, q$. -/
theorem foxHOmega_comp_perm {m l p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l) (hσq : ∀ j : Fin q, (σq j).val < m ↔
      j.val < m) :
    foxHOmega m l p q (α ∘ σp) (β ∘ σq) = foxHOmega m l p q α β := by
  rw [foxHOmega_def, foxHOmega_def]
  have hp1 := Finset.sum_equiv σp (s := Finset.univ.filter (fun i : Fin p ↦ i.val < l))
    (t := Finset.univ.filter (fun i : Fin p ↦ i.val < l)) (f := α ∘ σp) (g := α)
    (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσp i]) (by simp)
  have hp2 := Finset.sum_equiv σp (s := Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val))
    (t := Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val)) (f := α ∘ σp) (g := α)
    (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← not_lt, hσp i])
    (by simp)
  have hq1 := Finset.sum_equiv σq (s := Finset.univ.filter (fun j : Fin q ↦ j.val < m))
    (t := Finset.univ.filter (fun j : Fin q ↦ j.val < m)) (f := β ∘ σq) (g := β)
    (by intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσq j]) (by simp)
  have hq2 := Finset.sum_equiv σq (s := Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val))
    (t := Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val)) (f := β ∘ σq) (g := β)
    (by intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← not_lt, hσq j])
    (by simp)
  rw [hp1, hp2, hq1, hq2]

/-- Invariance of `Real.foxHAbscissa` under block-preserving permutations of $\mathrm{Fin}\, p$
and $\mathrm{Fin}\, q$. -/
theorem foxHAbscissa_comp_perm {m l p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ)
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l) (hσq : ∀ j : Fin q, (σq j).val < m ↔
      j.val < m) :
    foxHAbscissa m l p q (a ∘ σp) (α ∘ σp) (b ∘ σq) (β ∘ σq) = foxHAbscissa m l p q a α b β := by
  simp only [foxHAbscissa_def]; split_ifs with hL hU hU'
  · simpa only [Function.comp_def] using congrArg₂ (fun x y ↦ (x + y) / 2)
      (finset_sup'_comp_perm hσp hL fun i ↦ ((a i).re - 1) / α i)
      (finset_inf'_comp_perm hσq hU fun j ↦ (b j).re / β j)
  · simpa only [Function.comp_def] using
      congrArg (· + 1) (finset_sup'_comp_perm hσp hL fun i ↦ ((a i).re - 1) / α i)
  · simpa only [Function.comp_def] using
      congrArg (· - 1) (finset_inf'_comp_perm hσq hU' fun j ↦ (b j).re / β j)
  · rfl

end Real

namespace Complex

/-- Mellin--Barnes kernel $\Theta(s)$ of the Fox $H$-function $H_{p,q}^{m,l}$. -/
noncomputable def foxHTheta (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
      Complex.Gamma (b j - (β j : ℂ) * s)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
      Complex.Gamma (1 - a i + (α i : ℂ) * s))) /
  ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val),
      Complex.Gamma (a i - (α i : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
      Complex.Gamma (1 - b j + (β j : ℂ) * s)))

/-- Definitional unfolding of `Complex.foxHTheta`. -/
theorem foxHTheta_def (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (s : ℂ) :
    foxHTheta m l p q a α b β s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (b j - (β j : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
          Complex.Gamma (1 - a i + (α i : ℂ) * s))) /
      ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val),
          Complex.Gamma (a i - (α i : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          Complex.Gamma (1 - b j + (β j : ℂ) * s))) := by rfl

/-- When $p = 0$ and $q = 0$, `Complex.foxHTheta` is identically $1$. -/
@[simp, grind =]
theorem foxHTheta_zero_zero (m l : ℕ) (a : Fin 0 → ℂ) (α : Fin 0 → ℝ)
    (b : Fin 0 → ℂ) (β : Fin 0 → ℝ) (s : ℂ) :
    foxHTheta m l 0 0 a α b β s = 1 := by simp [foxHTheta_def]

/-- Global factorization of `Complex.foxHTheta` into numerator Gamma factors and entire reciprocal
Gamma factors $w \mapsto \Gamma(w)^{-1}$. -/
theorem foxHTheta_eq_prod_mul_inv (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (s : ℂ) :
    foxHTheta m l p q a α b β s =
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
        Complex.Gamma (b j - (β j : ℂ) * s)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
        Complex.Gamma (1 - a i + (α i : ℂ) * s)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val),
        (Complex.Gamma (a i - (α i : ℂ) * s))⁻¹) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
        (Complex.Gamma (1 - b j + (β j : ℂ) * s))⁻¹) := by
  rw [foxHTheta_def, div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring

/-- Vertical-line Mellin--Barnes integral $H_{p,q}^{m,l}(z; \gamma) =
(2\pi)^{-1} \int_{-\infty}^{\infty} \Theta(\gamma + i t) z^{\gamma + i t}\, \mathrm{d}t$.
Evaluates to $0$ under Bochner totalization when the integrand is not integrable. -/
noncomputable def foxHContour (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (γ : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
      z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)

/-- Definitional unfolding of `Complex.foxHContour`. -/
theorem foxHContour_def (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (γ : ℝ) (z : ℂ) :
    foxHContour m l p q a α b β γ z =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
          z ^ ((γ : ℂ) + (t : ℂ) * Complex.I) := by rfl

/-- At $z = 0$, the integrand vanishes almost everywhere ($t \ne 0$), so `foxHContour` is $0$. -/
@[simp, grind =]
theorem foxHContour_zero (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (γ : ℝ) :
    foxHContour m l p q a α b β γ 0 = 0 := by
  rw [foxHContour_def]
  have hae : (fun t : ℝ ↦ foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
      (0 : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)) =ᵐ[volume] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
    have hs : (γ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦
      (Set.mem_compl_singleton_iff.mp ht) (by simpa using congrArg Complex.im h)
    simp [Complex.zero_cpow hs]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero, mul_zero]

/-- The Mellin--Barnes Fox $H$-function $H_{p,q}^{m,l}[z]$, evaluated along the canonical
midpoint/margin abscissa `Real.foxHAbscissa`. -/
noncomputable def foxHAuto (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) : ℂ :=
  foxHContour m l p q a α b β (Real.foxHAbscissa m l p q a α b β) z

/-- Definitional unfolding of `Complex.foxHAuto`. -/
theorem foxHAuto_def (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) :
    foxHAuto m l p q a α b β z =
      foxHContour m l p q a α b β (Real.foxHAbscissa m l p q a α b β) z := by rfl

/-- At $z = 0$, `Complex.foxHAuto` evaluates to $0$. -/
@[simp, grind =]
theorem foxHAuto_zero (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    foxHAuto m l p q a α b β 0 = 0 := by rw [foxHAuto_def, foxHContour_zero]

/-- Invariance of `Complex.foxHTheta` under block-preserving permutations of $\mathrm{Fin}\, p$
and $\mathrm{Fin}\, q$. -/
theorem foxHTheta_comp_perm {m l p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ)
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l) (hσq : ∀ j : Fin q, (σq j).val < m ↔ j.val < m)
    (s : ℂ) :
    foxHTheta m l p q (a ∘ σp) (α ∘ σp) (b ∘ σq) (β ∘ σq) s =
      foxHTheta m l p q a α b β s := by
  rw [foxHTheta_def, foxHTheta_def]
  have hq1 : ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
        Complex.Gamma (b (σq j) - (β (σq j) : ℂ) * s) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
        Complex.Gamma (b j - (β j : ℂ) * s) :=
    Finset.prod_equiv σq (by intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hσq j]) (by simp)
  have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
        Complex.Gamma (1 - a (σp i) + (α (σp i) : ℂ) * s) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
        Complex.Gamma (1 - a i + (α i : ℂ) * s) :=
    Finset.prod_equiv σp (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hσp i]) (by simp)
  have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val),
        Complex.Gamma (a (σp i) - (α (σp i) : ℂ) * s) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val),
        Complex.Gamma (a i - (α i : ℂ) * s) :=
    Finset.prod_equiv σp (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← not_lt, hσp i]) (by simp)
  have hq2 : ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
        Complex.Gamma (1 - b (σq j) + (β (σq j) : ℂ) * s) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
        Complex.Gamma (1 - b j + (β j : ℂ) * s) :=
    Finset.prod_equiv σq (by intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← not_lt, hσq j]) (by simp)
  simp only [Function.comp_apply, hq1, hp1, hp2, hq2]

/-- Invariance of `Complex.foxHContour` under block-preserving permutations of $\mathrm{Fin}\, p$
and $\mathrm{Fin}\, q$. -/
theorem foxHContour_comp_perm {m l p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ)
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l) (hσq : ∀ j : Fin q, (σq j).val < m ↔ j.val < m)
    (γ : ℝ) (z : ℂ) :
    foxHContour m l p q (a ∘ σp) (α ∘ σp) (b ∘ σq) (β ∘ σq) γ z =
      foxHContour m l p q a α b β γ z := by
  simp only [foxHContour_def, foxHTheta_comp_perm a α b β hσp hσq]

/-- Invariance of `Complex.foxHAuto` under block-preserving permutations of $\mathrm{Fin}\, p$ and
$\mathrm{Fin}\, q$. -/
theorem foxH_comp_perm {m l p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ)
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (hσp : ∀ i : Fin p, (σp i).val < l ↔ i.val < l) (hσq : ∀ j : Fin q, (σq j).val < m ↔ j.val < m)
    (z : ℂ) :
    foxHAuto m l p q (a ∘ σp) (α ∘ σp) (b ∘ σq) (β ∘ σq) z = foxHAuto m l p q a α b β z := by
  rw [foxHAuto_def, foxHAuto_def, Real.foxHAbscissa_comp_perm a α b β hσp hσq,
    foxHContour_comp_perm a α b β hσp hσq]

/-! ### Holomorphy, Vertical Stirling Decay, Moment Integrability, and Contour Shifting -/

private lemma differentiableAt_Gamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.Gamma w :=
  Complex.differentiableAt_Gamma w fun n hn ↦ by
    have hre : w.re = -(n : ℝ) := by simpa using congrArg Complex.re hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {s : ℂ}
    (hf : ∀ k ∈ S, DifferentiableAt ℂ (f k) s) :
    DifferentiableAt ℂ (fun z ↦ ∏ k ∈ S, f k z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k₀ t hk₀ ih =>
    have hmul := (hf k₀ (Finset.mem_insert_self k₀ t)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.mul_apply]; exact Finset.prod_insert hk₀)

/-- At every complex point $s$ with $\mathrm{Re}(s) \in \mathcal{I}$, `Complex.foxHTheta` is
complex differentiable. -/
theorem differentiableAt_foxHTheta {m l p q : ℕ} (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {s : ℂ}
    (hs : s.re ∈ Real.foxHStrip m l p q a α b β) :
    DifferentiableAt ℂ (foxHTheta m l p q a α b β) s := by
  rw [funext (foxHTheta_eq_prod_mul_inv m l p q a α b β), Real.mem_foxHStrip_iff] at *
  have h1 : DifferentiableAt ℂ (fun z ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
      Complex.Gamma (b j - (β j : ℂ) * z)) s :=
    differentiableAt_finset_prod _ _ fun j hj ↦ by
      have hre : 0 < (b j - (β j : ℂ) * s).re := by
        simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        linarith [hs.2 j (Finset.mem_filter.mp hj).2]
      exact (differentiableAt_Gamma_of_re_pos hre).comp s (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun z ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
      Complex.Gamma (1 - a i + (α i : ℂ) * z)) s :=
    differentiableAt_finset_prod _ _ fun i hi ↦ by
      have hre : 0 < (1 - a i + (α i : ℂ) * s).re := by
        simp only [add_re, sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        linarith [hs.1 i (Finset.mem_filter.mp hi).2]
      exact (differentiableAt_Gamma_of_re_pos hre).comp s (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun z ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val),
      (Complex.Gamma (a i - (α i : ℂ) * z))⁻¹) s :=
    differentiableAt_finset_prod _ _ fun _ _ ↦
      Complex.differentiable_one_div_Gamma.differentiableAt.comp s (by fun_prop)
  have h4 : DifferentiableAt ℂ (fun z ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
      (Complex.Gamma (1 - b j + (β j : ℂ) * z))⁻¹) s :=
    differentiableAt_finset_prod _ _ fun _ _ ↦
      Complex.differentiable_one_div_Gamma.differentiableAt.comp s (by fun_prop)
  exact ((h1.mul h2).mul h3).mul h4

/-- `Complex.foxHTheta` is holomorphic on $\{s : \mathrm{Re}(s) \in \mathcal{I}\}$. -/
theorem differentiableOn_foxHTheta (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    DifferentiableOn ℂ (foxHTheta m l p q a α b β)
      {s : ℂ | s.re ∈ Real.foxHStrip m l p q a α b β} :=
  fun _ hs ↦ (differentiableAt_foxHTheta a α b β hs).differentiableWithinAt

/-- Continuity of `Complex.foxHTheta` on $\{s : \mathrm{Re}(s) \in \mathcal{I}\}$. -/
theorem continuousOn_foxHTheta (m l p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    ContinuousOn (foxHTheta m l p q a α b β)
      {s : ℂ | s.re ∈ Real.foxHStrip m l p q a α b β} :=
  (differentiableOn_foxHTheta m l p q a α b β).continuousOn

private lemma affine_re_mem_Icc {u_re c γ₁ γ₂ γ : ℝ} (hγ : γ ∈ Set.Icc γ₁ γ₂) :
    u_re + c * γ ∈ Set.Icc (min (u_re + c * γ₁) (u_re + c * γ₂))
      (max (u_re + c * γ₁) (u_re + c * γ₂)) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (by nlinarith [hγ.1]),
      (by nlinarith [hγ.2] : u_re + c * γ ≤ u_re + c * γ₂).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith [hγ.2]),
      (by nlinarith [hγ.1] : u_re + c * γ ≤ u_re + c * γ₁).trans (le_max_left _ _)⟩

private lemma rpow_le_of_abs_le_on_scale {η K y t p : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (ht : 1 ≤ |t|) (hlo : η / 2 * |t| ≤ y) (hhi : y ≤ 2 * η * |t|) (hp : |p| ≤ K) :
    y ^ p ≤ max 1 (max ((2 * η) ^ K) ((2 / η) ^ K)) * |t| ^ K := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hlo
  have ht_pos : 0 < |t| := lt_of_lt_of_le one_pos ht
  have ⟨hp1, hp2⟩ := abs_le.mp hp
  rcases le_total 0 p with hp_nn | hp_np
  · have hy_pow : y ^ p ≤ (2 * η) ^ p * |t| ^ p := by
      rw [← Real.mul_rpow (by positivity) ht_pos.le]; exact Real.rpow_le_rpow hy_pos.le hhi hp_nn
    have hcoef : (2 * η) ^ p ≤ max 1 (max ((2 * η) ^ K) ((2 / η) ^ K)) := by
      rcases le_or_gt 1 (2 * η) with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hp2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (Real.rpow_le_one (by positivity) h1.le hp_nn).trans (le_max_left _ _)
    exact hy_pow.trans (mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le ht hp2)
      (by positivity) (by positivity))
  · have hy_pow : y ^ p ≤ (η / 2) ^ p * |t| ^ p := by
      rw [← Real.mul_rpow (by positivity) ht_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo hp_np
    have hinv : (η / 2) ^ p = (2 / η) ^ (-p) := by
      rw [show (2 / η : ℝ) = (η / 2)⁻¹ by field_simp,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
    have hcoef : (η / 2) ^ p ≤ max 1 (max ((2 * η) ^ K) ((2 / η) ^ K)) := by
      rw [hinv]
      rcases le_or_gt 1 (2 / η) with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (Real.rpow_le_one (by positivity) h1.le (by linarith)).trans (le_max_left _ _)
    exact hy_pow.trans (mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le ht (hp_np.trans hK))
      (by positivity) (by positivity))

private lemma exists_affine_Gamma_two_sided_bound (u : ℂ) {c : ℝ} (hc : c ≠ 0) (γ₁ γ₂ : ℝ) :
    ∃ C > 0, ∃ T₀ > 0, ∃ M : ℝ, ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖Complex.Gamma (u + (c : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * |t| ^ M * Real.exp (-(Real.pi * |c| / 2) * |t|) ∧
      ‖(Complex.Gamma (u + (c : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        C * |t| ^ M * Real.exp ((Real.pi * |c| / 2) * |t|) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  let a₀ : ℝ := min (u.re + c * γ₁) (u.re + c * γ₂)
  let a₁ : ℝ := max (u.re + c * γ₁) (u.re + c * γ₂)
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  let K : ℝ := max |a₀ - 1 / 2| |a₁ - 1 / 2|
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  let C_pow : ℝ := max 1 (max ((2 * |c|) ^ K) ((2 / |c|) ^ K))
  have hC_pow_pos : 0 < C_pow := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C_gam : ℝ := max c₂ c₁⁻¹
  have hC_gam_pos : 0 < C_gam := lt_max_of_lt_left hc₂
  let T₀ : ℝ := max 1 ((2 * |u.im| + 2) / |c|)
  refine ⟨C_gam * C_pow * Real.exp (Real.pi * |u.im| / 2), by positivity,
    T₀, lt_of_lt_of_le one_pos (le_max_left _ _), K, fun γ hγ t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have hct : 2 * |u.im| + 2 ≤ |c| * |t| := by
    have h := (div_le_iff₀ hc_pos).mp ((le_max_right 1 ((2 * |u.im| + 2) / |c|)).trans ht)
    rw [mul_comm |t| |c|] at h; exact h
  let a : ℝ := u.re + c * γ
  let y : ℝ := u.im + c * t
  have ha_mem : a ∈ Set.Icc a₀ a₁ := affine_re_mem_Icc hγ
  have hy_lo_diff : |c| * |t| - |u.im| ≤ |y| := by
    have htri := abs_sub_le (c * t) (-u.im) 0
    rw [sub_zero, sub_neg_eq_add, add_comm (c * t) u.im, sub_zero, abs_neg, abs_mul] at htri
    linarith
  have hy_hi_sum : |y| ≤ |c| * |t| + |u.im| := by
    have htri := abs_add_le u.im (c * t); rw [abs_mul] at htri; linarith
  have hy1 : 1 ≤ |y| := by linarith [abs_nonneg u.im]
  have hy_pos : 0 < |y| := lt_of_lt_of_le one_pos hy1
  have hy_lo : |c| / 2 * |t| ≤ |y| := by linarith [abs_nonneg u.im]
  have hy_hi : |y| ≤ 2 * |c| * |t| := by linarith
  have hsplit : u + (c : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I) = (a : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, y]
  rw [hsplit]
  obtain ⟨hgam_lo, hgam_hi⟩ := hstrip a ha_mem y hy1
  have hp_abs : |a - 1 / 2| ≤ K := abs_le.mpr
    ⟨by linarith [ha_mem.1, neg_abs_le (a₀ - 1 / 2), le_max_left |a₀ - 1 / 2| |a₁ - 1 / 2|],
     by linarith [ha_mem.2, le_abs_self (a₁ - 1 / 2), le_max_right |a₀ - 1 / 2| |a₁ - 1 / 2|]⟩
  have hpow_pos := rpow_le_of_abs_le_on_scale hc_pos hK_nn ht1 hy_lo hy_hi hp_abs
  have hpow_neg := rpow_le_of_abs_le_on_scale hc_pos hK_nn ht1 hy_lo hy_hi
    (by rwa [abs_sub_comm] : |1 / 2 - a| ≤ K)
  constructor
  · have hexp_bd : Real.exp (-Real.pi * |y| / 2) ≤
        Real.exp (Real.pi * |u.im| / 2) * Real.exp (-(Real.pi * |c| / 2) * |t|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ c₂ * |y| ^ (a - 1 / 2) * Real.exp (-Real.pi * |y| / 2) := hgam_hi
      _ ≤ C_gam * (C_pow * |t| ^ K) *
            (Real.exp (Real.pi * |u.im| / 2) * Real.exp (-(Real.pi * |c| / 2) * |t|)) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hpow_pos (by positivity) hC_gam_pos.le)
            hexp_bd (by positivity) (by positivity)
      _ = C_gam * C_pow * Real.exp (Real.pi * |u.im| / 2) * |t| ^ K *
            Real.exp (-(Real.pi * |c| / 2) * |t|) := by ring
  · rw [norm_inv]
    have hinv_gam : ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖⁻¹ ≤
        c₁⁻¹ * |y| ^ (1 / 2 - a) * Real.exp (Real.pi * |y| / 2) := by
      have hlo_pos : 0 < c₁ * |y| ^ (a - 1 / 2) * Real.exp (-Real.pi * |y| / 2) :=
        mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hy_pos _)) (Real.exp_pos _)
      refine (inv_anti₀ hlo_pos hgam_lo).trans_eq ?_
      rw [mul_inv, mul_inv, ← Real.rpow_neg hy_pos.le, show -(a - 1 / 2) = 1 / 2 - a by ring,
        ← Real.exp_neg, show -(-Real.pi * |y| / 2) = Real.pi * |y| / 2 by ring]
    have hexp_bd : Real.exp (Real.pi * |y| / 2) ≤
        Real.exp (Real.pi * |u.im| / 2) * Real.exp ((Real.pi * |c| / 2) * |t|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖⁻¹
        ≤ c₁⁻¹ * |y| ^ (1 / 2 - a) * Real.exp (Real.pi * |y| / 2) := hinv_gam
      _ ≤ C_gam * (C_pow * |t| ^ K) *
            (Real.exp (Real.pi * |u.im| / 2) * Real.exp ((Real.pi * |c| / 2) * |t|)) :=
          mul_le_mul (mul_le_mul (le_max_right _ _) hpow_neg (by positivity) hC_gam_pos.le)
            hexp_bd (by positivity) (by positivity)
      _ = C_gam * C_pow * Real.exp (Real.pi * |u.im| / 2) * |t| ^ K *
            Real.exp ((Real.pi * |c| / 2) * |t|) := by ring

private lemma exists_finset_prod_vertical_bound {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℝ → ℂ) (r : ι → ℝ) (γ₁ γ₂ : ℝ)
    (h : ∀ k ∈ S, ∃ C > 0, ∃ T₀ > 0, ∃ M : ℝ, ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f k γ t‖ ≤ C * |t| ^ M * Real.exp (r k * |t|)) :
    ∃ C > 0, ∃ T₀ > 0, ∃ M : ℝ, ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖∏ k ∈ S, f k γ t‖ ≤ C * |t| ^ M * Real.exp ((∑ k ∈ S, r k) * |t|) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, one_pos, 0, fun _ _ _ _ ↦ by simp⟩
  | insert k₀ s hk₀ ih =>
    obtain ⟨C₀, hC₀, T₀, hT₀, M₀, h₀⟩ := h k₀ (Finset.mem_insert_self k₀ s)
    obtain ⟨Cs, hCs, Ts, _, Ms, hs⟩ := ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    refine ⟨C₀ * Cs, mul_pos hC₀ hCs, max T₀ Ts, lt_max_of_lt_left hT₀, M₀ + Ms,
      fun γ hγ t ht ↦ ?_⟩
    have ht_pos : 0 < |t| := lt_of_lt_of_le hT₀ ((le_max_left T₀ Ts).trans ht)
    rw [Finset.prod_insert hk₀, norm_mul, Finset.sum_insert hk₀]
    calc ‖f k₀ γ t‖ * ‖∏ k ∈ s, f k γ t‖
        ≤ (C₀ * |t| ^ M₀ * Real.exp (r k₀ * |t|)) *
            (Cs * |t| ^ Ms * Real.exp ((∑ k ∈ s, r k) * |t|)) :=
          mul_le_mul (h₀ γ hγ t ((le_max_left T₀ Ts).trans ht))
            (hs γ hγ t ((le_max_right T₀ Ts).trans ht)) (norm_nonneg _) (by positivity)
      _ = C₀ * Cs * (|t| ^ M₀ * |t| ^ Ms) *
            (Real.exp (r k₀ * |t|) * Real.exp ((∑ k ∈ s, r k) * |t|)) := by ring
      _ = C₀ * Cs * |t| ^ (M₀ + Ms) * Real.exp ((r k₀ + ∑ k ∈ s, r k) * |t|) := by
          rw [← Real.rpow_add ht_pos, ← Real.exp_add, add_mul]

private lemma norm_cpow_vertical {z : ℂ} (hz0 : z ≠ 0) (γ t : ℝ) :
    ‖z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ = ‖z‖ ^ γ * Real.exp (-z.arg * t) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
  have hre : (Complex.log z * ((γ : ℂ) + (t : ℂ) * Complex.I)).re =
      Real.log ‖z‖ * γ + (-z.arg * t) := by
    simp only [mul_re, log_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, log_im, add_im, zero_add]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hn]

/-- **Uniform vertical Stirling bound for the Fox $H$-integrand**: for $\alpha_i > 0$,
$\beta_j > 0$, $z \ne 0$, and real bounds $\gamma_1, \gamma_2$, there exist $C > 0$, $T_0 > 0$,
and $M \in \mathbb{R}$ such that for all $\gamma \in [\gamma_1, \gamma_2]$ and $|t| \ge T_0$,
$\|\Theta(\gamma + i t) z^{\gamma + i t}\| \le C |t|^M \exp(-(\pi \omega / 2 - |\arg z|)|t|)$. -/
theorem exists_foxHTheta_vertical_decay (m l : ℕ) {p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} {z : ℂ} (γ₁ γ₂ : ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0) :
    ∃ C > 0, ∃ T₀ > 0, ∃ M : ℝ, ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
        z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ M *
          Real.exp (-(Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|) * |t|) := by
  obtain ⟨C₁, hC₁, T₁, hT₁, M₁, h₁⟩ := exists_finset_prod_vertical_bound
    (Finset.univ.filter (fun j : Fin q ↦ j.val < m))
    (fun j γ t ↦ Complex.Gamma (b j - (β j : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I)))
    (fun j ↦ -(Real.pi * β j / 2)) γ₁ γ₂ fun j _ ↦ by
      obtain ⟨C, hC, T₀, hT₀, M, hbd⟩ :=
        exists_affine_Gamma_two_sided_bound (b j) (neg_ne_zero.mpr (hβ j).ne') γ₁ γ₂
      exact ⟨C, hC, T₀, hT₀, M, fun γ hγ t ht ↦ by
        simpa [abs_neg, abs_of_pos (hβ j), sub_eq_add_neg, neg_mul] using (hbd γ hγ t ht).1⟩
  obtain ⟨C₂, hC₂, T₂, _, M₂, h₂⟩ := exists_finset_prod_vertical_bound
    (Finset.univ.filter (fun i : Fin p ↦ i.val < l))
    (fun i γ t ↦ Complex.Gamma (1 - a i + (α i : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I)))
    (fun i ↦ -(Real.pi * α i / 2)) γ₁ γ₂ fun i _ ↦ by
      obtain ⟨C, hC, T₀, hT₀, M, hbd⟩ :=
        exists_affine_Gamma_two_sided_bound (1 - a i) (hα i).ne' γ₁ γ₂
      exact ⟨C, hC, T₀, hT₀, M, fun γ hγ t ht ↦ by
        simpa [abs_of_pos (hα i)] using (hbd γ hγ t ht).1⟩
  obtain ⟨C₃, hC₃, T₃, _, M₃, h₃⟩ := exists_finset_prod_vertical_bound
    (Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val))
    (fun i γ t ↦ (Complex.Gamma (a i - (α i : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I)))⁻¹)
    (fun i ↦ Real.pi * α i / 2) γ₁ γ₂ fun i _ ↦ by
      obtain ⟨C, hC, T₀, hT₀, M, hbd⟩ :=
        exists_affine_Gamma_two_sided_bound (a i) (neg_ne_zero.mpr (hα i).ne') γ₁ γ₂
      exact ⟨C, hC, T₀, hT₀, M, fun γ hγ t ht ↦ by
        simpa [abs_neg, abs_of_pos (hα i), sub_eq_add_neg, neg_mul] using (hbd γ hγ t ht).2⟩
  obtain ⟨C₄, hC₄, T₄, _, M₄, h₄⟩ := exists_finset_prod_vertical_bound
    (Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val))
    (fun j γ t ↦ (Complex.Gamma (1 - b j + (β j : ℂ) * ((γ : ℂ) + (t : ℂ) * Complex.I)))⁻¹)
    (fun j ↦ Real.pi * β j / 2) γ₁ γ₂ fun j _ ↦ by
      obtain ⟨C, hC, T₀, hT₀, M, hbd⟩ :=
        exists_affine_Gamma_two_sided_bound (1 - b j) (hβ j).ne' γ₁ γ₂
      exact ⟨C, hC, T₀, hT₀, M, fun γ hγ t ht ↦ by
        simpa [abs_of_pos (hβ j)] using (hbd γ hγ t ht).2⟩
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let Cz : ℝ := max (‖z‖ ^ γ₁) (‖z‖ ^ γ₂)
  have hCz : 0 < Cz := lt_max_of_lt_left (Real.rpow_pos_of_pos hnz γ₁)
  let T₀ : ℝ := max (max T₁ T₂) (max T₃ T₄)
  have hT₀ : 0 < T₀ := lt_max_of_lt_left (lt_max_of_lt_left hT₁)
  refine ⟨C₁ * C₂ * C₃ * C₄ * Cz, by positivity, T₀, hT₀, M₁ + M₂ + M₃ + M₄,
    fun γ hγ t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := lt_of_lt_of_le hT₀ ht
  have hz_pow : ‖z‖ ^ γ ≤ Cz := by
    rcases le_or_gt 1 ‖z‖ with hz1 | hz1
    · exact (Real.rpow_le_rpow_of_exponent_le hz1 hγ.2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hnz hz1.le hγ.1).trans (le_max_left _ _)
  have hz_exp : Real.exp (-z.arg * t) ≤ Real.exp (|z.arg| * |t|) :=
    Real.exp_le_exp.mpr <| (le_abs_self (-z.arg * t)).trans_eq (by rw [abs_mul, abs_neg])
  have hz_bd : ‖z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Cz * Real.exp (|z.arg| * |t|) := by
    rw [norm_cpow_vertical hz0 γ t]; exact mul_le_mul hz_pow hz_exp (Real.exp_pos _).le hCz.le
  rw [foxHTheta_eq_prod_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul]
  have hmul12 := mul_le_mul
    (h₁ γ hγ t (((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht))
    (h₂ γ hγ t (((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht))
    (norm_nonneg _) (by positivity)
  have hmul123 := mul_le_mul hmul12
    (h₃ γ hγ t (((le_max_left T₃ T₄).trans (le_max_right _ _)).trans ht))
    (norm_nonneg _) (by positivity)
  have hmul1234 := mul_le_mul hmul123
    (h₄ γ hγ t (((le_max_right T₃ T₄).trans (le_max_right _ _)).trans ht))
    (norm_nonneg _) (by positivity)
  refine (mul_le_mul hmul1234 hz_bd (norm_nonneg _) (by positivity)).trans_eq ?_
  have hrate : (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), -(Real.pi * β j / 2)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l), -(Real.pi * α i / 2)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val), Real.pi * α i / 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), Real.pi * β j / 2) + |z.arg| =
      -(Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|) := by
    simp only [Real.foxHOmega_def, Finset.sum_neg_distrib, div_eq_mul_inv, ← Finset.mul_sum,
      ← Finset.sum_mul]; ring
  have hrpow : |t| ^ M₁ * |t| ^ M₂ * |t| ^ M₃ * |t| ^ M₄ = |t| ^ (M₁ + M₂ + M₃ + M₄) := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
  have hexp_eq :
      Real.exp ((∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
        -(Real.pi * β j / 2)) * |t|) *
      Real.exp ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
        -(Real.pi * α i / 2)) * |t|) *
      Real.exp ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val), Real.pi * α i / 2) * |t|) *
      Real.exp ((∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), Real.pi * β j / 2) * |t|) *
      Real.exp (|z.arg| * |t|) =
      Real.exp (-(Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|) * |t|) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← add_mul, ← add_mul, ← add_mul, ← add_mul, hrate]
  linear_combination (norm := ring_nf)
    (C₁ * C₂ * C₃ * C₄ * Cz) * |t| ^ (M₁ + M₂ + M₃ + M₄) * hexp_eq +
    (C₁ * C₂ * C₃ * C₄ * Cz) *
      Real.exp ((∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
        -(Real.pi * β j / 2)) * |t|) *
      Real.exp ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < l),
        -(Real.pi * α i / 2)) * |t|) *
      Real.exp ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ l ≤ i.val), Real.pi * α i / 2) * |t|) *
      Real.exp ((∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), Real.pi * β j / 2) * |t|) *
      Real.exp (|z.arg| * |t|) * hrpow

private lemma rpow_mul_exp_neg_le_const (P : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A > 0, ∀ x : ℝ, 1 ≤ x → x ^ P * Real.exp (-δ * x) ≤ A := by
  obtain ⟨N, hN⟩ := exists_nat_ge P
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hxP : x ^ P ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx (by simpa using hN : P ≤ (0 : ℝ))
    exact (mul_le_mul hxP (Real.exp_le_one_iff.mpr (by nlinarith))
      (Real.exp_pos _).le (by positivity)).trans_eq (one_mul 1)
  · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    refine ⟨((N : ℝ) / δ) ^ N + 1, by positivity, fun x hx ↦ ?_⟩
    have hxP : x ^ P ≤ x ^ N := by
      rw [← Real.rpow_natCast x N]; exact Real.rpow_le_rpow_of_exponent_le hx hN
    have hpow : (δ * x / N) ^ N ≤ Real.exp (δ * x) := by
      calc (δ * x / N) ^ N ≤ (Real.exp (δ * x / N)) ^ N :=
            pow_le_pow_left₀ (by positivity)
              ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) N
        _ = Real.exp (δ * x) := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hN_real.ne']
    have h1 : (δ / N) ^ N * (x ^ N * Real.exp (-δ * x)) ≤ 1 := by
      calc (δ / N) ^ N * (x ^ N * Real.exp (-δ * x))
          = (δ * x / N) ^ N * Real.exp (-δ * x) := by
            rw [← mul_assoc, ← mul_pow, mul_div_right_comm]
        _ ≤ Real.exp (δ * x) * Real.exp (-δ * x) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hcancel : (δ / N) ^ N * ((N : ℝ) / δ) ^ N = 1 := by
      rw [← mul_pow]; have hc : (δ / N) * ((N : ℝ) / δ) = 1 := by field_simp
      rw [hc, one_pow]
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((N : ℝ) / δ) ^ N)
    have heq : (δ / N) ^ N * (x ^ N * Real.exp (-δ * x)) * ((N : ℝ) / δ) ^ N =
        ((δ / N) ^ N * ((N : ℝ) / δ) ^ N) * (x ^ N * Real.exp (-δ * x)) := by ring
    rw [heq, hcancel, one_mul, one_mul] at hm
    have hbd := (mul_le_mul_of_nonneg_right hxP (Real.exp_pos _).le).trans hm
    linarith

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- **Global uniform exponential bound for $K$-moments on compact pole-free strips**: whenever
$[\gamma_1, \gamma_2] \subseteq \mathcal{I}$, $z \ne 0$, and $|\arg z| < \pi \omega / 2$, there
exists $A > 0$ bounding $\|\Theta(\gamma + i t) z^{\gamma + i t} (\gamma + i t)^K\|$ by
$A \exp(-((\pi \omega / 2 - |\arg z|) / 2) |t|)$ for all $\gamma \in [\gamma_1, \gamma_2]$ and
$t \in \mathbb{R}$. -/
theorem exists_foxHTheta_global_exp_bound {m l p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ₁ γ₂ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hsub : Set.Icc γ₁ γ₂ ⊆ Real.foxHStrip m l p q a α b β) (K : ℕ) :
    ∃ A > 0, ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ t : ℝ,
      ‖foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
        z ^ ((γ : ℂ) + (t : ℂ) * Complex.I) *
        ((γ : ℂ) + (t : ℂ) * Complex.I) ^ K‖ ≤
        A * Real.exp (-((Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|) / 2) * |t|) := by
  rcases lt_or_ge γ₂ γ₁ with hlt | hle
  · exact ⟨1, one_pos, fun _ hγ _ ↦ absurd (hγ.1.trans hγ.2) (not_le.mpr hlt)⟩
  let η : ℝ := Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|
  have hη : 0 < η := sub_pos.mpr harg
  obtain ⟨C, hC, T₁, _, M, htail⟩ := exists_foxHTheta_vertical_decay m l a b γ₁ γ₂ hα hβ hz0
  let T₀ : ℝ := max 1 T₁
  let G : ℝ := max |γ₁| |γ₂|
  have hG_nn : 0 ≤ G := (abs_nonneg γ₁).trans (le_max_left _ _)
  obtain ⟨Apoly, hApoly_pos, hApoly⟩ := rpow_mul_exp_neg_le_const (M + K) (half_pos hη)
  let Rect : Set (ℝ × ℝ) := Set.Icc γ₁ γ₂ ×ˢ Set.Icc (-T₀) T₀
  have hRect_ne : Rect.Nonempty := ⟨(γ₁, 0), left_mem_Icc.mpr hle,
    ⟨by linarith [le_max_left 1 T₁], by linarith [le_max_left 1 T₁]⟩⟩
  let Φ : ℝ × ℝ → ℝ := fun r ↦
    ‖foxHTheta m l p q a α b β ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I) *
      z ^ ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I) * ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I) ^ K‖
  have hΦ_cont : ContinuousOn Φ Rect := by
    have hmap : Continuous (fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * Complex.I) := by fun_prop
    have hker : ContinuousOn
        (fun r : ℝ × ℝ ↦ foxHTheta m l p q a α b β ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I)) Rect :=
      (continuousOn_foxHTheta m l p q a α b β).comp hmap.continuousOn
        (fun ⟨_, _⟩ ⟨hγ, _⟩ ↦ by simpa using hsub hγ)
    have hcpow : Continuous (fun r : ℝ × ℝ ↦ z ^ ((r.1 : ℂ) + (r.2 : ℂ) * Complex.I)) :=
      (differentiable_id.const_cpow (Or.inl hz0)).continuous.comp hmap
    exact ((hker.mul hcpow.continuousOn).mul (hmap.pow K).continuousOn).norm
  obtain ⟨r_max, _, hr_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hRect_ne hΦ_cont
  let A_box : ℝ := max 1 (Φ r_max) * Real.exp ((η / 2) * T₀)
  let A_tail : ℝ := C * (G + 1) ^ K * Apoly
  refine ⟨max A_box A_tail, lt_max_of_lt_left (by positivity), fun γ hγ t ↦ ?_⟩
  rcases le_or_gt |t| T₀ with ht_le | ht_gt
  · have hle_max : Φ (γ, t) ≤ max 1 (Φ r_max) :=
      (hr_max ⟨hγ, abs_le.mp ht_le⟩).trans (le_max_right _ _)
    have hexp_ge : 1 ≤ Real.exp ((η / 2) * T₀) * Real.exp (-(η / 2) * |t|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc Φ (γ, t) ≤ max 1 (Φ r_max) * 1 := by rw [mul_one]; exact hle_max
      _ ≤ max 1 (Φ r_max) * (Real.exp ((η / 2) * T₀) * Real.exp (-(η / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = A_box * Real.exp (-(η / 2) * |t|) := by dsimp only [A_box]; ring
      _ ≤ max A_box A_tail * Real.exp (-(η / 2) * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have ht1 : 1 ≤ |t| := (le_max_left 1 T₁).trans ht_gt.le
    have ht_pos : 0 < |t| := lt_of_lt_of_le one_pos ht1
    have hγ_abs : |γ| ≤ G := abs_le.mpr
      ⟨by linarith [hγ.1, neg_abs_le γ₁, le_max_left |γ₁| |γ₂|],
       by linarith [hγ.2, le_abs_self γ₂, le_max_right |γ₁| |γ₂|]⟩
    have hs_norm : ‖(γ : ℂ) + (t : ℂ) * Complex.I‖ ≤ (G + 1) * |t| := by
      have htri := norm_add_le (γ : ℂ) ((t : ℂ) * Complex.I)
      simp only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one] at htri; nlinarith
    have hsK : ‖((γ : ℂ) + (t : ℂ) * Complex.I) ^ K‖ ≤ (G + 1) ^ K * |t| ^ (K : ℝ) := by
      rw [norm_pow, Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hs_norm K
    calc Φ (γ, t)
        = ‖foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
            z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖((γ : ℂ) + (t : ℂ) * Complex.I) ^ K‖ := norm_mul _ _
      _ ≤ (C * |t| ^ M * Real.exp (-η * |t|)) * ((G + 1) ^ K * |t| ^ (K : ℝ)) :=
          mul_le_mul (htail γ hγ t ((le_max_right 1 T₁).trans ht_gt.le)) hsK
            (norm_nonneg _) (by positivity)
      _ = C * (G + 1) ^ K * (|t| ^ (M + K) * Real.exp (-(η / 2) * |t|)) *
            Real.exp (-(η / 2) * |t|) := by
          rw [Real.rpow_add ht_pos, show -η * |t| = -(η / 2) * |t| + -(η / 2) * |t| by ring,
            Real.exp_add]; ring
      _ ≤ A_tail * Real.exp (-(η / 2) * |t|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hApoly |t| ht1) (by positivity)) (Real.exp_pos _).le
      _ ≤ max A_box A_tail * Real.exp (-(η / 2) * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Uniform $K$-moment integrable domination on compact strips**: for every
$[\gamma_1, \gamma_2] \subseteq \mathcal{I}$, $z \ne 0$ with $|\arg z| < \pi \omega / 2$, and
$K \in \mathbb{N}$, there exists an integrable $B : \mathbb{R} \to \mathbb{R}$ dominating
$\|\Theta(\gamma + i t) z^{\gamma + i t} (\gamma + i t)^K\|$ for all
$\gamma \in [\gamma_1, \gamma_2]$ and $t \in \mathbb{R}$. -/
theorem exists_integrable_bound_foxHTheta_strip {m l p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ₁ γ₂ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hsub : Set.Icc γ₁ γ₂ ⊆ Real.foxHStrip m l p q a α b β) (K : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ t : ℝ,
        ‖foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
          z ^ ((γ : ℂ) + (t : ℂ) * Complex.I) *
          ((γ : ℂ) + (t : ℂ) * Complex.I) ^ K‖ ≤ B t := by
  obtain ⟨A, _, hA⟩ := exists_foxHTheta_global_exp_bound hα hβ hz0 harg hsub K
  exact ⟨fun t ↦ A * Real.exp (-((Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|) / 2) * |t|),
    (integrable_exp_neg_mul_abs (half_pos (sub_pos.mpr harg))).const_mul A, hA⟩

/-- **Bochner integrability of $K$-moments along vertical lines in $\mathcal{I}$**. -/
theorem integrable_foxHTheta_mul_cpow_mul_pow {m l p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ : γ ∈ Real.foxHStrip m l p q a α b β) (K : ℕ) :
    Integrable
      (fun t : ℝ ↦ foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
        z ^ ((γ : ℂ) + (t : ℂ) * Complex.I) * ((γ : ℂ) + (t : ℂ) * Complex.I) ^ K) volume := by
  have hsub : Set.Icc γ γ ⊆ Real.foxHStrip m l p q a α b β := by
    rw [Set.Icc_self]; exact Set.singleton_subset_iff.mpr hγ
  obtain ⟨B, hB_int, hB_bd⟩ := exists_integrable_bound_foxHTheta_strip hα hβ hz0 harg hsub K
  have hline : Continuous (fun t : ℝ ↦ (γ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hker : Continuous (fun t : ℝ ↦
      foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := foxHTheta m l p q a α b β)
        (f := fun s : ℝ ↦ (γ : ℂ) + (s : ℂ) * Complex.I)
        (differentiableAt_foxHTheta a α b β (by simpa using hγ)).continuousAt hline.continuousAt
  have hcont : Continuous (fun t : ℝ ↦
      foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
        z ^ ((γ : ℂ) + (t : ℂ) * Complex.I) * ((γ : ℂ) + (t : ℂ) * Complex.I) ^ K) :=
    (hker.mul ((differentiable_id.const_cpow (Or.inl hz0)).continuous.comp hline)).mul
      (hline.pow K)
  exact hB_int.mono' hcont.aestronglyMeasurable
    (.of_forall fun t ↦ hB_bd γ (Set.left_mem_Icc.mpr le_rfl) t)

/-- **Bochner integrability of the Fox $H$-integrand along vertical lines in $\mathcal{I}$**. -/
theorem integrable_foxHTheta_mul_cpow {m l p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ : γ ∈ Real.foxHStrip m l p q a α b β) :
    Integrable
      (fun t : ℝ ↦ foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
        z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)) volume := by
  simpa using integrable_foxHTheta_mul_cpow_mul_pow hα hβ hz0 harg hγ 0

/-- **Contour independence of `Complex.foxHContour`**: for $\alpha_i > 0$, $\beta_j > 0$,
$z \ne 0$ with $|\arg z| < \pi \omega / 2$, and any $\gamma_1, \gamma_2 \in \mathcal{I}$, the
vertical-line Mellin--Barnes integrals at $\gamma_1$ and $\gamma_2$ are equal. -/
theorem foxHContour_eq_of_mem_foxHStrip {m l p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ₁ γ₂ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ₁ : γ₁ ∈ Real.foxHStrip m l p q a α b β)
    (hγ₂ : γ₂ ∈ Real.foxHStrip m l p q a α b β) :
    foxHContour m l p q a α b β γ₁ z = foxHContour m l p q a α b β γ₂ z := by
  let F : ℂ → ℂ := fun s ↦ foxHTheta m l p q a α b β s * z ^ s
  have hsub_uIcc : [[γ₁, γ₂]] ⊆ Real.foxHStrip m l p q a α b β :=
    Real.uIcc_subset_foxHStrip hγ₁ hγ₂
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | s.re ∈ Real.foxHStrip m l p q a α b β} :=
    (differentiableOn_foxHTheta m l p q a α b β).mul
      (differentiable_id.const_cpow (Or.inl hz0)).differentiableOn
  have hrect_zero : ∀ R : ℝ,
      (∫ σ in γ₁..γ₂, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in γ₁..γ₂, F ((σ : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I • (∫ t in (-R)..R, F ((γ₂ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t in (-R)..R, F ((γ₁ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    intro R
    let z₀ : ℂ := (γ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    let w₀ : ℂ := (γ₂ : ℂ) + (R : ℂ) * Complex.I
    have hrect_sub : ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) ⊆
        {s : ℂ | s.re ∈ Real.foxHStrip m l p q a α b β} :=
      fun _ ⟨hsre, _⟩ ↦ hsub_uIcc (by simpa [z₀, w₀] using hsre)
    simpa [z₀, w₀] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₀ w₀ (hF_diff.mono hrect_sub)
  let δ : ℝ := (Real.pi * Real.foxHOmega m l p q α β / 2 - |z.arg|) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr harg)
  obtain ⟨A, _, hA_raw⟩ := exists_foxHTheta_global_exp_bound hα hβ hz0 harg
    (show Set.Icc (min γ₁ γ₂) (max γ₁ γ₂) ⊆ Real.foxHStrip m l p q a α b β from hsub_uIcc) 0
  have hhoriz : ∀ s_fn : ℝ → ℝ, (∀ R : ℝ, |s_fn R| = |R|) →
      Tendsto (fun R : ℝ ↦ ∫ σ in γ₁..γ₂, F ((σ : ℂ) + (s_fn R : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro s_fn hs_abs
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ A * Real.exp (-δ * R) * |γ₂ - γ₁|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
      have h : ‖F ((σ : ℂ) + (s_fn R : ℂ) * Complex.I)‖ ≤ A * Real.exp (-δ * |s_fn R|) := by
        simpa [F, δ] using hA_raw σ (Set.uIoc_subset_uIcc hσ) (s_fn R)
      rwa [hs_abs R, abs_of_nonneg hR] at h
    · have hlin : Tendsto (fun R : ℝ ↦ -δ * R) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ)).congr fun R ↦ by
          simp [neg_mul]
      simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul A).mul_const |γ₂ - γ₁|
  have hV₁ := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_foxHTheta_mul_cpow hα hβ hz0 harg hγ₁) tendsto_neg_atTop_atBot tendsto_id
  have hV₂ := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_foxHTheta_mul_cpow hα hβ hz0 harg hγ₂) tendsto_neg_atTop_atBot tendsto_id
  let rectSum : ℝ → ℂ := fun R ↦
    (∫ σ in γ₁..γ₂, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ σ in γ₁..γ₂, F ((σ : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I • (∫ t in (-R)..R, F ((γ₂ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I • (∫ t in (-R)..R, F ((γ₁ : ℂ) + (t : ℂ) * Complex.I))
  have hlim_sum : Tendsto rectSum atTop (𝓝 (0 - 0 +
      Complex.I • (∫ t : ℝ, F ((γ₂ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I • (∫ t : ℝ, F ((γ₁ : ℂ) + (t : ℂ) * Complex.I)))) :=
    (((hhoriz (fun R ↦ -R) abs_neg).sub (hhoriz id fun _ ↦ rfl)).add
      (hV₂.const_smul Complex.I)).sub (hV₁.const_smul Complex.I)
  have heq_I : Complex.I • (∫ t : ℝ, F ((γ₂ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I • (∫ t : ℝ, F ((γ₁ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hlim_sum
      ((tendsto_const_nhds (x := (0 : ℂ))).congr fun R ↦ (hrect_zero R).symm)
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub] at heq_I
  have heq_int : (∫ t : ℝ, F ((γ₁ : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, F ((γ₂ : ℂ) + (t : ℂ) * Complex.I) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp heq_I).resolve_left Complex.I_ne_zero)).symm
  rw [foxHContour_def, foxHContour_def]
  exact congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) heq_int

/-- **Evaluation of `Complex.foxHAuto` along any valid abscissa $\gamma \in \mathcal{I}$**: under
$\alpha_i > 0$, $\beta_j > 0$, $z \ne 0$, $|\arg z| < \pi \omega / 2$, and
$\gamma \in \mathcal{I}$, the Fox $H$-function equals `foxHContour` at $\gamma$. -/
theorem foxH_eq_foxHContour {m l p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ : γ ∈ Real.foxHStrip m l p q a α b β) :
    foxHAuto m l p q a α b β z = foxHContour m l p q a α b β γ z :=
  foxHContour_eq_of_mem_foxHStrip hα hβ hz0 harg
    (Real.foxHAbscissa_mem_foxHStrip hα hβ ⟨γ, hγ⟩) hγ

end Complex

/-! ### Positive and Negative Benchmark and Sharpness Witnesses -/

namespace Real

/-- Positive pole-separation benchmark: for $m = l = p = q = 1$ with $a_0 = 0$, $\alpha_0 = 1$,
$b_0 = 1$, and $\beta_0 = 1$, `Real.foxHStrip` is $(-1, 1)$ with abscissa $0$ and $\omega = 2$. -/
theorem foxHStrip_benchmark_nonempty :
    foxHStrip 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = Set.Ioo (-1) 1 ∧
      foxHAbscissa 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 0 ∧
      foxHOmega 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) = 2 := by
  have hlt : Finset.univ.filter (fun i : Fin 1 ↦ i.val < 1) = {0} := by ext i; fin_cases i; simp
  have hge : Finset.univ.filter (fun i : Fin 1 ↦ 1 ≤ i.val) = ∅ := by ext i; fin_cases i; simp
  refine ⟨?_, by simp [foxHAbscissa_def], by rw [foxHOmega_def, hlt, hge]; norm_num⟩
  ext γ; simp only [mem_foxHStrip_iff, Set.mem_Ioo, Complex.zero_re, zero_sub, one_mul,
    Complex.one_re]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0 Nat.zero_lt_one, h2 0 Nat.zero_lt_one⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ _ ↦ h1, fun _ _ ↦ h2⟩⟩

/-- Negative pole-separation benchmark: when $a_0 = 2$, $\alpha_0 = 1$, $b_0 = 0$, and $\beta_0 = 1$
($m = l = p = q = 1$), the constraints $1 < \gamma$ and $\gamma < 0$ make `Real.foxHStrip` empty. -/
theorem foxHStrip_benchmark_empty :
    foxHStrip 1 1 1 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) = ∅ := by
  ext γ; simp only [mem_foxHStrip_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have hl := h1 0 Nat.zero_lt_one; have hr := h2 0 Nat.zero_lt_one
  norm_num at hl hr; linarith

end Real

namespace Complex

/-- Non-vacuity benchmark: at $m = l = p = q = 1$, $a_0 = 0$, $\alpha_0 = 1$, $b_0 = 1$,
$\beta_0 = 1$, and $z = 1$, all contour hypotheses hold and $H_{1,1}^{1,1}[1] \ne 0$. -/
theorem foxH_benchmark_one_ne_zero :
    foxHAuto 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 ≠ 0 := by
  obtain ⟨hstrip, habs, homega⟩ := Real.foxHStrip_benchmark_nonempty
  have h0_mem : (0 : ℝ) ∈ Real.foxHStrip 1 1 1 1
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by rw [hstrip]; norm_num
  have hint := integrable_foxHTheta_mul_cpow (m := 1) (l := 1)
    (a := fun _ ↦ 0) (b := fun _ ↦ 1) (z := 1) (γ := 0)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) one_ne_zero
    (by rw [Complex.arg_one, abs_zero, homega]; positivity) h0_mem
  have hker_eq : ∀ t : ℝ,
      foxHTheta 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (1 : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    have hlt : Finset.univ.filter (fun i : Fin 1 ↦ i.val < 1) = {0} := by ext i; fin_cases i; simp
    have hge : Finset.univ.filter (fun i : Fin 1 ↦ 1 ≤ i.val) = ∅ := by ext i; fin_cases i; simp
    rw [foxHTheta_def, hlt, hge, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_empty, Finset.prod_empty, mul_one, div_one, Complex.one_cpow, mul_one]
    have hconj : (1 : ℂ) - (1 : ℝ) * (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        conj (1 + (t : ℂ) * Complex.I) := by apply Complex.ext <;> simp
    have hpos : (1 : ℂ) - 0 + (1 : ℝ) * (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        1 + (t : ℂ) * Complex.I := by push_cast; ring
    rw [hconj, hpos, Complex.Gamma_conj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_real : Integrable (fun t : ℝ ↦ ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2) volume :=
    (Complex.reCLM.integrable_comp hint).congr (.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]; rw [hker_eq t]; exact Complex.ofReal_re _)
  have hpos_int : 0 < ∫ t : ℝ, ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 := by
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint_real).mpr ?_
    have hsupp : Function.support (fun t : ℝ ↦ ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2) =
        Set.univ := by
      ext t; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr <| Complex.Gamma_ne_zero_of_re_pos (by simp))
    rw [hsupp, Real.volume_univ]; exact ENNReal.zero_lt_top
  rw [foxHAuto_def, habs, foxHContour_def]
  refine mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) fun hzero ↦ ?_
  have hre_int := Complex.reCLM.integral_comp_comm hint
  have hre_eq : (∫ t : ℝ, Complex.reCLM
      (foxHTheta 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (1 : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
      ∫ t : ℝ, ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 :=
    integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hker_eq t]; exact Complex.ofReal_re _)
  rw [hre_eq, hzero, map_zero] at hre_int
  linarith

/-- **Sector-angle sharpness witness**: for $m = 1, l = 0, p = 0, q = 1$ with $b_0 = 0$ and
$\beta_0 = 1$ (where $\omega = 1$ and $\mathcal{I} = (-\infty, 0)$), at $z = -1$ we have
$|\arg(-1)| = \pi > \pi \omega / 2 = \pi / 2$, and the vertical Mellin--Barnes integrand is not
Bochner integrable on $\mathbb{R}$ for any abscissa $\gamma \in \mathbb{R}$. -/
theorem not_integrable_foxHTheta_exp_neg_one (a : Fin 0 → ℂ) (α : Fin 0 → ℝ) (γ : ℝ) :
    Real.foxHOmega 1 0 0 1 α (fun _ ↦ 1) = 1 ∧
      |(-1 : ℂ).arg| = Real.pi ∧
      ¬ Integrable
        (fun t : ℝ ↦
          foxHTheta 1 0 0 1 a α (fun _ ↦ 0) (fun _ ↦ 1) ((γ : ℂ) + (t : ℂ) * Complex.I) *
            (-1 : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I))
        volume := by
  have hlt : Finset.univ.filter (fun j : Fin 1 ↦ j.val < 1) = {0} := by ext j; fin_cases j; simp
  have hge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.val) = ∅ := by ext j; fin_cases j; simp
  have homega : Real.foxHOmega 1 0 0 1 α (fun _ ↦ 1) = 1 := by
    rw [Real.foxHOmega_zero_left, hlt, hge]; simp
  refine ⟨homega, by rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos], fun hint ↦ ?_⟩
  obtain ⟨c₁, _, hc₁, _, hgam⟩ := Complex.exists_vertical_Gamma_bounds (-γ)
  obtain ⟨A, _, hApoly⟩ := rpow_mul_exp_neg_le_const (γ + 1 / 2)
    (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  let R : ℝ := max 1 ((4 / Real.pi) * (A / c₁ + 1))
  have hge_one : ∀ t : ℝ, t ≤ -R →
      1 ≤ ‖foxHTheta 1 0 0 1 a α (fun _ ↦ 0) (fun _ ↦ 1) ((γ : ℂ) + (t : ℂ) * Complex.I) *
            (-1 : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t ht
    let u : ℝ := -t
    have huR : R ≤ u := by dsimp only [u]; linarith
    have hu1 : 1 ≤ u := (le_max_left _ _).trans huR
    have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu1
    have hp0_lt : Finset.univ.filter (fun i : Fin 0 ↦ i.val < 0) = ∅ := Finset.eq_empty_of_isEmpty _
    have hp0_ge : Finset.univ.filter (fun i : Fin 0 ↦ 0 ≤ i.val) = ∅ := Finset.eq_empty_of_isEmpty _
    have hker : foxHTheta 1 0 0 1 a α (fun _ ↦ 0) (fun _ ↦ 1) ((γ : ℂ) + (t : ℂ) * Complex.I) =
        Complex.Gamma (((-γ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
      simp only [foxHTheta_def, hlt, hge, hp0_lt, hp0_ge, Finset.prod_singleton,
        Finset.prod_empty, mul_one, div_one]
      congr 1; dsimp only [u]; push_cast; ring
    have hpow : ‖(-1 : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ = Real.exp (Real.pi * u) := by
      rw [norm_cpow_vertical (by norm_num : (-1 : ℂ) ≠ 0) γ t, norm_neg, norm_one,
        Real.one_rpow, one_mul, Complex.arg_neg_one]; dsimp only [u]; ring_nf
    rw [norm_mul, hker, hpow]
    have hg_lo := (hgam u (by rwa [abs_of_pos hu_pos])).1
    rw [abs_of_pos hu_pos] at hg_lo
    have hstep1 : c₁ * u ^ (-γ - 1 / 2) * Real.exp (Real.pi * u / 2) ≤
        ‖Complex.Gamma (((-γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * Real.exp (Real.pi * u) := by
      calc c₁ * u ^ (-γ - 1 / 2) * Real.exp (Real.pi * u / 2)
          = (c₁ * u ^ (-γ - 1 / 2) * Real.exp (-Real.pi * u / 2)) * Real.exp (Real.pi * u) := by
            rw [mul_assoc (c₁ * _), ← Real.exp_add]; congr 2; ring
        _ ≤ ‖Complex.Gamma (((-γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * Real.exp (Real.pi * u) :=
            mul_le_mul_of_nonneg_right hg_lo (Real.exp_pos _).le
    have h1 : A / c₁ + 1 ≤ Real.pi / 4 * R := by
      have hm := mul_le_mul_of_nonneg_left (le_max_right 1 ((4 / Real.pi) * (A / c₁ + 1)))
        (by positivity : (0 : ℝ) ≤ Real.pi / 4)
      have hc : (Real.pi / 4) * (4 / Real.pi) = 1 := by field_simp
      rwa [← mul_assoc, hc, one_mul] at hm
    have hexp_big : A / c₁ < Real.exp (Real.pi / 4 * u) := by
      have h2 : Real.pi / 4 * R ≤ Real.pi / 4 * u :=
        mul_le_mul_of_nonneg_left huR (by positivity)
      linarith [Real.add_one_le_exp (Real.pi / 4 * u)]
    have hc1_exp : A < c₁ * Real.exp (Real.pi / 4 * u) := by
      have h := (div_lt_iff₀ hc₁).mp hexp_big; linarith
    have hprod : u ^ (γ + 1 / 2) * Real.exp (-(Real.pi / 4) * u) *
        (c₁ * u ^ (-γ - 1 / 2) * Real.exp (Real.pi * u / 2)) =
        c₁ * Real.exp (Real.pi / 4 * u) := by
      have hexp_split : Real.exp (Real.pi * u / 2) =
          Real.exp (Real.pi / 4 * u) * Real.exp (Real.pi / 4 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc u ^ (γ + 1 / 2) * Real.exp (-(Real.pi / 4) * u) *
            (c₁ * u ^ (-γ - 1 / 2) * Real.exp (Real.pi * u / 2))
          = c₁ * Real.exp (Real.pi / 4 * u) * (u ^ (γ + 1 / 2) * u ^ (-γ - 1 / 2)) *
              (Real.exp (-(Real.pi / 4) * u) * Real.exp (Real.pi / 4 * u)) := by
            rw [hexp_split]; ring
        _ = c₁ * Real.exp (Real.pi / 4 * u) := by
            rw [← Real.rpow_add hu_pos, show γ + 1 / 2 + (-γ - 1 / 2) = 0 by ring, Real.rpow_zero,
              mul_one, ← Real.exp_add, show -(Real.pi / 4) * u + Real.pi / 4 * u = 0 by ring,
              Real.exp_zero, mul_one]
    have hpos_f : 0 < u ^ (γ + 1 / 2) * Real.exp (-(Real.pi / 4) * u) := by positivity
    have hpoly_u := hApoly u hu1
    have h1_le : 1 ≤ c₁ * u ^ (-γ - 1 / 2) * Real.exp (Real.pi * u / 2) := by nlinarith
    exact h1_le.trans hstep1
  have hlt_top : ∫⁻ _ in Set.Iic (-R), (1 : ENNReal) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hint.2
    calc ∫⁻ _ in Set.Iic (-R), (1 : ENNReal) ∂volume
        ≤ ∫⁻ t in Set.Iic (-R),
            ‖foxHTheta 1 0 0 1 a α (fun _ ↦ 0) (fun _ ↦ 1) ((γ : ℂ) + (t : ℂ) * Complex.I) *
              (-1 : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ₑ ∂volume := by
          refine setLIntegral_mono' measurableSet_Iic fun t ht ↦ ?_
          rw [← ENNReal.ofReal_one, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hge_one t ht)
      _ ≤ ∫⁻ t : ℝ,
            ‖foxHTheta 1 0 0 1 a α (fun _ ↦ 0) (fun _ ↦ 1) ((γ : ℂ) + (t : ℂ) * Complex.I) *
              (-1 : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ₑ ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  rw [setLIntegral_one, Real.volume_Iic] at hlt_top
  exact lt_irrefl ⊤ hlt_top

end Complex

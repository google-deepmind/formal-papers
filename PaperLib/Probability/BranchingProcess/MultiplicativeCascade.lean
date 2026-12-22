module

public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration

/-!
# Multiplicative Cascades on Rooted Trees

Develops the general theory of $L^2$-bounded multiplicative cascades on a rooted tree
$\mathrm{List}\,\beta \to \alpha$ equipped with the i.i.d. product probability measure
`PaperLib.ProbabilityTheory.treeProductMeasure`.

## Main declarations

- `PaperLib.ProbabilityTheory.treeProductMeasure`, `PaperLib.ProbabilityTheory.subtreeShift`,
  `PaperLib.ProbabilityTheory.measurePreserving_eval_treeProductMeasure`,
  `PaperLib.ProbabilityTheory.measurePreserving_subtreeShift`,
  `PaperLib.ProbabilityTheory.iIndepFun_subtreeShift_singleton`,
  `PaperLib.ProbabilityTheory.indepFun_eval_nil_subtreeShift_singleton`,
  `PaperLib.ProbabilityTheory.indepFun_root_prod_subtreeShift_singleton`,
  `PaperLib.ProbabilityTheory.iIndepFun_root_and_two_subtrees`.
- `PaperLib.ProbabilityTheory.cascadeWordWeight`, `PaperLib.ProbabilityTheory.cascadeMass`,
  `PaperLib.ProbabilityTheory.cascadeMass_succ`,
  `PaperLib.ProbabilityTheory.integrable_cascadeMass`,
  `PaperLib.ProbabilityTheory.integral_cascadeMass_eq_pow`,
  `PaperLib.ProbabilityTheory.integral_cascadeMass`.
- `PaperLib.ProbabilityTheory.memLp_two_cascadeMass`,
  `PaperLib.ProbabilityTheory.integral_cascadeMass_succ_sub_sq`,
  `PaperLib.ProbabilityTheory.integral_cascadeMass_sq`.
- `PaperLib.ProbabilityTheory.cascadeLimit`, `PaperLib.ProbabilityTheory.ae_tendsto_cascadeMass`,
  `PaperLib.ProbabilityTheory.memLp_two_cascadeLimit`,
  `PaperLib.ProbabilityTheory.integrable_cascadeLimit`,
  `PaperLib.ProbabilityTheory.integral_cascadeLimit`,
  `PaperLib.ProbabilityTheory.ae_cascadeLimit_eq_sum`,
  `PaperLib.ProbabilityTheory.ae_pos_cascadeLimit`.
- `PaperLib.ProbabilityTheory.cascadeGoodSet`,
  `PaperLib.ProbabilityTheory.measurableSet_cascadeGoodSet`,
  `PaperLib.ProbabilityTheory.cascadeGoodSet_ae_mem`,
  `PaperLib.ProbabilityTheory.measure_cascadeGoodSet_eq_one`,
  `PaperLib.ProbabilityTheory.subtreeShift_mem_cascadeGoodSet`,
  `PaperLib.ProbabilityTheory.pos_of_mem_cascadeGoodSet`,
  `PaperLib.ProbabilityTheory.eq_sum_of_mem_cascadeGoodSet`,
  `PaperLib.ProbabilityTheory.tendsto_of_mem_cascadeGoodSet`.
- Non-vacuity and sharpness witnesses:
  `PaperLib.ProbabilityTheory.cascadeMass_uniform_binary`,
  `PaperLib.ProbabilityTheory.cascadeLimit_uniform_binary`,
  `PaperLib.ProbabilityTheory.cascadeGoodSet_uniform_binary`,
  `PaperLib.ProbabilityTheory.cascadeGoodSet_zero_eq_empty`,
  `PaperLib.ProbabilityTheory.one_le_integral_sq_unit_cascade`,
  `PaperLib.ProbabilityTheory.not_rho_lt_one_unit_const`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.ProbabilityTheory

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    ∫ ω, g (f ω) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg), hf.map_eq]

private lemma integrable_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) {g : Ω₂ → ℝ} (hg : Integrable g μ₂) :
    Integrable (fun ω ↦ g (f ω)) μ₁ :=
  (integrable_map_measure (hf.map_eq.symm ▸ hg.aestronglyMeasurable) hf.measurable.aemeasurable
    ).mp (hf.map_eq.symm ▸ hg)

/-! ### 1. Product tree measures, subtree shifts, and independence -/

section SubtreeShift

variable {α β : Type*}

/-- Subtree shift $\theta_u \omega(v) = \omega(u \mathbin{+\!+} v)$ on vertex-labeled trees. -/
def subtreeShift (u : List β) (ω : List β → α) : List β → α := fun v ↦ ω (u ++ v)

theorem subtreeShift_def (u : List β) (ω : List β → α) :
    subtreeShift u ω = fun v ↦ ω (u ++ v) := by rfl

@[simp, grind =]
theorem subtreeShift_apply (u : List β) (ω : List β → α) (v : List β) :
    subtreeShift u ω v = ω (u ++ v) := by rfl

@[simp]
theorem subtreeShift_nil (ω : List β → α) : subtreeShift ([] : List β) ω = ω :=
  funext fun v ↦ by simp [subtreeShift]

/-- Composition of subtree shifts corresponds to list concatenation. -/
theorem subtreeShift_append (u w : List β) (ω : List β → α) :
    subtreeShift (u ++ w) ω = subtreeShift w (subtreeShift u ω) :=
  funext fun v ↦ by simp [subtreeShift, List.append_assoc]

end SubtreeShift

section TreeProductMeasure

variable {α : Type*} [MeasurableSpace α]

/-- The i.i.d. product measure $\bigotimes_{u \in \mathrm{List}\,\beta} \pi$ on `List β → α`. -/
def treeProductMeasure (β : Type*) (π : Measure α) : Measure (List β → α) :=
  Measure.infinitePi (fun _ : List β ↦ π)

theorem treeProductMeasure_def (β : Type*) (π : Measure α) :
    treeProductMeasure β π = Measure.infinitePi (fun _ : List β ↦ π) := by rfl

/-- `treeProductMeasure β π` is a probability measure whenever $\pi$ is a probability measure. -/
instance instIsProbabilityMeasureTreeProductMeasure (β : Type*) (π : Measure α)
    [IsProbabilityMeasure π] : IsProbabilityMeasure (treeProductMeasure β π) := by
  rw [treeProductMeasure_def]; infer_instance

/-- Coordinate evaluation $\omega \mapsto \omega(u)$ pushes `treeProductMeasure` onto $\pi$. -/
theorem measurePreserving_eval_treeProductMeasure (β : Type*) (π : Measure α)
    [IsProbabilityMeasure π] (u : List β) :
    MeasurePreserving (fun ω : List β → α ↦ ω u) (treeProductMeasure β π) π :=
  measurePreserving_eval_infinitePi (fun _ : List β ↦ π) u

@[simp]
theorem treeProductMeasure_map_eval (β : Type*) (π : Measure α) [IsProbabilityMeasure π]
    (u : List β) : (treeProductMeasure β π).map (fun ω : List β → α ↦ ω u) = π :=
  (measurePreserving_eval_treeProductMeasure β π u).map_eq

/-- Coordinate evaluations on `List β → α` are mutually independent under `treeProductMeasure`. -/
theorem iIndepFun_eval_treeProductMeasure (β : Type*) (π : Measure α) [IsProbabilityMeasure π] :
    iIndepFun (fun u (ω : List β → α) ↦ ω u) (treeProductMeasure β π) :=
  iIndepFun_infinitePi (P := fun _ : List β ↦ π) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Subtree shift is measurable with respect to the product $\sigma$-algebra on `List β → α`. -/
@[fun_prop]
theorem measurable_subtreeShift {β : Type*} (u : List β) :
    Measurable (subtreeShift (α := α) u) :=
  measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (u ++ v)

/-- Subtree shifts preserve `treeProductMeasure`. -/
theorem measurePreserving_subtreeShift {β : Type*} (π : Measure α) [IsProbabilityMeasure π]
    (u : List β) :
    MeasurePreserving (subtreeShift u) (treeProductMeasure β π) (treeProductMeasure β π) where
  measurable := measurable_subtreeShift u
  map_eq := by
    rw [show subtreeShift (α := α) u = fun ω v ↦ ω (u ++ v) from rfl, treeProductMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List β ↦ π)
      (f := fun v ↦ u ++ v) (fun _ _ h ↦ List.append_cancel_left h)

@[simp]
theorem treeProductMeasure_map_subtreeShift {β : Type*} (π : Measure α) [IsProbabilityMeasure π]
    (u : List β) : (treeProductMeasure β π).map (subtreeShift u) = treeProductMeasure β π :=
  (measurePreserving_subtreeShift π u).map_eq

private def branchIdx (β : Type*) : Option β → Type _
  | none => PUnit | some _ => List β

private def treeDecompEquiv (β : Type*) : ((i : Option β) × branchIdx β i) ≃ List β where
  toFun | ⟨none, _⟩ => [] | ⟨some b, v⟩ => b :: v
  invFun | [] => ⟨none, PUnit.unit⟩ | b :: v => ⟨some b, v⟩
  left_inv | ⟨none, PUnit.unit⟩ => rfl | ⟨some _, _⟩ => rfl
  right_inv | [] => rfl | _ :: _ => rfl

private lemma iIndepFun_branchDecomp {β : Type*} (π : Measure α) [IsProbabilityMeasure π] :
    iIndepFun (fun (i : Option β) (ω : List β → α) (j : branchIdx β i) ↦
      ω (treeDecompEquiv β ⟨i, j⟩)) (treeProductMeasure β π) := by
  let e := treeDecompEquiv β
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e ⟨i, j⟩))]
  have hcomp : (fun (ω : List β → α) (i : Option β) (j : branchIdx β i) ↦ ω (e ⟨i, j⟩)) =
      (MeasurableEquiv.piCurry (fun (i : Option β) (_ : branchIdx β i) ↦ α)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm := by ext ω i j; rfl
  have hcongr : (Measure.infinitePi (fun _ : List β ↦ π)).map
      (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm =
      Measure.infinitePi (fun _ : (i : Option β) × branchIdx β i ↦ π) :=
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).map_apply_eq_iff_map_symm_apply_eq.mp
      (Measure.infinitePi_map_piCongrLeft (fun _ : List β ↦ π) e)).symm
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), treeProductMeasure_def, hcongr,
    Measure.infinitePi_map_piCurry (fun (_ : Option β) (_ : branchIdx β _) ↦ π)]
  exact congrArg Measure.infinitePi (funext fun i ↦
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List β ↦ π) fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2).symm)

/-- Disjoint child subtrees $\theta_{[b]} \omega$ are mutually independent under
`treeProductMeasure`, hence so are measurable functionals of them. -/
theorem iIndepFun_subtreeShift_singleton {β E : Type*} [MeasurableSpace E] (π : Measure α)
    [IsProbabilityMeasure π] {f : (List β → α) → E} (hf : Measurable f) :
    iIndepFun (fun b : β ↦ fun ω : List β → α ↦ f (subtreeShift [b] ω))
      (treeProductMeasure β π) :=
  ((iIndepFun_branchDecomp (β := β) π).precomp (Option.some_injective β)).comp
    (fun _ ↦ f) (fun _ ↦ hf)

/-- The root label $\omega([])$ and any child subtree $\theta_{[b]} \omega$ are independent under
`treeProductMeasure`. -/
theorem indepFun_eval_nil_subtreeShift_singleton {β E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] (π : Measure α) [IsProbabilityMeasure π] {g : α → E} {f : (List β → α) → F}
    (hg : Measurable g) (hf : Measurable f) (b : β) :
    IndepFun (fun ω : List β → α ↦ g (ω [])) (fun ω : List β → α ↦ f (subtreeShift [b] ω))
      (treeProductMeasure β π) :=
  ((iIndepFun_branchDecomp (β := β) π).indepFun (show (none : Option β) ≠ some b by simp)).comp
    (hg.comp (measurable_pi_apply PUnit.unit)) hf

/-- For distinct $b \ne c$, the pair $(\omega([]), \theta_{[b]} \omega)$ is independent of
$\theta_{[c]} \omega$ under `treeProductMeasure`. -/
theorem indepFun_root_prod_subtreeShift_singleton {β : Type*} (π : Measure α)
    [IsProbabilityMeasure π] {b c : β} (hbc : b ≠ c) :
    IndepFun (fun ω : List β → α ↦ (ω [], subtreeShift [b] ω))
      (fun ω : List β → α ↦ subtreeShift [c] ω) (treeProductMeasure β π) :=
  ((iIndepFun_branchDecomp (β := β) π).indepFun_prodMk
    (fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (treeDecompEquiv β ⟨i, j⟩))
    none (some b) (some c) (by simp) (by simpa)).comp
    ((measurable_pi_apply PUnit.unit).prodMap measurable_id) measurable_id

/-- For distinct $b \ne c$, measurable functions of the root $\omega([])$ and the two child
subtrees $\theta_{[b]} \omega, \theta_{[c]} \omega$ are mutually independent under
`treeProductMeasure`. -/
theorem iIndepFun_root_and_two_subtrees {β E : Type*} [MeasurableSpace E] (π : Measure α)
    [IsProbabilityMeasure π] {b c : β} (hbc : b ≠ c) {g : α → E} {f₁ f₂ : (List β → α) → E}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    iIndepFun
      (fun (i : Fin 3) (ω : List β → α) ↦
        match i with
        | ⟨0, _⟩ => g (ω []) | ⟨1, _⟩ => f₁ (subtreeShift [b] ω)
        | ⟨2, _⟩ => f₂ (subtreeShift [c] ω))
      (treeProductMeasure β π) := by
  let idx : Fin 3 → Option β | ⟨0, _⟩ => none | ⟨1, _⟩ => some b | ⟨2, _⟩ => some c
  have hidx : Function.Injective idx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [idx, hbc, hbc.symm] at hij ⊢
  let φ : (i : Fin 3) → (branchIdx β (idx i) → α) → E
    | ⟨0, _⟩ => fun p ↦ g (p PUnit.unit) | ⟨1, _⟩ => f₁ | ⟨2, _⟩ => f₂
  have hφ : ∀ i : Fin 3, Measurable (φ i) := fun i ↦ by
    fin_cases i; exacts [hg.comp (measurable_pi_apply PUnit.unit), hf₁, hf₂]
  convert ((iIndepFun_branchDecomp (β := β) π).precomp hidx).comp φ hφ using 1
  funext i ω; fin_cases i <;> rfl

end TreeProductMeasure

/-! ### 2. Cascade weights, level-$k$ masses, and first-moment propagation -/

section CascadeMass

variable {α β : Type*}

/-- Multiplicative cascade weight along a length-$k$ word $u : \mathrm{Fin}\,k \to \beta$:
$\prod_{r=0}^{k-1} W_{u(r)}(\omega(u(0),\dots,u(r-1)))$. -/
def cascadeWordWeight (W : β → α → ℝ) (k : ℕ) (u : Fin k → β) (ω : List β → α) : ℝ :=
  ∏ r : Fin k, W (u r) (ω (List.ofFn (fun j : Fin r.val ↦ u ⟨j.val, j.isLt.trans r.isLt⟩)))

theorem cascadeWordWeight_def (W : β → α → ℝ) (k : ℕ) (u : Fin k → β) (ω : List β → α) :
    cascadeWordWeight W k u ω =
      ∏ r : Fin k, W (u r) (ω (List.ofFn (fun j : Fin r.val ↦ u ⟨j.val, j.isLt.trans r.isLt⟩))) :=
        by
        rfl

@[simp]
theorem cascadeWordWeight_zero (W : β → α → ℝ) (u : Fin 0 → β) (ω : List β → α) :
    cascadeWordWeight W 0 u ω = 1 := by simp [cascadeWordWeight]

/-- Top-down factorization of a word weight at the root edge $u(0)$ and child subtree
$\theta_{[u(0)]} \omega$. -/
theorem cascadeWordWeight_succ (W : β → α → ℝ) (k : ℕ) (u : Fin (k + 1) → β) (ω : List β → α) :
    cascadeWordWeight W (k + 1) u ω =
      W (u 0) (ω []) * cascadeWordWeight W k (fun r ↦ u r.succ) (subtreeShift [u 0] ω) := by
  rw [cascadeWordWeight_def, Fin.prod_univ_succ, cascadeWordWeight_def]
  congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [subtreeShift_apply]; refine congrArg (W (u r.succ)) (congrArg ω ?_)
  rw [List.singleton_append]; exact List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp

/-- `cascadeWordWeight W k u` is measurable when every single-step weight $W_b$ is measurable. -/
@[fun_prop]
theorem measurable_cascadeWordWeight [MeasurableSpace α] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (k : ℕ) (u : Fin k → β) :
    Measurable (cascadeWordWeight W k u) := by
  unfold cascadeWordWeight
  exact Finset.measurable_prod _ fun r _ ↦ (hWm (u r)).comp (measurable_pi_apply _)

/-- Nonnegativity of `cascadeWordWeight` for nonnegative single-step weights. -/
theorem cascadeWordWeight_nonneg {W : β → α → ℝ} (hW0 : ∀ b x, 0 ≤ W b x) (k : ℕ)
    (u : Fin k → β) (ω : List β → α) : 0 ≤ cascadeWordWeight W k u ω :=
  Finset.prod_nonneg fun r _ ↦ hW0 (u r) _

/-- Level-$k$ total multiplicative cascade mass
$M_k(\omega) = \sum_{u : \mathrm{Fin}\,k \to \beta} \prod_{r=0}^{k-1} W_{u(r)}(\omega(u|_{<r}))$. -/
def cascadeMass [Fintype β] (W : β → α → ℝ) (k : ℕ) (ω : List β → α) : ℝ :=
  ∑ u : Fin k → β, cascadeWordWeight W k u ω

theorem cascadeMass_def [Fintype β] (W : β → α → ℝ) (k : ℕ) (ω : List β → α) :
    cascadeMass W k ω = ∑ u : Fin k → β, cascadeWordWeight W k u ω := by rfl

@[simp]
theorem cascadeMass_zero [Fintype β] (W : β → α → ℝ) (ω : List β → α) :
    cascadeMass W 0 ω = 1 := by simp [cascadeMass]

/-- Top-down branching recursion for level-$(k+1)$ cascade masses across first-generation
subtrees. -/
theorem cascadeMass_succ [Fintype β] (W : β → α → ℝ) (k : ℕ) (ω : List β → α) :
    cascadeMass W (k + 1) ω =
      ∑ b : β, W b (ω []) * cascadeMass W k (subtreeShift [b] ω) := by
  rw [cascadeMass_def, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ β)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cascadeMass_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [cascadeWordWeight_succ,
    show (fun r : Fin k ↦ (Fin.consEquiv (fun _ : Fin (k + 1) ↦ β) (b, v)) r.succ) = v from
      funext fun r ↦ by simp]; simp

/-- Level-$1$ cascade mass equals the sum of root edge weights $\sum_b W_b(\omega([]))$. -/
theorem cascadeMass_one [Fintype β] (W : β → α → ℝ) (ω : List β → α) :
    cascadeMass W 1 ω = ∑ b : β, W b (ω []) := by simp [cascadeMass_succ]

/-- `cascadeMass W k` is measurable whenever each weight $W_b$ is measurable. -/
@[fun_prop]
theorem measurable_cascadeMass [MeasurableSpace α] [Fintype β] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (k : ℕ) : Measurable (cascadeMass W k) := by
  unfold cascadeMass
  exact Finset.measurable_sum _ fun u _ ↦ measurable_cascadeWordWeight hWm k u

/-- Nonnegativity of `cascadeMass` for nonnegative single-step weights. -/
theorem cascadeMass_nonneg [Fintype β] {W : β → α → ℝ} (hW0 : ∀ b x, 0 ≤ W b x) (k : ℕ)
    (ω : List β → α) : 0 ≤ cascadeMass W k ω :=
  Finset.sum_nonneg fun u _ ↦ cascadeWordWeight_nonneg hW0 k u ω

/-- Each level-$k$ cascade mass is integrable under `treeProductMeasure` when the single-step
weights are measurable and $\pi$-integrable. -/
theorem integrable_cascadeMass [MeasurableSpace α] [Fintype β] {π : Measure α}
    [IsProbabilityMeasure π] {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b))
    (hWi : ∀ b, Integrable (W b) π) (k : ℕ) :
    Integrable (cascadeMass W k) (treeProductMeasure β π) := by
  induction k with
  | zero => rw [funext (cascadeMass_zero W)]; exact integrable_const (1 : ℝ)
  | succ k ih =>
    rw [funext (cascadeMass_succ W k)]
    exact integrable_finsetSum _ fun b _ ↦
      (indepFun_eval_nil_subtreeShift_singleton π (hWm b) (measurable_cascadeMass hWm k) b
        ).integrable_mul
        (integrable_comp_measurePreserving (measurePreserving_eval_treeProductMeasure β π [])
          (hWi b))
        (integrable_comp_measurePreserving (measurePreserving_subtreeShift π [b]) ih)

/-- First-moment propagation: $\mathbb{E}[M_k] = \bigl(\sum_b \int W_b\,\mathrm{d}\pi\bigr)^k$. -/
theorem integral_cascadeMass_eq_pow [MeasurableSpace α] [Fintype β] {π : Measure α}
    [IsProbabilityMeasure π] {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b))
    (hWi : ∀ b, Integrable (W b) π) (k : ℕ) :
    ∫ ω, cascadeMass W k ω ∂(treeProductMeasure β π) = (∑ b : β, ∫ x, W b x ∂π) ^ k := by
  induction k with
  | zero => simp [cascadeMass_zero]
  | succ k ih =>
    simp_rw [cascadeMass_succ]
    rw [integral_finsetSum _ fun b _ ↦
      show Integrable (fun ω ↦ W b (ω []) * cascadeMass W k (subtreeShift [b] ω))
          (treeProductMeasure β π) from
        (indepFun_eval_nil_subtreeShift_singleton π (hWm b) (measurable_cascadeMass hWm k) b
          ).integrable_mul
          (integrable_comp_measurePreserving
            (measurePreserving_eval_treeProductMeasure β π []) (hWi b))
          (integrable_comp_measurePreserving (measurePreserving_subtreeShift π [b])
            (integrable_cascadeMass hWm hWi k))]
    have hterm : ∀ b : β,
        ∫ ω, W b (ω []) * cascadeMass W k (subtreeShift [b] ω) ∂(treeProductMeasure β π) =
          (∫ x, W b x ∂π) * (∑ c : β, ∫ x, W c x ∂π) ^ k := fun b ↦ by
      rw [(indepFun_eval_nil_subtreeShift_singleton π (hWm b) (measurable_cascadeMass hWm k) b
          ).integral_fun_mul_eq_mul_integral
          ((hWm b).comp (measurable_pi_apply [])).aestronglyMeasurable
          ((measurable_cascadeMass hWm k).comp (measurable_subtreeShift [b])).aestronglyMeasurable,
        integral_comp_measurePreserving (measurePreserving_eval_treeProductMeasure β π [])
          (hWm b).aestronglyMeasurable,
        integral_comp_measurePreserving (measurePreserving_subtreeShift π [b])
          (measurable_cascadeMass hWm k).aestronglyMeasurable, ih]
    simp_rw [hterm, ← Finset.sum_mul, pow_succ']

/-- Under the unit-mean normalization $\sum_b \int W_b\,\mathrm{d}\pi = 1$, every level-$k$
cascade mass has expectation $1$. -/
theorem integral_cascadeMass [MeasurableSpace α] [Fintype β] {π : Measure α}
    [IsProbabilityMeasure π] {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b))
    (hWi : ∀ b, Integrable (W b) π) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1) (k : ℕ) :
    ∫ ω, cascadeMass W k ω ∂(treeProductMeasure β π) = 1 := by
  rw [integral_cascadeMass_eq_pow hWm hWi k, hmean, one_pow]

end CascadeMass

/-! ### 3. $L^2$ increment orthogonality and second-moment propagation -/

section L2Convergence

variable {α : Type*} [MeasurableSpace α]

private lemma memLp_two_mul_subtreeShift {β : Type*} {π : Measure α} [IsProbabilityMeasure π]
    {g : α → ℝ} {f : (List β → α) → ℝ} (hgm : Measurable g) (hfm : Measurable f)
    (hg2 : MemLp g 2 π) (hf2 : MemLp f 2 (treeProductMeasure β π)) (b : β) :
    MemLp (fun ω : List β → α ↦ g (ω []) * f (subtreeShift [b] ω)) 2 (treeProductMeasure β π) := by
  have hm : Measurable (fun ω : List β → α ↦ g (ω []) * f (subtreeShift [b] ω)) :=
    (hgm.comp (measurable_pi_apply [])).mul (hfm.comp (measurable_subtreeShift [b]))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [mul_pow]
  exact (indepFun_eval_nil_subtreeShift_singleton π (hgm.pow_const 2) (hfm.pow_const 2) b
    ).integrable_mul
    (integrable_comp_measurePreserving (measurePreserving_eval_treeProductMeasure β π [])
      ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mp hg2))
    (integrable_comp_measurePreserving (measurePreserving_subtreeShift π [b])
      ((memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mp hf2))

variable {β : Type*} [Fintype β]

/-- Each level-$k$ cascade mass belongs to $L^2$ under `treeProductMeasure` when each weight
$W_b$ is measurable and in $L^2(\pi)$. -/
theorem memLp_two_cascadeMass {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π) (k : ℕ) :
    MemLp (cascadeMass W k) 2 (treeProductMeasure β π) := by
  induction k with
  | zero => rw [funext (cascadeMass_zero W)]; exact memLp_const (1 : ℝ)
  | succ k ih =>
    rw [funext (cascadeMass_succ W k)]
    exact memLp_finsetSum _ fun b _ ↦
      memLp_two_mul_subtreeShift (hWm b) (measurable_cascadeMass hWm k) (hW2 b) ih b

private lemma integral_cascadeMass_succ_sub_eq_zero {π : Measure α} [IsProbabilityMeasure π]
    {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) (hWi : ∀ b, Integrable (W b) π)
    (hmean : ∑ b : β, ∫ x, W b x ∂π = 1) (k : ℕ) :
    ∫ ω, (cascadeMass W (k + 1) ω - cascadeMass W k ω) ∂(treeProductMeasure β π) = 0 := by
  rw [integral_sub (integrable_cascadeMass hWm hWi (k + 1)) (integrable_cascadeMass hWm hWi k),
    integral_cascadeMass hWm hWi hmean (k + 1), integral_cascadeMass hWm hWi hmean k, sub_self]

private lemma integral_sum_mul_subtreeShift_mul_sum {π : Measure α} [IsProbabilityMeasure π]
    {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    {f g : (List β → α) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp f 2 (treeProductMeasure β π)) (hg2 : MemLp g 2 (treeProductMeasure β π))
    (hf0 : ∫ ω, f ω ∂(treeProductMeasure β π) = 0) :
    ∫ ω, (∑ b : β, W b (ω []) * f (subtreeShift [b] ω)) *
        (∑ c : β, W c (ω []) * g (subtreeShift [c] ω)) ∂(treeProductMeasure β π) =
      (∑ b : β, ∫ x, (W b x) ^ 2 ∂π) * ∫ ω, f ω * g ω ∂(treeProductMeasure β π) := by
  have hint : ∀ b c : β, Integrable (fun ω : List β → α ↦
      (W b (ω []) * f (subtreeShift [b] ω)) * (W c (ω []) * g (subtreeShift [c] ω)))
      (treeProductMeasure β π) := fun b c ↦
    (memLp_two_mul_subtreeShift (hWm b) hfm (hW2 b) hf2 b).integrable_mul
      (memLp_two_mul_subtreeShift (hWm c) hgm (hW2 c) hg2 c)
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ hint b c]
  have hinner : ∀ b : β,
      ∫ ω, (∑ c : β, (W b (ω []) * f (subtreeShift [b] ω)) *
          (W c (ω []) * g (subtreeShift [c] ω))) ∂(treeProductMeasure β π) =
        (∫ x, (W b x) ^ 2 ∂π) * ∫ ω, f ω * g ω ∂(treeProductMeasure β π) := fun b ↦ by
    rw [integral_finsetSum _ fun c _ ↦ hint b c, Finset.sum_eq_single b]
    · simp_rw [show ∀ ω,
          (W b (ω []) * f (subtreeShift [b] ω)) * (W b (ω []) * g (subtreeShift [b] ω)) =
            (W b (ω [])) ^ 2 * (f (subtreeShift [b] ω) * g (subtreeShift [b] ω)) from
          fun ω ↦ by ring]
      have hfgm : Measurable (fun ω : List β → α ↦ f ω * g ω) := hfm.mul hgm
      rw [(indepFun_eval_nil_subtreeShift_singleton π ((hWm b).pow_const 2) hfgm b
          ).integral_fun_mul_eq_mul_integral
          (((hWm b).pow_const 2).comp (measurable_pi_apply [])).aestronglyMeasurable
          (hfgm.comp (measurable_subtreeShift [b])).aestronglyMeasurable,
        integral_comp_measurePreserving (measurePreserving_eval_treeProductMeasure β π [])
          ((hWm b).pow_const 2).aestronglyMeasurable,
        integral_comp_measurePreserving (measurePreserving_subtreeShift π [b])
          hfgm.aestronglyMeasurable]
    · intro c _ hcb
      simp_rw [show ∀ ω,
          (W b (ω []) * f (subtreeShift [b] ω)) * (W c (ω []) * g (subtreeShift [c] ω)) =
            (W b (ω []) * W c (ω []) * g (subtreeShift [c] ω)) * f (subtreeShift [b] ω) from
          fun ω ↦ by ring]
      have hφm : Measurable (fun p : α × (List β → α) ↦ W b p.1 * W c p.1 * g p.2) :=
        (((hWm b).comp measurable_fst).mul ((hWm c).comp measurable_fst)).mul
          (hgm.comp measurable_snd)
      rw [(indepFun_root_prod_subtreeShift_singleton π hcb).integral_fun_comp_mul_comp
          ((measurable_pi_apply []).prodMk (measurable_subtreeShift [c])).aemeasurable
          (measurable_subtreeShift [b]).aemeasurable
          hφm.aestronglyMeasurable hfm.aestronglyMeasurable,
        integral_comp_measurePreserving (measurePreserving_subtreeShift π [b])
          hfm.aestronglyMeasurable, hf0, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hinner, ← Finset.sum_mul]

/-- **Geometric $L^2$ increment decay**: under unit mean $\sum_b \int W_b\,\mathrm{d}\pi = 1$,
the squared $L^2$ norm of the level-$k$ increment satisfies
$\mathbb{E}[(M_{k+1} - M_k)^2] = \rho^k \int \bigl(\sum_b W_b - 1\bigr)^2\,\mathrm{d}\pi$
with $\rho = \sum_b \int W_b^2\,\mathrm{d}\pi$. -/
theorem integral_cascadeMass_succ_sub_sq {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hmean : ∑ b : β, ∫ x, W b x ∂π = 1) (k : ℕ) :
    ∫ ω, (cascadeMass W (k + 1) ω - cascadeMass W k ω) ^ 2 ∂(treeProductMeasure β π) =
      (∑ b : β, ∫ x, (W b x) ^ 2 ∂π) ^ k * ∫ x, ((∑ b : β, W b x) - 1) ^ 2 ∂π := by
  have hWi : ∀ b, Integrable (W b) π := fun b ↦ (hW2 b).integrable one_le_two
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, cascadeMass_one, cascadeMass_zero]
    exact integral_comp_measurePreserving (measurePreserving_eval_treeProductMeasure β π [])
      ((((Finset.measurable_sum _ fun b _ ↦ hWm b).sub measurable_const).pow_const 2
        ).aestronglyMeasurable)
  | succ k ih =>
    let Δ : (List β → α) → ℝ := fun ω ↦ cascadeMass W (k + 1) ω - cascadeMass W k ω
    have hΔm : Measurable Δ :=
      (measurable_cascadeMass hWm (k + 1)).sub (measurable_cascadeMass hWm k)
    have hΔ2 : MemLp Δ 2 (treeProductMeasure β π) :=
      (memLp_two_cascadeMass hWm hW2 (k + 1)).sub (memLp_two_cascadeMass hWm hW2 k)
    have hsq_lhs : (fun ω ↦ (cascadeMass W (k + 2) ω - cascadeMass W (k + 1) ω) ^ 2) =
        fun ω ↦ (∑ b : β, W b (ω []) * Δ (subtreeShift [b] ω)) *
          (∑ c : β, W c (ω []) * Δ (subtreeShift [c] ω)) := funext fun ω ↦ by
      rw [cascadeMass_succ W (k + 1), cascadeMass_succ W k, ← Finset.sum_sub_distrib, sq]
      congr 1 <;> exact Finset.sum_congr rfl fun b _ ↦ by dsimp [Δ]; ring
    rw [hsq_lhs, integral_sum_mul_subtreeShift_mul_sum hWm hW2 hΔm hΔm hΔ2 hΔ2
        (integral_cascadeMass_succ_sub_eq_zero hWm hWi hmean k)]
    simp_rw [← sq]; rw [ih, pow_succ', mul_assoc]

private lemma integral_cascadeMass_succ_sub_mul_eq_zero {π : Measure α} [IsProbabilityMeasure π]
    {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hmean : ∑ b : β, ∫ x, W b x ∂π = 1) (k : ℕ) :
    ∫ ω, (cascadeMass W (k + 1) ω - cascadeMass W k ω) * cascadeMass W k ω
      ∂(treeProductMeasure β π) = 0 := by
  have hWi : ∀ b, Integrable (W b) π := fun b ↦ (hW2 b).integrable one_le_two
  induction k with
  | zero => simpa [cascadeMass_zero] using integral_cascadeMass_succ_sub_eq_zero hWm hWi hmean 0
  | succ k ih =>
    let Δ : (List β → α) → ℝ := fun ω ↦ cascadeMass W (k + 1) ω - cascadeMass W k ω
    have hΔm : Measurable Δ :=
      (measurable_cascadeMass hWm (k + 1)).sub (measurable_cascadeMass hWm k)
    have hΔ2 : MemLp Δ 2 (treeProductMeasure β π) :=
      (memLp_two_cascadeMass hWm hW2 (k + 1)).sub (memLp_two_cascadeMass hWm hW2 k)
    have hstep : ∀ ω, cascadeMass W (k + 2) ω - cascadeMass W (k + 1) ω =
        ∑ b : β, W b (ω []) * Δ (subtreeShift [b] ω) := fun ω ↦ by
      rw [cascadeMass_succ W (k + 1), cascadeMass_succ W k, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by dsimp [Δ]; ring
    simp_rw [hstep, cascadeMass_succ W k]
    rw [integral_sum_mul_subtreeShift_mul_sum hWm hW2 hΔm (measurable_cascadeMass hWm k) hΔ2
        (memLp_two_cascadeMass hWm hW2 k)
        (integral_cascadeMass_succ_sub_eq_zero hWm hWi hmean k), ih, mul_zero]

/-- **Exact second moment of $M_k$**:
$\mathbb{E}[M_k^2] = 1 + \bigl(\sum_{j=0}^{k-1} \rho^j\bigr)
\int \bigl(\sum_b W_b - 1\bigr)^2\,\mathrm{d}\pi$. -/
theorem integral_cascadeMass_sq {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hmean : ∑ b : β, ∫ x, W b x ∂π = 1) (k : ℕ) :
    ∫ ω, (cascadeMass W k ω) ^ 2 ∂(treeProductMeasure β π) =
      1 + (∑ j ∈ Finset.range k, (∑ b : β, ∫ x, (W b x) ^ 2 ∂π) ^ j) *
        ∫ x, ((∑ b : β, W b x) - 1) ^ 2 ∂π := by
  induction k with
  | zero => simp [cascadeMass_zero]
  | succ k ih =>
    have hM2 := memLp_two_cascadeMass hWm hW2 k
    have hΔ2 : MemLp (fun ω ↦ cascadeMass W (k + 1) ω - cascadeMass W k ω) 2
        (treeProductMeasure β π) := (memLp_two_cascadeMass hWm hW2 (k + 1)).sub hM2
    have h1 : Integrable (fun ω ↦ (cascadeMass W k ω) ^ 2) (treeProductMeasure β π) :=
      (memLp_two_iff_integrable_sq (measurable_cascadeMass hWm k).aestronglyMeasurable).mp hM2
    have h2 : Integrable (fun ω ↦ 2 * ((cascadeMass W (k + 1) ω - cascadeMass W k ω) *
        cascadeMass W k ω)) (treeProductMeasure β π) := (hΔ2.integrable_mul hM2).const_mul 2
    have h12 : Integrable (fun ω ↦ (cascadeMass W k ω) ^ 2 +
        2 * ((cascadeMass W (k + 1) ω - cascadeMass W k ω) * cascadeMass W k ω))
        (treeProductMeasure β π) := h1.add h2
    have h3 : Integrable (fun ω ↦ (cascadeMass W (k + 1) ω - cascadeMass W k ω) ^ 2)
        (treeProductMeasure β π) := (memLp_two_iff_integrable_sq hΔ2.aestronglyMeasurable).mp hΔ2
    have hsq : (fun ω ↦ (cascadeMass W (k + 1) ω) ^ 2) =
        fun ω ↦ ((cascadeMass W k ω) ^ 2 +
          2 * ((cascadeMass W (k + 1) ω - cascadeMass W k ω) * cascadeMass W k ω)) +
          (cascadeMass W (k + 1) ω - cascadeMass W k ω) ^ 2 := funext fun ω ↦ by ring
    rw [hsq, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
      integral_cascadeMass_succ_sub_mul_eq_zero hWm hW2 hmean k, mul_zero, add_zero, ih,
      integral_cascadeMass_succ_sub_sq hWm hW2 hmean k, Finset.sum_range_succ, add_mul, add_assoc]

end L2Convergence

/-! ### 4. Pointwise and $L^2$ limit, smoothing equation, strict positivity, and good set -/

section CascadeLimitDefs

variable {α β : Type*} [Fintype β]

/-- Pointwise limit functional of a nonnegative multiplicative cascade:
$M_\infty(\omega) = (\limsup_{k \to \infty} \mathrm{ofReal}(M_k(\omega))).\mathrm{toReal}$. -/
def cascadeLimit (W : β → α → ℝ) (ω : List β → α) : ℝ :=
  (Filter.limsup (fun k ↦ ENNReal.ofReal (cascadeMass W k ω)) Filter.atTop).toReal

theorem cascadeLimit_def (W : β → α → ℝ) (ω : List β → α) :
    cascadeLimit W ω =
      (Filter.limsup (fun k ↦ ENNReal.ofReal (cascadeMass W k ω)) Filter.atTop).toReal := by rfl

/-- Nonnegativity of `cascadeLimit`. -/
theorem cascadeLimit_nonneg (W : β → α → ℝ) (ω : List β → α) : 0 ≤ cascadeLimit W ω :=
  ENNReal.toReal_nonneg

private lemma cascadeLimit_eq_of_tendsto {W : β → α → ℝ} {ω : List β → α} {L : ℝ}
    (hL : 0 ≤ L) (ht : Tendsto (fun k ↦ cascadeMass W k ω) atTop (𝓝 L)) :
    cascadeLimit W ω = L := by
  have ht' : Tendsto (fun k ↦ ENNReal.ofReal (cascadeMass W k ω)) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp ht
  rw [cascadeLimit_def, ht'.limsup_eq, ENNReal.toReal_ofReal hL]

/-- The shift-invariant full-measure Borel event on which all subtrees converge to a strictly
positive limit satisfying the smoothing fixed-point equation. -/
def cascadeGoodSet (W : β → α → ℝ) : Set (List β → α) :=
  {ω | ∀ u : List β,
    Filter.Tendsto (fun k ↦ cascadeMass W k (subtreeShift u ω)) Filter.atTop
      (𝓝 (cascadeLimit W (subtreeShift u ω))) ∧
    0 < cascadeLimit W (subtreeShift u ω) ∧
    cascadeLimit W (subtreeShift u ω) =
      ∑ b : β, W b (ω u) * cascadeLimit W (subtreeShift (u ++ [b]) ω)}

theorem cascadeGoodSet_def (W : β → α → ℝ) :
    cascadeGoodSet W = {ω | ∀ u : List β,
      Filter.Tendsto (fun k ↦ cascadeMass W k (subtreeShift u ω)) Filter.atTop
        (𝓝 (cascadeLimit W (subtreeShift u ω))) ∧
      0 < cascadeLimit W (subtreeShift u ω) ∧
      cascadeLimit W (subtreeShift u ω) =
        ∑ b : β, W b (ω u) * cascadeLimit W (subtreeShift (u ++ [b]) ω)} := by rfl

@[grind =]
theorem mem_cascadeGoodSet_iff {W : β → α → ℝ} {ω : List β → α} :
    ω ∈ cascadeGoodSet W ↔ ∀ u : List β,
      Filter.Tendsto (fun k ↦ cascadeMass W k (subtreeShift u ω)) Filter.atTop
        (𝓝 (cascadeLimit W (subtreeShift u ω))) ∧
      0 < cascadeLimit W (subtreeShift u ω) ∧
      cascadeLimit W (subtreeShift u ω) =
        ∑ b : β, W b (ω u) * cascadeLimit W (subtreeShift (u ++ [b]) ω) := by rfl

/-- `cascadeGoodSet W` is invariant under every subtree shift. -/
theorem subtreeShift_mem_cascadeGoodSet {W : β → α → ℝ} {ω : List β → α}
    (hω : ω ∈ cascadeGoodSet W) (u : List β) :
    subtreeShift u ω ∈ cascadeGoodSet W := fun v ↦ by
  rcases hω (u ++ v) with ⟨h1, h2, h3⟩
  refine ⟨by simpa [subtreeShift_append] using h1, by simpa [subtreeShift_append] using h2, ?_⟩
  simpa [subtreeShift_append, subtreeShift_apply, List.append_assoc] using h3

/-- Every $\omega \in \mathrm{cascadeGoodSet}\,W$ has strictly positive cascade limit. -/
theorem pos_of_mem_cascadeGoodSet {W : β → α → ℝ} {ω : List β → α} (hω : ω ∈ cascadeGoodSet W) :
    0 < cascadeLimit W ω := by simpa [subtreeShift_nil] using (hω []).2.1

/-- Every $\omega \in \mathrm{cascadeGoodSet}\,W$ satisfies the smoothing equation at the root. -/
theorem eq_sum_of_mem_cascadeGoodSet {W : β → α → ℝ} {ω : List β → α}
    (hω : ω ∈ cascadeGoodSet W) :
    cascadeLimit W ω = ∑ b : β, W b (ω []) * cascadeLimit W (subtreeShift [b] ω) := by
  simpa [subtreeShift_nil] using (hω []).2.2

/-- Every $\omega \in \mathrm{cascadeGoodSet}\,W$ has convergent level-$k$ masses at the root. -/
theorem tendsto_of_mem_cascadeGoodSet {W : β → α → ℝ} {ω : List β → α}
    (hω : ω ∈ cascadeGoodSet W) :
    Filter.Tendsto (fun k ↦ cascadeMass W k ω) Filter.atTop (𝓝 (cascadeLimit W ω)) := by
  simpa [subtreeShift_nil] using (hω []).1

end CascadeLimitDefs

section CascadeLimit

variable {α β : Type*} [MeasurableSpace α] [Fintype β]

/-- `cascadeLimit W` is measurable whenever every single-step weight $W_b$ is measurable. -/
@[fun_prop]
theorem measurable_cascadeLimit {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) :
    Measurable (cascadeLimit W) :=
  (Measurable.limsup fun k ↦
    ENNReal.measurable_ofReal.comp (measurable_cascadeMass hWm k)).ennreal_toReal

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf2 : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  have hf1 : Integrable (fun ω ↦ |f ω|) μ := (hf2.integrable one_le_two).abs
  have hfsq : Integrable (fun ω ↦ (f ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  set m := ∫ ω, |f ω| ∂μ
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * |f ω|) μ := hfsq.sub (hf1.const_mul (2 * m))
  have h0 : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|f ω| - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * |f ω|) + m ^ 2 :=
    funext fun ω ↦ by
      linarith [sq_abs (f ω), show (|f ω| - m) ^ 2 = |f ω| ^ 2 - 2 * m * |f ω| + m ^ 2 by ring]
  rw [hexp, integral_add hsub (integrable_const (m ^ 2)),
    integral_sub hfsq (hf1.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h0
  have hsq : m ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by linarith
  exact (Real.le_sqrt (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hsq

private lemma measurable_abs_increment {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) (k : ℕ) :
    Measurable (fun ω : List β → α ↦
      ENNReal.ofReal |cascadeMass W (k + 1) ω - cascadeMass W k ω|) :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    ((measurable_cascadeMass hWm (k + 1)).sub (measurable_cascadeMass hWm k)))

private lemma lintegral_tsum_abs_increment_lt_top {π : Measure α} [IsProbabilityMeasure π]
    {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hmean : ∑ b : β, ∫ x, W b x ∂π = 1) (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) :
    ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal |cascadeMass W (k + 1) ω - cascadeMass W k ω|
      ∂(treeProductMeasure β π) < ⊤ := by
  set ρ := ∑ b : β, ∫ x, (W b x) ^ 2 ∂π
  set V := ∫ x, ((∑ b : β, W b x) - 1) ^ 2 ∂π
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun b _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsqrtρ_nn : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hsqrtρ_lt : Real.sqrt ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hρ
  rw [lintegral_tsum fun k ↦ (measurable_abs_increment hWm k).aemeasurable]
  have hle : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal |cascadeMass W (k + 1) ω - cascadeMass W k ω|
        ∂(treeProductMeasure β π) ≤ ENNReal.ofReal (Real.sqrt V * (Real.sqrt ρ) ^ k) := fun k ↦ by
    have hΔ2 : MemLp (fun ω ↦ cascadeMass W (k + 1) ω - cascadeMass W k ω) 2
        (treeProductMeasure β π) :=
      (memLp_two_cascadeMass hWm hW2 (k + 1)).sub (memLp_two_cascadeMass hWm hW2 k)
    rw [← ofReal_integral_eq_lintegral_ofReal (hΔ2.integrable one_le_two).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_pow : Real.sqrt (ρ ^ k) = (Real.sqrt ρ) ^ k := by
      rw [← Real.sqrt_sq (pow_nonneg hsqrtρ_nn k), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ_nn]
    calc ∫ ω, |cascadeMass W (k + 1) ω - cascadeMass W k ω| ∂(treeProductMeasure β π)
        ≤ Real.sqrt (∫ ω, (cascadeMass W (k + 1) ω - cascadeMass W k ω) ^ 2
            ∂(treeProductMeasure β π)) := integral_abs_le_sqrt_integral_sq hΔ2
      _ = Real.sqrt (ρ ^ k * V) := by rw [integral_cascadeMass_succ_sub_sq hWm hW2 hmean k]
      _ = Real.sqrt V * (Real.sqrt ρ) ^ k := by
          rw [Real.sqrt_mul (pow_nonneg hρ_nn k), hsqrt_pow, mul_comm]
  have hsum : Summable (fun k : ℕ ↦ Real.sqrt V * (Real.sqrt ρ) ^ k) :=
    (summable_geometric_of_lt_one hsqrtρ_nn hsqrtρ_lt).mul_left (Real.sqrt V)
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  exact (tsum_le_tsum hle).trans_lt <|
    (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm.trans_lt ENNReal.ofReal_lt_top

/-- **Almost-sure convergence of $L^2$-bounded multiplicative cascades**: when $W_b \ge 0$,
$\sum_b \int W_b\,\mathrm{d}\pi = 1$, and $\sum_b \int W_b^2\,\mathrm{d}\pi < 1$, the level-$k$
masses $M_k$ converge almost surely to `cascadeLimit`. -/
theorem ae_tendsto_cascadeMass {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) :
    ∀ᵐ ω ∂(treeProductMeasure β π),
      Filter.Tendsto (fun k ↦ cascadeMass W k ω) Filter.atTop (𝓝 (cascadeLimit W ω)) := by
  have hlt := lintegral_tsum_abs_increment_lt_top hWm hW2 hmean hρ
  filter_upwards [ae_lt_top (Measurable.tsum (measurable_abs_increment hWm)) hlt.ne] with ω hω
  let g : ℕ → NNReal := fun k ↦ ⟨|cascadeMass W (k + 1) ω - cascadeMass W k ω|, abs_nonneg _⟩
  have heq : (fun k : ℕ ↦ (g k : ℝ≥0∞)) =
      fun k ↦ ENNReal.ofReal |cascadeMass W (k + 1) ω - cascadeMass W k ω| :=
    funext fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)).symm
  have hsum : Summable (fun k : ℕ ↦ cascadeMass W (k + 1) ω - cascadeMass W k ω) :=
    Summable.of_abs <| (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := g)).mp
      (by rw [heq]; exact hω.ne)
  have ht : Tendsto (fun k ↦ cascadeMass W k ω) atTop
      (𝓝 (1 + ∑' j : ℕ, (cascadeMass W (j + 1) ω - cascadeMass W j ω))) := by
    rw [show (fun k : ℕ ↦ cascadeMass W k ω) =
        fun k ↦ 1 + ∑ j ∈ Finset.range k, (cascadeMass W (j + 1) ω - cascadeMass W j ω) from
      funext fun k ↦ by
        rw [Finset.sum_range_sub (fun j ↦ cascadeMass W j ω) k, cascadeMass_zero]; ring]
    exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  rwa [cascadeLimit_eq_of_tendsto (ge_of_tendsto' ht fun k ↦ cascadeMass_nonneg hW0 k ω) ht]

/-- Under $\sum_b \int W_b\,\mathrm{d}\pi = 1$ and $\sum_b \int W_b^2\,\mathrm{d}\pi < 1$, the
cascade limit belongs to $L^2$. -/
theorem memLp_two_cascadeLimit {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) :
    MemLp (cascadeLimit W) 2 (treeProductMeasure β π) := by
  rw [memLp_two_iff_integrable_sq ((measurable_cascadeLimit hWm).aestronglyMeasurable)]
  set ρ := ∑ b : β, ∫ x, (W b x) ^ 2 ∂π
  set V := ∫ x, ((∑ b : β, W b x) - 1) ^ 2 ∂π
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun b _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hbound : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((cascadeMass W k ω) ^ 2) ∂(treeProductMeasure β π) ≤
        ENNReal.ofReal (1 + V / (1 - ρ)) := fun k ↦ by
    have hsq_int := (memLp_two_iff_integrable_sq
      (measurable_cascadeMass hWm k).aestronglyMeasurable).mp (memLp_two_cascadeMass hWm hW2 k)
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_cascadeMass_sq hWm hW2 hmean k]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom : ∑ j ∈ Finset.range k, ρ ^ j ≤ 1 / (1 - ρ) := by
      rw [geom_sum_eq hρ.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_nn k)) (sub_pos.mpr hρ).le
    linarith [(mul_le_mul_of_nonneg_right hgeom hV_nn).trans_eq (show 1 / (1 - ρ) * V =
      V / (1 - ρ) by ring)]
  have hae_lim :
      (fun ω ↦ ENNReal.ofReal ((cascadeLimit W ω) ^ 2)) =ᵐ[treeProductMeasure β π]
        fun ω ↦ liminf (fun k ↦ ENNReal.ofReal ((cascadeMass W k ω) ^ 2)) atTop := by
    filter_upwards [ae_tendsto_cascadeMass hWm hW2 hW0 hmean hρ] with ω hω
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
  have hlint_lt :
      ∫⁻ ω, ENNReal.ofReal ((cascadeLimit W ω) ^ 2) ∂(treeProductMeasure β π) < ⊤ :=
    (lintegral_congr_ae hae_lim).trans_lt <|
      ((lintegral_liminf_le fun k ↦
        ENNReal.measurable_ofReal.comp ((measurable_cascadeMass hWm k).pow_const 2)).trans
        (liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently)).trans_lt
        ENNReal.ofReal_lt_top
  refine ⟨((measurable_cascadeLimit hWm).pow_const 2).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hlint_lt

/-- Under $\sum_b \int W_b\,\mathrm{d}\pi = 1$ and $\sum_b \int W_b^2\,\mathrm{d}\pi < 1$, the
cascade limit is integrable. -/
theorem integrable_cascadeLimit {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) :
    Integrable (cascadeLimit W) (treeProductMeasure β π) :=
  (memLp_two_cascadeLimit hWm hW2 hW0 hmean hρ).integrable one_le_two

/-- **Unit expectation of the cascade limit**:
$\mathbb{E}[M_\infty] = 1$ when $W_b \ge 0$, $\sum_b \int W_b\,\mathrm{d}\pi = 1$, and
$\sum_b \int W_b^2\,\mathrm{d}\pi < 1$. -/
theorem integral_cascadeLimit {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) :
    ∫ ω, cascadeLimit W ω ∂(treeProductMeasure β π) = 1 := by
  have hWi : ∀ b, Integrable (W b) π := fun b ↦ (hW2 b).integrable one_le_two
  let S : (List β → α) → ℝ≥0∞ :=
    fun ω ↦ ∑' k : ℕ, ENNReal.ofReal |cascadeMass W (k + 1) ω - cascadeMass W k ω|
  have hSm : Measurable S := Measurable.tsum (measurable_abs_increment hWm)
  have hS_lt : ∫⁻ ω, S ω ∂(treeProductMeasure β π) < ⊤ :=
    lintegral_tsum_abs_increment_lt_top hWm hW2 hmean hρ
  let bound : (List β → α) → ℝ := fun ω ↦ 1 + (S ω).toReal
  have hbound_int : Integrable bound (treeProductMeasure β π) :=
    (integrable_const (1 : ℝ)).add ⟨hSm.ennreal_toReal.aestronglyMeasurable,
      (lintegral_mono fun ω ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
      ).trans_lt hS_lt⟩
  have hdom : ∀ k : ℕ, ∀ᵐ ω ∂(treeProductMeasure β π), ‖cascadeMass W k ω‖ ≤ bound ω := fun k ↦ by
    filter_upwards [ae_lt_top hSm hS_lt.ne] with ω hω
    have htel : cascadeMass W k ω =
        1 + ∑ j ∈ Finset.range k, (cascadeMass W (j + 1) ω - cascadeMass W j ω) := by
      rw [Finset.sum_range_sub (fun j ↦ cascadeMass W j ω) k, cascadeMass_zero]; ring
    have hfin_le : ∑ j ∈ Finset.range k, |cascadeMass W (j + 1) ω - cascadeMass W j ω| ≤
        (S ω).toReal := by
      have h1 : ENNReal.ofReal
          (∑ j ∈ Finset.range k, |cascadeMass W (j + 1) ω - cascadeMass W j ω|) ≤ S ω := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        exact sum_le_tsum (Finset.range k)
      exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ▸
        ENNReal.toReal_mono hω.ne h1
    calc ‖cascadeMass W k ω‖
        = |1 + ∑ j ∈ Finset.range k, (cascadeMass W (j + 1) ω - cascadeMass W j ω)| := by
          rw [Real.norm_eq_abs, htel]
      _ ≤ |1| + |∑ j ∈ Finset.range k, (cascadeMass W (j + 1) ω - cascadeMass W j ω)| :=
          abs_add_le _ _
      _ ≤ 1 + ∑ j ∈ Finset.range k, |cascadeMass W (j + 1) ω - cascadeMass W j ω| := by
          rw [abs_one]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 + (S ω).toReal := by linarith
  have ht := tendsto_integral_of_dominated_convergence bound
    (fun k ↦ (measurable_cascadeMass hWm k).aestronglyMeasurable) hbound_int hdom
    (ae_tendsto_cascadeMass hWm hW2 hW0 hmean hρ)
  rw [funext (integral_cascadeMass hWm hWi hmean)] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **Smoothing fixed-point equation**: almost surely,
$M_\infty(\omega) = \sum_{b \in \beta} W_b(\omega([]))\,M_\infty(\theta_{[b]} \omega)$. -/
theorem ae_cascadeLimit_eq_sum {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) :
    ∀ᵐ ω ∂(treeProductMeasure β π),
      cascadeLimit W ω = ∑ b : β, W b (ω []) * cascadeLimit W (subtreeShift [b] ω) := by
  have hroot := ae_tendsto_cascadeMass hWm hW2 hW0 hmean hρ
  have hchild : ∀ᵐ ω ∂(treeProductMeasure β π), ∀ b : β,
      Tendsto (fun k ↦ cascadeMass W k (subtreeShift [b] ω)) atTop
        (𝓝 (cascadeLimit W (subtreeShift [b] ω))) :=
    ae_all_iff.mpr fun b ↦
      (measurePreserving_subtreeShift π [b]).quasiMeasurePreserving.ae hroot
  filter_upwards [hroot, hchild] with ω hω hωb
  have h1 : Tendsto (fun k ↦ cascadeMass W (k + 1) ω) atTop (𝓝 (cascadeLimit W ω)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hω
  simp_rw [cascadeMass_succ] at h1
  exact tendsto_nhds_unique h1 (tendsto_finsetSum _ fun b _ ↦ (hωb b).const_mul (W b (ω [])))

/-- **Strict positivity of the cascade limit**: if $|\beta| \ge 2$ and each weight $W_b$ is
$\pi$-almost surely positive, then $M_\infty > 0$ almost surely. -/
theorem ae_pos_cascadeLimit {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) (hcard : 2 ≤ Fintype.card β)
    (hWpos : ∀ b, ∀ᵐ x ∂π, 0 < W b x) :
    ∀ᵐ ω ∂(treeProductMeasure β π), 0 < cascadeLimit W ω := by
  let P := treeProductMeasure β π
  let A : Set (List β → α) := {ω | cascadeLimit W ω = 0}
  have hAm : MeasurableSet A := (measurable_cascadeLimit hWm) (measurableSet_singleton 0)
  have hpos_root : ∀ᵐ ω ∂P, ∀ b : β, 0 < W b (ω []) :=
    ae_all_iff.mpr fun b ↦
      (measurePreserving_eval_treeProductMeasure β π []).quasiMeasurePreserving.ae (hWpos b)
  have hA_ae : (A : Set (List β → α)) =ᵐ[P] ⋂ b : β, (subtreeShift [b]) ⁻¹' A := by
    filter_upwards [ae_cascadeLimit_eq_sum hWm hW2 hW0 hmean hρ, hpos_root] with ω hsum hpos
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq, A]
    rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hW0 b (ω [])) (cascadeLimit_nonneg W _)]
    exact ⟨fun h b ↦ (mul_eq_zero.mp (h b (Finset.mem_univ b))).resolve_left (hpos b).ne',
      fun h b _ ↦ by rw [h b, mul_zero]⟩
  have hpow : P A = (P A) ^ Fintype.card β := by
    have hind := iIndepFun_subtreeShift_singleton (β := β) π (measurable_cascadeLimit hWm)
    have hinter : (⋂ b : β, (subtreeShift [b]) ⁻¹' A) =
        ⋂ b ∈ (Finset.univ : Finset β),
          (fun ω ↦ cascadeLimit W (subtreeShift [b] ω)) ⁻¹' {0} := by ext ω; simp [A]
    have hsame : ∀ b : β, P ((fun ω ↦ cascadeLimit W (subtreeShift [b] ω)) ⁻¹' {0}) = P A :=
      fun b ↦ (measurePreserving_subtreeShift π [b]).measure_preimage hAm.nullMeasurableSet
    calc P A = P (⋂ b : β, (subtreeShift [b]) ⁻¹' A) := measure_congr hA_ae
      _ = P (⋂ b ∈ (Finset.univ : Finset β),
            (fun ω ↦ cascadeLimit W (subtreeShift [b] ω)) ⁻¹' {0}) := by rw [hinter]
      _ = ∏ b ∈ (Finset.univ : Finset β),
            P ((fun ω ↦ cascadeLimit W (subtreeShift [b] ω)) ⁻¹' {0}) :=
          hind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_singleton 0)
      _ = ∏ _b ∈ (Finset.univ : Finset β), P A := Finset.prod_congr rfl fun b _ ↦ hsame b
      _ = (P A) ^ Fintype.card β := by rw [Finset.prod_const, Finset.card_univ]
  set p : ℝ := P.real A
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hp_le : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hp_pow : p = p ^ Fintype.card β := by
    conv_lhs => rw [show p = (P A).toReal from rfl, hpow, ENNReal.toReal_pow]
    rfl
  have hp_ne_one : p ≠ 1 := fun hp1 ↦ by
    have hA1 : P A = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P A), show (P A).toReal = 1 from hp1,
        ENNReal.ofReal_one]
    have hae0 : ∀ᵐ ω ∂P, cascadeLimit W ω = 0 := by
      rw [ae_iff]; change P Aᶜ = 0; rw [prob_compl_eq_one_sub hAm, hA1, tsub_self]
    have hint0 : ∫ ω, cascadeLimit W ω ∂P = 0 := by rw [integral_congr_ae hae0, integral_zero]
    linarith [integral_cascadeLimit hWm hW2 hW0 hmean hρ]
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp_ne)
    have hlt : p ^ Fintype.card β < p :=
      (pow_le_pow_of_le_one hp_nn hp_le hcard).trans_lt
        (by rw [sq]; exact (mul_lt_mul_of_pos_left (lt_of_le_of_ne hp_le hp_ne_one) hp_pos
          ).trans_eq (mul_one p))
    linarith
  have hA0 : P A = 0 :=
    (ENNReal.toReal_eq_zero_iff (P A)).mp hp_zero |>.resolve_right (measure_ne_top P A)
  filter_upwards [show ∀ᵐ ω ∂P, cascadeLimit W ω ≠ 0 by rw [ae_iff]; simpa [A] using hA0] with ω hω
  exact lt_of_le_of_ne (cascadeLimit_nonneg W ω) (Ne.symm hω)

/-- `cascadeGoodSet W` is a Borel measurable set whenever each weight $W_b$ is measurable. -/
theorem measurableSet_cascadeGoodSet {W : β → α → ℝ} (hWm : ∀ b, Measurable (W b)) :
    MeasurableSet (cascadeGoodSet W) := by
  have heq : cascadeGoodSet W = ⋂ u : List β,
      ({ω | Filter.Tendsto (fun k ↦ cascadeMass W k (subtreeShift u ω)) Filter.atTop
          (𝓝 (cascadeLimit W (subtreeShift u ω)))} ∩
        ({ω | 0 < cascadeLimit W (subtreeShift u ω)} ∩
          {ω | cascadeLimit W (subtreeShift u ω) =
            ∑ b : β, W b (ω u) * cascadeLimit W (subtreeShift (u ++ [b]) ω)})) := by
    ext ω; simp [cascadeGoodSet]
  rw [heq]; refine MeasurableSet.iInter fun u ↦ ?_
  have h1 := measurableSet_tendsto_fun (l := atTop)
    (fun k ↦ (measurable_cascadeMass hWm k).comp (measurable_subtreeShift u))
    ((measurable_cascadeLimit hWm).comp (measurable_subtreeShift u))
  have h2 := measurableSet_lt (measurable_const (a := (0 : ℝ)))
    ((measurable_cascadeLimit hWm).comp (measurable_subtreeShift u))
  have h3m : Measurable (fun ω : List β → α ↦
      ∑ b : β, W b (ω u) * cascadeLimit W (subtreeShift (u ++ [b]) ω)) :=
    Finset.measurable_sum Finset.univ fun b _ ↦
      ((hWm b).comp (measurable_pi_apply u)).mul
        ((measurable_cascadeLimit hWm).comp (measurable_subtreeShift (u ++ [b])))
  exact h1.inter (h2.inter (measurableSet_eq_fun
    ((measurable_cascadeLimit hWm).comp (measurable_subtreeShift u)) h3m))

/-- Under the $L^2$-contraction and strict-positivity hypotheses, `cascadeGoodSet W` has full
measure under `treeProductMeasure`. -/
theorem cascadeGoodSet_ae_mem {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) (hcard : 2 ≤ Fintype.card β)
    (hWpos : ∀ b, ∀ᵐ x ∂π, 0 < W b x) :
    ∀ᵐ ω ∂(treeProductMeasure β π), ω ∈ cascadeGoodSet W := by
  have hbase : ∀ᵐ ω ∂(treeProductMeasure β π),
      Filter.Tendsto (fun k ↦ cascadeMass W k ω) Filter.atTop (𝓝 (cascadeLimit W ω)) ∧
      0 < cascadeLimit W ω ∧
      cascadeLimit W ω = ∑ b : β, W b (ω []) * cascadeLimit W (subtreeShift [b] ω) := by
    filter_upwards [ae_tendsto_cascadeMass hWm hW2 hW0 hmean hρ,
      ae_pos_cascadeLimit hWm hW2 hW0 hmean hρ hcard hWpos,
      ae_cascadeLimit_eq_sum hWm hW2 hW0 hmean hρ] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  change ∀ᵐ ω ∂(treeProductMeasure β π), ∀ u : List β, _
  refine ae_all_iff.mpr fun u ↦ ?_
  filter_upwards [(measurePreserving_subtreeShift π u).quasiMeasurePreserving.ae hbase] with ω hω
  exact ⟨hω.1, hω.2.1, by simpa [subtreeShift_apply, subtreeShift_append] using hω.2.2⟩

/-- The probability of `cascadeGoodSet W` under `treeProductMeasure` is $1$. -/
theorem measure_cascadeGoodSet_eq_one {π : Measure α} [IsProbabilityMeasure π] {W : β → α → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW2 : ∀ b, MemLp (W b) 2 π)
    (hW0 : ∀ b x, 0 ≤ W b x) (hmean : ∑ b : β, ∫ x, W b x ∂π = 1)
    (hρ : ∑ b : β, ∫ x, (W b x) ^ 2 ∂π < 1) (hcard : 2 ≤ Fintype.card β)
    (hWpos : ∀ b, ∀ᵐ x ∂π, 0 < W b x) :
    treeProductMeasure β π (cascadeGoodSet W) = 1 := by
  have hae := cascadeGoodSet_ae_mem hWm hW2 hW0 hmean hρ hcard hWpos
  rw [ae_iff] at hae
  have hcompl := prob_compl_eq_one_sub (μ := treeProductMeasure β π)
    (measurableSet_cascadeGoodSet hWm)
  have hzero : 1 - treeProductMeasure β π (cascadeGoodSet W) = 0 := by
    simpa [Set.compl_def] using hcompl.symm.trans hae
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hzero)

end CascadeLimit

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: for the uniform binary cascade on `Bool` ($W_b(x) = 1/2$), every level-$k$
mass is identically $1$. -/
theorem cascadeMass_uniform_binary (k : ℕ) (ω : List Bool → Bool) :
    cascadeMass (fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ)) k ω = 1 := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih => rw [cascadeMass_succ, Fintype.sum_bool, ih, ih]; norm_num

/-- Non-vacuity witness: the uniform binary cascade on `Bool` has `cascadeLimit` identically $1$. -/
theorem cascadeLimit_uniform_binary (ω : List Bool → Bool) :
    cascadeLimit (fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ)) ω = 1 := by
  refine cascadeLimit_eq_of_tendsto zero_le_one ?_
  simp_rw [cascadeMass_uniform_binary]; exact tendsto_const_nhds

/-- Non-vacuity witness: the uniform binary cascade satisfies all $L^2$-contraction and strict
positivity hypotheses (with $\rho = 1/2 < 1$) and has `cascadeGoodSet` equal to `Set.univ`. -/
theorem cascadeGoodSet_uniform_binary :
    cascadeGoodSet (fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ)) = Set.univ ∧
      (∑ b : Bool, ∫ x, ((fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ)) b x)
        ∂(Measure.dirac true)) = 1 ∧
      (∑ b : Bool, ∫ x, ((fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ)) b x) ^ 2
        ∂(Measure.dirac true)) < 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  ext ω; simp only [mem_cascadeGoodSet_iff, mem_univ, iff_true]; intro u
  refine ⟨?_, by rw [cascadeLimit_uniform_binary]; norm_num, ?_⟩
  · simp_rw [cascadeMass_uniform_binary, cascadeLimit_uniform_binary]; exact tendsto_const_nhds
  · rw [Fintype.sum_bool, cascadeLimit_uniform_binary, cascadeLimit_uniform_binary,
      cascadeLimit_uniform_binary]; norm_num

/-- Non-tautology witness on a nontrivial binary tree: the identically zero weight family has
empty `cascadeGoodSet`. -/
theorem cascadeGoodSet_zero_eq_empty :
    cascadeGoodSet (fun (_ : Bool) (_ : Bool) ↦ (0 : ℝ)) = ∅ := by
  ext ω; simp only [mem_cascadeGoodSet_iff, mem_empty_iff_false, iff_false]; intro h
  have h1 : ∀ k : ℕ, cascadeMass (fun (_ : Bool) (_ : Bool) ↦ (0 : ℝ)) (k + 1) ω = 0 := fun k ↦ by
    rw [cascadeMass_succ]; simp
  have ht : Tendsto (fun k ↦ cascadeMass (fun (_ : Bool) (_ : Bool) ↦ (0 : ℝ)) k ω) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simp_rw [h1]; exact tendsto_const_nhds)
  linarith [cascadeLimit_eq_of_tendsto le_rfl ht, pos_of_mem_cascadeGoodSet h]

/-- Sharpness witness for $|\beta| \ge 2$: on a unary tree (`β = Unit`), any $L^2$ unit-mean
cascade satisfies $1 \le \sum_b \int W_b^2\,\mathrm{d}\pi$, so the $L^2$-contraction condition
$\rho < 1$ cannot hold. -/
theorem one_le_integral_sq_unit_cascade {α : Type*} [MeasurableSpace α] {π : Measure α}
    [IsProbabilityMeasure π] {W : Unit → α → ℝ} (hW2 : MemLp (W ()) 2 π)
    (hmean : ∑ b : Unit, ∫ x, W b x ∂π = 1) :
    1 ≤ ∑ b : Unit, ∫ x, (W b x) ^ 2 ∂π := by
  have h1 : ∫ x, W () x ∂π = 1 := by simpa using hmean
  have hle : 1 ≤ ∫ x, |W () x| ∂π :=
    calc (1 : ℝ) = |∫ x, W () x ∂π| := by rw [h1, abs_one]
      _ ≤ ∫ x, |W () x| ∂π := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (W ())
  simpa using (Real.le_sqrt zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)).mp
    (hle.trans (integral_abs_le_sqrt_integral_sq hW2))

/-- Concrete unary sharpness instance: $W_{()}(x) = 1$ on `Bool` has unit mean and $\rho = 1$,
violating the $L^2$-contraction hypothesis $\rho < 1$. -/
theorem not_rho_lt_one_unit_const :
    (∑ b : Unit, ∫ x, (Function.const Unit (Function.const Bool (1 : ℝ)) b x)
        ∂(Measure.dirac true)) = 1 ∧
      ¬ (∑ b : Unit, ∫ x, (Function.const Unit (Function.const Bool (1 : ℝ)) b x) ^ 2
        ∂(Measure.dirac true)) < 1 := by
  constructor <;> norm_num

end Witnesses

end PaperLib.ProbabilityTheory

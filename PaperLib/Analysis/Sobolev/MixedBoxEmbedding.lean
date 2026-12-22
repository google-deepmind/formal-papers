module

public import PaperLib.Analysis.Sobolev.MixedBox
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Tensor-Product Mixed-`H^2` Parseval Identities and `W^{1,∞}` Embeddings on Hypercubes

Exact tensor-product Parseval identity in `H^2_mix([a, b]^d)` for univariate `H^2([a, b])`-
orthonormal bases, dimension-inductive `{0, 1}^d` mixed-`H^1` supremum bounds, continuous
embeddings `H^2_mix([a, b]^d) ↪ W^{1,∞}([a, b]^d)` for finite tensor-product expansions on closed
hypercubes `[a, b]^d`, and finite-dimensional `L^2([a, b]^d) → L^∞([a, b]^d)` subspace norm bounds,
proved under standard Lean axioms.

## Main declarations

* `MixedBox.mixedH2NormSq_sum_mul_prod_eq_sum_sq`.
* `MixedBox.sq_sum_mul_prod_le_mixedH1`, `MixedBox.sq_sum_mul_prod_le_mixedH2NormSq`,
  `MixedBox.sq_deriv_sum_mul_prod_le_mixedH2NormSq`,
  `MixedBox.sum_sq_deriv_sum_mul_prod_le_mixedH2NormSq`.
* `MixedBox.exists_sup_le_l2_of_finiteDimensional_closedBox`,
  `MixedBox.exists_abs_le_l2_of_mapsTo_finiteDimensional_closedBox`,
  `MixedBox.exists_abs_le_l2_of_finiteDimensional_closedBox`.

## References

* Mathias Oster, Leon Sallandt, Reinhold Schneider, *Approximating Optimal feedback Controllers
  of Finite Horizon Control Problems Using Hierarchical Tensor Formats*, arXiv:2104.06108 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace MixedBox

open MeasureTheory

/-! ### 1. Tensor-product mixed-`H^2` Parseval identity and `H^2_mix ↪ W^{1,∞}` embedding -/

section TensorProductEmbedding

private lemma integrable_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact Integrable.add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_apply μ s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_prod_apply {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ p, Continuous (f p)) :
    Continuous (fun x : Fin d → ℝ ↦ ∏ p : Fin d, f p (x p)) := by
  have hmem : ∀ s : Finset (Fin d), Continuous fun x : Fin d → ℝ ↦ ∏ p ∈ s, f p (x p) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert p s hp ih =>
      simp_rw [Finset.prod_insert hp]; exact ((hf p).comp (continuous_apply p)).mul ih
  exact hmem Finset.univ

private lemma continuous_sum_mul_prod_iterDeriv {d : ℕ} {ι : Type*} [Fintype ι]
    (α : Fin d → Fin 3) (c : ι → ℝ) {g : ι → Fin d → ℝ → ℝ}
    (hg : ∀ (m : ι) (p : Fin d), ContDiff ℝ ((α p).val : ℕ) (g m p)) :
    Continuous (fun y : Fin d → ℝ ↦
      ∑ m : ι, c m * ∏ p : Fin d, univariateIterDeriv (α p) (g m p) (y p)) := by
  have hmem : ∀ s : Finset ι, Continuous fun y : Fin d → ℝ ↦
      ∑ m ∈ s, c m * ∏ p : Fin d, univariateIterDeriv (α p) (g m p) (y p) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact (continuous_const.mul
        (continuous_prod_apply fun p ↦ continuous_univariateIterDeriv (α p) (hg m p))).add ih
  exact hmem Finset.univ

/-- **Tensor-product mixed-`H^2` Parseval identity**: if each mode basis `Φ p` is
`H^2([a, b])`-orthonormal, the squared mixed-`H^2` norm of a Cartesian tensor-product expansion
equals the sum of squared expansion coefficients. -/
theorem mixedH2NormSq_sum_mul_prod_eq_sum_sq {d : ℕ} {n : Fin d → ℕ} {a b : ℝ}
    {Φ : (p : Fin d) → Fin (n p) → ℝ → ℝ} (hΦ : ∀ p : Fin d, IsH2OrthonormalOn a b (Φ p))
    (c : ((p : Fin d) → Fin (n p)) → ℝ) :
    mixedH2NormSq a b (fun x ↦ ∑ i : (p : Fin d) → Fin (n p), c i * ∏ p : Fin d, Φ p (i p) (x p)) =
      ∑ i : (p : Fin d) → Fin (n p), (c i) ^ 2 := by
  have hC2 : ∀ (i : (p : Fin d) → Fin (n p)) (p : Fin d), ContDiff ℝ 2 (Φ p (i p)) :=
    fun i p ↦ (hΦ p).contDiff (i p)
  have hcont_u : ∀ (α : Fin d → Fin 3) (p : Fin d) (s : Fin (n p)),
      Continuous (univariateIterDeriv (α p) (Φ p s)) := fun α p s ↦
    continuous_univariateIterDeriv (α p)
      (((hΦ p).contDiff s).of_le (by exact_mod_cast Nat.le_of_lt_succ (α p).isLt))
  have hα_int : ∀ α : Fin d → Fin 3,
      ∫ x in closedBox d a b,
          (mixedPartial α
            (fun y ↦ ∑ i : (p : Fin d) → Fin (n p), c i * ∏ p : Fin d, Φ p (i p) (y p)) x) ^ 2 =
        ∑ i : (p : Fin d) → Fin (n p), ∑ j : (p : Fin d) → Fin (n p),
          c i * c j * ∏ p : Fin d, ∫ t in Set.Icc a b,
            univariateIterDeriv (α p) (Φ p (i p)) t * univariateIterDeriv (α p) (Φ p (j p)) t := by
    intro α
    have hfun : (fun x : Fin d → ℝ ↦ (mixedPartial α
        (fun y ↦ ∑ i : (p : Fin d) → Fin (n p), c i * ∏ p : Fin d, Φ p (i p) (y p)) x) ^ 2) =
        fun x ↦ ∑ i, ∑ j, (c i * c j) * ∏ p : Fin d,
          (univariateIterDeriv (α p) (Φ p (i p)) (x p) *
            univariateIterDeriv (α p) (Φ p (j p)) (x p)) := by
      ext x; rw [mixedPartial_sum_mul_prod α c hC2 x, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.prod_mul_distrib]; ring
    have hint_ij : ∀ i j : (p : Fin d) → Fin (n p), IntegrableOn
        (fun x : Fin d → ℝ ↦ (c i * c j) * ∏ p : Fin d,
          (univariateIterDeriv (α p) (Φ p (i p)) (x p) *
            univariateIterDeriv (α p) (Φ p (j p)) (x p)))
        (closedBox d a b) volume := fun i j ↦
      (continuous_const.mul (continuous_prod_apply fun p ↦
        (hcont_u α p (i p)).mul (hcont_u α p (j p)))).continuousOn.integrableOn_compact
          (isCompact_closedBox d a b)
    rw [hfun, integral_finset_sum_apply _ _
      (fun i _ ↦ integrable_finset_sum_apply _ _ fun j _ ↦ hint_ij i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_apply _ _ (fun j _ ↦ hint_ij i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_closedBox_prod
      (f := fun p t ↦ univariateIterDeriv (α p) (Φ p (i p)) t *
        univariateIterDeriv (α p) (Φ p (j p)) t)
      (fun p ↦ ((hcont_u α p (i p)).mul (hcont_u α p (j p))).continuousOn)]
  rw [mixedH2NormSq_def]; simp_rw [hα_int]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have hj_eval : ∀ j : (p : Fin d) → Fin (n p),
      (∑ α : Fin d → Fin 3, c i * c j * ∏ p : Fin d, ∫ t in Set.Icc a b,
        univariateIterDeriv (α p) (Φ p (i p)) t * univariateIterDeriv (α p) (Φ p (j p)) t) =
        if j = i then (c i) ^ 2 else 0 := fun j ↦ by
    rw [← Finset.mul_sum, ← Fintype.prod_sum
      (fun (p : Fin d) (k : Fin 3) ↦ ∫ t in Set.Icc a b,
        univariateIterDeriv k (Φ p (i p)) t * univariateIterDeriv k (Φ p (j p)) t)]
    have hprod : (∏ p : Fin d, ∑ k : Fin 3, ∫ t in Set.Icc a b,
        univariateIterDeriv k (Φ p (i p)) t * univariateIterDeriv k (Φ p (j p)) t) =
        ∏ p : Fin d, (if i p = j p then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun p _ ↦ by
        rw [← h2InnerOn_def]
        exact (hΦ p).h2InnerOn_eq (i p) (j p)
    rw [hprod]
    by_cases hji : j = i
    · subst hji; simp [sq]
    · simp only [hji, ↓reduceIte]
      have hex : ∃ p : Fin d, i p ≠ j p := by
        by_contra h; push Not at h; exact hji (funext h).symm
      rcases hex with ⟨p, hp⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp]), mul_zero]
  simp_rw [hj_eval]; simp

/-- **Dimension-inductive `{0, 1}^d` mixed-`H^1` supremum bound** for finite `C^1` tensor-product
expansions on `MixedBox.closedBox d a b` (`a < b`). -/
theorem sq_sum_mul_prod_le_mixedH1 :
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b) (c : ι → ℝ)
      {ψ : ι → Fin d → ℝ → ℝ} (hψ : ∀ (m : ι) (p : Fin d), ContDiff ℝ 1 (ψ m p))
      {x : Fin d → ℝ} (hx : x ∈ closedBox d a b),
      (∑ m : ι, c m * ∏ p : Fin d, ψ m p (x p)) ^ 2 ≤
        sobolev1DConst a b ^ d *
          ∑ β : Fin d → Fin 2, ∫ y in closedBox d a b,
            (mixedPartial (fun p ↦ ⟨(β p).val, by omega⟩)
              (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)) y) ^ 2
  | 0, ι, _, a, b, _, c, ψ, _, x, _ => by
    have hzero : ∀ β : Fin 0 → Fin 2, (fun p : Fin 0 ↦ (⟨(β p).val, by omega⟩ : Fin 3)) = 0 :=
      fun _ ↦ Subsingleton.elim _ _
    simp_rw [hzero, mixedPartial_zero]
    have hβ : (∑ _ : Fin 0 → Fin 2, ∫ y in closedBox 0 a b,
        (∑ m : ι, c m * ∏ p : Fin 0, ψ m p (y p)) ^ 2) =
        ∫ y in closedBox 0 a b, (∑ m : ι, c m * ∏ p : Fin 0, ψ m p (y p)) ^ 2 :=
      Fintype.sum_unique _
    rw [pow_zero, one_mul, hβ, setIntegral_closedBox_zero a b _ x]
  | d + 1, ι, _, a, b, hab, c, ψ, hψ, x, hx => by
    let v : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ ∑ m : ι, c m * ∏ p : Fin (d + 1), ψ m p (z p)
    have hx₀ : x 0 ∈ Set.Icc a b := (mem_closedBox_iff.mp hx) 0
    have hx' : Fin.tail x ∈ closedBox d a b :=
      mem_closedBox_iff.mpr fun p ↦ (mem_closedBox_iff.mp hx) p.succ
    let w : Fin 2 → ℝ → (Fin d → ℝ) → ℝ := fun b₀ t y' ↦
      ∑ m : ι, (c m * univariateIterDeriv ⟨b₀.val, by omega⟩ (ψ m 0) t) *
        ∏ p : Fin d, ψ m p.succ (y' p)
    let g : ℝ → ℝ := fun t ↦ v (Fin.cons t (Fin.tail x))
    have hg_eq :
        ∀ t, g t = ∑ m : ι, (c m * ∏ p : Fin d, ψ m p.succ (Fin.tail x p)) * ψ m 0 t := by
      intro t; simp only [g, v, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hg_contDiff : ContDiff ℝ 1 g := by
      rw [funext hg_eq]
      have hmem : ∀ s : Finset ι, ContDiff ℝ 1
          fun t ↦ ∑ m ∈ s, (c m * ∏ p : Fin d, ψ m p.succ (Fin.tail x p)) * ψ m 0 t := fun s ↦ by
        classical
        induction s using Finset.induction with
        | empty => simpa using contDiff_const
        | insert m s hm ih =>
          simp_rw [Finset.sum_insert hm]; exact (contDiff_const.mul (hψ m 0)).add ih
      exact hmem Finset.univ
    have hgx₀ : g (x 0) = v x := congr_arg v (Fin.cons_self_tail x)
    have hgw₀ : ∀ t, g t = w 0 t (Fin.tail x) := fun t ↦
      (hg_eq t).trans (Finset.sum_congr rfl fun m _ ↦ by
        rw [show (⟨(0 : Fin 2).val, _⟩ : Fin 3) = 0 from rfl, univariateIterDeriv_zero]; ring)
    have hdgw₁ : ∀ t, deriv g t = w 1 t (Fin.tail x) := fun t ↦ by
      rw [funext hg_eq]
      refine ((HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
        (((hψ m 0).differentiable one_ne_zero t).hasDerivAt).const_mul
          (c m * ∏ p : Fin d, ψ m p.succ (Fin.tail x p))).deriv).trans
        (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [show (⟨(1 : Fin 2).val, _⟩ : Fin 3) = 1 from rfl, univariateIterDeriv_one]; ring
    have h1d := sq_le_sobolev1DConst_mul_integral_Icc hab hg_contDiff hx₀
    rw [hgx₀] at h1d
    let G : (Fin (d + 1) → Fin 2) → (Fin (d + 1) → ℝ) → ℝ := fun β y ↦
      (mixedPartial (fun p ↦ ⟨(β p).val, by omega⟩) v y) ^ 2
    have hG_int : ∀ β : Fin (d + 1) → Fin 2,
        IntegrableOn (G β) (closedBox (d + 1) a b) volume := fun β ↦ by
      have heq : G β = fun y ↦ (∑ m : ι, c m * ∏ p : Fin (d + 1),
          univariateIterDeriv ⟨(β p).val, by omega⟩ (ψ m p) (y p)) ^ 2 := by
        ext y
        dsimp only [G]
        rw [mixedPartial_sum_mul_prod_of_le_one (α := fun p ↦ ⟨(β p).val, by omega⟩)
          (fun p ↦ Nat.le_of_lt_succ (β p).isLt) c hψ y]
      rw [heq]
      exact ((continuous_sum_mul_prod_iterDeriv (fun p ↦ ⟨(β p).val, by omega⟩) c
        fun m p ↦ (hψ m p).of_le
          (by exact_mod_cast Nat.le_of_lt_succ (β p).isLt)).pow 2).continuousOn
        |>.integrableOn_compact (isCompact_closedBox (d + 1) a b)
    have hG_slice_int : ∀ β : Fin (d + 1) → Fin 2,
        IntegrableOn (fun t ↦ ∫ y' in closedBox d a b, G β (Fin.cons t y')) (Set.Icc a b) volume :=
      fun β ↦ by
        have hp := integrableOn_prod_of_closedBox_succ (hG_int β)
        rw [IntegrableOn, ← Measure.prod_restrict] at hp
        exact hp.integral_prod_left
    have hw_int : ∀ b₀ : Fin 2,
        IntegrableOn (fun t ↦ (w b₀ t (Fin.tail x)) ^ 2) (Set.Icc a b) volume := fun b₀ ↦ by
      rcases Fin.exists_fin_two.mp ⟨b₀, rfl⟩ with rfl | rfl
      · rw [show (fun t ↦ (w 0 t (Fin.tail x)) ^ 2) = fun t ↦ (g t) ^ 2 from
          funext fun t ↦ congr_arg (· ^ 2) (hgw₀ t).symm]
        exact (hg_contDiff.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      · rw [show (fun t ↦ (w 1 t (Fin.tail x)) ^ 2) = fun t ↦ (deriv g t) ^ 2 from
          funext fun t ↦ congr_arg (· ^ 2) (hdgw₁ t).symm]
        exact (hg_contDiff.continuous_deriv_one.pow 2).continuousOn.integrableOn_compact
          isCompact_Icc
    have hb₀_int : ∀ b₀ : Fin 2,
        ∫ t in Set.Icc a b, (w b₀ t (Fin.tail x)) ^ 2 ≤
          sobolev1DConst a b ^ d *
            ∑ β' : Fin d → Fin 2, ∫ y in closedBox (d + 1) a b, G (Fin.cons b₀ β') y := fun b₀ ↦ by
      have hpt : ∀ t ∈ Set.Icc a b, (w b₀ t (Fin.tail x)) ^ 2 ≤ sobolev1DConst a b ^ d *
          ∑ β' : Fin d → Fin 2, ∫ y' in closedBox d a b, G (Fin.cons b₀ β') (Fin.cons t y') := by
        intro t _
        refine (sq_sum_mul_prod_le_mixedH1 hab
          (fun m ↦ c m * univariateIterDeriv ⟨b₀.val, by omega⟩ (ψ m 0) t)
          (fun m p ↦ hψ m p.succ) hx').trans_eq (congr_arg (sobolev1DConst a b ^ d * ·) ?_)
        refine Finset.sum_congr rfl fun β' _ ↦
          setIntegral_congr_fun (measurableSet_closedBox d a b) fun y' _ ↦ ?_
        let β : Fin (d + 1) → Fin 2 := Fin.cons b₀ β'
        dsimp only [G]
        rw [mixedPartial_sum_mul_prod_of_le_one (α := fun p ↦ ⟨(β' p).val, by omega⟩)
            (fun p ↦ Nat.le_of_lt_succ (β' p).isLt) _ (fun m p ↦ hψ m p.succ) y',
          mixedPartial_sum_mul_prod_of_le_one (α := fun p ↦ ⟨(β p).val, by omega⟩)
            (fun p ↦ Nat.le_of_lt_succ (β p).isLt) c hψ (Fin.cons t y')]
        refine congr_arg (· ^ 2) (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [Fin.prod_univ_succ]; simp only [β, Fin.cons_zero, Fin.cons_succ]; ring
      have hint_rhs : IntegrableOn (fun t ↦ sobolev1DConst a b ^ d *
          ∑ β' : Fin d → Fin 2, ∫ y' in closedBox d a b, G (Fin.cons b₀ β') (Fin.cons t y'))
          (Set.Icc a b) volume :=
        (integrable_finset_sum_apply _ _ fun β' _ ↦ hG_slice_int (Fin.cons b₀ β')).const_mul _
      refine (setIntegral_mono_on (hw_int b₀) hint_rhs measurableSet_Icc hpt).trans_eq ?_
      rw [integral_const_mul,
        integral_finset_sum_apply _ _ fun β' _ ↦ hG_slice_int (Fin.cons b₀ β')]
      exact congr_arg (sobolev1DConst a b ^ d * ·) (Finset.sum_congr rfl fun β' _ ↦
        (setIntegral_closedBox_succ (hG_int (Fin.cons b₀ β'))).symm)
    have hg_sum : ∫ t in Set.Icc a b, ((g t) ^ 2 + (deriv g t) ^ 2) =
        (∫ t in Set.Icc a b, (w 0 t (Fin.tail x)) ^ 2) +
          ∫ t in Set.Icc a b, (w 1 t (Fin.tail x)) ^ 2 := by
      have hcongr : (fun t ↦ (g t) ^ 2 + (deriv g t) ^ 2) =
          fun t ↦ (w 0 t (Fin.tail x)) ^ 2 + (w 1 t (Fin.tail x)) ^ 2 :=
        funext fun t ↦
          congrArg₂ (· + ·) (congr_arg (· ^ 2) (hgw₀ t)) (congr_arg (· ^ 2) (hdgw₁ t))
      rw [hcongr]
      exact integral_add (f := fun t ↦ (w 0 t (Fin.tail x)) ^ 2)
        (g := fun t ↦ (w 1 t (Fin.tail x)) ^ 2) (hw_int 0) (hw_int 1)
    have hcons_sum : (∑ b₀ : Fin 2, ∑ β' : Fin d → Fin 2,
        ∫ y in closedBox (d + 1) a b, G (Fin.cons b₀ β') y) =
        ∑ β : Fin (d + 1) → Fin 2, ∫ y in closedBox (d + 1) a b, G β y := by
      rw [← Finset.sum_product']
      let eCons : (Fin d → Fin 2) × Fin 2 ≃ (Fin (d + 1) → Fin 2) :=
        { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin 2) p.2 p.1
          invFun := fun β ↦ (Fin.tail β, β 0)
          left_inv := fun ⟨β', b₀⟩ ↦ Prod.ext
            (Fin.tail_cons (α := fun _ ↦ Fin 2) b₀ β') (Fin.cons_zero (α := fun _ ↦ Fin 2) b₀ β')
          right_inv := fun β ↦ Fin.cons_self_tail β }
      exact Equiv.sum_comp ((Equiv.prodComm (Fin 2) (Fin d → Fin 2)).trans eCons)
        (fun β ↦ ∫ y in closedBox (d + 1) a b, G β y)
    calc (v x) ^ 2
        ≤ sobolev1DConst a b * ∫ t in Set.Icc a b, ((g t) ^ 2 + (deriv g t) ^ 2) := h1d
      _ ≤ sobolev1DConst a b *
          (sobolev1DConst a b ^ d *
              (∑ β' : Fin d → Fin 2, ∫ y in closedBox (d + 1) a b, G (Fin.cons 0 β') y) +
            sobolev1DConst a b ^ d *
              (∑ β' : Fin d → Fin 2, ∫ y in closedBox (d + 1) a b, G (Fin.cons 1 β') y)) := by
          rw [hg_sum]
          exact mul_le_mul_of_nonneg_left (add_le_add (hb₀_int 0) (hb₀_int 1))
            (sobolev1DConst_pos hab).le
      _ = sobolev1DConst a b ^ (d + 1) *
          ∑ β : Fin (d + 1) → Fin 2, ∫ y in closedBox (d + 1) a b, G β y := by
          rw [← hcons_sum, Fin.sum_univ_two, pow_succ']; ring

/-- **Continuous embedding `H^2_mix([a, b]^d) ↪ L^∞([a, b]^d)`** for finite `C^2` tensor-product
expansions on `MixedBox.closedBox d a b` (`a < b`). -/
theorem sq_sum_mul_prod_le_mixedH2NormSq {d : ℕ} {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    (c : ι → ℝ) {ψ : ι → Fin d → ℝ → ℝ} (hψ : ∀ (m : ι) (p : Fin d), ContDiff ℝ 2 (ψ m p))
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    (∑ m : ι, c m * ∏ p : Fin d, ψ m p (x p)) ^ 2 ≤
      sobolev1DConst a b ^ d *
        mixedH2NormSq a b (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)) := by
  let v : (Fin d → ℝ) → ℝ := fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)
  let emb : (Fin d → Fin 2) ↪ (Fin d → Fin 3) :=
    ⟨fun β p ↦ ⟨(β p).val, by omega⟩, fun β₁ β₂ h ↦ funext fun p ↦ by
      have hp := congr_arg Fin.val (congr_fun h p); dsimp only at hp; exact Fin.ext hp⟩
  refine (sq_sum_mul_prod_le_mixedH1 hab c (fun m p ↦ (hψ m p).of_le one_le_two) hx).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sobolev1DConst_pos hab).le d)
  have hmap : (∑ β : Fin d → Fin 2, ∫ y in closedBox d a b, (mixedPartial (emb β) v y) ^ 2) =
      ∑ α ∈ Finset.univ.map emb, ∫ y in closedBox d a b, (mixedPartial α v y) ^ 2 :=
    (Finset.sum_map Finset.univ emb
      (fun α ↦ ∫ y in closedBox d a b, (mixedPartial α v y) ^ 2)).symm
  rw [mixedH2NormSq_def]
  exact hmap.trans_le (Finset.sum_le_univ_sum_of_nonneg fun α ↦
    setIntegral_nonneg (measurableSet_closedBox d a b) fun _ _ ↦ sq_nonneg _)

private lemma contDiff_one_deriv_of_contDiff_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2

/-- **Coordinate-gradient bound `H^2_mix([a, b]^d) ↪ W^{1,∞}([a, b]^d)`** for finite `C^2`
tensor-product expansions on `MixedBox.closedBox d a b` (`a < b`). -/
theorem sq_deriv_sum_mul_prod_le_mixedH2NormSq {d : ℕ} {ι : Type*} [Fintype ι] {a b : ℝ}
    (hab : a < b) (c : ι → ℝ) {ψ : ι → Fin d → ℝ → ℝ}
    (hψ : ∀ (m : ι) (p : Fin d), ContDiff ℝ 2 (ψ m p)) (k : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    (deriv (fun t ↦ (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)) (Function.update x k t))
      (x k)) ^ 2 ≤
      sobolev1DConst a b ^ d *
        mixedH2NormSq a b (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)) := by
  let v : (Fin d → ℝ) → ℝ := fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)
  let e_k : Fin d → Fin 3 := Pi.single k 1
  let ψ' : ι → Fin d → ℝ → ℝ := fun m p ↦ univariateIterDeriv (e_k p) (ψ m p)
  have hψ' : ∀ (m : ι) (p : Fin d), ContDiff ℝ 1 (ψ' m p) := fun m p ↦ by
    by_cases hpk : p = k
    · subst hpk; simp [ψ', e_k, contDiff_one_deriv_of_contDiff_two' (hψ m p)]
    · simp [ψ', e_k, Pi.single_eq_of_ne hpk, (hψ m p).of_le one_le_two]
  rw [← mixedPartial_single_one k v x, mixedPartial_sum_mul_prod e_k c hψ x]
  have he_k_le : ∀ p : Fin d, (e_k p).val ≤ 1 := fun p ↦ by
    by_cases hpk : p = k <;> simp [e_k, hpk]
  let emb : (Fin d → Fin 2) ↪ (Fin d → Fin 3) :=
    ⟨fun β p ↦ ⟨(β p).val + (e_k p).val, by have := (β p).isLt; have := he_k_le p; omega⟩,
     fun β₁ β₂ h ↦ funext fun p ↦ Fin.ext <| by
        have hp := congr_arg Fin.val (congr_fun h p); dsimp only at hp; omega⟩
  refine (sq_sum_mul_prod_le_mixedH1 hab c hψ' hx).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sobolev1DConst_pos hab).le d))
  have hsum_eq : (∑ β : Fin d → Fin 2, ∫ y in closedBox d a b,
      (mixedPartial (fun p ↦ ⟨(β p).val, by omega⟩)
        (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ' m p (z p)) y) ^ 2) =
      ∑ α ∈ Finset.univ.map emb, ∫ y in closedBox d a b, (mixedPartial α v y) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun β _ ↦
      setIntegral_congr_fun (measurableSet_closedBox d a b) fun y _ ↦ congr_arg (· ^ 2) ?_
    rw [mixedPartial_sum_mul_prod_of_le_one (α := fun p ↦ ⟨(β p).val, by omega⟩)
        (fun p ↦ Nat.le_of_lt_succ (β p).isLt) c hψ' y,
      mixedPartial_sum_mul_prod (emb β) c hψ y]
    refine Finset.sum_congr rfl fun m _ ↦ congr_arg (c m * ·) (Finset.prod_congr rfl fun p _ ↦ ?_)
    exact congr_fun (univariateIterDeriv_comp_of_le_one (β p) (he_k_le p) (ψ m p)) (y p)
  rw [hsum_eq, mixedH2NormSq_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun α ↦
    setIntegral_nonneg (measurableSet_closedBox d a b) fun _ _ ↦ sq_nonneg _

/-- **Squared Euclidean gradient bound `H^2_mix([a, b]^d) ↪ W^{1,∞}([a, b]^d)`** for finite `C^2`
tensor-product expansions on `MixedBox.closedBox d a b` (`a < b`). -/
theorem sum_sq_deriv_sum_mul_prod_le_mixedH2NormSq {d : ℕ} {ι : Type*} [Fintype ι] {a b : ℝ}
    (hab : a < b) (c : ι → ℝ) {ψ : ι → Fin d → ℝ → ℝ}
    (hψ : ∀ (m : ι) (p : Fin d), ContDiff ℝ 2 (ψ m p))
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    (∑ k : Fin d,
        (deriv (fun t ↦ (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)) (Function.update x k t))
          (x k)) ^ 2) ≤
      d * sobolev1DConst a b ^ d *
        mixedH2NormSq a b (fun z ↦ ∑ m : ι, c m * ∏ p : Fin d, ψ m p (z p)) := by
  refine
    (Finset.sum_le_sum fun k _ ↦ sq_deriv_sum_mul_prod_le_mixedH2NormSq hab c hψ k hx).trans_eq ?_
  simp [mul_assoc]

end TensorProductEmbedding

/-! ### 2. Finite-dimensional `L^2([a, b]^d) → L^∞([a, b]^d)` subspace norm bound -/

section FiniteDimensionalL2Sup

private def boxRetract {d : ℕ} {a b : ℝ} (hab : a ≤ b) (y : Fin d → ℝ) : closedBox d a b :=
  ⟨fun p ↦ max a (min b (y p)),
    mem_closedBox_iff.mpr fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

private lemma continuous_boxRetract {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    Continuous (boxRetract (d := d) hab) :=
  (continuous_pi fun p ↦
    continuous_const.max (continuous_const.min (continuous_apply p))).subtype_mk _

private lemma boxRetract_eq_of_mem {d : ℕ} {a b : ℝ} (hab : a ≤ b) {y : Fin d → ℝ}
    (hy : y ∈ closedBox d a b) : boxRetract hab y = ⟨y, hy⟩ := by
  ext p; have hp := (mem_closedBox_iff.mp hy) p
  simp [boxRetract, min_eq_right hp.2, max_eq_right hp.1]

private lemma extend_closedBox_eq_of_mem {d : ℕ} {a b : ℝ} (f : C(closedBox d a b, ℝ))
    {y : Fin d → ℝ} (hy : y ∈ closedBox d a b) :
    Function.extend Subtype.val f 0 y = f ⟨y, hy⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨y, hy⟩

private lemma integrableOn_boxExtSq {d : ℕ} {a b : ℝ} (hab : a ≤ b) (f : C(closedBox d a b, ℝ)) :
    IntegrableOn (fun y ↦ (Function.extend Subtype.val f 0 y) ^ 2) (closedBox d a b) volume :=
  (((f.continuous.comp (continuous_boxRetract hab)).pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBox d a b)).congr_fun
    (fun y hy ↦ by
      dsimp only [Pi.pow_apply, Function.comp_apply]
      rw [extend_closedBox_eq_of_mem f hy, boxRetract_eq_of_mem hab hy])
    (measurableSet_closedBox d a b)

private lemma pos_integral_boxExtSq_of_ne_zero {d : ℕ} {a b : ℝ} (hab : a < b)
    {f : C(closedBox d a b, ℝ)} (hf : f ≠ 0) :
    0 < ∫ y in closedBox d a b, (Function.extend Subtype.val f 0 y) ^ 2 := by
  have hex : ∃ x₀ : closedBox d a b, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf (DFunLike.ext _ _ h)
  rcases hex with ⟨x₀, hx₀⟩
  let g : (Fin d → ℝ) → ℝ := fun y ↦ (f (boxRetract hab.le y)) ^ 2
  have hg_cont : Continuous g := (f.continuous.comp (continuous_boxRetract hab.le)).pow 2
  have hgx₀ : g x₀.val = (f x₀) ^ 2 := by simp only [g, boxRetract_eq_of_mem hab.le x₀.property]
  set c : ℝ := (f x₀) ^ 2 / 2
  have hc_pos : 0 < c := half_pos (sq_pos_of_ne_zero hx₀)
  rcases Metric.continuousAt_iff.mp hg_cont.continuousAt c hc_pos with ⟨δ₀, hδ₀_pos, hδ₀⟩
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  let a' : Fin d → ℝ := fun p ↦ max a (x₀.val p - δ)
  let b' : Fin d → ℝ := fun p ↦ min b (x₀.val p + δ)
  have ha'b' : ∀ p : Fin d, a' p < b' p := fun p ↦ by
    have hp := (mem_closedBox_iff.mp x₀.property) p
    exact max_lt (lt_min hab (by linarith [hp.1])) (lt_min (by linarith [hp.2]) (by linarith))
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun p ↦ Set.Icc (a' p) (b' p)
  have hK_sub : K ⊆ closedBox d a b := fun y hy ↦ mem_closedBox_iff.mpr fun p ↦ by
    have hyp : y p ∈ Set.Icc (a' p) (b' p) := hy p (Set.mem_univ p)
    exact ⟨(le_max_left _ _).trans hyp.1, hyp.2.trans (min_le_left _ _)⟩
  have hK_ge : ∀ y ∈ K, c ≤ (Function.extend Subtype.val f 0 y) ^ 2 := fun y hyK ↦ by
    have hy_box : y ∈ closedBox d a b := hK_sub hyK
    have hdist_le : dist y x₀.val ≤ δ := (dist_pi_le_iff hδ_pos.le).mpr fun p ↦ by
      have hyp : y p ∈ Set.Icc (a' p) (b' p) := hyK p (Set.mem_univ p)
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(le_max_right a (x₀.val p - δ)).trans hyp.1],
             by linarith [hyp.2.trans (min_le_right b (x₀.val p + δ))]⟩
    have h1 := (abs_lt.mp (by
      simpa [Real.dist_eq] using hδ₀ (lt_of_le_of_lt hdist_le (half_lt_self hδ₀_pos)))).1
    rw [hgx₀] at h1
    have hgy : c ≤ g y := by dsimp only [c] at h1 ⊢; linarith
    rwa [extend_closedBox_eq_of_mem f hy_box, ← boxRetract_eq_of_mem hab.le hy_box]
  have hK_ne_zero : volume K ≠ 0 := by
    rw [volume_pi_pi]; simp_rw [Real.volume_Icc]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (ha'b' p))).ne'
  have hK_lt_top : volume K < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hint_ext := integrableOn_boxExtSq hab.le f
  have hK_real_pos : 0 < Measure.real volume K := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hK_ne_zero hK_lt_top.ne
  calc 0 < Measure.real volume K * c := mul_pos hK_real_pos hc_pos
    _ = ∫ _ in K, c := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in K, (Function.extend Subtype.val f 0 y) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (hs := hK_lt_top.ne)) (hint_ext.mono_set hK_sub)
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hK_ge
    _ ≤ ∫ y in closedBox d a b, (Function.extend Subtype.val f 0 y) ^ 2 :=
        setIntegral_mono_set hint_ext (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall hK_sub)

/-- **Finite-dimensional `L^2([a, b]^d) → L^∞([a, b]^d)` subspace norm bound** on
`C(MixedBox.closedBox d a b, ℝ)` for `a < b`. -/
theorem exists_sup_le_l2_of_finiteDimensional_closedBox {d : ℕ} {a b : ℝ} (hab : a < b)
    (W : Submodule ℝ C(closedBox d a b, ℝ)) [FiniteDimensional ℝ W] :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ W, ∀ x : closedBox d a b,
      |f x| ≤ C * Real.sqrt (∫ y in closedBox d a b, (Function.extend Subtype.val f 0 y) ^ 2) := by
  by_cases hsub : Subsingleton W
  · refine ⟨1, zero_lt_one, fun f hf x ↦ ?_⟩
    have hf0 : f = 0 := congr_arg Subtype.val (hsub.elim (⟨f, hf⟩ : W) 0)
    subst hf0; simp
  · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
    have : CompactSpace (closedBox d a b) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBox d a b)
    let extSq : C(closedBox d a b, ℝ) → (Fin d → ℝ) → ℝ :=
      fun f y ↦ (Function.extend Subtype.val f 0 y) ^ 2
    let Q : W → ℝ := fun w ↦ ∫ y in closedBox d a b, extSq w.val y
    let N : W → ℝ := fun w ↦ Real.sqrt (Q w)
    have hvol_lt : volume (closedBox d a b) < ⊤ := (isCompact_closedBox d a b).measure_lt_top
    set M : ℝ := Measure.real volume (closedBox d a b)
    have hM_nonneg : 0 ≤ M := measureReal_nonneg
    have hQ_cont : Continuous Q := Metric.continuous_iff.mpr fun w₀ ε hε ↦ by
      have hdenom : 0 < (M + 1) * (2 * ‖w₀‖ + 2) :=
        mul_pos (by linarith) (by linarith [norm_nonneg w₀])
      refine ⟨min 1 (ε / ((M + 1) * (2 * ‖w₀‖ + 2))), lt_min zero_lt_one (div_pos hε hdenom),
        fun w hw ↦ ?_⟩
      have hnw_lt1 : ‖w - w₀‖ < 1 := by
        simpa [dist_eq_norm] using lt_of_lt_of_le hw (min_le_left _ _)
      have hnw_lt2 : ‖w - w₀‖ < ε / ((M + 1) * (2 * ‖w₀‖ + 2)) := by
        simpa [dist_eq_norm] using lt_of_lt_of_le hw (min_le_right _ _)
      have hnw_bound : ‖w‖ ≤ ‖w₀‖ + 1 := by linarith [norm_le_insert' w w₀]
      have hpt : ∀ y ∈ closedBox d a b,
          |extSq w.val y - extSq w₀.val y| ≤ ‖w - w₀‖ * (‖w‖ + ‖w₀‖) := fun y hy ↦ by
        simp only [extSq, extend_closedBox_eq_of_mem _ hy]
        rw [show (w.val ⟨y, hy⟩) ^ 2 - (w₀.val ⟨y, hy⟩) ^ 2 =
            (w.val ⟨y, hy⟩ - w₀.val ⟨y, hy⟩) * (w.val ⟨y, hy⟩ + w₀.val ⟨y, hy⟩) by ring, abs_mul]
        refine mul_le_mul ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (abs_nonneg _) (norm_nonneg _)
        · simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (w.val - w₀.val) ⟨y, hy⟩
        · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm w.val ⟨y, hy⟩
        · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm w₀.val ⟨y, hy⟩
      have hQ_diff : |Q w - Q w₀| ≤ M * (‖w - w₀‖ * (‖w‖ + ‖w₀‖)) := by
        rw [← integral_sub (integrableOn_boxExtSq hab.le w.val)
          (integrableOn_boxExtSq hab.le w₀.val)]
        have hni : |∫ y in closedBox d a b, (extSq w.val y - extSq w₀.val y)| ≤
            ∫ y in closedBox d a b, |extSq w.val y - extSq w₀.val y| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ extSq w.val y - extSq w₀.val y)
        refine hni.trans ?_
        refine (setIntegral_mono_on
          (Integrable.sub (integrableOn_boxExtSq hab.le w.val)
            (integrableOn_boxExtSq hab.le w₀.val)).abs
          (integrableOn_const (hs := hvol_lt.ne)) (measurableSet_closedBox d a b) hpt).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul]
      rw [Real.dist_eq]
      have hstep : M * (‖w - w₀‖ * (‖w‖ + ‖w₀‖)) ≤ ‖w - w₀‖ * ((M + 1) * (2 * ‖w₀‖ + 2)) := by
        have h2 : M * (‖w‖ + ‖w₀‖) ≤ (M + 1) * (2 * ‖w₀‖ + 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        calc M * (‖w - w₀‖ * (‖w‖ + ‖w₀‖)) = ‖w - w₀‖ * (M * (‖w‖ + ‖w₀‖)) := by ring
          _ ≤ ‖w - w₀‖ * ((M + 1) * (2 * ‖w₀‖ + 2)) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      exact lt_of_le_of_lt (hQ_diff.trans hstep) ((lt_div_iff₀ hdenom).mp hnw_lt2)
    have hN_cont : Continuous N := Real.continuous_sqrt.comp hQ_cont
    obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hN_cont.continuousOn
    have hw_min_ne : w_min.val ≠ 0 := fun h0 ↦ by
      have hwz : w_min = 0 := Subtype.ext h0
      rw [hwz, mem_sphere_zero_iff_norm, norm_zero] at hw_min_mem
      exact zero_ne_one hw_min_mem
    have hm_pos : 0 < N w_min :=
      Real.sqrt_pos.mpr (pos_integral_boxExtSq_of_ne_zero hab hw_min_ne)
    refine ⟨(N w_min)⁻¹, inv_pos.mpr hm_pos, fun f hf x ↦ ?_⟩
    let w : W := ⟨f, hf⟩
    by_cases hw0 : w = 0
    · have hf0 : f = 0 := congr_arg Subtype.val hw0
      subst hf0; simp
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : W := ‖w‖⁻¹ • w
      have hu_mem : u ∈ Metric.sphere (0 : W) 1 := by
        rw [mem_sphere_zero_iff_norm]
        change ‖‖w‖⁻¹ • w.val‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le),
          show ‖w.val‖ = ‖w‖ from rfl, inv_mul_cancel₀ hnw_pos.ne']
      have hQu : Q u = (‖w‖⁻¹) ^ 2 * Q w := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (measurableSet_closedBox d a b) fun y hy ↦ by
          simp only [extSq, extend_closedBox_eq_of_mem _ hy, u, Submodule.coe_smul_of_tower,
            smul_apply, smul_eq_mul, mul_pow]
      have hNu : N u = ‖w‖⁻¹ * N w := by
        dsimp only [N]
        rw [hQu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnw_pos.le)]
      have hmin_le : N w_min ≤ ‖w‖⁻¹ * N w := hNu ▸ hw_min hu_mem
      have hnorm_le : ‖w‖ ≤ (N w_min)⁻¹ * N w := by
        rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
        calc ‖w‖ * N w_min ≤ ‖w‖ * (‖w‖⁻¹ * N w) :=
              mul_le_mul_of_nonneg_left hmin_le hnw_pos.le
          _ = N w := by rw [← mul_assoc, mul_inv_cancel₀ hnw_pos.ne', one_mul]
      have hfx : |f x| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
      exact hfx.trans hnorm_le

/-- Function-level `L^2([a, b]^d) → L^∞([a, b]^d)` norm bound for any subspace
`V : Submodule ℝ ((Fin d → ℝ) → ℝ)` of functions continuous on `MixedBox.closedBox d a b`
whose restrictions lie in a finite-dimensional subspace `W : Submodule ℝ C(closedBox d a b, ℝ)`.
-/
theorem exists_abs_le_l2_of_mapsTo_finiteDimensional_closedBox {d : ℕ} {a b : ℝ} (hab : a < b)
    (V : Submodule ℝ ((Fin d → ℝ) → ℝ)) (hV : ∀ g ∈ V, ContinuousOn g (closedBox d a b))
    (W : Submodule ℝ C(closedBox d a b, ℝ)) [FiniteDimensional ℝ W]
    (hVW : ∀ (g : (Fin d → ℝ) → ℝ) (hg : g ∈ V),
      (⟨(closedBox d a b).domRestrict g, (hV g hg).domRestrict⟩ : C(closedBox d a b, ℝ)) ∈ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ V, ∀ x ∈ closedBox d a b,
      |g x| ≤ C * Real.sqrt (∫ y in closedBox d a b, (g y) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_sup_le_l2_of_finiteDimensional_closedBox hab W
  refine ⟨C, hC_pos, fun g hg x hx ↦ ?_⟩
  let f : C(closedBox d a b, ℝ) := ⟨(closedBox d a b).domRestrict g, (hV g hg).domRestrict⟩
  have hint_eq : (∫ y in closedBox d a b, (Function.extend Subtype.val f 0 y) ^ 2) =
      ∫ y in closedBox d a b, (g y) ^ 2 :=
    setIntegral_congr_fun (measurableSet_closedBox d a b) fun y hy ↦ by
      rw [extend_closedBox_eq_of_mem f hy]; rfl
  have hval := hC f (hVW g hg) ⟨x, hx⟩
  rwa [hint_eq] at hval

/-- Function-level `L^2([a, b]^d) → L^∞([a, b]^d)` norm bound for any finite-dimensional subspace
`V : Submodule ℝ ((Fin d → ℝ) → ℝ)` of functions continuous on `MixedBox.closedBox d a b`
(`a < b`). -/
theorem exists_abs_le_l2_of_finiteDimensional_closedBox {d : ℕ} {a b : ℝ} (hab : a < b)
    (V : Submodule ℝ ((Fin d → ℝ) → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ g ∈ V, ContinuousOn g (closedBox d a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ V, ∀ x ∈ closedBox d a b,
      |g x| ≤ C * Real.sqrt (∫ y in closedBox d a b, (g y) ^ 2) := by
  let res : V →ₗ[ℝ] C(closedBox d a b, ℝ) :=
    { toFun := fun v ↦
        ⟨(closedBox d a b).domRestrict v.val, (hV v.val v.property).domRestrict⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  exact exists_abs_le_l2_of_mapsTo_finiteDimensional_closedBox hab V hV (LinearMap.range res)
    fun g hg ↦ ⟨⟨g, hg⟩, rfl⟩

end FiniteDimensionalL2Sup

end MixedBox

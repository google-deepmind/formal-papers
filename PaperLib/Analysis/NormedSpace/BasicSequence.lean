module

public import PaperLib.Analysis.Normed.SpreadingBasis.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Norming

/-!
# Mazur's Basic Sequence Theorem

This module proves Mazur's basic sequence theorem (1932) for infinite-dimensional real Banach
spaces under standard Lean axioms: every infinite-dimensional real Banach space `X` admits a
closed subspace `Y` with a normalized Schauder basis whose coordinate functionals are uniformly
bounded by `4`, and consequently contains a normalized basic sequence.

## Main declarations

- `NormedSpace.exists_schauderBasis_subspace_of_not_finiteDimensional`: every
  infinite-dimensional real Banach space contains a closed subspace admitting a normalized Schauder
  basis with coordinate functionals bounded in norm by `C ≥ 1`.
- `NormedSpace.exists_isBasicSequence_of_not_finiteDimensional`: every infinite-dimensional real
  Banach space contains a normalized basic sequence.
- `NormedSpace.not_finiteDimensional_lp_two`: the real Hilbert sequence space `ℓ²(ℕ, ℝ)` is
  infinite-dimensional.
- `NormedSpace.exists_schauderBasis_subspace_lp_two`: concrete instantiation of Mazur's basic
  sequence theorem on `ℓ²(ℕ, ℝ)`.

## References

* Jerzy Grzybowski, Hubert Przybycien, *Order Cancellation Law in a Semigroup of Closed Convex
  Sets*, arXiv:2109.01418 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set
open scoped BigOperators Topology

namespace NormedSpace

section MazurBasicSequence

/-- Kernel step in infinite dimensions: given any finite-dimensional subspace `F` of an
infinite-dimensional real normed space `X` and `ε > 0`, there exists a unit vector `y ∈ X` such
that `‖x‖ ≤ (1 + ε) * ‖x + t • y‖` for all `x ∈ F` and `t : ℝ`. -/
private lemma exists_norm_one_forall_le_mul_norm_add_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X)
    (F : Submodule ℝ X) [FiniteDimensional ℝ F] {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, ‖y‖ = 1 ∧ ∀ x ∈ F, ∀ t : ℝ, ‖x‖ ≤ (1 + ε) * ‖x + t • y‖ := by
  obtain ⟨S, hS_norm, hS_net⟩ :=
    Submodule.exists_finset_strongDual_norming F (by linarith : (1 : ℝ) < 1 + ε)
  let Φ : X →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x f ↦ f.val x
      map_add' := fun x y ↦ by ext f; exact map_add f.val x y
      map_smul' := fun c x ↦ by ext f; exact map_smul f.val c x }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    exact hX (FiniteDimensional.of_injective Φ (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨z, hz_ker, hz_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  have hz_ann : ∀ f ∈ S, f z = 0 := fun f hf ↦ congrFun (LinearMap.mem_ker.mp hz_ker) ⟨f, hf⟩
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  · intro x hx t
    obtain ⟨f, hfS, hfx⟩ := hS_net x hx
    have hfy : f (‖z‖⁻¹ • z) = 0 := by rw [map_smul, hz_ann f hfS, smul_zero]
    have hfeq : f (x + t • (‖z‖⁻¹ • z)) = f x := by
      rw [map_add, map_smul, hfy, smul_zero, add_zero]
    calc
      ‖x‖ ≤ (1 + ε) * ‖f x‖ := hfx
      _ = (1 + ε) * ‖f (x + t • (‖z‖⁻¹ • z))‖ := by rw [hfeq]
      _ ≤ (1 + ε) * (‖f‖ * ‖x + t • (‖z‖⁻¹ • z)‖) :=
        mul_le_mul_of_nonneg_left (f.le_opNorm _) (by linarith)
      _ ≤ (1 + ε) * (1 * ‖x + t • (‖z‖⁻¹ • z)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hS_norm f hfS) (norm_nonneg _)) (by linarith)
      _ = (1 + ε) * ‖x + t • (‖z‖⁻¹ • z)‖ := by rw [one_mul]

/-- Geometric tail bound `∑ i ∈ range N, (1 / 2) ^ (i + 2) ≤ 1 / 2`. -/
private lemma sum_half_pow_le_half (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 2) ≤ 1 / 2 := by
  have hid : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 2) + (1 / 2 : ℝ) ^ (n + 1) = 1 / 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [show (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) by ring]
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
  linarith [hid N]

/-- Product bound `∏ i ∈ range N, (1 + (1 / 2) ^ (i + 2)) ≤ 2`. -/
private lemma prod_one_add_half_pow_le_two (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + (1 / 2 : ℝ) ^ (i + 2)) ≤ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [h2] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hprod_exp : ∀ n : ℕ,
      ∏ i ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ (i + 2)) ≤
        Real.exp (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (n + 2))])
        (by positivity) (Real.exp_nonneg _)
  calc
    ∏ i ∈ Finset.range N, (1 + (1 / 2 : ℝ) ^ (i + 2))
      ≤ Real.exp (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 2)) := hprod_exp N
    _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (sum_half_pow_le_half N)
    _ ≤ 2 := hexp_half

/-- Dependent finite prefix of a Mazur sequence of length `n + 1`. -/
private structure MazurPrefix (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  vec : Fin (n + 1) → X
  norm_eq : ∀ i : Fin (n + 1), ‖vec i‖ = 1

/-- Inductive extraction of a normalized sequence `e : ℕ → X` satisfying Mazur's partial-sum
monotonicity bound `‖∑_{i ≤ m} a_i e_i‖ ≤ 2 ‖∑_{i ≤ n} a_i e_i‖` for all `m ≤ n`. -/
private lemma exists_mazur_sequence
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) :
    ∃ e : ℕ → X,
      (∀ i : ℕ, ‖e i‖ = 1) ∧
      ∀ {m n : ℕ}, m ≤ n → ∀ a : ℕ → ℝ,
        ‖∑ i ∈ Finset.range (m + 1), a i • e i‖ ≤ 2 * ‖∑ i ∈ Finset.range (n + 1), a i • e i‖ := by
  have hnt : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hX inferInstance
  obtain ⟨z₀, hz₀⟩ := exists_norm_ne_zero X
  let e₀ : X := ‖z₀‖⁻¹ • z₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hz₀_pos : 0 < ‖z₀‖ := lt_of_le_of_ne (norm_nonneg z₀) hz₀.symm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₀_pos), inv_mul_cancel₀ hz₀]
  have hstep : ∀ (n : ℕ) (p : MazurPrefix X n),
      ∃ y : X, ‖y‖ = 1 ∧
        ∀ x ∈ Submodule.span ℝ (Set.range p.vec), ∀ t : ℝ,
          ‖x‖ ≤ (1 + (1 / 2 : ℝ) ^ (n + 2)) * ‖x + t • y‖ := by
    intro n p
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range p.vec)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range p.vec)
    exact exists_norm_one_forall_le_mul_norm_add_smul hX _ (by positivity)
  choose yOf hyOf_norm hyOf_bound using hstep
  let st : ∀ n : ℕ, MazurPrefix X n :=
    Nat.rec
      ⟨fun _ ↦ e₀, fun _ ↦ he₀_norm⟩
      (fun n p ↦
        ⟨Fin.snoc p.vec (yOf n p),
          fun i ↦ Fin.lastCases
            (by simpa [Fin.snoc_last] using hyOf_norm n p)
            (fun j ↦ by simpa [Fin.snoc_castSucc] using p.norm_eq j)
            i⟩)
  have hst_succ (n : ℕ) (i : Fin (n + 1)) :
      (st (n + 1)).vec i.castSucc = (st n).vec i := by
    dsimp [st]
    exact Fin.snoc_castSucc _ _ i
  have hst_last (n : ℕ) : (st (n + 1)).vec (Fin.last (n + 1)) = yOf n (st n) := by
    dsimp [st]
    exact Fin.snoc_last _ _
  let e (n : ℕ) : X := (st n).vec (Fin.last n)
  have hst_eq : ∀ (n j : ℕ) (hj : j ≤ n), (st n).vec ⟨j, Nat.lt_succ_of_le hj⟩ = e j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      rfl
    | succ n ih =>
      intro j hj
      rcases Nat.of_le_succ hj with hjn | rfl
      · have hcast : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 2)) =
            (⟨j, Nat.lt_succ_of_le hjn⟩ : Fin (n + 1)).castSucc := rfl
        rw [hcast, hst_succ, ih j hjn]
      · rfl
  have he_norm (n : ℕ) : ‖e n‖ = 1 := (st n).norm_eq (Fin.last n)
  have he_step (k : ℕ) (x : X) (hx : x ∈ Submodule.span ℝ (e '' Set.Iic k)) (t : ℝ) :
      ‖x‖ ≤ (1 + (1 / 2 : ℝ) ^ (k + 2)) * ‖x + t • e (k + 1)‖ := by
    have hrange : e '' Set.Iic k = Set.range (st k).vec := by
      ext v
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_range]
      constructor
      · rintro ⟨j, hjk, rfl⟩
        exact ⟨⟨j, Nat.lt_succ_of_le hjk⟩, hst_eq k j hjk⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, Nat.le_of_lt_succ i.isLt, (hst_eq k i.val (Nat.le_of_lt_succ i.isLt)).symm⟩
    rw [hrange] at hx
    simpa only [e, hst_last k] using hyOf_bound k (st k) x hx t
  have hprod_step : ∀ {m n : ℕ} (hmn : m ≤ n) (a : ℕ → ℝ),
      ‖∑ i ∈ Finset.range (m + 1), a i • e i‖ ≤
        (∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2))) *
          ‖∑ i ∈ Finset.range (n + 1), a i • e i‖ := by
    intro m n hmn a
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      set x : X := ∑ i ∈ Finset.range (n + 1), a i • e i
      have hx_span : x ∈ Submodule.span ℝ (e '' Set.Iic n) := by
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩
      have h1 : ‖x‖ ≤ (1 + (1 / 2 : ℝ) ^ (n + 2)) * ‖x + a (n + 1) • e (n + 1)‖ :=
        he_step n x hx_span (a (n + 1))
      have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2)) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      calc
        ‖∑ i ∈ Finset.range (m + 1), a i • e i‖
          ≤ (∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2))) * ‖x‖ := ih
        _ ≤ (∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2))) *
              ((1 + (1 / 2 : ℝ) ^ (n + 2)) * ‖x + a (n + 1) • e (n + 1)‖) :=
          mul_le_mul_of_nonneg_left h1 hprod_nonneg
        _ = (∏ k ∈ Finset.Ico m (n + 1), (1 + (1 / 2 : ℝ) ^ (k + 2))) *
              ‖∑ i ∈ Finset.range (n + 2), a i • e i‖ := by
          rw [Finset.prod_Ico_succ_top hmn, Finset.sum_range_succ]
          ring
  refine ⟨e, he_norm, fun {m n} hmn a ↦ ?_⟩
  have hprod_le : ∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤ 2 := by
    have h1 : ∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤
        ∏ k ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ (k + 2)) := by
      induction n, hmn using Nat.le_induction with
      | base =>
        rw [Finset.Ico_self, Finset.prod_empty]
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ]
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) by positivity]
      | succ n hmn ih =>
        rw [Finset.prod_Ico_succ_top hmn, Finset.prod_range_succ]
        exact mul_le_mul_of_nonneg_right ih (by positivity)
    exact h1.trans (prod_one_add_half_pow_le_two n)
  calc
    ‖∑ i ∈ Finset.range (m + 1), a i • e i‖
      ≤ (∏ k ∈ Finset.Ico m n, (1 + (1 / 2 : ℝ) ^ (k + 2))) *
          ‖∑ i ∈ Finset.range (n + 1), a i • e i‖ := hprod_step hmn a
    _ ≤ 2 * ‖∑ i ∈ Finset.range (n + 1), a i • e i‖ :=
      mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)

/-- Any normalized sequence satisfying the partial-sum monotonicity bound `‖∑_{i ≤ m} a_i e_i‖ ≤
2 ‖∑_{i ≤ n} a_i e_i‖` (`m ≤ n`) is linearly independent over `ℝ`. -/
private lemma linearIndependent_of_partial_sum_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} (he_norm : ∀ i : ℕ, ‖e i‖ = 1)
    (h_mon : ∀ {m n : ℕ}, m ≤ n → ∀ a : ℕ → ℝ,
      ‖∑ i ∈ Finset.range (m + 1), a i • e i‖ ≤ 2 * ‖∑ i ∈ Finset.range (n + 1), a i • e i‖) :
    LinearIndependent ℝ e := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  let a (i : ℕ) : ℝ := if i ∈ s then g i else 0
  have ha_zero : ∀ m : ℕ, a m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let N : ℕ := max m (s.sup id)
      have hsumN : ∑ i ∈ Finset.range (N + 1), a i • e i = 0 := by
        have hsub : s ⊆ Finset.range (N + 1) := fun i hi ↦
          Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right _ _)))
        have h1 : ∑ i ∈ Finset.range (N + 1), a i • e i = ∑ i ∈ s, a i • e i :=
          (Finset.sum_subset hsub fun i _ his ↦ by simp [a, his]).symm
        rw [h1]
        have h2 : ∑ i ∈ s, a i • e i = ∑ i ∈ s, g i • e i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [a, hi]
        rw [h2, hsum]
      have hm_zero : ∑ i ∈ Finset.range (m + 1), a i • e i = 0 := by
        have hle := h_mon (le_max_left m (s.sup id)) a
        rw [hsumN, norm_zero, mul_zero, norm_le_zero_iff] at hle
        exact hle
      rw [Finset.sum_range_succ] at hm_zero
      have hprev : ∑ i ∈ Finset.range m, a i • e i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_smul]
      rw [hprev, zero_add, smul_eq_zero] at hm_zero
      exact hm_zero.resolve_right (fun he0 ↦ by simpa [he0] using he_norm m)
  intro i hi
  have hai := ha_zero i
  simpa [a, hi] using hai

/-- **Mazur's Basic Sequence Theorem (1932), subspace Schauder basis form.** Every
infinite-dimensional real Banach space `X` contains a closed subspace `Y` admitting a normalized
Schauder basis `sb` whose coordinate functionals satisfy `‖sb.coord i y‖ ≤ C * ‖y‖` with
`C = 4 ≥ 1`. -/
theorem exists_schauderBasis_subspace_of_not_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ (Y : Submodule ℝ X) (sb : SchauderBasis ℝ Y) (C : ℝ),
      IsClosed (Y : Set X) ∧ 1 ≤ C ∧
      (∀ i : ℕ, ‖(sb i : X)‖ = 1) ∧
      (∀ (i : ℕ) (y : Y), ‖sb.coord i y‖ ≤ C * ‖y‖) := by
  classical
  obtain ⟨e, he_norm, h_mon⟩ := exists_mazur_sequence hX
  have he_lin : LinearIndependent ℝ e := linearIndependent_of_partial_sum_bound he_norm h_mon
  let F₀ : Submodule ℝ X := Submodule.span ℝ (Set.range e)
  let Y : Submodule ℝ X := F₀.topologicalClosure
  have hY_closed : IsClosed (Y : Set X) := F₀.isClosed_topologicalClosure
  have : CompleteSpace Y := hY_closed.completeSpace_coe
  let ι : F₀ →ₗ[ℝ] Y := Submodule.inclusion (Submodule.le_topologicalClosure F₀)
  have h_dense : DenseRange ι := by
    intro y
    rw [_root_.mem_closure_iff]
    intro U hU hyU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have hyV : (y : X) ∈ closure (F₀ : Set X) := y.property
    obtain ⟨w, hwV, hwF⟩ := _root_.mem_closure_iff.mp hyV V hV hyU
    exact ⟨⟨w, Submodule.le_topologicalClosure F₀ hwF⟩, hwV, ⟨⟨w, hwF⟩, rfl⟩⟩
  let e₀ : ℕ → F₀ := fun i ↦ ⟨e i, Submodule.subset_span (Set.mem_range_self i)⟩
  have he₀_lin : LinearIndependent ℝ e₀ := he_lin.of_comp F₀.subtype
  have he₀_span : ⊤ ≤ Submodule.span ℝ (Set.range e₀) := by
    rintro ⟨x, hx⟩ _
    have hmap : Submodule.map F₀.subtype (Submodule.span ℝ (Set.range e₀)) = F₀ := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hx' : x ∈ Submodule.map F₀.subtype (Submodule.span ℝ (Set.range e₀)) := hmap.symm ▸ hx
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hx'
    have hzeq : z = ⟨x, hx⟩ := Subtype.ext hzx
    rwa [← hzeq]
  let B : Module.Basis ℕ ℝ F₀ := Module.Basis.mk he₀_lin he₀_span
  have hB_apply (i : ℕ) : B i = e₀ i := Module.Basis.mk_apply he₀_lin he₀_span i
  have hz_sum_range : ∀ (z : F₀) (N : ℕ),
      (B.repr z).support ⊆ Finset.range (N + 1) →
      (z : X) = ∑ i ∈ Finset.range (N + 1), B.repr z i • e i := by
    intro z N hsub
    have h1 : (B.repr z).sum (fun i c ↦ c • B i) = z := B.linearCombination_repr z
    have h2 : (z : X) = ∑ i ∈ (B.repr z).support, B.repr z i • e i := by
      conv_lhs => rw [← h1]
      rw [Finsupp.sum]
      simp only [Submodule.coe_sum, hB_apply]
      rfl
    rw [h2]
    exact Finset.sum_subset hsub fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  let P_lin (m : ℕ) : F₀ →ₗ[ℝ] Y :=
    ∑ i ∈ Finset.range m, (B.coord i).smulRight (ι (e₀ i))
  have hP_lin_apply (m : ℕ) (z : F₀) :
      P_lin m z = ∑ i ∈ Finset.range m, B.repr z i • ι (e₀ i) := by
    simp [P_lin]
  have hP_lin_norm (m : ℕ) (z : F₀) : ‖P_lin m z‖ ≤ 2 * ‖ι z‖ := by
    cases m with
    | zero =>
      simp [hP_lin_apply]
    | succ k =>
      let N : ℕ := max k ((B.repr z).support.sup id)
      have hsub : (B.repr z).support ⊆ Finset.range (N + 1) := fun i hi ↦
        Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right _ _)))
      have hcoe1 : ((P_lin (k + 1) z : Y) : X) = ∑ i ∈ Finset.range (k + 1), B.repr z i • e i := by
        rw [hP_lin_apply]
        simp [ι, e₀]
      have hcoe2 : ((ι z : Y) : X) = ∑ i ∈ Finset.range (N + 1), B.repr z i • e i :=
        hz_sum_range z N hsub
      change ‖((P_lin (k + 1) z : Y) : X)‖ ≤ 2 * ‖((ι z : Y) : X)‖
      rw [hcoe1, hcoe2]
      exact h_mon (le_max_left k _) (fun i ↦ B.repr z i)
  let φ_lin (m : ℕ) : F₀ →ₗ[ℝ] ℝ := B.coord m
  have hφ_lin_norm (m : ℕ) (z : F₀) : ‖φ_lin m z‖ ≤ 4 * ‖ι z‖ := by
    have hdiff : ((P_lin (m + 1) z - P_lin m z : Y) : X) = B.repr z m • e m := by
      rw [Submodule.coe_sub, hP_lin_apply, hP_lin_apply]
      simp [ι, e₀, Finset.sum_range_succ]
    calc
      ‖φ_lin m z‖ = |B.repr z m| := by simp [φ_lin]
      _ = |B.repr z m| * ‖e m‖ := by rw [he_norm m, mul_one]
      _ = ‖B.repr z m • e m‖ := (norm_smul (B.repr z m) (e m)).symm
      _ = ‖((P_lin (m + 1) z - P_lin m z : Y) : X)‖ := by rw [hdiff]
      _ = ‖P_lin (m + 1) z - P_lin m z‖ := rfl
      _ ≤ ‖P_lin (m + 1) z‖ + ‖P_lin m z‖ := norm_sub_le _ _
      _ ≤ 2 * ‖ι z‖ + 2 * ‖ι z‖ := add_le_add (hP_lin_norm (m + 1) z) (hP_lin_norm m z)
      _ = 4 * ‖ι z‖ := by ring
  let P (m : ℕ) : Y →L[ℝ] Y := (P_lin m).extendOfNorm ι
  have hP_eq (m : ℕ) (z : F₀) : P m (ι z) = P_lin m z :=
    LinearMap.extendOfNorm_eq h_dense ⟨2, hP_lin_norm m⟩ z
  have hP_opNorm (m : ℕ) : ‖P m‖ ≤ 2 :=
    LinearMap.opNorm_extendOfNorm_le h_dense (by norm_num) (hP_lin_norm m)
  let coord (m : ℕ) : StrongDual ℝ Y := (φ_lin m).extendOfNorm ι
  have hcoord_eq (m : ℕ) (z : F₀) : coord m (ι z) = B.repr z m :=
    LinearMap.extendOfNorm_eq h_dense ⟨4, hφ_lin_norm m⟩ z
  have hcoord_opNorm (m : ℕ) : ‖coord m‖ ≤ 4 :=
    LinearMap.opNorm_extendOfNorm_le h_dense (by norm_num) (hφ_lin_norm m)
  let bY (i : ℕ) : Y := ι (e₀ i)
  have hbY_norm (i : ℕ) : ‖(bY i : X)‖ = 1 := he_norm i
  have hP_sum_eq (m : ℕ) (y : Y) : ∑ i ∈ Finset.range m, coord i y • bY i = P m y := by
    let Q : Y →L[ℝ] Y := ∑ i ∈ Finset.range m, (coord i).smulRight (bY i)
    have hQP : Q = P m := by
      refine ContinuousLinearMap.ext fun y' ↦ ?_
      refine h_dense.induction_on y' (isClosed_eq Q.continuous (P m).continuous) fun z ↦ ?_
      simp only [Q, sum_apply, ContinuousLinearMap.smulRight_apply]
      rw [hP_eq m z, hP_lin_apply m z]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord_eq i z]
    simpa [Q] using congrFun (congrArg DFunLike.coe hQP) y
  have hexp : ∀ y : Y, HasSum (fun i ↦ coord i y • bY i) y (SummationFilter.conditional ℕ) := by
    intro y
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
    change Tendsto (fun m ↦ ∑ i ∈ Finset.range m, coord i y • bY i) atTop (𝓝 y)
    simp_rw [hP_sum_eq]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp h_dense y (δ / 4) (by positivity)
    rw [dist_comm, dist_eq_norm, norm_sub_rev] at hz
    refine ⟨(B.repr z).support.sup id + 1, fun m hm ↦ ?_⟩
    have hsub : (B.repr z).support ⊆ Finset.range m := fun i hi ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (Nat.lt_of_succ_le hm))
    have hPmz : P m (ι z) = ι z := by
      rw [hP_eq m z, hP_lin_apply m z]
      apply Subtype.ext
      have h1 : ((∑ i ∈ Finset.range m, B.repr z i • ι (e₀ i) : Y) : X) =
          ∑ i ∈ Finset.range m, B.repr z i • e i := by simp [ι, e₀]
      rw [h1]
      have h2 : (B.repr z).sum (fun i c ↦ c • B i) = z := B.linearCombination_repr z
      have h3 : ((ι z : Y) : X) = ∑ i ∈ (B.repr z).support, B.repr z i • e i := by
        change (z : X) = _
        conv_lhs => rw [← h2]
        rw [Finsupp.sum]
        simp only [Submodule.coe_sum, hB_apply]
        rfl
      rw [h3]
      exact (Finset.sum_subset hsub fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]).symm
    have hdiff : P m y - y = P m (y - ι z) + (ι z - y) := by
      rw [map_sub, hPmz]
      abel
    rw [dist_eq_norm, hdiff]
    calc
      ‖P m (y - ι z) + (ι z - y)‖
        ≤ ‖P m (y - ι z)‖ + ‖ι z - y‖ := norm_add_le _ _
      _ ≤ ‖P m‖ * ‖y - ι z‖ + ‖y - ι z‖ := by
        rw [norm_sub_rev (ι z) y]
        gcongr
        exact (P m).le_opNorm _
      _ ≤ 2 * ‖y - ι z‖ + ‖y - ι z‖ := by
        gcongr
        exact hP_opNorm m
      _ = 3 * ‖y - ι z‖ := by ring
      _ < 3 * (δ / 4) := by linarith
      _ < δ := by linarith
  let sb : SchauderBasis ℝ Y :=
    { basis := bY
      coord := coord
      ortho := fun i j ↦ by
        change coord i (ι (e₀ j)) = _
        rw [hcoord_eq i (e₀ j), ← hB_apply j, B.repr_self]
        by_cases hij : i = j <;> simp [hij]
      expansion := hexp }
  refine ⟨Y, sb, 4, hY_closed, by norm_num, hbY_norm, fun i y ↦ ?_⟩
  calc
    ‖sb.coord i y‖ ≤ ‖coord i‖ * ‖y‖ := (coord i).le_opNorm y
    _ ≤ 4 * ‖y‖ := mul_le_mul_of_nonneg_right (hcoord_opNorm i) (norm_nonneg y)

/-- **Mazur's Basic Sequence Theorem (1932), basic sequence form.** Every infinite-dimensional
real Banach space `X` contains a normalized basic sequence `b : ℕ → X`. -/
theorem exists_isBasicSequence_of_not_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ b : ℕ → X, (∀ i : ℕ, ‖b i‖ = 1) ∧ PaperLib.NormedSpace.IsBasicSequence b := by
  obtain ⟨Y, sb, -, hY_closed, -, hsb_norm, -⟩ :=
    exists_schauderBasis_subspace_of_not_finiteDimensional hX
  let b : ℕ → X := fun i ↦ (sb i : X)
  have hZY : (Submodule.span ℝ (Set.range b)).topologicalClosure = Y := by
    apply le_antisymm
    · rw [← hY_closed.submodule_topologicalClosure_eq]
      apply Submodule.topologicalClosure_mono
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (sb i).property
    · intro y hy
      have htend : Tendsto (fun n ↦ ((sb.proj n ⟨y, hy⟩ : Y) : X)) atTop (𝓝 y) :=
        (continuous_subtypeVal.tendsto ⟨y, hy⟩).comp (sb.tendsto_proj ⟨y, hy⟩)
      refine (Submodule.span ℝ (Set.range b)).isClosed_topologicalClosure.mem_of_tendsto
        htend (Eventually.of_forall fun n ↦ ?_)
      apply Submodule.le_topologicalClosure
      rw [SchauderBasis.proj_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, rfl⟩
  let eZY : (Submodule.span ℝ (Set.range b)).topologicalClosure ≃ₗᵢ[ℝ] Y :=
    LinearIsometryEquiv.ofEq _ Y hZY
  let eYZ : Y ≃ₗᵢ[ℝ] (Submodule.span ℝ (Set.range b)).topologicalClosure :=
    LinearIsometryEquiv.ofEq Y _ hZY.symm
  refine ⟨b, hsb_norm, ?_⟩
  rw [PaperLib.NormedSpace.isBasicSequence_iff]
  refine ⟨
    { basis := fun i ↦ eYZ (sb i)
      coord := fun i ↦ (sb.coord i).comp eZY.toLinearIsometry.toContinuousLinearMap
      ortho := fun i j ↦ by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        have hinv : eZY (eYZ (sb j)) = sb j := Subtype.ext rfl
        rw [hinv, sb.ortho]
      expansion := fun z ↦ by
        have hinv : eYZ (eZY z) = z := Subtype.ext rfl
        simpa [Function.comp_def, hinv] using
          (sb.expansion (eZY z)).map eYZ.toLinearIsometry.toContinuousLinearMap eYZ.continuous },
    fun _ ↦ rfl⟩

/-- The real Hilbert sequence space `ℓ²(ℕ, ℝ)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.not_finite

/-- Concrete non-degenerate witness of Mazur's basic sequence theorem on `ℓ²(ℕ, ℝ)`. -/
theorem exists_schauderBasis_subspace_lp_two :
    ∃ (Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (sb : SchauderBasis ℝ Y) (C : ℝ),
      IsClosed (Y : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧ 1 ≤ C ∧
      (∀ i : ℕ, ‖(sb i : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1) ∧
      (∀ (i : ℕ) (y : Y), ‖sb.coord i y‖ ≤ C * ‖y‖) :=
  exists_schauderBasis_subspace_of_not_finiteDimensional lp.not_finite

end MazurBasicSequence

end NormedSpace

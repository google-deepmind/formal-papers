module

public import PaperLib.NumericalAnalysis.FiniteDifference.FrechetDifference
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Forward Difference Operators, Subset Identities, and Integral Representations

This module develops the algebraic, combinatorial, and analytic theory of the basepoint iterated
forward difference operator with arbitrary step increments on functions `g : V → W` from an
additive commutative monoid `V` into an additive commutative group `W` (and specialized to real
functions `g : ℝ → ℝ`):
$$
  \Delta_{h_0, \dots, h_{m-1}} g(a)
    = (\Delta_{h_{m-1}} \circ \cdots \circ \Delta_{h_0}) g(a)
    = \sum_{L \subseteq \{0, \dots, m - 1\}} (-1)^{m - |L|}\,
        g\!\left(a + \sum_{r \in L} h_r\right).
$$

## Main declarations

* `FiniteDifference.forwardDiffStep`, `FiniteDifference.forwardDiffStep_def`,
  `FiniteDifference.forwardDiffStep_apply`, `FiniteDifference.forwardDiffStep_eq_fwdDiff`:
  single-step forward difference operator and its bridge to Mathlib's `fwdDiff`.
* `FiniteDifference.iterForwardDiff`, `FiniteDifference.iterForwardDiff_zero`,
  `FiniteDifference.iterForwardDiff_succ`, `FiniteDifference.iterForwardDiff_cons`,
  `FiniteDifference.iterForwardDiff_snoc`: tuple-indexed iterated forward difference and its last-
  and first-step recursions.
* `FiniteDifference.iterForwardDiff_eq_sum_powerset`,
  `FiniteDifference.iterForwardDiff_eq_sum_powerset_real`: alternating subset-sum expansion over
  `Finset (Fin m)` and its real-valued specialization.
* `FiniteDifference.iterForwardDiff_add`, `FiniteDifference.iterForwardDiff_sub`,
  `FiniteDifference.iterForwardDiff_neg`, `FiniteDifference.iterForwardDiff_smul`,
  `FiniteDifference.iterForwardDiff_sum`, `FiniteDifference.iterForwardDiff_comp_add_right`,
  `FiniteDifference.iterForwardDiff_comp_perm`,
  `FiniteDifference.iterForwardDiff_eq_zero_of_exists_eq_zero`,
  `FiniteDifference.iterForwardDiff_const_step`,
  `FiniteDifference.iterForwardDiff_zero_base_eq_frechetDiff_add`,
  `FiniteDifference.iterForwardDiff_zero_base_eq_frechetDiff`,
  `FiniteDifference.iterForwardDiff_pow_eq_zero_of_lt`,
  `FiniteDifference.iterForwardDiff_pow_self`: linearity, translation, permutation symmetry,
  zero-step vanishing, bridges to `(fwdDiff s)^[m]` and `FiniteDifference.frechetDiff`, and
  monomial degree laws.
* `FiniteDifference.finsetForwardDiff`, `FiniteDifference.finsetForwardDiff_def`,
  `FiniteDifference.finsetForwardDiff_empty`, `FiniteDifference.finsetForwardDiff_insert`,
  `FiniteDifference.finsetForwardDiff_eq_sum_real`,
  `FiniteDifference.finsetForwardDiff_eq_iterForwardDiff`: `Finset`-indexed iterated forward
  difference and its equivalence with `iterForwardDiff` along any bijection `Fin m ≃ S`.
* `FiniteDifference.sum_Icc_powersetCard_mem_eq_finsetForwardDiff`,
  `FiniteDifference.sum_Icc_powersetCard_mem_eq_finsetForwardDiff_real`,
  `FiniteDifference.sum_Icc_powersetCard_mem_eq_finsetForwardDiff_fin`: unconditional
  inclusion-exclusion subset-coefficient re-indexing identity.
* `FiniteDifference.iterForwardDiff_cons_eq_intervalIntegral`,
  `FiniteDifference.iterForwardDiff_eq_setIntegral_pi_Ioc`,
  `FiniteDifference.iterForwardDiff_eq_setIntegral_pi_Icc`,
  `FiniteDifference.iterForwardDiff_eq_setIntegral_pi_Ioc_of_contDiff`,
  `FiniteDifference.finsetForwardDiff_eq_setIntegral_pi_Ioc`: Fundamental Theorem of Calculus
  iterated box-integral representations over `∏ i, (0, h_i]` and `∏ i, [0, h_i]`.
* `FiniteDifference.iterForwardDiff_nonneg_of_iteratedDeriv_nonneg`,
  `FiniteDifference.iterForwardDiff_pos_of_iteratedDeriv_nonneg`,
  `FiniteDifference.neg_one_pow_mul_iterForwardDiff_nonneg`,
  `FiniteDifference.neg_one_pow_mul_iterForwardDiff_pos_of_exists`,
  `FiniteDifference.neg_one_pow_mul_finsetForwardDiff_nonneg`,
  `FiniteDifference.neg_one_pow_mul_finsetForwardDiff_pos_of_exists`,
  `FiniteDifference.neg_one_pow_mul_finsetForwardDiff_pos`: nonnegativity and strict positivity of
  signed iterated forward differences under `C^m` derivative sign conditions.
* `FiniteDifference.iterForwardDiff_nonneg_of_monotoneOn_iteratedDeriv_pred`,
  `FiniteDifference.iterForwardDiff_pos_of_strictMonoOn_iteratedDeriv_pred`,
  `FiniteDifference.neg_one_pow_mul_iterForwardDiff_nonneg_of_antitoneOn`,
  `FiniteDifference.neg_one_pow_mul_iterForwardDiff_pos_of_strictAntiOn`,
  `FiniteDifference.neg_one_pow_mul_finsetForwardDiff_nonneg_of_antitoneOn`,
  `FiniteDifference.neg_one_pow_mul_finsetForwardDiff_pos_of_strictAntiOn`: sign preservation under
  `C^{m-1}` smoothness and `(m - 1)`-th derivative monotonicity/antitonicity.
* `FiniteDifference.iterForwardDiff_two_sq_real`,
  `FiniteDifference.neg_one_pow_mul_iterForwardDiff_two_exp_neg_pos`,
  `FiniteDifference.neg_one_pow_mul_iterForwardDiff_hinge_pos`,
  `FiniteDifference.sum_Icc_powersetCard_mem_ne_finsetForwardDiff_at_boundary`: concrete
  polynomial, exponential, non-smooth hinge, and index-bound sharpness witnesses.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteDifference

section ForwardDiffStep

/-- Single-step forward difference operator `forwardDiffStep h g a = g (a + h) - g a` with increment
`h : V` at basepoint `a : V`. -/
def forwardDiffStep {V W : Type*} [Add V] [Sub W] (h : V) (g : V → W) (a : V) : W :=
  g (a + h) - g a

/-- Definitional expansion of `forwardDiffStep`. -/
theorem forwardDiffStep_def {V W : Type*} [Add V] [Sub W] (h : V) (g : V → W) :
    forwardDiffStep h g = fun a ↦ g (a + h) - g a := rfl

@[simp, grind =]
theorem forwardDiffStep_apply {V W : Type*} [Add V] [Sub W] (h : V) (g : V → W) (a : V) :
    forwardDiffStep h g a = g (a + h) - g a := rfl

theorem forwardDiffStep_zero_step {V W : Type*} [AddZeroClass V] [AddGroup W]
    (g : V → W) (a : V) : forwardDiffStep (0 : V) g a = 0 := by simp

theorem forwardDiffStep_const {V W : Type*} [Add V] [AddGroup W] (h : V) (c : W) (a : V) :
    forwardDiffStep h (fun _ : V ↦ c) a = 0 := by simp

theorem forwardDiffStep_zero_fun {V W : Type*} [Add V] [AddGroup W] (h : V) (a : V) :
    forwardDiffStep h (0 : V → W) a = 0 := by simp

theorem forwardDiffStep_add {V W : Type*} [Add V] [AddCommGroup W]
    (h : V) (f g : V → W) (a : V) :
    forwardDiffStep h (fun x ↦ f x + g x) a = forwardDiffStep h f a + forwardDiffStep h g a := by
  simp only [forwardDiffStep_apply]; abel

theorem forwardDiffStep_sub {V W : Type*} [Add V] [AddCommGroup W]
    (h : V) (f g : V → W) (a : V) :
    forwardDiffStep h (fun x ↦ f x - g x) a = forwardDiffStep h f a - forwardDiffStep h g a := by
  simp only [forwardDiffStep_apply]; abel

theorem forwardDiffStep_neg {V W : Type*} [Add V] [AddCommGroup W]
    (h : V) (g : V → W) (a : V) :
    forwardDiffStep h (fun x ↦ -g x) a = -forwardDiffStep h g a := by
  simp only [forwardDiffStep_apply]; abel

theorem forwardDiffStep_smul {R V W : Type*} [Add V] [AddGroup W] [DistribSMul R W]
    (r : R) (h : V) (g : V → W) (a : V) :
    forwardDiffStep h (fun x ↦ r • g x) a = r • forwardDiffStep h g a := by simp [smul_sub]

/-- Single-step forward differences with arbitrary increments commute on `[AddCommSemigroup V]`. -/
theorem forwardDiffStep_comm {V W : Type*} [AddCommSemigroup V] [AddCommGroup W]
    (h₁ h₂ : V) (g : V → W) (a : V) :
    forwardDiffStep h₁ (forwardDiffStep h₂ g) a = forwardDiffStep h₂ (forwardDiffStep h₁ g) a := by
  simp only [forwardDiffStep_apply, add_assoc, add_comm h₁ h₂]; abel

/-- On `[AddCommMonoid V] [AddCommGroup W]`, `forwardDiffStep` coincides with Mathlib's
`fwdDiff`. -/
theorem forwardDiffStep_eq_fwdDiff {V W : Type*} [AddCommMonoid V] [AddCommGroup W]
    (h : V) (g : V → W) : forwardDiffStep h g = fwdDiff h g := rfl

end ForwardDiffStep

section IterForwardDiff

variable {V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- Tuple-indexed iterated forward difference operator `(Δ_{h_{m-1}} ∘ ⋯ ∘ Δ_{h_0}) g (a)` with
step tuple `h : Fin m → V` at basepoint `a : V`. -/
def iterForwardDiff : ∀ {m : ℕ}, (Fin m → V) → (V → W) → V → W
  | 0, _, g, a => g a
  | m + 1, h, g, a => forwardDiffStep (h (Fin.last m)) (iterForwardDiff (Fin.init h) g) a

/-- Order-`0` evaluation of `iterForwardDiff`. -/
@[simp, grind =]
theorem iterForwardDiff_zero (h : Fin 0 → V) (g : V → W) (a : V) :
    iterForwardDiff h g a = g a := rfl

/-- Last-step recursion for `iterForwardDiff` in terms of `forwardDiffStep`. -/
theorem iterForwardDiff_succ {m : ℕ} (h : Fin (m + 1) → V) (g : V → W) (a : V) :
    iterForwardDiff h g a =
      forwardDiffStep (h (Fin.last m)) (iterForwardDiff (Fin.init h) g) a := rfl

/-- Explicit difference recursion for `iterForwardDiff` along `Fin.init` and `Fin.last`. -/
theorem iterForwardDiff_succ_apply {m : ℕ} (h : Fin (m + 1) → V) (g : V → W) (a : V) :
    iterForwardDiff h g a =
      iterForwardDiff (Fin.init h) g (a + h (Fin.last m)) - iterForwardDiff (Fin.init h) g a := rfl

/-- Appending a step `c` via `Fin.snoc` applies `forwardDiffStep c` to `iterForwardDiff h g`. -/
@[simp]
theorem iterForwardDiff_snoc {m : ℕ} (h : Fin m → V) (c : V) (g : V → W) (a : V) :
    iterForwardDiff (Fin.snoc h c) g a =
      iterForwardDiff h g (a + c) - iterForwardDiff h g a := by
  rw [iterForwardDiff_succ_apply, Fin.snoc_last, Fin.init_snoc]

/-- Order-`1` evaluation of `iterForwardDiff`. -/
theorem iterForwardDiff_one (h : Fin 1 → V) (g : V → W) (a : V) :
    iterForwardDiff h g a = g (a + h 0) - g a := rfl

/-- Order-`2` evaluation of `iterForwardDiff`. -/
theorem iterForwardDiff_two (h : Fin 2 → V) (g : V → W) (a : V) :
    iterForwardDiff h g a = g (a + h 1 + h 0) - g (a + h 1) - g (a + h 0) + g a := by
  rw [iterForwardDiff_succ_apply, iterForwardDiff_one, iterForwardDiff_one]
  change (g (a + h 1 + Fin.init h 0) - g (a + h 1)) - (g (a + Fin.init h 0) - g a) = _
  simp only [Fin.init_def, Fin.castSucc_zero]; abel

/-- Any single-step forward difference commutes with `iterForwardDiff`. -/
theorem forwardDiffStep_iterForwardDiff {m : ℕ} (c : V) (h : Fin m → V) (g : V → W) (a : V) :
    forwardDiffStep c (iterForwardDiff h g) a = iterForwardDiff h (forwardDiffStep c g) a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have hlhs : iterForwardDiff h g =
        forwardDiffStep (h (Fin.last m)) (iterForwardDiff (Fin.init h) g) := rfl
    rw [hlhs, forwardDiffStep_comm, iterForwardDiff_succ, forwardDiffStep_apply, ih, ih]
    rfl

/-- First-step recursion for `iterForwardDiff` along `Fin.cons`. -/
theorem iterForwardDiff_cons {m : ℕ} (h₀ : V) (h : Fin m → V) (g : V → W) (a : V) :
    iterForwardDiff (Fin.cons h₀ h) g a =
      iterForwardDiff h g (a + h₀) - iterForwardDiff h g a := by
  induction m generalizing a with
  | zero => rw [iterForwardDiff_one, Fin.cons_zero, iterForwardDiff_zero, iterForwardDiff_zero]
  | succ m ih =>
    have hinit :
        Fin.init (@Fin.cons (m + 1) (fun _ ↦ V) h₀ h) =
          @Fin.cons m (fun _ ↦ V) h₀ (Fin.init h) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.init]
    have hlast : @Fin.cons (m + 1) (fun _ ↦ V) h₀ h (Fin.last (m + 1)) = h (Fin.last m) :=
      @Fin.cons_succ (m + 1) (fun _ ↦ V) h₀ h (Fin.last m)
    rw [iterForwardDiff_succ_apply, hinit, hlast, ih, ih, iterForwardDiff_succ_apply,
      iterForwardDiff_succ_apply]
    simp only [add_assoc, add_comm h₀ (h (Fin.last m))]; abel

/-- First-step recursion for `iterForwardDiff` in terms of `h 0` and `Fin.tail h`. -/
theorem iterForwardDiff_succ_cons {m : ℕ} (h : Fin (m + 1) → V) (g : V → W) (a : V) :
    iterForwardDiff h g a =
      iterForwardDiff (Fin.tail h) g (a + h 0) - iterForwardDiff (Fin.tail h) g a := by
  conv_lhs => rw [← Fin.cons_self_tail h]
  exact iterForwardDiff_cons (h 0) (Fin.tail h) g a

private lemma insert_last_map_castSucc_univ (m : ℕ) :
    insert (Fin.last m) ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) = Finset.univ := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
  exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i

private lemma last_notMem_map_castSucc_univ (m : ℕ) :
    Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  exact Fin.castSucc_ne_last

private lemma sum_powerset_map_castSucc {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : Finset (Fin (m + 1)) → M) :
    ∑ J ∈ ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb).powerset, F J =
      ∑ I : Finset (Fin m), F (I.map Fin.castSuccEmb) := by
  symm
  refine Finset.sum_bij (fun I _ ↦ I.map Fin.castSuccEmb)
    (fun I _ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ I)))
    (fun _ _ _ _ h ↦ Finset.map_inj.mp h) ?_ (fun _ _ ↦ rfl)
  intro J hJ
  refine ⟨J.preimage Fin.castSucc (Fin.castSucc_injective m).injOn, Finset.mem_univ _, ?_⟩
  ext a; simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun ha ↦ ?_⟩
  rcases Finset.mem_map.mp (Finset.mem_powerset.mp hJ ha) with ⟨i, _, rfl⟩
  exact ⟨i, ha, rfl⟩

/-- **Subset-expansion formula for `iterForwardDiff`**: for every `m : ℕ`, step tuple
`h : Fin m → V`, map `g : V → W`, and basepoint `a : V`,
`iterForwardDiff h g a = ∑ L : Finset (Fin m), (-1 : ℤ) ^ (m - L.card) • g (a + ∑ r ∈ L, h r)`. -/
theorem iterForwardDiff_eq_sum_powerset {m : ℕ} (h : Fin m → V) (g : V → W) (a : V) :
    iterForwardDiff h g a =
      ∑ L : Finset (Fin m), (-1 : ℤ) ^ (m - L.card) • g (a + ∑ r ∈ L, h r) := by
  induction m generalizing a with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext L; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty L),
        fun _ ↦ Finset.mem_univ L⟩
    rw [huniv, Finset.sum_singleton]; simp
  | succ m ih =>
    rw [iterForwardDiff_succ_apply, ih, ih]
    let S : Finset (Fin (m + 1)) := (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb
    let F : Finset (Fin (m + 1)) → W :=
      fun L ↦ (-1 : ℤ) ^ (m + 1 - L.card) • g (a + ∑ r ∈ L, h r)
    have hpow : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
        (Finset.univ : Finset (Fin (m + 1))).powerset := by ext L; simp
    rw [hpow, ← insert_last_map_castSucc_univ m,
      Finset.sum_powerset_insert (last_notMem_map_castSucc_univ m)]
    have h1 : ∑ L ∈ S.powerset, F (insert (Fin.last m) L) =
        ∑ I : Finset (Fin m),
          (-1 : ℤ) ^ (m - I.card) • g (a + h (Fin.last m) + ∑ r ∈ I, Fin.init h r) := by
      rw [sum_powerset_map_castSucc]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hnot : Fin.last m ∉ I.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, not_exists, not_and]; exact fun r _ ↦ Fin.castSucc_ne_last r
      dsimp only [F]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.succ_sub_succ_eq_sub,
        Finset.sum_insert hnot, Finset.sum_map, ← add_assoc]; rfl
    have h2 : ∑ L ∈ S.powerset, F L =
        -∑ I : Finset (Fin m), (-1 : ℤ) ^ (m - I.card) • g (a + ∑ r ∈ I, Fin.init h r) := by
      rw [sum_powerset_map_castSucc, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      dsimp only [F]
      have hle : I.card ≤ m := by simpa using Finset.card_le_univ I
      have hsub : m + 1 - I.card = (m - I.card) + 1 := by omega
      rw [Finset.card_map, Finset.sum_map, hsub, pow_succ, mul_neg_one, neg_smul]; rfl
    change _ = ∑ L ∈ S.powerset, F L + ∑ L ∈ S.powerset, F (insert (Fin.last m) L)
    rw [h1, h2]; abel

/-- Real-valued specialization of `iterForwardDiff_eq_sum_powerset`. -/
theorem iterForwardDiff_eq_sum_powerset_real {m : ℕ} (h : Fin m → V) (g : V → ℝ) (a : V) :
    iterForwardDiff h g a =
      ∑ L : Finset (Fin m), (-1 : ℝ) ^ (m - L.card) * g (a + ∑ r ∈ L, h r) := by
  rw [iterForwardDiff_eq_sum_powerset]
  exact Finset.sum_congr rfl fun L _ ↦ by simp [zsmul_eq_mul]

/-- The iterated forward difference of the constant zero function vanishes. -/
@[simp]
theorem iterForwardDiff_zero_fun {m : ℕ} (h : Fin m → V) (a : V) :
    iterForwardDiff h (fun _ : V ↦ (0 : W)) a = 0 := by simp [iterForwardDiff_eq_sum_powerset]

/-- The iterated forward difference of `(0 : V → W)` vanishes. -/
@[simp]
theorem iterForwardDiff_zero_pi {m : ℕ} (h : Fin m → V) (a : V) :
    iterForwardDiff h (0 : V → W) a = 0 := iterForwardDiff_zero_fun h a

/-- `iterForwardDiff` is additive in the function `g`. -/
theorem iterForwardDiff_add {m : ℕ} (h : Fin m → V) (f g : V → W) (a : V) :
    iterForwardDiff h (fun x ↦ f x + g x) a =
      iterForwardDiff h f a + iterForwardDiff h g a := by
  simp only [iterForwardDiff_eq_sum_powerset, smul_add, Finset.sum_add_distrib]

/-- `iterForwardDiff` preserves differences in the function `g`. -/
theorem iterForwardDiff_sub {m : ℕ} (h : Fin m → V) (f g : V → W) (a : V) :
    iterForwardDiff h (fun x ↦ f x - g x) a =
      iterForwardDiff h f a - iterForwardDiff h g a := by
  simp only [iterForwardDiff_eq_sum_powerset, smul_sub, Finset.sum_sub_distrib]

/-- `iterForwardDiff` commutes with negation in `g`. -/
theorem iterForwardDiff_neg {m : ℕ} (h : Fin m → V) (g : V → W) (a : V) :
    iterForwardDiff h (fun x ↦ -g x) a = -iterForwardDiff h g a := by
  simp only [iterForwardDiff_eq_sum_powerset, smul_neg, Finset.sum_neg_distrib]

/-- `iterForwardDiff` commutes with distributive scalar actions on the codomain. -/
theorem iterForwardDiff_smul {R : Type*} [DistribSMul R W] {m : ℕ} (r : R) (h : Fin m → V)
    (g : V → W) (a : V) :
    iterForwardDiff h (fun x ↦ r • g x) a = r • iterForwardDiff h g a := by
  simp only [iterForwardDiff_eq_sum_powerset, Finset.smul_sum]
  exact Finset.sum_congr rfl fun L _ ↦ (map_zsmul (DistribSMul.toAddMonoidHom W r) _ _).symm

/-- `iterForwardDiff` commutes with integer scalar multiplication on the codomain. -/
theorem iterForwardDiff_zsmul {m : ℕ} (k : ℤ) (h : Fin m → V) (g : V → W) (a : V) :
    iterForwardDiff h (fun x ↦ k • g x) a = k • iterForwardDiff h g a :=
  iterForwardDiff_smul k h g a

/-- `iterForwardDiff` commutes with finite sums of functions. -/
theorem iterForwardDiff_sum {ι : Type*} (s : Finset ι) {m : ℕ} (h : Fin m → V) (F : ι → V → W)
    (a : V) :
    iterForwardDiff h (fun x ↦ ∑ j ∈ s, F j x) a = ∑ j ∈ s, iterForwardDiff h (F j) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp only [Finset.sum_insert hj, iterForwardDiff_add, ih]

/-- For positive order `1 ≤ m`, `iterForwardDiff` annihilates every constant function. -/
theorem iterForwardDiff_const {m : ℕ} (hm : 1 ≤ m) (h : Fin m → V) (c : W) (a : V) :
    iterForwardDiff h (fun _ : V ↦ c) a = 0 := by
  cases m with
  | zero => omega
  | succ k => rw [iterForwardDiff_succ, forwardDiffStep_iterForwardDiff, forwardDiffStep_def]; simp

/-- Right-translating the argument of `g` by `b` shifts the basepoint to `a + b`. -/
theorem iterForwardDiff_comp_add_right {m : ℕ} (h : Fin m → V) (g : V → W) (a b : V) :
    iterForwardDiff h (fun x ↦ g (x + b)) a = iterForwardDiff h g (a + b) := by
  simp only [iterForwardDiff_eq_sum_powerset, add_right_comm a _ b]

/-- Left-translating the argument of `g` by `b` shifts the basepoint to `b + a`. -/
theorem iterForwardDiff_comp_add_left {m : ℕ} (h : Fin m → V) (g : V → W) (a b : V) :
    iterForwardDiff h (fun x ↦ g (b + x)) a = iterForwardDiff h g (b + a) := by
  simp only [iterForwardDiff_eq_sum_powerset, add_assoc]

/-- Precomposing `g` with an additive monoid homomorphism maps the basepoint and every step. -/
theorem iterForwardDiff_comp_addMonoidHom {U : Type*} [AddCommMonoid U] {m : ℕ} (φ : U →+ V)
    (h : Fin m → U) (g : V → W) (a : U) :
    iterForwardDiff h (fun u ↦ g (φ u)) a = iterForwardDiff (fun i ↦ φ (h i)) g (φ a) := by
  simp only [iterForwardDiff_eq_sum_powerset, map_add, map_sum]

/-- `iterForwardDiff` is invariant under arbitrary permutations of its `m` step increments. -/
theorem iterForwardDiff_comp_perm {m : ℕ} (h : Fin m → V) (σ : Equiv.Perm (Fin m)) (g : V → W)
    (a : V) :
    iterForwardDiff (h ∘ σ) g a = iterForwardDiff h g a := by
  rw [iterForwardDiff_eq_sum_powerset, iterForwardDiff_eq_sum_powerset]
  refine Finset.sum_bij (fun L _ ↦ L.map σ.toEmbedding) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hmap ↦ Finset.map_inj.mp hmap) ?_ ?_
  · intro J _; refine ⟨J.map σ.symm.toEmbedding, Finset.mem_univ _, by ext i; simp⟩
  · intro L _; rw [Finset.card_map, Finset.sum_map]; rfl

/-- If at least one step increment vanishes (`h i = 0`), then `iterForwardDiff h g a = 0`. -/
theorem iterForwardDiff_eq_zero_of_exists_eq_zero {m : ℕ} (h : Fin m → V) (g : V → W) (a : V)
    (hh : ∃ i : Fin m, h i = 0) :
    iterForwardDiff h g a = 0 := by
  rcases hh with ⟨i, hi⟩
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i 0
    rw [← iterForwardDiff_comp_perm h σ, iterForwardDiff_succ_cons]
    have h0 : (h ∘ σ) 0 = 0 := by simp [σ, hi]
    rw [h0, add_zero, sub_self]

/-- With constant step `s`, `iterForwardDiff` coincides with `(fwdDiff s)^[m]`. -/
theorem iterForwardDiff_const_step (m : ℕ) (s : V) (g : V → W) (a : V) :
    iterForwardDiff (fun _ : Fin m ↦ s) g a = (fwdDiff s)^[m] g a := by
  induction m generalizing g a with
  | zero => rfl
  | succ m ih =>
    have hinit : Fin.init (fun _ : Fin (m + 1) ↦ s) = fun _ : Fin m ↦ s := rfl
    rw [iterForwardDiff_succ, hinit, forwardDiffStep_apply, ih, ih, Function.iterate_succ_apply']
    rfl

/-- Exact bridge between `iterForwardDiff` at arbitrary basepoint `a` and `frechetDiff`. -/
theorem iterForwardDiff_eq_frechetDiff_add (n : ℕ) (x : Fin (n + 1) → V) (f : V → W) (a : V) :
    iterForwardDiff x f a =
      frechetDiff n (fun v ↦ f (a + v)) x + (-1 : ℤ) ^ (n + 1) • f a := by
  rw [iterForwardDiff_eq_sum_powerset, frechetDiff_def]
  have hpow : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      (Finset.univ : Finset (Fin (n + 1))).powerset := by ext I; simp
  rw [hpow, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hle : I.card ≤ n + 1 := by simpa using Finset.card_le_univ I
    have hsum : n + 1 - I.card + (I.card + 1 + n) = 2 * (n + 1) := by omega
    have hmul : (-1 : ℤ) ^ (n + 1 - I.card) * (-1 : ℤ) ^ (I.card + 1 + n) = 1 := by
      rw [← pow_add, hsum, pow_mul]; norm_num
    have hsq : (-1 : ℤ) ^ (I.card + 1 + n) * (-1 : ℤ) ^ (I.card + 1 + n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hne : (-1 : ℤ) ^ (I.card + 1 + n) ≠ 0 := by positivity
    rw [mul_right_cancel₀ hne (hmul.trans hsq.symm)]
  · simp

/-- Exact bridge between `iterForwardDiff` at basepoint `0` and `frechetDiff`. -/
theorem iterForwardDiff_zero_base_eq_frechetDiff_add (n : ℕ) (x : Fin (n + 1) → V) (f : V → W) :
    iterForwardDiff x f 0 = frechetDiff n f x + (-1 : ℤ) ^ (n + 1) • f 0 := by
  simpa using iterForwardDiff_eq_frechetDiff_add n x f 0

/-- When `f 0 = 0`, `iterForwardDiff` at basepoint `0` coincides identically with `frechetDiff`. -/
theorem iterForwardDiff_zero_base_eq_frechetDiff (n : ℕ) (x : Fin (n + 1) → V) (f : V → W)
    (hf0 : f 0 = 0) :
    iterForwardDiff x f 0 = frechetDiff n f x := by
  rw [iterForwardDiff_zero_base_eq_frechetDiff_add, hf0, smul_zero, add_zero]

end IterForwardDiff

section PolynomialLaws

/-- Over any commutative ring `R`, `iterForwardDiff` of order `m` annihilates every monomial
`x ↦ x ^ d` of degree `d < m`. -/
theorem iterForwardDiff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {m d : ℕ} (hdm : d < m)
    (h : Fin m → R) (a : R) :
    iterForwardDiff h (fun x : R ↦ x ^ d) a = 0 := by
  induction m generalizing d a with
  | zero => omega
  | succ m ih =>
    rw [iterForwardDiff_succ, forwardDiffStep_iterForwardDiff]
    have hexp : forwardDiffStep (h (Fin.last m)) (fun x : R ↦ x ^ d) =
        fun x : R ↦ ∑ k ∈ Finset.range d,
          ((h (Fin.last m)) ^ (d - k) * (d.choose k : R)) • x ^ k := by
      ext x
      simp only [forwardDiffStep_apply, add_pow, Finset.sum_range_succ, tsub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, iterForwardDiff_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [iterForwardDiff_smul, ih (by have := Finset.mem_range.mp hk; omega), smul_zero]

/-- Over any commutative ring `R`, `iterForwardDiff` of order `m` annihilates every polynomial of
degree strictly less than `m`. -/
theorem iterForwardDiff_polynomial_eval_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] {m : ℕ}
    (p : Polynomial R) (hp : p.natDegree < m) (h : Fin m → R) (a : R) :
    iterForwardDiff h (fun x ↦ p.eval x) a = 0 := by
  have hfun : (fun x : R ↦ p.eval x) = fun x : R ↦ ∑ d ∈ Finset.range m, p.coeff d • x ^ d := by
    ext x; rw [Polynomial.eval_eq_sum_range' hp]
    exact Finset.sum_congr rfl fun d _ ↦ (smul_eq_mul _ _).symm
  rw [hfun, iterForwardDiff_sum]
  exact Finset.sum_eq_zero fun d hd ↦ by
    rw [iterForwardDiff_smul, iterForwardDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hd), smul_zero]

/-- Over any commutative ring `R`, the order-`m` iterated forward difference of `x ↦ x ^ m` equals
`m! * ∏ i, h i`, independent of the basepoint `a`. -/
theorem iterForwardDiff_pow_self {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R) (a : R) :
    iterForwardDiff h (fun x : R ↦ x ^ m) a = (m.factorial : R) * ∏ i, h i := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [iterForwardDiff_succ, forwardDiffStep_iterForwardDiff]
    have hexp : forwardDiffStep (h (Fin.last m)) (fun x : R ↦ x ^ (m + 1)) =
        fun x : R ↦ ∑ k ∈ Finset.range (m + 1),
          ((h (Fin.last m)) ^ (m + 1 - k) * ((m + 1).choose k : R)) • x ^ k := by
      ext x
      rw [forwardDiffStep_apply, add_pow, Finset.sum_range_succ]
      simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, iterForwardDiff_sum, Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range m,
        iterForwardDiff (Fin.init h)
          (fun x : R ↦ ((h (Fin.last m)) ^ (m + 1 - k) * ((m + 1).choose k : R)) • x ^ k) a = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [iterForwardDiff_smul, iterForwardDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hk),
          smul_zero]
    rw [hlow, zero_add, iterForwardDiff_smul, ih, Nat.add_sub_cancel_left, pow_one,
      Nat.choose_succ_self_right, smul_eq_mul, Fin.prod_univ_castSucc, Nat.factorial_succ,
      Nat.cast_mul]
    dsimp only [Fin.init]
    push_cast; ring

end PolynomialLaws

section FinsetForwardDiff

variable {ι V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- `Finset`-indexed iterated forward difference operator over a finite index set `S : Finset ι`
with increment family `t : ι → V`, defined by the alternating powerset sum. -/
def finsetForwardDiff (S : Finset ι) (t : ι → V) (g : V → W) (a : V) : W :=
  ∑ L ∈ S.powerset, (-1 : ℤ) ^ (S.card - L.card) • g (a + ∑ r ∈ L, t r)

/-- Definitional expansion of `finsetForwardDiff`. -/
theorem finsetForwardDiff_def (S : Finset ι) (t : ι → V) (g : V → W) (a : V) :
    finsetForwardDiff S t g a =
      ∑ L ∈ S.powerset, (-1 : ℤ) ^ (S.card - L.card) • g (a + ∑ r ∈ L, t r) := rfl

/-- Over the empty index set, `finsetForwardDiff ∅ t g a = g a`. -/
@[simp, grind =]
theorem finsetForwardDiff_empty (t : ι → V) (g : V → W) (a : V) :
    finsetForwardDiff (∅ : Finset ι) t g a = g a := by simp [finsetForwardDiff_def]

/-- Insertion recursion for `finsetForwardDiff`: inserting `i ∉ S` applies increment `t i`. -/
theorem finsetForwardDiff_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S)
    (t : ι → V) (g : V → W) (a : V) :
    finsetForwardDiff (insert i S) t g a =
      finsetForwardDiff S t g (a + t i) - finsetForwardDiff S t g a := by
  rw [finsetForwardDiff_def, Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi]
  have h1 : ∑ L ∈ S.powerset, (-1 : ℤ) ^ (S.card + 1 - L.card) • g (a + ∑ r ∈ L, t r) =
      -finsetForwardDiff S t g a := by
    rw [finsetForwardDiff_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hle : L.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hL)
    have hsub : S.card + 1 - L.card = (S.card - L.card) + 1 := by omega
    rw [hsub, pow_succ, mul_neg_one, neg_smul]
  have h2 : ∑ L ∈ S.powerset,
        (-1 : ℤ) ^ (S.card + 1 - (insert i L).card) • g (a + ∑ r ∈ insert i L, t r) =
      finsetForwardDiff S t g (a + t i) := by
    rw [finsetForwardDiff_def]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hnot : i ∉ L := fun hmem ↦ hi (Finset.mem_powerset.mp hL hmem)
    rw [Finset.card_insert_of_notMem hnot, Nat.succ_sub_succ_eq_sub, Finset.sum_insert hnot,
      ← add_assoc]
  rw [h1, h2]; abel

/-- Over a singleton `{i}`, `finsetForwardDiff {i} t g a = g (a + t i) - g a`. -/
theorem finsetForwardDiff_singleton (i : ι) (t : ι → V) (g : V → W) (a : V) :
    finsetForwardDiff {i} t g a = g (a + t i) - g a := by
  classical
  change finsetForwardDiff (insert i ∅) t g a = _
  rw [finsetForwardDiff_insert (Finset.notMem_empty i), finsetForwardDiff_empty,
    finsetForwardDiff_empty]

/-- Real-valued expansion of `finsetForwardDiff`. -/
theorem finsetForwardDiff_eq_sum_real (S : Finset ι) (t : ι → V) (g : V → ℝ) (a : V) :
    finsetForwardDiff S t g a =
      ∑ L ∈ S.powerset, (-1 : ℝ) ^ (S.card - L.card) * g (a + ∑ r ∈ L, t r) := by
  rw [finsetForwardDiff_def]
  exact Finset.sum_congr rfl fun L _ ↦ by simp [zsmul_eq_mul]

/-- Equivalence between `finsetForwardDiff` and `iterForwardDiff` along any `e : Fin m ≃ S`. -/
theorem finsetForwardDiff_eq_iterForwardDiff {m : ℕ} (S : Finset ι) (e : Fin m ≃ S)
    (t : ι → V) (g : V → W) (a : V) :
    finsetForwardDiff S t g a = iterForwardDiff (fun r : Fin m ↦ t (e r)) g a := by
  classical
  have hcard : S.card = m := by
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e.symm)
  rw [finsetForwardDiff_def, iterForwardDiff_eq_sum_powerset, hcard]
  let emb : Fin m ↪ ι := ⟨fun r ↦ (e r : ι), fun r₁ r₂ hr ↦ e.injective (Subtype.ext hr)⟩
  symm
  refine Finset.sum_bij (fun L _ ↦ L.map emb)
    (fun L _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩; exact (e r).property)
    (fun _ _ _ _ hmap ↦ Finset.map_inj.mp hmap) ?_
    (fun L _ ↦ by rw [Finset.card_map, Finset.sum_map]; rfl)
  intro J hJ
  have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
  refine ⟨J.preimage emb emb.injective.injOn, Finset.mem_univ _, ?_⟩
  ext x; simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨r, hr, heq⟩ ↦ heq ▸ hr, fun hx ↦ ?_⟩
  let r : Fin m := e.symm ⟨x, hJS hx⟩
  have hr : emb r = x := by change (e (e.symm ⟨x, hJS hx⟩) : ι) = x; simp
  exact ⟨r, hr.symm ▸ hx, hr⟩

@[simp]
theorem finsetForwardDiff_zero_fun (S : Finset ι) (t : ι → V) (a : V) :
    finsetForwardDiff S t (fun _ : V ↦ (0 : W)) a = 0 := by simp [finsetForwardDiff_def]

theorem finsetForwardDiff_add (S : Finset ι) (t : ι → V) (f g : V → W) (a : V) :
    finsetForwardDiff S t (fun x ↦ f x + g x) a =
      finsetForwardDiff S t f a + finsetForwardDiff S t g a := by
  simp only [finsetForwardDiff_def, smul_add, Finset.sum_add_distrib]

theorem finsetForwardDiff_sub (S : Finset ι) (t : ι → V) (f g : V → W) (a : V) :
    finsetForwardDiff S t (fun x ↦ f x - g x) a =
      finsetForwardDiff S t f a - finsetForwardDiff S t g a := by
  simp only [finsetForwardDiff_def, smul_sub, Finset.sum_sub_distrib]

theorem finsetForwardDiff_neg (S : Finset ι) (t : ι → V) (g : V → W) (a : V) :
    finsetForwardDiff S t (fun x ↦ -g x) a = -finsetForwardDiff S t g a := by
  simp only [finsetForwardDiff_def, smul_neg, Finset.sum_neg_distrib]

theorem finsetForwardDiff_smul {R : Type*} [DistribSMul R W] (r : R) (S : Finset ι) (t : ι → V)
    (g : V → W) (a : V) :
    finsetForwardDiff S t (fun x ↦ r • g x) a = r • finsetForwardDiff S t g a := by
  simp only [finsetForwardDiff_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun L _ ↦ (map_zsmul (DistribSMul.toAddMonoidHom W r) _ _).symm

/-- If at least one index `i ∈ S` has zero increment `t i = 0`, then
`finsetForwardDiff S t g a = 0`. -/
theorem finsetForwardDiff_eq_zero_of_exists_eq_zero {S : Finset ι} (t : ι → V) (g : V → W) (a : V)
    (ht : ∃ i ∈ S, t i = 0) :
    finsetForwardDiff S t g a = 0 := by
  classical
  rcases ht with ⟨i, hi, hti⟩
  rw [← Finset.insert_erase hi, finsetForwardDiff_insert (Finset.notMem_erase i S), hti, add_zero,
    sub_self]

end FinsetForwardDiff

section SubsetCoefficientIdentity

private lemma disjoint_of_subset_sdiff {ι : Type*} [DecidableEq ι] {N J L : Finset ι}
    (hL : L ⊆ N \ J) : Disjoint J L :=
  Finset.disjoint_left.mpr fun _ hxJ hxL ↦ (Finset.mem_sdiff.mp (hL hxL)).2 hxJ

/-- **Subset-coefficient / inclusion-exclusion re-indexing identity**: for any finite set
`U : Finset ι` of cardinality `n`, element `ℓ ∈ U`, order parameter `k ≤ n - 1`, increment family
`t : ι → V`, and map `g : V → W`, the alternating binomial sum over subsets `I ⊆ U` containing `ℓ`
of size `n - k ≤ |I| ≤ n` equals `(-1) ^ k` times the sum over `(n - k - 1)`-subsets
`J ⊆ U.erase ℓ` of `finsetForwardDiff ((U.erase ℓ) \ J) t g (t ℓ + ∑ j ∈ J, t j)`. -/
theorem sum_Icc_powersetCard_mem_eq_finsetForwardDiff {ι V W : Type*} [DecidableEq ι]
    [AddCommMonoid V] [AddCommGroup W] {U : Finset ι} {n k : ℕ} {ℓ : ι}
    (hU : U.card = n) (hℓ : ℓ ∈ U) (hkn : k ≤ n - 1) (t : ι → V) (g : V → W) :
    ∑ j ∈ Finset.Icc (n - k) n,
        ((-1 : ℤ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℤ)) •
          ∑ I ∈ U.powersetCard j with ℓ ∈ I, g (∑ i ∈ I, t i) =
      (-1 : ℤ) ^ k •
        ∑ J ∈ (U.erase ℓ).powersetCard (n - k - 1),
          finsetForwardDiff ((U.erase ℓ) \ J) t g (t ℓ + ∑ j ∈ J, t j) := by
  have hn1 : 1 ≤ n := hU ▸ Finset.card_pos.mpr ⟨ℓ, hℓ⟩
  let N : Finset ι := U.erase ℓ
  have hNcard : N.card = n - 1 := by dsimp only [N]; rw [Finset.card_erase_of_mem hℓ, hU]
  have hrhs1 :
      (-1 : ℤ) ^ k • ∑ J ∈ N.powersetCard (n - k - 1),
          finsetForwardDiff (N \ J) t g (t ℓ + ∑ j ∈ J, t j) =
        ∑ p ∈ (N.powersetCard (n - k - 1)).sigma (fun J ↦ (N \ J).powerset),
          (-1 : ℤ) ^ p.2.card • g (t ℓ + ∑ a ∈ p.1 ∪ p.2, t a) := by
    rw [Finset.smul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [finsetForwardDiff_def, Finset.smul_sum]
    obtain ⟨hJN, hJcard⟩ := Finset.mem_powersetCard.mp hJ
    have hdiff_card : (N \ J).card = k := by
      rw [Finset.card_sdiff_of_subset hJN, hNcard, hJcard]; omega
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hLNJ : L ⊆ N \ J := Finset.mem_powerset.mp hL
    have hLcard : L.card ≤ k := hdiff_card ▸ Finset.card_le_card hLNJ
    have hsign : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - L.card) = (-1 : ℤ) ^ L.card := by
      have hexp : k + (k - L.card) = 2 * (k - L.card) + L.card := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]; norm_num
    rw [hdiff_card, smul_smul, hsign, add_assoc, Finset.sum_union (disjoint_of_subset_sdiff hLNJ)]
  have hrhs2 :
      ∑ p ∈ (N.powersetCard (n - k - 1)).sigma (fun J ↦ (N \ J).powerset),
          (-1 : ℤ) ^ p.2.card • g (t ℓ + ∑ a ∈ p.1 ∪ p.2, t a) =
        ∑ q ∈ N.powerset.sigma (fun A ↦ A.powersetCard (n - k - 1)),
          (-1 : ℤ) ^ (q.1.card - (n - k - 1)) • g (t ℓ + ∑ a ∈ q.1, t a) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨J, L⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hJ, hL⟩
      obtain ⟨hJN, hJcard⟩ := Finset.mem_powersetCard.mp hJ
      have hLN : L ⊆ N := (Finset.mem_powerset.mp hL).trans Finset.sdiff_subset
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hJN hLN),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hJcard⟩⟩
    · rintro ⟨J₁, L₁⟩ hp₁ ⟨J₂, L₂⟩ hp₂ heq
      simp only [Sigma.mk.injEq] at heq; rcases heq with ⟨hun, rfl⟩
      have hd₁ : Disjoint J₁ L₁ :=
        disjoint_of_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2)
      have hd₂ : Disjoint J₁ L₂ :=
        disjoint_of_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2)
      have hL : L₁ = L₂ := by
        rw [← Finset.union_sdiff_cancel_left hd₁, hun, Finset.union_sdiff_cancel_left hd₂]
      subst hL; rfl
    · rintro ⟨A, J⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨hA, hJA⟩
      have hAN : A ⊆ N := Finset.mem_powerset.mp hA
      obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJA
      refine ⟨⟨J, A \ J⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hJsub.trans hAN, hJcard⟩,
          Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAN le_rfl)⟩, ?_⟩
      simp [Finset.union_sdiff_of_subset hJsub]
    · rintro ⟨J, L⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hJ, hL⟩
      rw [Finset.card_union_of_disjoint (disjoint_of_subset_sdiff (Finset.mem_powerset.mp hL)),
        (Finset.mem_powersetCard.mp hJ).2, Nat.add_sub_cancel_left]
  have hrhs3 :
      ∑ q ∈ N.powerset.sigma (fun A ↦ A.powersetCard (n - k - 1)),
          (-1 : ℤ) ^ (q.1.card - (n - k - 1)) • g (t ℓ + ∑ a ∈ q.1, t a) =
        ∑ m ∈ Finset.Icc (n - k - 1) (n - 1),
          ((-1 : ℤ) ^ (m - (n - k - 1)) * (m.choose (n - k - 1) : ℤ)) •
            ∑ A ∈ N.powersetCard m, g (t ℓ + ∑ a ∈ A, t a) := by
    rw [Finset.sum_sigma]
    have hsimp : ∀ A ∈ N.powerset,
        ∑ J ∈ A.powersetCard (n - k - 1),
            (-1 : ℤ) ^ (A.card - (n - k - 1)) • g (t ℓ + ∑ a ∈ A, t a) =
          ((-1 : ℤ) ^ (A.card - (n - k - 1)) * (A.card.choose (n - k - 1) : ℤ)) •
            g (t ℓ + ∑ a ∈ A, t a) := fun A _ ↦ by
      rw [Finset.sum_const, Finset.card_powersetCard, ← natCast_zsmul, smul_smul, mul_comm]
    rw [Finset.sum_congr rfl hsimp, Finset.sum_powerset, hNcard]
    have hcongr : ∑ m ∈ Finset.range (n - 1 + 1),
          ∑ A ∈ N.powersetCard m,
            ((-1 : ℤ) ^ (A.card - (n - k - 1)) * (A.card.choose (n - k - 1) : ℤ)) •
              g (t ℓ + ∑ a ∈ A, t a) =
        ∑ m ∈ Finset.range (n - 1 + 1),
          ((-1 : ℤ) ^ (m - (n - k - 1)) * (m.choose (n - k - 1) : ℤ)) •
            ∑ A ∈ N.powersetCard m, g (t ℓ + ∑ a ∈ A, t a) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcongr]
    symm
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
      fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
    simp [Nat.choose_eq_zero_of_lt (show m < n - k - 1 by omega)]
  rw [hrhs1, hrhs2, hrhs3]
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [show j - 1 - (n - k - 1) = j - (n - k) by omega]
  congr 1
  refine Finset.sum_bij (fun I _ ↦ I.erase ℓ) ?_ ?_ ?_ ?_
  · intro I hI
    rcases Finset.mem_filter.mp hI with ⟨hIcard, hℓI⟩
    obtain ⟨hIU, hcardI⟩ := Finset.mem_powersetCard.mp hIcard
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase ℓ hIU, by rw [Finset.card_erase_of_mem hℓI, hcardI]⟩
  · intro I₁ hI₁ I₂ hI₂ heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp hI₁).2, heq,
      Finset.insert_erase (Finset.mem_filter.mp hI₂).2]
  · intro A hA
    obtain ⟨hAN, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have hℓA : ℓ ∉ A := fun hm ↦ (Finset.mem_erase.mp (hAN hm)).1 rfl
    exact ⟨insert ℓ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hℓ (hAN.trans (Finset.erase_subset ℓ U)),
        by rw [Finset.card_insert_of_notMem hℓA, hAcard]; omega⟩,
      Finset.mem_insert_self ℓ A⟩, Finset.erase_insert hℓA⟩
  · intro I hI; rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mp hI).2]

/-- Real-valued specialization of `sum_Icc_powersetCard_mem_eq_finsetForwardDiff`. -/
theorem sum_Icc_powersetCard_mem_eq_finsetForwardDiff_real {ι V : Type*} [DecidableEq ι]
    [AddCommMonoid V] {U : Finset ι} {n k : ℕ} {ℓ : ι}
    (hU : U.card = n) (hℓ : ℓ ∈ U) (hkn : k ≤ n - 1) (t : ι → V) (g : V → ℝ) :
    ∑ j ∈ Finset.Icc (n - k) n,
        (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
          ∑ I ∈ U.powersetCard j with ℓ ∈ I, g (∑ i ∈ I, t i) =
      (-1 : ℝ) ^ k *
        ∑ J ∈ (U.erase ℓ).powersetCard (n - k - 1),
          finsetForwardDiff ((U.erase ℓ) \ J) t g (t ℓ + ∑ j ∈ J, t j) := by
  simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using sum_Icc_powersetCard_mem_eq_finsetForwardDiff hU hℓ hkn t g

/-- `Fin n`-indexed real specialization of `sum_Icc_powersetCard_mem_eq_finsetForwardDiff` over
`U = Finset.univ : Finset (Fin n)`. -/
theorem sum_Icc_powersetCard_mem_eq_finsetForwardDiff_fin {n k : ℕ} (ℓ : Fin n) (hkn : k ≤ n - 1)
    (t : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ j ∈ Finset.Icc (n - k) n,
        (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j with ℓ ∈ I, g (∑ i ∈ I, t i) =
      (-1 : ℝ) ^ k *
        ∑ J ∈ ((Finset.univ : Finset (Fin n)).erase ℓ).powersetCard (n - k - 1),
          finsetForwardDiff (((Finset.univ : Finset (Fin n)).erase ℓ) \ J) t g
            (t ℓ + ∑ j ∈ J, t j) :=
  sum_Icc_powersetCard_mem_eq_finsetForwardDiff_real (Finset.card_fin n) (Finset.mem_univ ℓ) hkn t g

end SubsetCoefficientIdentity

section IntegralAndSign

open MeasureTheory

private lemma mem_Icc_subset_sum {m : ℕ} {h : Fin m → ℝ} {a : ℝ} (hh : ∀ i, 0 ≤ h i)
    (L : Finset (Fin m)) {u u₀ : ℝ} (hu : 0 ≤ u) (hu₀ : u ≤ u₀) :
    a + u + ∑ r ∈ L, h r ∈ Set.Icc a (a + u₀ + ∑ i, h i) := by
  have hL0 : 0 ≤ ∑ r ∈ L, h r := Finset.sum_nonneg fun r _ ↦ hh r
  have hLle : ∑ r ∈ L, h r ≤ ∑ i, h i := Finset.sum_le_univ_sum_of_nonneg hh
  exact ⟨by linarith, by linarith⟩

private lemma Icc_tail_subset {m : ℕ} {h : Fin (m + 1) → ℝ} {a u : ℝ} (hu0 : 0 ≤ u)
    (hule : u ≤ h 0) :
    Set.Icc (a + u) (a + u + ∑ j, Fin.tail h j) ⊆ Set.Icc a (a + ∑ i, h i) := by
  intro y hy
  have hsum : ∑ i, h i = h 0 + ∑ j, Fin.tail h j := Fin.sum_univ_succ h
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- One-step Fundamental Theorem of Calculus recursion for `iterForwardDiff`: prepending a
nonnegative step `h₀` expresses `iterForwardDiff (Fin.cons h₀ h) g a` as the interval integral of
`iterForwardDiff h (deriv g) (a + u)` over `0..h₀`. -/
theorem iterForwardDiff_cons_eq_intervalIntegral {m : ℕ} {h₀ : ℝ} {h : Fin m → ℝ} {g : ℝ → ℝ}
    {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hh₀ : 0 ≤ h₀) (hh : ∀ i, 0 ≤ h i)
    (hsub : Set.Icc a (a + h₀ + ∑ i, h i) ⊆ s) (hg : ContDiffOn ℝ 1 g s) :
    iterForwardDiff (Fin.cons h₀ h) g a =
      ∫ u in (0 : ℝ)..h₀, iterForwardDiff h (deriv g) (a + u) := by
  have hstep : iterForwardDiff (Fin.cons h₀ h) g a =
      iterForwardDiff h (forwardDiffStep h₀ g) a := by
    rw [iterForwardDiff_cons, ← forwardDiffStep_apply, forwardDiffStep_iterForwardDiff]
  rw [hstep, iterForwardDiff_eq_sum_powerset_real]
  have hd_cont : ContinuousOn (deriv g) s := hg.continuousOn_deriv_of_isOpen hs le_rfl
  have hint : ∀ L ∈ (Finset.univ : Finset (Finset (Fin m))),
      IntervalIntegrable (fun u ↦ (-1 : ℝ) ^ (m - L.card) * deriv g (a + u + ∑ r ∈ L, h r))
        volume 0 h₀ := fun L _ ↦ by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hh₀]
    exact continuousOn_const.mul (hd_cont.comp (by fun_prop) fun u hu ↦
      hsub (mem_Icc_subset_sum hh L hu.1 hu.2))
  have hterm : ∀ L : Finset (Fin m),
      (-1 : ℝ) ^ (m - L.card) * forwardDiffStep h₀ g (a + ∑ r ∈ L, h r) =
        ∫ u in (0 : ℝ)..h₀, (-1 : ℝ) ^ (m - L.card) * deriv g (a + u + ∑ r ∈ L, h r) := by
    intro L
    rw [intervalIntegral.integral_const_mul]
    congr 1
    let b : ℝ := a + ∑ r ∈ L, h r
    have hb_mem : ∀ u ∈ Set.uIcc (0 : ℝ) h₀, b + u ∈ s := by
      intro u hu
      rw [Set.uIcc_of_le hh₀] at hu
      have hmem := mem_Icc_subset_sum (a := a) hh L hu.1 hu.2
      have heq : a + u + ∑ r ∈ L, h r = b + u := by dsimp [b]; ring
      exact hsub (heq ▸ hmem)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ g (b + u)) (f' := fun u ↦ deriv g (b + u)) (a := 0) (b := h₀)
      (fun u hu ↦ by
        have hdiff : DifferentiableAt ℝ g (b + u) :=
          (hg.differentiableOn one_ne_zero (b + u) (hb_mem u hu)).differentiableAt
            (hs.mem_nhds (hb_mem u hu))
        exact hdiff.hasDerivAt.comp_const_add b u)
      (ContinuousOn.intervalIntegrable (hd_cont.comp (by fun_prop) hb_mem))
    have hcongr : ∫ u in (0 : ℝ)..h₀, deriv g (a + u + ∑ r ∈ L, h r) =
        ∫ u in (0 : ℝ)..h₀, deriv g (b + u) :=
      intervalIntegral.integral_congr fun u _ ↦ by dsimp [b]; ring_nf
    rw [hcongr, hftc]
    simp [forwardDiffStep_apply, b]
  simp_rw [hterm, ← intervalIntegral.integral_finsetSum hint]
  exact intervalIntegral.integral_congr fun u _ ↦
    (iterForwardDiff_eq_sum_powerset_real h (deriv g) (a + u)).symm

/-- One-step FTC recursion in terms of `h 0` and `Fin.tail h`. -/
theorem iterForwardDiff_succ_eq_intervalIntegral {m : ℕ} {h : Fin (m + 1) → ℝ} {g : ℝ → ℝ}
    {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hh : ∀ i, 0 ≤ h i)
    (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hg : ContDiffOn ℝ 1 g s) :
    iterForwardDiff h g a =
      ∫ u in (0 : ℝ)..h 0, iterForwardDiff (Fin.tail h) (deriv g) (a + u) := by
  conv_lhs => rw [← Fin.cons_self_tail h]
  refine iterForwardDiff_cons_eq_intervalIntegral hs (hh 0) (fun j ↦ hh j.succ) ?_ hg
  simpa only [Fin.sum_univ_succ, Fin.tail, add_assoc] using hsub

/-- **Multidimensional Fundamental Theorem of Calculus box-integral representation**: for every
`m : ℕ`, open domain `s ⊆ ℝ`, basepoint `a : ℝ`, nonnegative steps `h : Fin m → ℝ` with
`[a, a + ∑ i, h i] ⊆ s`, and `ContDiffOn ℝ m g s`, `iterForwardDiff h g a` equals the Lebesgue
integral of `iteratedDeriv m g (a + ∑ i, u i)` over `∏ i, (0, h i]`. -/
theorem iterForwardDiff_eq_setIntegral_pi_Ioc {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ m g s) :
    iterForwardDiff h g a =
      ∫ u in Set.pi Set.univ (fun i : Fin m ↦ Set.Ioc (0 : ℝ) (h i)),
        iteratedDeriv m g (a + ∑ i, u i) := by
  induction m generalizing g a with
  | zero =>
    have hpi : Set.pi Set.univ (fun i : Fin 0 ↦ Set.Ioc (0 : ℝ) (h i)) = Set.univ := by ext u; simp
    simp [hpi, Measure.real, volume_pi, Measure.pi_empty_univ]
  | succ m ih =>
    have hg1 : ContDiffOn ℝ 1 g s := hg.of_le (by norm_cast; omega)
    have hgd : ContDiffOn ℝ m (deriv g) s := hg.deriv_of_isOpen hs (by norm_cast)
    rw [iterForwardDiff_succ_eq_intervalIntegral hs hh hsub hg1,
      intervalIntegral.integral_of_le (hh 0)]
    have hinner : ∀ u₀ ∈ Set.Ioc (0 : ℝ) (h 0),
        iterForwardDiff (Fin.tail h) (deriv g) (a + u₀) =
          ∫ v in Set.pi Set.univ (fun j : Fin m ↦ Set.Ioc (0 : ℝ) (h j.succ)),
            iteratedDeriv (m + 1) g (a + u₀ + ∑ j, v j) := fun u₀ hu₀ ↦ by
      rw [ih ((Icc_tail_subset hu₀.1.le hu₀.2).trans hsub) (fun j ↦ hh j.succ) hgd]
      simp only [Fin.tail, iteratedDeriv_succ']
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    let B : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun i ↦ Set.Ioc (0 : ℝ) (h i))
    let B' : Set (Fin m → ℝ) := Set.pi Set.univ (fun j ↦ Set.Ioc (0 : ℝ) (h j.succ))
    let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he_apply : ∀ p : ℝ × (Fin m → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
      ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_pre : e ⁻¹' B = Set.Ioc (0 : ℝ) (h 0) ×ˢ B' := by
      ext ⟨u₀, v⟩
      simp only [Set.mem_preimage, he_apply, B, B', Set.mem_univ_pi, Set.mem_prod,
        Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    have hcont_id : ContinuousOn (iteratedDeriv (m + 1) g) s :=
      (hg.continuousOn_iteratedDerivWithin le_rfl hs.uniqueDiffOn).congr fun y hy ↦
        (iteratedDerivWithin_of_isOpen hs hy).symm
    let K : Set (ℝ × (Fin m → ℝ)) :=
      Set.Icc (0 : ℝ) (h 0) ×ˢ Set.pi Set.univ (fun j : Fin m ↦ Set.Icc (0 : ℝ) (h j.succ))
    have hcontK : ContinuousOn
        (fun p : ℝ × (Fin m → ℝ) ↦ iteratedDeriv (m + 1) g (a + p.1 + ∑ j, p.2 j)) K := by
      refine hcont_id.comp (by fun_prop) fun p hp ↦ hsub ?_
      rcases hp with ⟨hp1, hp2⟩
      have hv0 : 0 ≤ ∑ j : Fin m, p.2 j := Finset.sum_nonneg fun j _ ↦ (hp2 j trivial).1
      have hvle : ∑ j : Fin m, p.2 j ≤ ∑ j : Fin m, h j.succ :=
        Finset.sum_le_sum fun j _ ↦ (hp2 j trivial).2
      have hsum : ∑ i, h i = h 0 + ∑ j : Fin m, h j.succ := Fin.sum_univ_succ h
      exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
    have hint_prod : IntegrableOn
        (fun p : ℝ × (Fin m → ℝ) ↦ iteratedDeriv (m + 1) g (a + p.1 + ∑ j, p.2 j))
        (Set.Ioc (0 : ℝ) (h 0) ×ˢ B') (volume.prod volume) :=
      (hcontK.integrableOn_compact (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
        ).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
          (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self))
    symm
    calc
      ∫ u in B, iteratedDeriv (m + 1) g (a + ∑ i, u i)
          = ∫ p in e ⁻¹' B, iteratedDeriv (m + 1) g (a + ∑ i, e p i) ∂(volume.prod volume) := by
            rw [← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
      _ = ∫ p in Set.Ioc (0 : ℝ) (h 0) ×ˢ B',
            iteratedDeriv (m + 1) g (a + p.1 + ∑ j, p.2 j) ∂(volume.prod volume) := by
            rw [he_pre]
            refine setIntegral_congr_fun (measurableSet_Ioc.prod
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)) fun p _ ↦ ?_
            rw [he_apply, Fin.sum_univ_succ, Fin.cons_zero, add_assoc]; rfl
      _ = ∫ u₀ in Set.Ioc (0 : ℝ) (h 0),
            ∫ v in B', iteratedDeriv (m + 1) g (a + u₀ + ∑ j, v j) := setIntegral_prod _ hint_prod

/-- Closed-box variant of `iterForwardDiff_eq_setIntegral_pi_Ioc` over `∏ i, [0, h i]`. -/
theorem iterForwardDiff_eq_setIntegral_pi_Icc {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ m g s) :
    iterForwardDiff h g a =
      ∫ u in Set.pi Set.univ (fun i : Fin m ↦ Set.Icc (0 : ℝ) (h i)),
        iteratedDeriv m g (a + ∑ i, u i) := by
  rw [iterForwardDiff_eq_setIntegral_pi_Ioc hs hsub hh hg, Set.pi_univ_Icc, volume_pi,
    setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc, ← volume_pi]

/-- Global `ContDiff ℝ m g` corollary of `iterForwardDiff_eq_setIntegral_pi_Ioc`. -/
theorem iterForwardDiff_eq_setIntegral_pi_Ioc_of_contDiff {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ}
    (a : ℝ) (hh : ∀ i, 0 ≤ h i) (hg : ContDiff ℝ m g) :
    iterForwardDiff h g a =
      ∫ u in Set.pi Set.univ (fun i : Fin m ↦ Set.Ioc (0 : ℝ) (h i)),
        iteratedDeriv m g (a + ∑ i, u i) :=
  iterForwardDiff_eq_setIntegral_pi_Ioc isOpen_univ (Set.subset_univ _) hh hg.contDiffOn

/-- `Finset` box-integral representation along any bijection `e : Fin m ≃ S`. -/
theorem finsetForwardDiff_eq_setIntegral_pi_Ioc_equiv {ι : Type*} {m : ℕ} (S : Finset ι)
    (e : Fin m ≃ S) {t : ι → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ContDiffOn ℝ m g s) :
    finsetForwardDiff S t g a =
      ∫ u in Set.pi Set.univ (fun r : Fin m ↦ Set.Ioc (0 : ℝ) (t (e r))),
        iteratedDeriv m g (a + ∑ r, u r) := by
  have hsum : ∑ r : Fin m, t (e r) = ∑ i ∈ S, t i := by
    rw [← Finset.sum_coe_sort S t]; exact Equiv.sum_comp e fun x : S ↦ t x
  rw [finsetForwardDiff_eq_iterForwardDiff S e t g a]
  exact iterForwardDiff_eq_setIntegral_pi_Ioc hs (hsum ▸ hsub) (fun r ↦ ht (e r) (e r).property) hg

private lemma exists_fin_equiv_finset {ι : Type*} (S : Finset ι) (t : ι → ℝ) :
    ∃ e : Fin S.card ≃ S, (∑ r : Fin S.card, t (e r)) = ∑ i ∈ S, t i := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨e, ?_⟩
  rw [← Finset.sum_coe_sort S t]
  exact Equiv.sum_comp e fun x : S ↦ t x

/-- Intrinsic `Finset` box-integral representation over `∏ i : S, (0, t i]` on `S → ℝ`. -/
theorem finsetForwardDiff_eq_setIntegral_pi_Ioc {ι : Type*} (S : Finset ι) {t : ι → ℝ}
    {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ContDiffOn ℝ S.card g s) :
    finsetForwardDiff S t g a =
      ∫ u in Set.pi Set.univ (fun i : S ↦ Set.Ioc (0 : ℝ) (t i)),
        iteratedDeriv S.card g (a + ∑ i : S, u i) := by
  classical
  obtain ⟨e, _⟩ := exists_fin_equiv_finset S t
  rw [finsetForwardDiff_eq_setIntegral_pi_Ioc_equiv S e hs hsub ht hg]
  let me : (Fin S.card → ℝ) ≃ᵐ (S → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : S ↦ ℝ) e
  have hmp : MeasurePreserving me volume volume := by
    simpa only [volume_pi] using measurePreserving_piCongrLeft (fun _ : S ↦ (volume : Measure ℝ)) e
  have hpre : me ⁻¹' Set.pi Set.univ (fun i : S ↦ Set.Ioc (0 : ℝ) (t i)) =
      Set.pi Set.univ (fun r : Fin S.card ↦ Set.Ioc (0 : ℝ) (t (e r))) := by
    ext u; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h r ↦ ?_, fun h i ↦ ?_⟩
    · simpa [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using h (e r)
    · obtain ⟨r, rfl⟩ := e.surjective i
      simpa [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using h r
  rw [← hmp.setIntegral_preimage_emb me.measurableEmbedding, hpre]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun u _ ↦ ?_
  have hsum : ∑ i : S, me u i = ∑ r : Fin S.card, u r := by
    rw [← Equiv.sum_comp e (me u)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hsum]

/-- Nonnegativity of `iterForwardDiff h g a` from `0 ≤ iteratedDeriv m g` on
`[a, a + ∑ i, h i]`. -/
theorem iterForwardDiff_nonneg_of_iteratedDeriv_nonneg {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ}
    {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s)
    (hh : ∀ i, 0 ≤ h i) (hg : ContDiffOn ℝ m g s)
    (hsign : ∀ y ∈ Set.Icc a (a + ∑ i, h i), 0 ≤ iteratedDeriv m g y) :
    0 ≤ iterForwardDiff h g a := by
  rw [iterForwardDiff_eq_setIntegral_pi_Ioc hs hsub hh hg]
  refine setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun u hu ↦ hsign _ ?_
  have hu0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ ↦ (hu i trivial).1.le
  have hule : ∑ i, u i ≤ ∑ i, h i := Finset.sum_le_sum fun i _ ↦ (hu i trivial).2
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `iterForwardDiff h g a` when all steps satisfy `0 < h i`,
`0 ≤ iteratedDeriv m g` on `[a, a + ∑ i, h i]`, and `0 < iteratedDeriv m g y₀` at some point
`y₀ ∈ [a, a + ∑ i, h i]`. -/
theorem iterForwardDiff_pos_of_iteratedDeriv_nonneg {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ}
    {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s)
    (hh : ∀ i, 0 < h i) (hg : ContDiffOn ℝ m g s)
    (hnonneg : ∀ y ∈ Set.Icc a (a + ∑ i, h i), 0 ≤ iteratedDeriv m g y)
    (hpos : ∃ y ∈ Set.Icc a (a + ∑ i, h i), 0 < iteratedDeriv m g y) :
    0 < iterForwardDiff h g a := by
  induction m generalizing g a with
  | zero =>
    rcases hpos with ⟨y, hy, hgy⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Set.Icc_self,
      Set.mem_singleton_iff] at hy
    subst hy; simpa using hgy
  | succ m ih =>
    have hh0 : ∀ i, 0 ≤ h i := fun i ↦ (hh i).le
    have hg1 : ContDiffOn ℝ 1 g s := hg.of_le (by norm_cast; omega)
    have hgd : ContDiffOn ℝ m (deriv g) s := hg.deriv_of_isOpen hs (by norm_cast)
    rw [iterForwardDiff_succ_eq_intervalIntegral hs hh0 hsub hg1]
    have hd_cont : ContinuousOn (deriv g) s := hg1.continuousOn_deriv_of_isOpen hs le_rfl
    have hF_cont : ContinuousOn (fun u ↦ iterForwardDiff (Fin.tail h) (deriv g) (a + u))
        (Set.Icc 0 (h 0)) := by
      have hfn : (fun u ↦ iterForwardDiff (Fin.tail h) (deriv g) (a + u)) =
          fun u ↦ ∑ L : Finset (Fin m),
            (-1 : ℝ) ^ (m - L.card) * deriv g (a + u + ∑ r ∈ L, Fin.tail h r) := by
        ext u; exact iterForwardDiff_eq_sum_powerset_real (Fin.tail h) (deriv g) (a + u)
      rw [hfn]
      refine continuousOn_finsetSum Finset.univ fun L _ ↦ continuousOn_const.mul ?_
      refine hd_cont.comp (by fun_prop) fun u hu ↦ hsub ?_
      have hmem := mem_Icc_subset_sum (a := a) (fun j ↦ (hh j.succ).le) L hu.1 hu.2
      simpa only [Fin.sum_univ_succ, Fin.tail, add_assoc] using hmem
    have hF_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) (h 0),
        0 ≤ iterForwardDiff (Fin.tail h) (deriv g) (a + u) := fun u hu ↦ by
      have hsub_u := Icc_tail_subset (h := h) (a := a) hu.1.le hu.2
      refine iterForwardDiff_nonneg_of_iteratedDeriv_nonneg hs (hsub_u.trans hsub)
        (fun j ↦ (hh j.succ).le) hgd fun y hy ↦ ?_
      rw [← iteratedDeriv_succ']; exact hnonneg y (hsub_u hy)
    rcases hpos with ⟨y₀, hy₀, hgy₀⟩
    let u₀ : ℝ := min (y₀ - a) (h 0)
    have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) (h 0) :=
      ⟨le_min (by linarith [hy₀.1]) (hh 0).le, min_le_right _ _⟩
    have hy₀_mem : y₀ ∈ Set.Icc (a + u₀) (a + u₀ + ∑ j, Fin.tail h j) := by
      have hy₀_sum : y₀ ≤ a + h 0 + ∑ j, Fin.tail h j := by
        simpa only [Fin.sum_univ_succ, Fin.tail, add_assoc] using hy₀.2
      have htail_nonneg : 0 ≤ ∑ j, Fin.tail h j := Finset.sum_nonneg fun j _ ↦ (hh j.succ).le
      rcases le_total (y₀ - a) (h 0) with hle | hge
      · have hu₀_eq : u₀ = y₀ - a := min_eq_left hle; exact ⟨by linarith, by linarith⟩
      · have hu₀_eq : u₀ = h 0 := min_eq_right hge; exact ⟨by linarith, by linarith⟩
    have hsub_u₀ := Icc_tail_subset (h := h) (a := a) hu₀_mem.1 hu₀_mem.2
    have hF_pos : 0 < iterForwardDiff (Fin.tail h) (deriv g) (a + u₀) :=
      ih (hsub_u₀.trans hsub) (fun j ↦ hh j.succ) hgd
        (fun y hy ↦ by rw [← iteratedDeriv_succ']; exact hnonneg y (hsub_u₀ hy))
        ⟨y₀, hy₀_mem, by rwa [← iteratedDeriv_succ']⟩
    exact intervalIntegral.integral_pos (hh 0) hF_cont hF_nonneg ⟨u₀, hu₀_mem, hF_pos⟩

/-- General scalar-weighted nonnegativity of `iterForwardDiff`. -/
theorem mul_iterForwardDiff_nonneg {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a c : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ m g s)
    (hsign : ∀ y ∈ Set.Icc a (a + ∑ i, h i), 0 ≤ c * iteratedDeriv m g y) :
    0 ≤ c * iterForwardDiff h g a := by
  have hcg := iterForwardDiff_nonneg_of_iteratedDeriv_nonneg hs hsub hh (hg.const_smul c)
    (fun y hy ↦ by simpa [smul_eq_mul] using hsign y hy)
  simpa [← smul_eq_mul, iterForwardDiff_smul] using hcg

/-- General scalar-weighted strict positivity of `iterForwardDiff`. -/
theorem mul_iterForwardDiff_pos_of_exists {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a c : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 < h i)
    (hg : ContDiffOn ℝ m g s)
    (hnonneg : ∀ y ∈ Set.Icc a (a + ∑ i, h i), 0 ≤ c * iteratedDeriv m g y)
    (hpos : ∃ y ∈ Set.Icc a (a + ∑ i, h i), 0 < c * iteratedDeriv m g y) :
    0 < c * iterForwardDiff h g a := by
  have hcg := iterForwardDiff_pos_of_iteratedDeriv_nonneg hs hsub hh (hg.const_smul c)
    (fun y hy ↦ by simpa [smul_eq_mul] using hnonneg y hy)
    (by rcases hpos with ⟨y, hy, hpy⟩; exact ⟨y, hy, by simpa [smul_eq_mul] using hpy⟩)
  simpa [← smul_eq_mul, iterForwardDiff_smul] using hcg

/-- Alternating-sign nonnegativity of `iterForwardDiff`. -/
theorem neg_one_pow_mul_iterForwardDiff_nonneg {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ m g s) (hsign : ∀ y ∈ s, 0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m g y) :
    0 ≤ (-1 : ℝ) ^ m * iterForwardDiff h g a :=
  mul_iterForwardDiff_nonneg hs hsub hh hg fun y hy ↦ hsign y (hsub hy)

/-- Alternating-sign strict positivity of `iterForwardDiff` from pointwise existence on
`[a, a + ∑ i, h i]`. -/
theorem neg_one_pow_mul_iterForwardDiff_pos_of_exists {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ}
    {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s)
    (hh : ∀ i, 0 < h i) (hg : ContDiffOn ℝ m g s)
    (hnonneg : ∀ y ∈ s, 0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m g y)
    (hpos : ∃ y ∈ Set.Icc a (a + ∑ i, h i), 0 < (-1 : ℝ) ^ m * iteratedDeriv m g y) :
    0 < (-1 : ℝ) ^ m * iterForwardDiff h g a :=
  mul_iterForwardDiff_pos_of_exists hs hsub hh hg (fun y hy ↦ hnonneg y (hsub hy)) hpos

/-- Alternating-sign strict positivity of `iterForwardDiff` when `0 < (-1) ^ m * g^{(m)}(y)` on
`s`. -/
theorem neg_one_pow_mul_iterForwardDiff_pos {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 < h i)
    (hg : ContDiffOn ℝ m g s) (hpos : ∀ y ∈ s, 0 < (-1 : ℝ) ^ m * iteratedDeriv m g y) :
    0 < (-1 : ℝ) ^ m * iterForwardDiff h g a := by
  have ha : a ∈ Set.Icc a (a + ∑ i, h i) :=
    ⟨le_rfl, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (hh i).le)⟩
  exact neg_one_pow_mul_iterForwardDiff_pos_of_exists hs hsub hh hg
    (fun y hy ↦ (hpos y hy).le) ⟨a, ha, hpos a (hsub ha)⟩

/-- General scalar-weighted nonnegativity of `finsetForwardDiff`. -/
theorem mul_finsetForwardDiff_nonneg {ι : Type*} (S : Finset ι) {t : ι → ℝ} {g : ℝ → ℝ}
    {a c : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s)
    (ht : ∀ i ∈ S, 0 ≤ t i) (hg : ContDiffOn ℝ S.card g s)
    (hsign : ∀ y ∈ Set.Icc a (a + ∑ i ∈ S, t i), 0 ≤ c * iteratedDeriv S.card g y) :
    0 ≤ c * finsetForwardDiff S t g a := by
  obtain ⟨e, hsum⟩ := exists_fin_equiv_finset S t
  rw [finsetForwardDiff_eq_iterForwardDiff S e t g a]
  exact mul_iterForwardDiff_nonneg hs (hsum ▸ hsub)
    (fun r ↦ ht (e r) (e r).property) hg (hsum ▸ hsign)

/-- General scalar-weighted strict positivity of `finsetForwardDiff`. -/
theorem mul_finsetForwardDiff_pos_of_exists {ι : Type*} (S : Finset ι) {t : ι → ℝ} {g : ℝ → ℝ}
    {a c : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s)
    (ht : ∀ i ∈ S, 0 < t i) (hg : ContDiffOn ℝ S.card g s)
    (hnonneg : ∀ y ∈ Set.Icc a (a + ∑ i ∈ S, t i), 0 ≤ c * iteratedDeriv S.card g y)
    (hpos : ∃ y ∈ Set.Icc a (a + ∑ i ∈ S, t i), 0 < c * iteratedDeriv S.card g y) :
    0 < c * finsetForwardDiff S t g a := by
  obtain ⟨e, hsum⟩ := exists_fin_equiv_finset S t
  rw [finsetForwardDiff_eq_iterForwardDiff S e t g a]
  exact mul_iterForwardDiff_pos_of_exists hs (hsum ▸ hsub) (fun r ↦ ht (e r) (e r).property) hg
    (hsum ▸ hnonneg) (hsum ▸ hpos)

/-- **Nonnegative alternating sign for `finsetForwardDiff`**. -/
theorem neg_one_pow_mul_finsetForwardDiff_nonneg {ι : Type*} (S : Finset ι) {t : ι → ℝ}
    {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s)
    (ht : ∀ i ∈ S, 0 ≤ t i) (hg : ContDiffOn ℝ S.card g s)
    (hsign : ∀ y ∈ s, 0 ≤ (-1 : ℝ) ^ S.card * iteratedDeriv S.card g y) :
    0 ≤ (-1 : ℝ) ^ S.card * finsetForwardDiff S t g a :=
  mul_finsetForwardDiff_nonneg S hs hsub ht hg fun y hy ↦ hsign y (hsub hy)

/-- **Strict alternating sign for `finsetForwardDiff` (pointwise-existence form)**. -/
theorem neg_one_pow_mul_finsetForwardDiff_pos_of_exists {ι : Type*} (S : Finset ι) {t : ι → ℝ}
    {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s)
    (ht : ∀ i ∈ S, 0 < t i) (hg : ContDiffOn ℝ S.card g s)
    (hnonneg : ∀ y ∈ s, 0 ≤ (-1 : ℝ) ^ S.card * iteratedDeriv S.card g y)
    (hpos : ∃ y ∈ Set.Icc a (a + ∑ i ∈ S, t i),
      0 < (-1 : ℝ) ^ S.card * iteratedDeriv S.card g y) :
    0 < (-1 : ℝ) ^ S.card * finsetForwardDiff S t g a :=
  mul_finsetForwardDiff_pos_of_exists S hs hsub ht hg (fun y hy ↦ hnonneg y (hsub hy)) hpos

/-- **Strict alternating sign for `finsetForwardDiff`**. -/
theorem neg_one_pow_mul_finsetForwardDiff_pos {ι : Type*} (S : Finset ι) {t : ι → ℝ}
    {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s)
    (ht : ∀ i ∈ S, 0 < t i) (hg : ContDiffOn ℝ S.card g s)
    (hpos : ∀ y ∈ s, 0 < (-1 : ℝ) ^ S.card * iteratedDeriv S.card g y) :
    0 < (-1 : ℝ) ^ S.card * finsetForwardDiff S t g a := by
  have ha : a ∈ Set.Icc a (a + ∑ i ∈ S, t i) :=
    ⟨le_rfl, le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ (ht i hi).le)⟩
  exact neg_one_pow_mul_finsetForwardDiff_pos_of_exists S hs hsub ht hg
    (fun y hy ↦ (hpos y hy).le) ⟨a, ha, hpos a (hsub ha)⟩

end IntegralAndSign

section MonotonePredDerivative

private lemma step_shift_setup {k : ℕ} {h : Fin (k + 1) → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hc : 0 ≤ h (Fin.last k))
    (hg : ContDiffOn ℝ k g s) :
    let c := h (Fin.last k)
    let s' := s ∩ (fun x ↦ x + c) ⁻¹' s
    IsOpen s' ∧ Set.Icc a (a + ∑ j, Fin.init h j) ⊆ s' ∧
      ContDiffOn ℝ k (forwardDiffStep c g) s' ∧
      ∀ y ∈ Set.Icc a (a + ∑ j, Fin.init h j),
        iteratedDeriv k (forwardDiffStep c g) y =
          iteratedDeriv k g (y + c) - iteratedDeriv k g y := by
  intro c s'
  have hs' : IsOpen s' := hs.inter (hs.preimage (by fun_prop))
  have hsub' : Set.Icc a (a + ∑ j, Fin.init h j) ⊆ s' := fun y hy ↦ by
    have hsum : ∑ i, h i = (∑ j, Fin.init h j) + c := Fin.sum_univ_castSucc h
    exact ⟨hsub ⟨hy.1, by linarith [hy.2]⟩, hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hg_step : ContDiffOn ℝ k (forwardDiffStep c g) s' :=
    (hg.comp (contDiffOn_id.add contDiffOn_const) (fun x (hx : x ∈ s') ↦ hx.2)).sub
      (hg.mono Set.inter_subset_left)
  refine ⟨hs', hsub', hg_step, fun y hy ↦ ?_⟩
  have hcd1 : ContDiffAt ℝ k (fun z ↦ g (z + c)) y :=
    (hg.contDiffAt (hs.mem_nhds (hsub' hy).2)).comp y (contDiffAt_id.add contDiffAt_const)
  have hcd2 : ContDiffAt ℝ k g y := hg.contDiffAt (hs.mem_nhds (hsub' hy).1)
  rw [forwardDiffStep_def]
  have hsub_eq := iteratedDeriv_fun_sub hcd1 hcd2
  rwa [iteratedDeriv_comp_add_const] at hsub_eq

/-- **Nonnegativity under `C^{m-1}` regularity**: for `1 ≤ m`, if `g` is `C^{m-1}` on open
`s ⊇ [a, a + ∑ i, h i]`, `h i ≥ 0`, and `iteratedDeriv (m - 1) g` is monotone on `s`, then
`0 ≤ iterForwardDiff h g a` without assuming `m`-th differentiability. -/
theorem iterForwardDiff_nonneg_of_monotoneOn_iteratedDeriv_pred {m : ℕ} (hm : 1 ≤ m)
    {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ (m - 1 : ℕ) g s) (hmono : MonotoneOn (iteratedDeriv (m - 1) g) s) :
    0 ≤ iterForwardDiff h g a := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hg hmono
    obtain ⟨hs', hsub', hg_step, hderiv⟩ := step_shift_setup hs hsub (hh (Fin.last k)) hg
    rw [iterForwardDiff_succ, forwardDiffStep_iterForwardDiff]
    refine iterForwardDiff_nonneg_of_iteratedDeriv_nonneg hs' hsub' (fun j ↦ hh j.castSucc)
      hg_step fun y hy ↦ ?_
    rw [hderiv y hy, sub_nonneg]
    exact hmono (hsub' hy).1 (hsub' hy).2 (le_add_of_nonneg_right (hh (Fin.last k)))

/-- **Strict positivity under `C^{m-1}` regularity**: for `1 ≤ m`, if `g` is `C^{m-1}` on open
`s ⊇ [a, a + ∑ i, h i]`, `0 < h i`, and `iteratedDeriv (m - 1) g` is strictly monotone on `s`, then
`0 < iterForwardDiff h g a` without assuming `m`-th differentiability. -/
theorem iterForwardDiff_pos_of_strictMonoOn_iteratedDeriv_pred {m : ℕ} (hm : 1 ≤ m)
    {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 < h i)
    (hg : ContDiffOn ℝ (m - 1 : ℕ) g s) (hmono : StrictMonoOn (iteratedDeriv (m - 1) g) s) :
    0 < iterForwardDiff h g a := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hg hmono
    obtain ⟨hs', hsub', hg_step, hderiv⟩ := step_shift_setup hs hsub (hh (Fin.last k)).le hg
    have ha_mem : a ∈ Set.Icc a (a + ∑ j, Fin.init h j) :=
      ⟨le_rfl, le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hh j.castSucc).le)⟩
    rw [iterForwardDiff_succ, forwardDiffStep_iterForwardDiff]
    refine iterForwardDiff_pos_of_iteratedDeriv_nonneg hs' hsub' (fun j ↦ hh j.castSucc) hg_step
      (fun y hy ↦ ?_) ⟨a, ha_mem, ?_⟩
    · rw [hderiv y hy, sub_nonneg]
      exact (hmono (hsub' hy).1 (hsub' hy).2 (lt_add_of_pos_right y (hh (Fin.last k)))).le
    · rw [hderiv a ha_mem, sub_pos]
      exact hmono (hsub' ha_mem).1 (hsub' ha_mem).2 (lt_add_of_pos_right a (hh (Fin.last k)))

/-- **Alternating-sign nonnegativity under `C^{m-1}` regularity**. -/
theorem neg_one_pow_mul_iterForwardDiff_nonneg_of_antitoneOn {m : ℕ} (hm : 1 ≤ m)
    {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ (m - 1 : ℕ) g s)
    (hanti : AntitoneOn (fun y ↦ (-1 : ℝ) ^ (m - 1) * iteratedDeriv (m - 1) g y) s) :
    0 ≤ (-1 : ℝ) ^ m * iterForwardDiff h g a := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hg hanti
    let c : ℝ := (-1 : ℝ) ^ (k + 1)
    have hmono : MonotoneOn (iteratedDeriv k (c • g)) s := fun x hx y hy hxy ↦ by
      have hle := hanti hx hy hxy
      simp only [iteratedDeriv_const_smul_field, smul_eq_mul, c, pow_succ, mul_neg_one] at hle ⊢
      linarith
    have hres := iterForwardDiff_nonneg_of_monotoneOn_iteratedDeriv_pred (Nat.le_add_left 1 k)
      hs hsub hh (hg.const_smul c) hmono
    rw [iterForwardDiff_smul, smul_eq_mul] at hres
    exact hres

/-- **Alternating-sign strict positivity under `C^{m-1}` regularity**. -/
theorem neg_one_pow_mul_iterForwardDiff_pos_of_strictAntiOn {m : ℕ} (hm : 1 ≤ m)
    {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 < h i)
    (hg : ContDiffOn ℝ (m - 1 : ℕ) g s)
    (hanti : StrictAntiOn (fun y ↦ (-1 : ℝ) ^ (m - 1) * iteratedDeriv (m - 1) g y) s) :
    0 < (-1 : ℝ) ^ m * iterForwardDiff h g a := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hg hanti
    let c : ℝ := (-1 : ℝ) ^ (k + 1)
    have hmono : StrictMonoOn (iteratedDeriv k (c • g)) s := fun x hx y hy hxy ↦ by
      have hlt := hanti hx hy hxy
      simp only [iteratedDeriv_const_smul_field, smul_eq_mul, c, pow_succ, mul_neg_one] at hlt ⊢
      linarith
    have hres := iterForwardDiff_pos_of_strictMonoOn_iteratedDeriv_pred (Nat.le_add_left 1 k)
      hs hsub hh (hg.const_smul c) hmono
    rw [iterForwardDiff_smul, smul_eq_mul] at hres
    exact hres

/-- `Finset` counterpart of `neg_one_pow_mul_iterForwardDiff_nonneg_of_antitoneOn`. -/
theorem neg_one_pow_mul_finsetForwardDiff_nonneg_of_antitoneOn {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {t : ι → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ContDiffOn ℝ (S.card - 1 : ℕ) g s)
    (hanti : AntitoneOn (fun y ↦ (-1 : ℝ) ^ (S.card - 1) * iteratedDeriv (S.card - 1) g y) s) :
    0 ≤ (-1 : ℝ) ^ S.card * finsetForwardDiff S t g a := by
  obtain ⟨e, hsum⟩ := exists_fin_equiv_finset S t
  rw [finsetForwardDiff_eq_iterForwardDiff S e t g a]
  exact neg_one_pow_mul_iterForwardDiff_nonneg_of_antitoneOn (Finset.card_pos.mpr hS) hs
    (hsum ▸ hsub) (fun r ↦ ht (e r) (e r).property) hg hanti

/-- `Finset` counterpart of `neg_one_pow_mul_iterForwardDiff_pos_of_strictAntiOn`. -/
theorem neg_one_pow_mul_finsetForwardDiff_pos_of_strictAntiOn {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {t : ι → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsub : Set.Icc a (a + ∑ i ∈ S, t i) ⊆ s) (ht : ∀ i ∈ S, 0 < t i)
    (hg : ContDiffOn ℝ (S.card - 1 : ℕ) g s)
    (hanti : StrictAntiOn (fun y ↦ (-1 : ℝ) ^ (S.card - 1) * iteratedDeriv (S.card - 1) g y) s) :
    0 < (-1 : ℝ) ^ S.card * finsetForwardDiff S t g a := by
  obtain ⟨e, hsum⟩ := exists_fin_equiv_finset S t
  rw [finsetForwardDiff_eq_iterForwardDiff S e t g a]
  exact neg_one_pow_mul_iterForwardDiff_pos_of_strictAntiOn (Finset.card_pos.mpr hS) hs
    (hsum ▸ hsub) (fun r ↦ ht (e r) (e r).property) hg hanti

end MonotonePredDerivative

section Witnesses

/-- Non-vacuity witness on `ℝ`: `iterForwardDiff ![1, 2] (fun x : ℝ ↦ x ^ 2) 3 = 4`. -/
theorem iterForwardDiff_two_sq_real :
    iterForwardDiff ![1, 2] (fun x : ℝ ↦ x ^ 2) 3 = 4 := by
  rw [iterForwardDiff_pow_self]; simp [Fin.prod_univ_two]; norm_num

/-- Sharpness witness for `iterForwardDiff_pow_eq_zero_of_lt` at `d = m = 2`. -/
theorem iterForwardDiff_two_sq_real_ne_zero :
    iterForwardDiff ![1, 2] (fun x : ℝ ↦ x ^ 2) 3 ≠ 0 := by
  rw [iterForwardDiff_two_sq_real]; norm_num

/-- Closed-form evaluation of `iterForwardDiff ![1, 2]` on `x ↦ exp (-x)` at `a = 0`. -/
theorem iterForwardDiff_two_exp_neg_eq :
    iterForwardDiff ![1, 2] (fun x : ℝ ↦ Real.exp (-x)) 0 =
      (1 - Real.exp (-1)) * (1 - Real.exp (-2)) := by
  rw [iterForwardDiff_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, neg_zero]
  have h3 : (-((2 : ℝ) + 1) : ℝ) = -1 + -2 := by ring
  rw [h3, Real.exp_add, Real.exp_zero]; ring

/-- Non-vacuity witness for strict alternating sign on `x ↦ exp (-x)`. -/
theorem neg_one_pow_mul_iterForwardDiff_two_exp_neg_pos :
    0 < (-1 : ℝ) ^ 2 * iterForwardDiff ![1, 2] (fun x : ℝ ↦ Real.exp (-x)) 0 := by
  rw [iterForwardDiff_two_exp_neg_eq]
  have h1 : Real.exp (-1 : ℝ) < 1 := by simp
  have h2 : Real.exp (-2 : ℝ) < 1 := by simp
  nlinarith

/-- Non-smooth `C^0` antitone witness for `neg_one_pow_mul_iterForwardDiff_nonneg_of_antitoneOn`:
the hinge function `g(x) = max 0 (1 - x)` is non-differentiable at `1`, yet
`(-1) ^ 1 * Δ_1 g (1 / 2) > 0`. -/
theorem neg_one_pow_mul_iterForwardDiff_hinge_pos :
    0 < (-1 : ℝ) ^ 1 * iterForwardDiff ![1] (fun x : ℝ ↦ max 0 (1 - x)) (1 / 2) := by
  rw [iterForwardDiff_one]; simp only [Matrix.cons_val_zero]; norm_num

/-- Hypothesis-sharpness witness for `k ≤ n - 1` in
`sum_Icc_powersetCard_mem_eq_finsetForwardDiff_fin`: at `n = 2` and `k = 3` (`k > n - 1`), the
left-hand side equals `1` whereas the right-hand side equals `-1` for `t = ![1, 1]` and `g = id`. -/
theorem sum_Icc_powersetCard_mem_ne_finsetForwardDiff_at_boundary :
    (∑ j ∈ Finset.Icc (2 - 3) 2,
        (-1 : ℝ) ^ (j - (2 - 3)) * (Nat.choose (j - 1) (2 - 3 - 1) : ℝ) *
          ∑ I ∈ (Finset.univ : Finset (Fin 2)).powersetCard j with (0 : Fin 2) ∈ I,
            ∑ i ∈ I, (![1, 1] : Fin 2 → ℝ) i) ≠
      (-1 : ℝ) ^ 3 *
        ∑ J ∈ ((Finset.univ : Finset (Fin 2)).erase 0).powersetCard (2 - 3 - 1),
          finsetForwardDiff (((Finset.univ : Finset (Fin 2)).erase 0) \ J)
            (![1, 1] : Fin 2 → ℝ) (fun x : ℝ ↦ x)
            ((![1, 1] : Fin 2 → ℝ) 0 + ∑ j ∈ J, (![1, 1] : Fin 2 → ℝ) j) := by
  have hIcc : Finset.Icc (2 - 3) 2 = ({0, 1, 2} : Finset ℕ) := by decide
  have hf0 : ((Finset.univ : Finset (Fin 2)).powersetCard 0).filter ((0 : Fin 2) ∈ ·) = ∅ := by
    decide
  have hf1 : ((Finset.univ : Finset (Fin 2)).powersetCard 1).filter ((0 : Fin 2) ∈ ·) = {{0}} := by
    decide
  have hf2 : ((Finset.univ : Finset (Fin 2)).powersetCard 2).filter ((0 : Fin 2) ∈ ·) =
      {{0, 1}} := by decide
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hp0 : ({1} : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
  rw [hIcc]
  change (∑ j ∈ ({0, 1, 2} : Finset ℕ),
        (-1 : ℝ) ^ j * (Nat.choose (j - 1) 0 : ℝ) *
          ∑ I ∈ ((Finset.univ : Finset (Fin 2)).powersetCard j).filter ((0 : Fin 2) ∈ ·),
            ∑ i ∈ I, (![1, 1] : Fin 2 → ℝ) i) ≠
      (-1 : ℝ) ^ 3 *
        ∑ J ∈ ((Finset.univ : Finset (Fin 2)).erase 0).powersetCard 0,
          finsetForwardDiff (((Finset.univ : Finset (Fin 2)).erase 0) \ J)
            (![1, 1] : Fin 2 → ℝ) (fun x : ℝ ↦ x)
            ((![1, 1] : Fin 2 → ℝ) 0 + ∑ j ∈ J, (![1, 1] : Fin 2 → ℝ) j)
  rw [herase, hp0]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    hf0, hf1, hf2, Finset.sum_empty, Finset.sdiff_empty, finsetForwardDiff_singleton,
    Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end Witnesses

end FiniteDifference

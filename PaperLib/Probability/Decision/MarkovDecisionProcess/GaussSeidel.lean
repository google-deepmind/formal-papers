module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Gauss--Seidel Value Iteration and Anti-Optimal Bellman Operators for Finite MDPs

Operator-theoretic foundations for coordinate-wise Gauss--Seidel value iteration, coordinate-update
linear comparison operators, and anti-optimal (worst-case minimizing) Bellman operators on finite
Markov decision processes (Puterman 2014, Theorem 6.3.4; Bertsekas 2012, Proposition 1.3.2).

## Main declarations

- `ProbabilityTheory.gaussSeidelStep`, `ProbabilityTheory.gaussSeidelSweep`,
  `ProbabilityTheory.gaussSeidelFin`, `ProbabilityTheory.norm_gaussSeidelSweep_sub_le`,
  `ProbabilityTheory.contractingWith_gaussSeidelSweep`,
  `ProbabilityTheory.gaussSeidelSweep_fixedPoint_eq`: Gauss--Seidel sweeps and contraction theory.
- `ProbabilityTheory.coordUpdateLM`, `ProbabilityTheory.gaussSeidelLM`,
  `ProbabilityTheory.gaussSeidelLM_nonneg`, `ProbabilityTheory.norm_gaussSeidelLM_le`,
  `ProbabilityTheory.exists_gaussSeidelLM_sub_le`, `ProbabilityTheory.exists_gaussSeidelLM_le_sub`:
  coordinate-update linear comparison operators.
- `ProbabilityTheory.antiOptBellmanOp`, `ProbabilityTheory.antiOptValue`,
  `ProbabilityTheory.antiOptQBellmanOp`, `ProbabilityTheory.antiOptQValue`: anti-optimal Bellman
  operators, duality, and `Fin 2` witnesses.

## Source correspondence

Corresponds to (all in `ProbabilityTheory`):
- `gaussSeidelStep`, `gaussSeidelSweep`, `gaussSeidelFin`.
- monotonicity, fixed points, super/subharmonic sweeps and
  iterates, `norm_gaussSeidelSweep_sub_le`, `contractingWith_gaussSeidelSweep`,
  `tendsto_iterate_gaussSeidelSweep`, `norm_gaussSeidelFin_sub_le`,
  `contractingWith_gaussSeidelFin`.
- `coordUpdateLM`, `gaussSeidelLM`.
- `coordUpdateLM_nonneg`, `gaussSeidelLM_nonneg`,
  `norm_gaussSeidelLM_le`, `gaussSeidelStep_aff_sub_le`, `le_gaussSeidelStep_aff_sub`,
  `exists_gaussSeidelLM_sub_le`, `exists_gaussSeidelLM_le_sub`.
- `antiOptBellmanOp`, `antiOptQBellmanOp`.
- `antiOptBellmanOp_*`, `antiOptValue` and duality/bounds,
  `antiOptQBellmanOp_*`, `antiOptQValue` and $V$--$Q$ duality/bounds.
- Bellman Gauss--Seidel fixed points, linear comparison
  specializations (`exists_gaussSeidelLM_*`), and `Fin 2` witnesses (`exists_*_fin_two`).

## References

* Jongmin Lee, Ernest K. Ryu, *Accelerating Value Iteration with Anchoring*, arXiv:2305.16569
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma contractingWith_of_norm_sub_le {X : Type*} [Fintype X] {T : (X → ℝ) → (X → ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hT : ∀ v w : X → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T :=
  ⟨NNReal.coe_lt_coe.mp hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ by
    change dist (T v) (T w) ≤ γ * dist v w; simpa only [dist_eq_norm] using hT v w⟩

/-! ### Generic Coordinate-Update and Gauss--Seidel Sweep Operators -/

section GaussSeidelDefs
variable {ι : Type*} [DecidableEq ι]

/-- Single coordinate Gauss--Seidel update replacing coordinate `i` of `x` with `T x i`. -/
def gaussSeidelStep (T : (ι → ℝ) → (ι → ℝ)) (i : ι) (x : ι → ℝ) : ι → ℝ :=
  Function.update x i (T x i)

lemma gaussSeidelStep_def (T : (ι → ℝ) → (ι → ℝ)) (i : ι) (x : ι → ℝ) :
    gaussSeidelStep T i x = Function.update x i (T x i) := (rfl)

@[simp, grind =] lemma gaussSeidelStep_apply (T : (ι → ℝ) → (ι → ℝ)) (i : ι) (x : ι → ℝ) (j : ι) :
    gaussSeidelStep T i x j = if j = i then T x i else x j := Function.update_apply x i (T x i) j

lemma gaussSeidelStep_self (T : (ι → ℝ) → (ι → ℝ)) (i : ι) (x : ι → ℝ) :
    gaussSeidelStep T i x i = T x i := by simp

lemma gaussSeidelStep_of_ne (T : (ι → ℝ) → (ι → ℝ)) {i j : ι} (hji : j ≠ i) (x : ι → ℝ) :
    gaussSeidelStep T i x j = x j := by simp [hji]

/-- Sequential Gauss--Seidel sweep applying `gaussSeidelStep T i` in order along `order`. -/
def gaussSeidelSweep (T : (ι → ℝ) → (ι → ℝ)) (order : List ι) (x : ι → ℝ) : ι → ℝ :=
  order.foldl (fun y i ↦ gaussSeidelStep T i y) x

lemma gaussSeidelSweep_def (T : (ι → ℝ) → (ι → ℝ)) (order : List ι) (x : ι → ℝ) :
    gaussSeidelSweep T order x = order.foldl (fun y i ↦ gaussSeidelStep T i y) x := (rfl)

@[simp] lemma gaussSeidelSweep_nil (T : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    gaussSeidelSweep T [] x = x := (rfl)

@[simp] lemma gaussSeidelSweep_cons (T : (ι → ℝ) → (ι → ℝ)) (i : ι) (order : List ι) (x : ι → ℝ) :
    gaussSeidelSweep T (i :: order) x = gaussSeidelSweep T order (gaussSeidelStep T i x) := (rfl)

lemma gaussSeidelSweep_snoc (T : (ι → ℝ) → (ι → ℝ)) (order : List ι) (i : ι) (x : ι → ℝ) :
    gaussSeidelSweep T (order ++ [i]) x = gaussSeidelStep T i (gaussSeidelSweep T order x) := by
  simp only [gaussSeidelSweep_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma gaussSeidelSweep_apply_of_notMem (T : (ι → ℝ) → (ι → ℝ)) {order : List ι} {i : ι}
    (hi : i ∉ order) (x : ι → ℝ) : gaussSeidelSweep T order x i = x i := by
  induction order generalizing x with
  | nil => rfl | cons j _ ih =>
    rw [gaussSeidelSweep_cons, ih (fun h ↦ hi (List.mem_cons_of_mem j h)),
      gaussSeidelStep_of_ne T (fun h ↦ hi (by simp [h]))]

/-- Canonical Gauss--Seidel sweep over `Fin n` in increasing coordinate order. -/
def gaussSeidelFin {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → (Fin n → ℝ) :=
  gaussSeidelSweep T (List.finRange n)

lemma gaussSeidelFin_def {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) :
    gaussSeidelFin T = gaussSeidelSweep T (List.finRange n) := (rfl)

@[simp, grind =] lemma gaussSeidelFin_apply {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : gaussSeidelFin T x = gaussSeidelSweep T (List.finRange n) x := (rfl)
end GaussSeidelDefs

/-! ### Order, Fixed-Point, and Contraction Theory -/

section GaussSeidelTheory
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
private def negOp (T : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ := -T (-x)

omit [DecidableEq ι] in
private lemma negOp_mono {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T) : Monotone (negOp T) :=
  fun _ _ hxy ↦ neg_le_neg (hT (neg_le_neg hxy))

private lemma gaussSeidelStep_negOp (T : (ι → ℝ) → (ι → ℝ)) (i : ι) (x : ι → ℝ) :
    gaussSeidelStep (negOp T) i (-x) = -gaussSeidelStep T i x := by
  ext j; by_cases hj : j = i <;> simp [hj, negOp]

private lemma gaussSeidelSweep_negOp (T : (ι → ℝ) → (ι → ℝ)) (order : List ι) (x : ι → ℝ) :
    gaussSeidelSweep (negOp T) order (-x) = -gaussSeidelSweep T order x := by
  induction order generalizing x with
  | nil => rfl
  | cons i _ ih => rw [gaussSeidelSweep_cons, gaussSeidelStep_negOp, ih, gaussSeidelSweep_cons]

private lemma iterate_gaussSeidelSweep_negOp (T : (ι → ℝ) → (ι → ℝ)) (order : List ι) (k : ℕ)
    (x : ι → ℝ) : (gaussSeidelSweep (negOp T) order)^[k] (-x) = -(gaussSeidelSweep T order)^[k] x :=
  Nat.recOn k rfl fun _ ih ↦ by simp only [Function.iterate_succ_apply', ih, gaussSeidelSweep_negOp]

/-- Single-coordinate Gauss--Seidel updates preserve pointwise monotonicity of `T`. -/
theorem gaussSeidelStep_mono {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T) (i : ι) :
    Monotone (gaussSeidelStep T i) := fun _ _ hxy j ↦ by
  by_cases hj : j = i
  · subst hj; simpa only [gaussSeidelStep_self] using hT hxy j
  · simpa only [gaussSeidelStep_of_ne _ hj] using hxy j

/-- Sequential Gauss--Seidel sweeps preserve pointwise monotonicity of `T`. -/
theorem gaussSeidelSweep_mono {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T) (order : List ι) :
    Monotone (gaussSeidelSweep T order) :=
  List.recOn order (fun _ _ h ↦ h) fun i _ ih _ _ h ↦ ih (gaussSeidelStep_mono hT i h)

/-- Canonical `Fin n` Gauss--Seidel sweeps preserve pointwise monotonicity of `T`. -/
theorem gaussSeidelFin_mono {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : Monotone T) :
    Monotone (gaussSeidelFin T) := gaussSeidelSweep_mono hT (List.finRange n)

/-- If `T x i = x i`, updating coordinate `i` fixes `x`. -/
theorem gaussSeidelStep_eq_self {T : (ι → ℝ) → (ι → ℝ)} {i : ι} {x : ι → ℝ} (hx : T x i = x i) :
    gaussSeidelStep T i x = x := by ext j; by_cases hj : j = i <;> simp [hj, hx]

/-- Every fixed point of `T` is a fixed point of `gaussSeidelSweep T order`. -/
theorem gaussSeidelSweep_eq_self {T : (ι → ℝ) → (ι → ℝ)} (order : List ι) {x : ι → ℝ}
    (hx : T x = x) : gaussSeidelSweep T order x = x :=
  List.recOn order rfl fun i _ ih ↦ by
    rw [gaussSeidelSweep_cons, gaussSeidelStep_eq_self (congr_fun hx i), ih]

/-- Every fixed point of `T` on `Fin n → ℝ` is a fixed point of `gaussSeidelFin T`. -/
theorem gaussSeidelFin_eq_self {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : T x = x) : gaussSeidelFin T x = x := gaussSeidelSweep_eq_self (List.finRange n) hx

private lemma gaussSeidelSweep_le_self_of_op_le {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T)
    (order : List ι) {x : ι → ℝ} (hx : T x ≤ x) : gaussSeidelSweep T order x ≤ x := by
  induction order using List.reverseRecOn with
  | nil => exact le_rfl | append_singleton _ i ih =>
    rw [gaussSeidelSweep_snoc]; intro j; by_cases hj : j = i
    · subst hj; rw [gaussSeidelStep_self]; exact (hT ih j).trans (hx j)
    · rw [gaussSeidelStep_of_ne _ hj]; exact ih j

/-- Monotone superharmonic comparison: `gaussSeidelSweep T order x ≤ T x` when `T x ≤ x`. -/
theorem gaussSeidelSweep_le_of_op_le {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T) (order : List ι)
    (hord : ∀ i : ι, i ∈ order) {x : ι → ℝ} (hx : T x ≤ x) :
    gaussSeidelSweep T order x ≤ T x := fun j ↦ by
  suffices h : ∀ l : List ι, ∀ k ∈ l, gaussSeidelSweep T l x k ≤ T x k from h order j (hord j)
  intro l; induction l using List.reverseRecOn with
  | nil => intro k hk; simp at hk | append_singleton init i ih =>
    intro k hk; rw [gaussSeidelSweep_snoc]; by_cases hki : k = i
    · subst hki; rw [gaussSeidelStep_self]; exact hT (gaussSeidelSweep_le_self_of_op_le hT _ hx) k
    · rw [gaussSeidelStep_of_ne _ hki]
      exact ih k ((List.mem_append.mp hk).resolve_right (by simp [hki]))

/-- Monotone subharmonic comparison: `T x ≤ gaussSeidelSweep T order x` when `x ≤ T x`. -/
theorem le_gaussSeidelSweep_of_le_op {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T) (order : List ι)
    (hord : ∀ i : ι, i ∈ order) {x : ι → ℝ} (hx : x ≤ T x) :
    T x ≤ gaussSeidelSweep T order x := le_of_neg_le_neg <| by
  simpa only [gaussSeidelSweep_negOp, negOp, neg_neg] using gaussSeidelSweep_le_of_op_le
    (negOp_mono hT) order hord (x := -x) (by simpa only [negOp, neg_neg] using neg_le_neg hx)

/-- Iterated superharmonic dominance: `(gaussSeidelSweep T order)^[k] x ≤ T^[k] x`. -/
theorem iterate_gaussSeidelSweep_le_iterate {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T)
    (order : List ι) (hord : ∀ i : ι, i ∈ order) {x : ι → ℝ} (hx : T x ≤ x) (k : ℕ) :
    (gaussSeidelSweep T order)^[k] x ≤ T^[k] x := by
  have hstep : ∀ n : ℕ, T (T^[n] x) ≤ T^[n] x := fun n ↦
    Nat.recOn n hx fun _ ih ↦ by simpa only [Function.iterate_succ_apply'] using hT ih
  induction k with
  | zero => exact le_rfl | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (gaussSeidelSweep_mono hT order ih).trans
      (gaussSeidelSweep_le_of_op_le hT order hord (hstep k))

/-- Iterated subharmonic dominance: `T^[k] x ≤ (gaussSeidelSweep T order)^[k] x`. -/
theorem iterate_le_iterate_gaussSeidelSweep {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T)
    (order : List ι) (hord : ∀ i : ι, i ∈ order) {x : ι → ℝ} (hx : x ≤ T x) (k : ℕ) :
    T^[k] x ≤ (gaussSeidelSweep T order)^[k] x := le_of_neg_le_neg <| by
  have hneg : ∀ m : ℕ, (negOp T)^[m] (-x) = -T^[m] x := fun m ↦
    Nat.recOn m rfl fun _ ih ↦ by simp only [Function.iterate_succ_apply', ih, negOp, neg_neg]
  simpa only [iterate_gaussSeidelSweep_negOp, hneg k] using iterate_gaussSeidelSweep_le_iterate
    (negOp_mono hT) order hord (x := -x) (by simpa only [negOp, neg_neg] using neg_le_neg hx) k

private lemma norm_gaussSeidelSweep_aux [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hT : ∀ x y : ι → ℝ, ‖T x - T y‖ ≤ γ * ‖x - y‖)
    (l : List ι) (x y : ι → ℝ) : ‖gaussSeidelSweep T l x - gaussSeidelSweep T l y‖ ≤ ‖x - y‖ ∧
      ∀ j ∈ l, ‖gaussSeidelSweep T l x j - gaussSeidelSweep T l y j‖ ≤ γ * ‖x - y‖ := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨le_rfl, fun j hj ↦ by simp at hj⟩
  | append_singleton init i ih =>
    obtain ⟨hnorm, hmem⟩ := ih
    set sx := gaussSeidelSweep T init x; set sy := gaussSeidelSweep T init y
    have hi : ‖T sx i - T sy i‖ ≤ γ * ‖x - y‖ := (norm_le_pi_norm (T sx - T sy) i).trans
      ((hT sx sy).trans (mul_le_mul_of_nonneg_left hnorm hγ₀))
    have hi1 : ‖T sx i - T sy i‖ ≤ ‖x - y‖ := hi.trans (by nlinarith [norm_nonneg (x - y)])
    refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun j ↦ ?_, fun j hj ↦ ?_⟩ <;>
      rw [gaussSeidelSweep_snoc, gaussSeidelSweep_snoc] <;> by_cases hji : j = i
    · subst hji; simpa only [Pi.sub_apply, gaussSeidelStep_self] using hi1
    · simpa only [Pi.sub_apply, gaussSeidelStep_of_ne _ hji] using
        (norm_le_pi_norm (sx - sy) j).trans hnorm
    · subst hji; simpa only [gaussSeidelStep_self] using hi
    · rw [gaussSeidelStep_of_ne _ hji, gaussSeidelStep_of_ne _ hji]
      exact hmem j ((List.mem_append.mp hj).resolve_right (by simp [hji]))

/-- Supremum-norm Lipschitz bound for `gaussSeidelSweep T order` on full coordinate coverage. -/
theorem norm_gaussSeidelSweep_sub_le [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (hT : ∀ x y : ι → ℝ, ‖T x - T y‖ ≤ γ * ‖x - y‖) (order : List ι)
    (hord : ∀ i : ι, i ∈ order) (x y : ι → ℝ) :
    ‖gaussSeidelSweep T order x - gaussSeidelSweep T order y‖ ≤ γ * ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (x - y)))).mpr fun j ↦ by
    simpa only [Pi.sub_apply] using (norm_gaussSeidelSweep_aux hγ₀ hγ₁ hT order x y).2 j (hord j)

section SweepContraction
variable [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  (hT : ∀ x y : ι → ℝ, ‖T x - T y‖ ≤ γ * ‖x - y‖) (order : List ι) (hord : ∀ i : ι, i ∈ order)
include hγ₀ hγ₁ hT hord

/-- For `0 ≤ γ < 1` and full coverage, `gaussSeidelSweep T order` is a `γ`-contraction. -/
theorem contractingWith_gaussSeidelSweep : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0)
    (gaussSeidelSweep T order) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_gaussSeidelSweep_sub_le hγ₀ hγ₁.le hT order hord)

/-- The unique fixed point of `gaussSeidelSweep T order` coincides with that of `T`. -/
theorem gaussSeidelSweep_fixedPoint_eq {K : ℝ≥0} (hfT : ContractingWith K T) :
    (contractingWith_gaussSeidelSweep hγ₀ hγ₁ hT order hord).fixedPoint
      (gaussSeidelSweep T order) = hfT.fixedPoint T :=
  ((contractingWith_gaussSeidelSweep hγ₀ hγ₁ hT order hord).fixedPoint_unique
    (gaussSeidelSweep_eq_self order hfT.fixedPoint_isFixedPt)).symm

/-- Fixed-point equivalence `gaussSeidelSweep T order x = x ↔ T x = x`. -/
theorem gaussSeidelSweep_fixedPoint_iff (x : ι → ℝ) : gaussSeidelSweep T order x = x ↔ T x = x :=
  ⟨fun h ↦ by
    have hfT := contractingWith_of_norm_sub_le hγ₀ hγ₁ hT
    rw [(contractingWith_gaussSeidelSweep hγ₀ hγ₁ hT order hord).fixedPoint_unique h,
      gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁ hT order hord hfT]
    exact hfT.fixedPoint_isFixedPt, gaussSeidelSweep_eq_self order⟩

/-- Iterates of `gaussSeidelSweep T order` converge to the fixed point of `T` from any start. -/
theorem tendsto_iterate_gaussSeidelSweep {K : ℝ≥0} (hfT : ContractingWith K T) (x₀ : ι → ℝ) :
    Filter.Tendsto (fun n ↦ (gaussSeidelSweep T order)^[n] x₀) Filter.atTop
      (nhds (hfT.fixedPoint T)) :=
  gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁ hT order hord hfT ▸
    (contractingWith_gaussSeidelSweep hγ₀ hγ₁ hT order hord).tendsto_iterate_fixedPoint x₀
end SweepContraction

/-- Supremum-norm contraction bound for `gaussSeidelFin T`. -/
theorem norm_gaussSeidelFin_sub_le {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (hT : ∀ x y : Fin n → ℝ, ‖T x - T y‖ ≤ γ * ‖x - y‖) (x y : Fin n → ℝ) :
    ‖gaussSeidelFin T x - gaussSeidelFin T y‖ ≤ γ * ‖x - y‖ :=
  norm_gaussSeidelSweep_sub_le hγ₀ hγ₁ hT (List.finRange n) List.mem_finRange x y

section FinContraction
variable {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  (hT : ∀ x y : Fin n → ℝ, ‖T x - T y‖ ≤ γ * ‖x - y‖)
include hγ₀ hγ₁ hT
/-- For `0 ≤ γ < 1`, `gaussSeidelFin T` is a `γ`-contraction on `Fin n → ℝ`. -/
theorem contractingWith_gaussSeidelFin : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelFin T) :=
  contractingWith_gaussSeidelSweep hγ₀ hγ₁ hT (List.finRange n) List.mem_finRange

/-- The unique fixed point of `gaussSeidelFin T` coincides with that of `T`. -/
theorem gaussSeidelFin_fixedPoint_eq {K : ℝ≥0} (hfT : ContractingWith K T) :
    (contractingWith_gaussSeidelFin hγ₀ hγ₁ hT).fixedPoint (gaussSeidelFin T) = hfT.fixedPoint T :=
  gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁ hT (List.finRange n) List.mem_finRange hfT

/-- Fixed-point equivalence `gaussSeidelFin T x = x ↔ T x = x` for contractive `T`. -/
theorem gaussSeidelFin_fixedPoint_iff (x : Fin n → ℝ) : gaussSeidelFin T x = x ↔ T x = x :=
  gaussSeidelSweep_fixedPoint_iff hγ₀ hγ₁ hT (List.finRange n) List.mem_finRange x
end FinContraction
end GaussSeidelTheory

/-! ### Coordinate-Update Linear Operators and Sweep Comparison Inequalities -/

section GaussSeidelLinear
variable {ι : Type*} [DecidableEq ι]

/-- Single-coordinate linear update replacing coordinate `i` of `v` with `M v i`. -/
def coordUpdateLM (i : ι) (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v := Function.update v i (M v i)
  map_add' _ _ := by ext j; by_cases hj : j = i <;> simp [hj]
  map_smul' _ _ := by ext j; by_cases hj : j = i <;> simp [hj]

lemma coordUpdateLM_def (i : ι) (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (v : ι → ℝ) :
    coordUpdateLM i M v = Function.update v i (M v i) := (rfl)

@[simp, grind =] lemma coordUpdateLM_apply (i : ι) (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (v : ι → ℝ)
    (j : ι) : coordUpdateLM i M v j = if j = i then M v i else v j :=
  Function.update_apply v i (M v i) j

/-- Nonnegativity of `M` passes to `coordUpdateLM i M`. -/
theorem coordUpdateLM_nonneg (i : ι) {M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hM : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) (v : ι → ℝ) (hv : 0 ≤ v) : 0 ≤ coordUpdateLM i M v :=
  fun j ↦ by rw [Pi.zero_apply, coordUpdateLM_apply]; split_ifs <;> [exact hM v hv i; exact hv j]

/-- Sequential composition of coordinate-update linear maps along `ops`. -/
def gaussSeidelLM (ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  ops.foldl (fun acc p ↦ (coordUpdateLM p.1 p.2).comp acc) LinearMap.id

lemma gaussSeidelLM_def (ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))) :
    gaussSeidelLM ops = ops.foldl (fun acc p ↦ (coordUpdateLM p.1 p.2).comp acc) LinearMap.id :=
  (rfl)

@[simp] lemma gaussSeidelLM_nil :
    gaussSeidelLM ([] : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))) = LinearMap.id := (rfl)

lemma gaussSeidelLM_snoc (ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))) (i : ι)
    (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    gaussSeidelLM (ops ++ [(i, M)]) = (coordUpdateLM i M).comp (gaussSeidelLM ops) := by
  simp only [gaussSeidelLM_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- If every step operator in `ops` preserves nonnegativity, so does `gaussSeidelLM ops`. -/
theorem gaussSeidelLM_nonneg {ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))}
    (hops : ∀ p ∈ ops, ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ p.2 v) (v : ι → ℝ) (hv : 0 ≤ v) :
    0 ≤ gaussSeidelLM ops v := by
  induction ops using List.reverseRecOn with
  | nil => simpa using hv | append_singleton init p ih =>
    rw [gaussSeidelLM_snoc, LinearMap.comp_apply]
    exact coordUpdateLM_nonneg p.1 (hops p (by simp)) _ (ih fun q hq ↦ hops q (by simp [hq]))

private lemma norm_gaussSeidelLM_aux [Fintype ι] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))))
    (hops : ∀ p ∈ ops, ∀ v : ι → ℝ, ‖p.2 v‖ ≤ γ * ‖v‖) (v : ι → ℝ) :
    ‖gaussSeidelLM ops v‖ ≤ ‖v‖ ∧
      ∀ j : ι, (∃ M, (j, M) ∈ ops) → ‖gaussSeidelLM ops v j‖ ≤ γ * ‖v‖ := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨by simp, fun j ⟨M, hM⟩ ↦ by simp at hM⟩
  | append_singleton init p ih =>
    obtain ⟨hnorm, hmem⟩ := ih (fun q hq ↦ hops q (List.mem_append_left _ hq))
    set w := gaussSeidelLM init v
    have hpi : ‖p.2 w p.1‖ ≤ γ * ‖v‖ := (norm_le_pi_norm (p.2 w) p.1).trans
      ((hops p (by simp) w).trans (mul_le_mul_of_nonneg_left hnorm hγ₀))
    have hpi1 : ‖p.2 w p.1‖ ≤ ‖v‖ := hpi.trans (by nlinarith [norm_nonneg v])
    refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j ↦ ?_, fun j ⟨M, hj⟩ ↦ ?_⟩ <;>
      rw [gaussSeidelLM_snoc, LinearMap.comp_apply] <;> by_cases hjp : j = p.1
    · subst hjp; simpa only [coordUpdateLM_apply, ↓reduceIte] using hpi1
    · simpa only [coordUpdateLM_apply, hjp, ↓reduceIte] using (norm_le_pi_norm w j).trans hnorm
    · subst hjp; simpa only [coordUpdateLM_apply, ↓reduceIte] using hpi
    · simpa only [coordUpdateLM_apply, hjp, ↓reduceIte] using hmem j ⟨M,
        (List.mem_append.mp hj).resolve_right fun h ↦ hjp (congrArg Prod.fst (by simpa using h))⟩

/-- Supremum-norm contractivity of `gaussSeidelLM ops` under full coordinate coverage. -/
theorem norm_gaussSeidelLM_le [Fintype ι] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))}
    (hops : ∀ p ∈ ops, ∀ v : ι → ℝ, ‖p.2 v‖ ≤ γ * ‖v‖) (hcov : ∀ i : ι, ∃ M, (i, M) ∈ ops)
    (v : ι → ℝ) : ‖gaussSeidelLM ops v‖ ≤ γ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg v))).mpr fun j ↦
    (norm_gaussSeidelLM_aux hγ₀ hγ₁ ops hops v).2 j (hcov j)

omit [DecidableEq ι] in
private lemma linearMap_mono_of_nonneg (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hM : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) {u v : ι → ℝ} (huv : u ≤ v) : M u ≤ M v := fun j ↦ by
  have hdiff : (0 : ℝ) ≤ M (v - u) j := hM (v - u) (fun k ↦ sub_nonneg.mpr (huv k)) j
  rw [map_sub, Pi.sub_apply] at hdiff; linarith

omit [DecidableEq ι] in
private lemma neg_aff_comb (α : ℝ) (u u' w : ι → ℝ) :
    -u - (1 - α) • (-u') - α • (-w) = -(u - (1 - α) • u' - α • w) := by ext _; simp; ring

omit [DecidableEq ι] in
private lemma neg_aff_comb_apply (α a b c : ℝ) :
    -a - (1 - α) * (-b) - α * (-c) = -(a - (1 - α) * b - α * c) := by ring

/-- Single-step coordinate upper-bound propagation for `gaussSeidelStep` and `coordUpdateLM`. -/
theorem gaussSeidelStep_aff_sub_le {T₁ T₂ : (ι → ℝ) → (ι → ℝ)} {i : ι}
    {M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hMnn : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) (α : ℝ)
    {x x' w z : ι → ℝ} (hz : x - (1 - α) • x' - α • w ≤ z)
    (hstep : T₁ x i - (1 - α) * T₂ x' i - α * w i ≤ M (x - (1 - α) • x' - α • w) i) :
    gaussSeidelStep T₁ i x - (1 - α) • gaussSeidelStep T₂ i x' - α • w ≤ coordUpdateLM i M z := by
  intro j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; by_cases hj : j = i
  · subst hj; simp only [gaussSeidelStep_self, coordUpdateLM_apply, ↓reduceIte]
    exact hstep.trans (linearMap_mono_of_nonneg M hMnn hz j)
  · simp only [gaussSeidelStep_of_ne _ hj, coordUpdateLM_apply, hj, ↓reduceIte]; exact hz j

/-- Single-step coordinate lower-bound propagation for `gaussSeidelStep` and `coordUpdateLM`. -/
theorem le_gaussSeidelStep_aff_sub {T₁ T₂ : (ι → ℝ) → (ι → ℝ)} {i : ι}
    {M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hMnn : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) (α : ℝ)
    {x x' w z : ι → ℝ} (hz : z ≤ x - (1 - α) • x' - α • w)
    (hstep : M (x - (1 - α) • x' - α • w) i ≤ T₁ x i - (1 - α) * T₂ x' i - α * w i) :
    coordUpdateLM i M z ≤
      gaussSeidelStep T₁ i x - (1 - α) • gaussSeidelStep T₂ i x' - α • w := by
  have h := gaussSeidelStep_aff_sub_le (T₁ := negOp T₁) (T₂ := negOp T₂) (w := -w) (z := -z)
    hMnn α (by rw [neg_aff_comb]; exact neg_le_neg hz) (by
      simp only [negOp, Pi.neg_apply, neg_neg, neg_aff_comb, map_neg, neg_aff_comb_apply]
      exact neg_le_neg hstep)
  rw [gaussSeidelStep_negOp, gaussSeidelStep_negOp, neg_aff_comb, map_neg] at h
  exact le_of_neg_le_neg h

/-- Gauss--Seidel linear upper comparison inequality across a full sweep. -/
theorem exists_gaussSeidelLM_sub_le [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} (order : List ι)
    (hord : ∀ i : ι, i ∈ order) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α : ℝ) (u u' w : ι → ℝ)
    (hstep : ∀ (i : ι) (x x' : ι → ℝ), ∃ M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) ∧ (∀ v : ι → ℝ, ‖M v‖ ≤ γ * ‖v‖) ∧
      T x i - (1 - α) * T x' i - α * w i ≤ M (x - (1 - α) • x' - α • w) i) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : ι → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ gaussSeidelSweep T order u -
        (1 - α) • gaussSeidelSweep T order u' - α • w ≤ L (u - (1 - α) • u' - α • w) := by
  have hfold : ∀ l : List ι, ∃ ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))), ops.map Prod.fst = l ∧
      (∀ p ∈ ops, (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ p.2 v) ∧ (∀ v : ι → ℝ, ‖p.2 v‖ ≤ γ * ‖v‖)) ∧
      gaussSeidelSweep T l u - (1 - α) • gaussSeidelSweep T l u' - α • w ≤
        gaussSeidelLM ops (u - (1 - α) • u' - α • w) := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | append_singleton init i ih =>
      obtain ⟨ops, hmap, hops, hle⟩ := ih
      obtain ⟨M, hMnn, hMnorm, hMle⟩ := hstep i _ _
      refine ⟨ops ++ [(i, M)], by simp [hmap], fun p hp ↦ (List.mem_append.mp hp).elim (hops p)
        fun h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hMnn, hMnorm⟩, ?_⟩
      rw [gaussSeidelSweep_snoc, gaussSeidelSweep_snoc, gaussSeidelLM_snoc, LinearMap.comp_apply]
      exact gaussSeidelStep_aff_sub_le hMnn α hle hMle
  obtain ⟨ops, hmap, hops, hle⟩ := hfold order
  have hcov : ∀ i : ι, ∃ M, (i, M) ∈ ops := fun i ↦ by
    obtain ⟨p, hp, hpi⟩ := List.mem_map.mp (hmap.symm ▸ hord i); exact ⟨p.2, hpi ▸ hp⟩
  exact ⟨gaussSeidelLM ops, gaussSeidelLM_nonneg fun p hp ↦ (hops p hp).1,
    norm_gaussSeidelLM_le hγ₀ hγ₁ (fun p hp ↦ (hops p hp).2) hcov, hle⟩

private lemma exists_gaussSeidelLM_le_sub_of_neg {X : Type*} [Fintype X] [DecidableEq X]
    {γ α : ℝ} {T₁ T₂ : (X → ℝ) → (X → ℝ)} (hT : ∀ v, T₂ v = -T₁ (-v)) (order : List X)
    {u u' w₁ w₂ : X → ℝ} (hex : ∃ L : (X → ℝ) →ₗ[ℝ] (X → ℝ), (∀ v : X → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : X → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ gaussSeidelSweep T₁ order (-u) -
        (1 - α) • gaussSeidelSweep T₁ order (-u') - α • w₁ ≤ L (-u - (1 - α) • -u' - α • w₁))
    (hw : w₁ = -w₂) : ∃ L : (X → ℝ) →ₗ[ℝ] (X → ℝ), (∀ v : X → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : X → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ L (u - (1 - α) • u' - α • w₂) ≤
        gaussSeidelSweep T₂ order u - (1 - α) • gaussSeidelSweep T₂ order u' - α • w₂ := by
  obtain ⟨L, hLnn, hLnorm, hle⟩ := hex
  have hsw : ∀ v : X → ℝ, gaussSeidelSweep T₁ order (-v) = -gaussSeidelSweep T₂ order v := fun v ↦
    (show negOp T₂ = T₁ from funext fun w ↦ by rw [negOp, hT, neg_neg, neg_neg]) ▸
      gaussSeidelSweep_negOp T₂ order v
  rw [hsw u, hsw u', hw, neg_aff_comb, neg_aff_comb, map_neg] at hle
  exact ⟨L, hLnn, hLnorm, le_of_neg_le_neg hle⟩

/-- Gauss--Seidel linear lower comparison inequality across a full sweep. -/
theorem exists_gaussSeidelLM_le_sub [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} (order : List ι)
    (hord : ∀ i : ι, i ∈ order) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α : ℝ) (u u' w : ι → ℝ)
    (hstep : ∀ (i : ι) (x x' : ι → ℝ), ∃ M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) ∧ (∀ v : ι → ℝ, ‖M v‖ ≤ γ * ‖v‖) ∧
      M (x - (1 - α) • x' - α • w) i ≤ T x i - (1 - α) * T x' i - α * w i) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : ι → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ L (u - (1 - α) • u' - α • w) ≤
        gaussSeidelSweep T order u - (1 - α) • gaussSeidelSweep T order u' - α • w :=
  exists_gaussSeidelLM_le_sub_of_neg (T₁ := negOp T) (T₂ := T) (fun v ↦ by simp [negOp]) order
    (exists_gaussSeidelLM_sub_le order hord hγ₀ hγ₁ α (-u) (-u') (-w) fun i x x' ↦ by
      obtain ⟨M, hMnn, hMnorm, hMle⟩ := hstep i (-x) (-x')
      have hw : -x - (1 - α) • (-x') - α • w = -(x - (1 - α) • x' - α • (-w)) := by
        ext k; simp; ring
      refine ⟨M, hMnn, hMnorm, ?_⟩; rw [hw, map_neg, Pi.neg_apply] at hMle
      simpa only [negOp, Pi.neg_apply, neg_neg, neg_aff_comb_apply] using neg_le_neg hMle) rfl
end GaussSeidelLinear

/-! ### Anti-Optimal Bellman Operators and Contraction Duality -/

section AntiOptDualityHelpers
private lemma inf'_eq_neg_sup'_neg {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = -Finset.univ.sup' Finset.univ_nonempty (-f) :=
  le_antisymm (le_neg.mp (Finset.sup'_le _ _ fun a _ ↦ neg_le_neg (Finset.inf'_le f (by simp))))
    (Finset.le_inf' _ _ fun a _ ↦ neg_le.mp (Finset.le_sup' (-f) (Finset.mem_univ a)))

private lemma bellmanActionVal_neg {S A : Type*} [Fintype S] (P : S → A → PMF S)
    (r : S → A → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    bellmanActionVal P (-r) γ (-v) s a = -bellmanActionVal P r γ v s a := by
  simp only [bellmanActionVal_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
end AntiOptDualityHelpers

section AntiOptBellman
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Anti-optimal state-value Bellman operator taking the minimum over $a \in A$. -/
def antiOptBellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a)

lemma antiOptBellmanOp_def (γ : ℝ) (v : S → ℝ) : antiOptBellmanOp P r γ v =
    fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a) := (rfl)

@[simp, grind =] lemma antiOptBellmanOp_apply (γ : ℝ) (v : S → ℝ) (s : S) :
    antiOptBellmanOp P r γ v s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ bellmanActionVal P r γ v s a) := (rfl)

/-- Negation duality linking `antiOptBellmanOp` to `optBellmanOp` on negated rewards/values. -/
theorem antiOptBellmanOp_eq_neg_optBellmanOp (γ : ℝ) (v : S → ℝ) :
    antiOptBellmanOp P r γ v = -optBellmanOp P (-r) γ (-v) := by
  ext s; rw [antiOptBellmanOp_apply, Pi.neg_apply, optBellmanOp_apply, inf'_eq_neg_sup'_neg]
  exact congrArg (-Finset.univ.sup' Finset.univ_nonempty ·)
    (funext fun a ↦ (bellmanActionVal_neg P r γ v s a).symm)

lemma antiOptBellmanOp_le_bellmanActionVal (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    antiOptBellmanOp P r γ v s ≤ bellmanActionVal P r γ v s a :=
  Finset.inf'_le (fun b ↦ bellmanActionVal P r γ v s b) (Finset.mem_univ a)

lemma le_antiOptBellmanOp_iff (γ : ℝ) (v w : S → ℝ) :
    w ≤ antiOptBellmanOp P r γ v ↔ ∀ s a, w s ≤ bellmanActionVal P r γ v s a :=
  ⟨fun h s a ↦ (h s).trans (antiOptBellmanOp_le_bellmanActionVal P r γ v s a),
    fun h s ↦ Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ h s a⟩

lemma antiOptBellmanOp_le_policyBellmanOp (γ : ℝ) (d : S → A) (v : S → ℝ) :
    antiOptBellmanOp P r γ v ≤ policyBellmanOp P r γ d v := fun s ↦
  policyBellmanOp_apply P r γ d v s ▸ antiOptBellmanOp_le_bellmanActionVal P r γ v s (d s)

/-- `antiOptBellmanOp` is bounded above by every randomized `randPolicyBellmanOp`. -/
lemma antiOptBellmanOp_le_randPolicyBellmanOp (γ : ℝ) (π : S → PMF A) (v : S → ℝ) :
    antiOptBellmanOp P r γ v ≤ randPolicyBellmanOp P r γ π v := fun s ↦ le_of_neg_le_neg <| by
  simp only [antiOptBellmanOp_eq_neg_optBellmanOp, Pi.neg_apply, neg_neg]
  simpa [randPolicyBellmanOp_apply, bellmanActionVal_neg, Finset.sum_neg_distrib] using
    randPolicyBellmanOp_le_optBellmanOp P (-r) γ π (-v) s

/-- `antiOptBellmanOp` is bounded above by `optBellmanOp`. -/
lemma antiOptBellmanOp_le_optBellmanOp (γ : ℝ) (v : S → ℝ) :
    antiOptBellmanOp P r γ v ≤ optBellmanOp P r γ v := fun s ↦
  (antiOptBellmanOp_le_bellmanActionVal P r γ v s (Classical.arbitrary A)).trans
    (bellmanActionVal_le_optBellmanOp P r γ v s (Classical.arbitrary A))

/-- For $\gamma \ge 0$, `antiOptBellmanOp` is monotone. -/
theorem antiOptBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (antiOptBellmanOp P r γ) := fun _ _ h ↦ by
  simpa only [antiOptBellmanOp_eq_neg_optBellmanOp] using
    neg_le_neg (optBellmanOp_mono P (-r) hγ₀ (neg_le_neg h))

/-- Constant-shift equivariance for `antiOptBellmanOp`. -/
theorem antiOptBellmanOp_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) :
    antiOptBellmanOp P r γ (v + Function.const S c) =
      antiOptBellmanOp P r γ v + Function.const S (γ * c) := by
  rw [antiOptBellmanOp_eq_neg_optBellmanOp, show -(v + Function.const S c) = -v + Function.const S
    (-c) from by ext _; simp; ring, optBellmanOp_add_const, antiOptBellmanOp_eq_neg_optBellmanOp]
  ext _; simp; ring

/-- Supremum-norm Lipschitz bound for `antiOptBellmanOp`. -/
theorem norm_antiOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (v w : S → ℝ) :
    ‖antiOptBellmanOp P r γ v - antiOptBellmanOp P r γ w‖ ≤ γ * ‖v - w‖ := by
  simpa only [antiOptBellmanOp_eq_neg_optBellmanOp, neg_sub_neg, norm_sub_rev] using
    norm_optBellmanOp_sub_le P (-r) hγ₀ (-w) (-v)

/-- For $\gamma \in [0, 1)$, `antiOptBellmanOp P r γ` is a $\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_antiOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (antiOptBellmanOp P r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_antiOptBellmanOp_sub_le P r hγ₀)

section AntiOptValueSection
variable {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Unique anti-optimal Bellman value vector for $\gamma \in [0, 1)$. -/
def antiOptValue : S → ℝ :=
  (contractingWith_antiOptBellmanOp P r hγ₀ hγ₁).fixedPoint (antiOptBellmanOp P r γ)

lemma antiOptValue_def : antiOptValue P r hγ₀ hγ₁ =
    (contractingWith_antiOptBellmanOp P r hγ₀ hγ₁).fixedPoint (antiOptBellmanOp P r γ) := (rfl)

@[simp, grind =] theorem antiOptBellmanOp_antiOptValue :
    antiOptBellmanOp P r γ (antiOptValue P r hγ₀ hγ₁) = antiOptValue P r hγ₀ hγ₁ :=
  (contractingWith_antiOptBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

theorem antiOptValue_unique {v : S → ℝ} (hv : antiOptBellmanOp P r γ v = v) :
    v = antiOptValue P r hγ₀ hγ₁ :=
  (contractingWith_antiOptBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hv

/-- Negation duality linking `antiOptValue` to `optValue` on negated rewards. -/
theorem antiOptValue_eq_neg_optValue : antiOptValue P r hγ₀ hγ₁ = -optValue P (-r) hγ₀ hγ₁ :=
  (antiOptValue_unique P r hγ₀ hγ₁ <| by
    rw [antiOptBellmanOp_eq_neg_optBellmanOp, neg_neg, optBellmanOp_optValue]).symm

theorem antiOptValue_le_of_antiOptBellmanOp_le {v : S → ℝ} (hv : antiOptBellmanOp P r γ v ≤ v) :
    antiOptValue P r hγ₀ hγ₁ ≤ v :=
  antiOptValue_eq_neg_optValue P r hγ₀ hγ₁ ▸ neg_le.mp (le_optValue_of_le_optBellmanOp P (-r)
    hγ₀ hγ₁ (neg_le.mp (antiOptBellmanOp_eq_neg_optBellmanOp P r γ v ▸ hv)))

theorem le_antiOptValue_of_le_antiOptBellmanOp {v : S → ℝ} (hv : v ≤ antiOptBellmanOp P r γ v) :
    v ≤ antiOptValue P r hγ₀ hγ₁ :=
  antiOptValue_eq_neg_optValue P r hγ₀ hγ₁ ▸ le_neg.mp (optValue_le_of_optBellmanOp_le P (-r)
    hγ₀ hγ₁ (le_neg.mp (antiOptBellmanOp_eq_neg_optBellmanOp P r γ v ▸ hv)))

/-- Every randomized stationary policy satisfies `antiOptValue ≤ randPolicyValue`. -/
theorem antiOptValue_le_randPolicyValue (π : S → PMF A) :
    antiOptValue P r hγ₀ hγ₁ ≤ randPolicyValue P r hγ₀ hγ₁ π :=
  le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁ π
    ((antiOptBellmanOp_antiOptValue P r hγ₀ hγ₁).symm.trans_le
      (antiOptBellmanOp_le_randPolicyBellmanOp P r γ π _))

/-- Every deterministic stationary policy satisfies `antiOptValue ≤ policyValue`. -/
theorem antiOptValue_le_policyValue (d : S → A) :
    antiOptValue P r hγ₀ hγ₁ ≤ policyValue P r hγ₀ hγ₁ d :=
  randPolicyValue_pure P r hγ₀ hγ₁ d ▸ antiOptValue_le_randPolicyValue P r hγ₀ hγ₁ _

/-- `antiOptValue` is bounded above by `optValue`. -/
theorem antiOptValue_le_optValue : antiOptValue P r hγ₀ hγ₁ ≤ optValue P r hγ₀ hγ₁ :=
  (antiOptValue_le_policyValue P r hγ₀ hγ₁ (fun _ ↦ Classical.arbitrary A)).trans
    (policyValue_le_optValue P r hγ₀ hγ₁ (fun _ ↦ Classical.arbitrary A))
end AntiOptValueSection
end AntiOptBellman

section AntiOptQBellman
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Anti-optimal state-action Bellman operator taking the continuation minimum over $a' \in A$. -/
def antiOptQBellmanOp (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ := fun sa ↦
  bellmanActionVal P r γ (fun s' ↦ Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (s', a')))
    sa.1 sa.2

lemma antiOptQBellmanOp_def (γ : ℝ) (Q : S × A → ℝ) : antiOptQBellmanOp P r γ Q = fun sa ↦
    bellmanActionVal P r γ (fun s' ↦ Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (s', a')))
      sa.1 sa.2 := (rfl)

@[simp, grind =] lemma antiOptQBellmanOp_apply (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    antiOptQBellmanOp P r γ Q sa = bellmanActionVal P r γ
      (fun s' ↦ Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (s', a'))) sa.1 sa.2 := (rfl)

/-- Negation duality linking `antiOptQBellmanOp` to `optQBellmanOp` on negated inputs. -/
theorem antiOptQBellmanOp_eq_neg_optQBellmanOp (γ : ℝ) (Q : S × A → ℝ) :
    antiOptQBellmanOp P r γ Q = -optQBellmanOp P (-r) γ (-Q) := by
  ext sa; simp only [antiOptQBellmanOp_apply, Pi.neg_apply, optQBellmanOp_apply,
    bellmanActionVal_def, mul_neg, Finset.sum_neg_distrib, inf'_eq_neg_sup'_neg]; ring

lemma antiOptQBellmanOp_le_policyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A) (Q : S × A → ℝ) :
    antiOptQBellmanOp P r γ Q ≤ policyQBellmanOp P r γ d Q := fun sa ↦ by
  rw [antiOptQBellmanOp_apply, policyQBellmanOp_apply]
  exact bellmanActionVal_mono P r hγ₀
    (fun s' ↦ Finset.inf'_le (fun a' ↦ Q (s', a')) (Finset.mem_univ (d s'))) sa.1 sa.2

/-- For $\gamma \ge 0$, `antiOptQBellmanOp` is bounded above by `randPolicyQBellmanOp`. -/
lemma antiOptQBellmanOp_le_randPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A)
    (Q : S × A → ℝ) : antiOptQBellmanOp P r γ Q ≤ randPolicyQBellmanOp P r γ π Q := fun sa ↦ by
  rw [antiOptQBellmanOp_eq_neg_optQBellmanOp, Pi.neg_apply]
  exact neg_le.mp (le_of_eq_of_le (by simp only [Pi.neg_apply, randPolicyQBellmanOp_apply,
    bellmanActionVal_def, mul_neg, Finset.sum_neg_distrib]; ring)
      (randPolicyQBellmanOp_le_optQBellmanOp P (-r) hγ₀ π (-Q) sa))

lemma antiOptQBellmanOp_le_optQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q : S × A → ℝ) :
    antiOptQBellmanOp P r γ Q ≤ optQBellmanOp P r γ Q :=
  (antiOptQBellmanOp_le_policyQBellmanOp P r hγ₀ (fun _ ↦ Classical.arbitrary A) Q).trans
    (policyQBellmanOp_le_optQBellmanOp P r hγ₀ (fun _ ↦ Classical.arbitrary A) Q)

/-- For $\gamma \ge 0$, `antiOptQBellmanOp` is monotone. -/
theorem antiOptQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (antiOptQBellmanOp P r γ) := fun _ _ hQ ↦ by
  simpa only [antiOptQBellmanOp_eq_neg_optQBellmanOp] using
    neg_le_neg (optQBellmanOp_mono P (-r) hγ₀ (neg_le_neg hQ))

/-- Constant-shift equivariance for `antiOptQBellmanOp`. -/
theorem antiOptQBellmanOp_add_const (γ : ℝ) (Q : S × A → ℝ) (c : ℝ) :
    antiOptQBellmanOp P r γ (Q + Function.const (S × A) c) =
      antiOptQBellmanOp P r γ Q + Function.const (S × A) (γ * c) := by
  rw [antiOptQBellmanOp_eq_neg_optQBellmanOp, show -(Q + Function.const (S × A) c) = -Q +
    Function.const (S × A) (-c) from by ext _; simp; ring, optQBellmanOp_add_const,
    antiOptQBellmanOp_eq_neg_optQBellmanOp]; ext _; simp; ring

/-- Supremum-norm Lipschitz bound for `antiOptQBellmanOp`. -/
theorem norm_antiOptQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖antiOptQBellmanOp P r γ Q₁ - antiOptQBellmanOp P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  simpa only [antiOptQBellmanOp_eq_neg_optQBellmanOp, neg_sub_neg, norm_sub_rev] using
    norm_optQBellmanOp_sub_le P (-r) hγ₀ (-Q₂) (-Q₁)

/-- For $\gamma \in [0, 1)$, `antiOptQBellmanOp P r γ` is a $\gamma$-contraction. -/
theorem contractingWith_antiOptQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (antiOptQBellmanOp P r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_antiOptQBellmanOp_sub_le P r hγ₀)

section AntiOptQValueSection
variable {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Unique anti-optimal action-value function for $\gamma \in [0, 1)$. -/
def antiOptQValue : S × A → ℝ :=
  (contractingWith_antiOptQBellmanOp P r hγ₀ hγ₁).fixedPoint (antiOptQBellmanOp P r γ)

lemma antiOptQValue_def : antiOptQValue P r hγ₀ hγ₁ =
    (contractingWith_antiOptQBellmanOp P r hγ₀ hγ₁).fixedPoint (antiOptQBellmanOp P r γ) := (rfl)

@[simp, grind =] theorem antiOptQBellmanOp_antiOptQValue :
    antiOptQBellmanOp P r γ (antiOptQValue P r hγ₀ hγ₁) = antiOptQValue P r hγ₀ hγ₁ :=
  (contractingWith_antiOptQBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

theorem antiOptQValue_unique {Q : S × A → ℝ} (hQ : antiOptQBellmanOp P r γ Q = Q) :
    Q = antiOptQValue P r hγ₀ hγ₁ :=
  (contractingWith_antiOptQBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hQ

/-- Negation duality linking `antiOptQValue` to `optQValue` on negated rewards. -/
theorem antiOptQValue_eq_neg_optQValue :
    antiOptQValue P r hγ₀ hγ₁ = -optQValue P (-r) hγ₀ hγ₁ :=
  (antiOptQValue_unique P r hγ₀ hγ₁ <| by
    rw [antiOptQBellmanOp_eq_neg_optQBellmanOp, neg_neg, optQBellmanOp_optQValue]).symm

theorem antiOptQValue_le_of_antiOptQBellmanOp_le {Q : S × A → ℝ}
    (hQ : antiOptQBellmanOp P r γ Q ≤ Q) : antiOptQValue P r hγ₀ hγ₁ ≤ Q :=
  antiOptQValue_eq_neg_optQValue P r hγ₀ hγ₁ ▸ neg_le.mp (le_optQValue_of_le_optQBellmanOp P (-r)
    hγ₀ hγ₁ (neg_le.mp (antiOptQBellmanOp_eq_neg_optQBellmanOp P r γ Q ▸ hQ)))

theorem le_antiOptQValue_of_le_antiOptQBellmanOp {Q : S × A → ℝ}
    (hQ : Q ≤ antiOptQBellmanOp P r γ Q) : Q ≤ antiOptQValue P r hγ₀ hγ₁ :=
  antiOptQValue_eq_neg_optQValue P r hγ₀ hγ₁ ▸ le_neg.mp (optQValue_le_of_optQBellmanOp_le P (-r)
    hγ₀ hγ₁ (le_neg.mp (antiOptQBellmanOp_eq_neg_optQBellmanOp P r γ Q ▸ hQ)))

/-- Exact $V$--$Q$ identity linking `antiOptQValue` to `antiOptValue`. -/
theorem antiOptQValue_eq_bellmanActionVal (sa : S × A) :
    antiOptQValue P r hγ₀ hγ₁ sa = bellmanActionVal P r γ (antiOptValue P r hγ₀ hγ₁) sa.1 sa.2 := by
  simp only [antiOptQValue_eq_neg_optQValue, antiOptValue_eq_neg_optValue, Pi.neg_apply,
    optQValue_eq_bellmanActionVal, bellmanActionVal_def, mul_neg, Finset.sum_neg_distrib]; ring

/-- Action-infimum identity linking `antiOptQValue` to `antiOptValue`. -/
theorem inf'_antiOptQValue_eq_antiOptValue (s : S) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ antiOptQValue P r hγ₀ hγ₁ (s, a)) =
      antiOptValue P r hγ₀ hγ₁ s := by
  simp_rw [antiOptQValue_eq_bellmanActionVal P r hγ₀ hγ₁ (s, _), ← antiOptBellmanOp_apply,
    antiOptBellmanOp_antiOptValue]

/-- Every randomized stationary policy satisfies `antiOptQValue ≤ randPolicyQValue`. -/
theorem antiOptQValue_le_randPolicyQValue (π : S → PMF A) :
    antiOptQValue P r hγ₀ hγ₁ ≤ randPolicyQValue P r hγ₀ hγ₁ π := fun sa ↦ by
  rw [antiOptQValue_eq_bellmanActionVal, randPolicyQValue_eq_bellmanActionVal]
  exact bellmanActionVal_mono P r hγ₀ (antiOptValue_le_randPolicyValue P r hγ₀ hγ₁ π) sa.1 sa.2

/-- Every deterministic stationary policy satisfies `antiOptQValue ≤ detPolicyQValue`. -/
theorem antiOptQValue_le_detPolicyQValue (d : S → A) :
    antiOptQValue P r hγ₀ hγ₁ ≤ detPolicyQValue P r hγ₀ hγ₁ d :=
  randPolicyQValue_pure P r hγ₀ hγ₁ d ▸ antiOptQValue_le_randPolicyQValue P r hγ₀ hγ₁ _

/-- `antiOptQValue` is bounded above by `optQValue`. -/
theorem antiOptQValue_le_optQValue : antiOptQValue P r hγ₀ hγ₁ ≤ optQValue P r hγ₀ hγ₁ :=
  (antiOptQValue_le_detPolicyQValue P r hγ₀ hγ₁ (fun _ ↦ Classical.arbitrary A)).trans
    (detPolicyQValue_le_optQValue P r hγ₀ hγ₁ (fun _ ↦ Classical.arbitrary A))
end AntiOptQValueSection
end AntiOptQBellman

/-! ### MDP Gauss--Seidel Specializations and `Fin 2` Witnesses -/

private def pmfStepLM {X Y : Type*} [Fintype Y] (K : X → PMF Y) (γ : ℝ) (φ : Y → X) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := γ * ∑ y : Y, (K x y).toReal * v (φ y)
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pmfStepLM_nonneg {X Y : Type*} [Fintype Y] (K : X → PMF Y) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (φ : Y → X) (v : X → ℝ) (hv : 0 ≤ v) : 0 ≤ pmfStepLM K γ φ v := fun _ ↦
  mul_nonneg hγ₀ (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hv (φ y)))

private lemma norm_pmfStepLM_le {X Y : Type*} [Fintype X] [Fintype Y] (K : X → PMF Y) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (φ : Y → X) (v : X → ℝ) : ‖pmfStepLM K γ φ v‖ ≤ γ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg v))).mpr fun x ↦ by
    rw [Real.norm_eq_abs, pmfStepLM, LinearMap.coe_mk, AddHom.coe_mk, abs_mul, abs_of_nonneg hγ₀]
    have hsum : ∑ y : Y, |(K x y).toReal * v (φ y)| ≤ ∑ y : Y, (K x y).toReal * ‖v‖ :=
      Finset.sum_le_sum fun y _ ↦ by
        simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using mul_le_mul_of_nonneg_left
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm v _) ENNReal.toReal_nonneg
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (hsum.trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]))) hγ₀

section BellmanGaussSeidel
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
variable {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Fixed point of `gaussSeidelSweep (optBellmanOp P r γ) order` equals `optValue`. -/
theorem gaussSeidelSweep_optBellmanOp_fixedPoint_eq [DecidableEq S] (order : List S)
    (hord : ∀ s : S, s ∈ order) : (contractingWith_gaussSeidelSweep hγ₀ hγ₁
      (norm_optBellmanOp_sub_le P r hγ₀) order hord).fixedPoint
        (gaussSeidelSweep (optBellmanOp P r γ) order) = optValue P r hγ₀ hγ₁ :=
  optValue_def P r hγ₀ hγ₁ ▸ gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁
    (norm_optBellmanOp_sub_le P r hγ₀) order hord (contractingWith_optBellmanOp P r hγ₀ hγ₁)

/-- Fixed point of `gaussSeidelSweep (antiOptBellmanOp P r γ) order` equals `antiOptValue`. -/
theorem gaussSeidelSweep_antiOptBellmanOp_fixedPoint_eq [DecidableEq S] (order : List S)
    (hord : ∀ s : S, s ∈ order) : (contractingWith_gaussSeidelSweep hγ₀ hγ₁
      (norm_antiOptBellmanOp_sub_le P r hγ₀) order hord).fixedPoint
        (gaussSeidelSweep (antiOptBellmanOp P r γ) order) = antiOptValue P r hγ₀ hγ₁ :=
  antiOptValue_def P r hγ₀ hγ₁ ▸ gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁
    (norm_antiOptBellmanOp_sub_le P r hγ₀) order hord (contractingWith_antiOptBellmanOp P r hγ₀ hγ₁)

/-- Fixed point of `gaussSeidelSweep (optQBellmanOp P r γ) order` equals `optQValue`. -/
theorem gaussSeidelSweep_optQBellmanOp_fixedPoint_eq [DecidableEq S] [DecidableEq A]
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) : (contractingWith_gaussSeidelSweep
      hγ₀ hγ₁ (norm_optQBellmanOp_sub_le P r hγ₀) order hord).fixedPoint
        (gaussSeidelSweep (optQBellmanOp P r γ) order) = optQValue P r hγ₀ hγ₁ :=
  optQValue_def P r hγ₀ hγ₁ ▸ gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁
    (norm_optQBellmanOp_sub_le P r hγ₀) order hord (contractingWith_optQBellmanOp P r hγ₀ hγ₁)

/-- Fixed point of `gaussSeidelSweep (antiOptQBellmanOp P r γ) order` equals `antiOptQValue`. -/
theorem gaussSeidelSweep_antiOptQBellmanOp_fixedPoint_eq [DecidableEq S] [DecidableEq A]
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) : (contractingWith_gaussSeidelSweep
      hγ₀ hγ₁ (norm_antiOptQBellmanOp_sub_le P r hγ₀) order hord).fixedPoint
        (gaussSeidelSweep (antiOptQBellmanOp P r γ) order) = antiOptQValue P r hγ₀ hγ₁ :=
  antiOptQValue_def P r hγ₀ hγ₁ ▸ gaussSeidelSweep_fixedPoint_eq hγ₀ hγ₁
    (norm_antiOptQBellmanOp_sub_le P r hγ₀) order hord
    (contractingWith_antiOptQBellmanOp P r hγ₀ hγ₁)

omit [Fintype A] [Nonempty A] in
private lemma bellmanActionVal_aff_comb (γ α : ℝ) (x x' w : S → ℝ) (s : S) (a : A) :
    bellmanActionVal P r γ x s a - (1 - α) * bellmanActionVal P r γ x' s a -
        α * bellmanActionVal P r γ w s a =
      γ * ∑ s' : S, (P s a s').toReal * (x s' - (1 - α) * x' s' - α * w s') := by
  simp only [bellmanActionVal_def]
  have hs : ∑ s' : S, (P s a s').toReal * (x s' - (1 - α) * x' s' - α * w s') =
      (∑ s' : S, (P s a s').toReal * x s') - (1 - α) * (∑ s' : S, (P s a s').toReal * x' s') -
        α * (∑ s' : S, (P s a s').toReal * w s') := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

private lemma aff_comb_le_of_eq_le {a b c a' b' c' α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (ha : a = a') (hb : b' ≤ b) (hc : c' ≤ c) :
    a - (1 - α) * b - α * c ≤ a' - (1 - α) * b' - α * c' := by
  have := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hα₁)
  have := mul_le_mul_of_nonneg_left hc hα₀; linarith

/-- Gauss--Seidel linear upper comparison specialization for `optBellmanOp` around `optValue`. -/
theorem exists_gaussSeidelLM_sub_le_optBellmanOp [DecidableEq S] (order : List S)
    (hord : ∀ s : S, s ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (u u' : S → ℝ) :
    ∃ L : (S → ℝ) →ₗ[ℝ] (S → ℝ), (∀ v : S → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ gaussSeidelSweep (optBellmanOp P r γ) order u -
        (1 - α) • gaussSeidelSweep (optBellmanOp P r γ) order u' - α • optValue P r hγ₀ hγ₁ ≤
        L (u - (1 - α) • u' - α • optValue P r hγ₀ hγ₁) := by
  refine exists_gaussSeidelLM_sub_le order hord hγ₀ hγ₁.le α u u' (optValue P r hγ₀ hγ₁)
    fun s x x' ↦ ?_
  let d := greedyPolicy P r γ x
  refine ⟨pmfStepLM (fun s' ↦ P s' (d s')) γ id, pmfStepLM_nonneg _ hγ₀ id,
    norm_pmfStepLM_le _ hγ₀ id, (aff_comb_le_of_eq_le hα₀ hα₁
      (by rw [optBellmanOp_apply, ← bellmanActionVal_greedyPolicy P r γ x s])
      (bellmanActionVal_le_optBellmanOp P r γ x' s (d s))
      (by simpa only [optBellmanOp_optValue] using
        bellmanActionVal_le_optBellmanOp P r γ (optValue P r hγ₀ hγ₁) s (d s))).trans_eq ?_⟩
  simpa only [pmfStepLM, LinearMap.coe_mk, AddHom.coe_mk, id_eq, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] using bellmanActionVal_aff_comb P r γ α x x' (optValue P r hγ₀ hγ₁) s (d s)

/-- Gauss--Seidel linear lower comparison for `antiOptBellmanOp` around `antiOptValue`. -/
theorem exists_gaussSeidelLM_le_sub_antiOptBellmanOp [DecidableEq S] (order : List S)
    (hord : ∀ s : S, s ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (u u' : S → ℝ) :
    ∃ L : (S → ℝ) →ₗ[ℝ] (S → ℝ), (∀ v : S → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ L (u - (1 - α) • u' - α • antiOptValue P r hγ₀ hγ₁) ≤
        gaussSeidelSweep (antiOptBellmanOp P r γ) order u -
          (1 - α) • gaussSeidelSweep (antiOptBellmanOp P r γ) order u' -
          α • antiOptValue P r hγ₀ hγ₁ :=
  exists_gaussSeidelLM_le_sub_of_neg (antiOptBellmanOp_eq_neg_optBellmanOp P r γ) order
    (exists_gaussSeidelLM_sub_le_optBellmanOp P (-r) hγ₀ hγ₁ order hord hα₀ hα₁ (-u) (-u'))
    (by rw [antiOptValue_eq_neg_optValue, neg_neg])

/-- Gauss--Seidel linear upper comparison specialization for `optQBellmanOp` around `optQValue`. -/
theorem exists_gaussSeidelLM_sub_le_optQBellmanOp [DecidableEq S] [DecidableEq A]
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (u u' : S × A → ℝ) : ∃ L : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ), (∀ v : S × A → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S × A → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ gaussSeidelSweep (optQBellmanOp P r γ) order u -
        (1 - α) • gaussSeidelSweep (optQBellmanOp P r γ) order u' - α • optQValue P r hγ₀ hγ₁ ≤
        L (u - (1 - α) • u' - α • optQValue P r hγ₀ hγ₁) := by
  refine exists_gaussSeidelLM_sub_le order hord hγ₀ hγ₁.le α u u' (optQValue P r hγ₀ hγ₁)
    fun sa x x' ↦ ?_
  let d := greedyDetQPolicy x
  refine ⟨pmfStepLM (fun p ↦ P p.1 p.2) γ (fun s' ↦ (s', d s')), pmfStepLM_nonneg _ hγ₀ _,
    norm_pmfStepLM_le _ hγ₀ _, (aff_comb_le_of_eq_le hα₀ hα₁
      (by rw [← policyQBellmanOp_eq_optQBellmanOp_of_isGreedyDetQPolicy P r γ
        (isGreedyDetQPolicy_greedyDetQPolicy x)])
      (policyQBellmanOp_le_optQBellmanOp P r hγ₀ d x' sa)
      (by simpa only [optQBellmanOp_optQValue] using
        policyQBellmanOp_le_optQBellmanOp P r hγ₀ d (optQValue P r hγ₀ hγ₁) sa)).trans_eq ?_⟩
  simp only [policyQBellmanOp_apply, pmfStepLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  exact bellmanActionVal_aff_comb P r γ α (fun s' ↦ x (s', d s')) (fun s' ↦ x' (s', d s'))
    (fun s' ↦ optQValue P r hγ₀ hγ₁ (s', d s')) sa.1 sa.2

/-- Gauss--Seidel linear lower comparison for `antiOptQBellmanOp` around `antiOptQValue`. -/
theorem exists_gaussSeidelLM_le_sub_antiOptQBellmanOp [DecidableEq S] [DecidableEq A]
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (u u' : S × A → ℝ) : ∃ L : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ), (∀ v : S × A → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S × A → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧ L (u - (1 - α) • u' - α • antiOptQValue P r hγ₀ hγ₁) ≤
        gaussSeidelSweep (antiOptQBellmanOp P r γ) order u -
          (1 - α) • gaussSeidelSweep (antiOptQBellmanOp P r γ) order u' -
          α • antiOptQValue P r hγ₀ hγ₁ :=
  exists_gaussSeidelLM_le_sub_of_neg (antiOptQBellmanOp_eq_neg_optQBellmanOp P r γ) order
    (exists_gaussSeidelLM_sub_le_optQBellmanOp P (-r) hγ₀ hγ₁ order hord hα₀ hα₁ (-u) (-u'))
    (by rw [antiOptQValue_eq_neg_optQValue, neg_neg])
end BellmanGaussSeidel

section FinTwoWitnesses
private lemma indicator_fin_two_norm : ‖(fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0)‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun s ↦ by fin_cases s <;> simp)
    (by simpa using norm_le_pi_norm (fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0) 1)

/-- Positive witness on `Fin 2`: `gaussSeidelFin (optBellmanOp P r (1 / 2))` strictly differs
from synchronous `optBellmanOp P r (1 / 2)` while sharing the fixed point `optValue`. -/
theorem exists_gaussSeidelFin_ne_optBellmanOp_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (v₀ : Fin 2 → ℝ),
      gaussSeidelFin (optBellmanOp P r (1 / 2)) v₀ ≠ optBellmanOp P r (1 / 2) v₀ ∧
      (contractingWith_gaussSeidelFin (γ := 1 / 2) (by norm_num) (by norm_num)
        (norm_optBellmanOp_sub_le P r (by norm_num : (0 : ℝ) ≤ 1 / 2))).fixedPoint
          (gaussSeidelFin (optBellmanOp P r (1 / 2))) =
        optValue P r (γ := 1 / 2) (by norm_num) (by norm_num) := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let r : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  refine ⟨P, r, 0, fun heq ↦ ?_, optValue_def P r _ _ ▸ gaussSeidelFin_fixedPoint_eq (by norm_num)
    (by norm_num) (norm_optBellmanOp_sub_le P r (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (contractingWith_optBellmanOp P r (by norm_num) (by norm_num))⟩
  have hgs : gaussSeidelFin (optBellmanOp P r (1 / 2)) 0 1 = 3 / 2 := by
    simp [gaussSeidelFin, List.finRange_succ, gaussSeidelStep_apply, optBellmanOp_apply,
      bellmanActionVal_def, P, r, Fin.univ_succ, PMF.pure_apply]; norm_num
  have hjac : optBellmanOp P r (1 / 2) 0 1 = 1 := by
    simp [optBellmanOp_apply, bellmanActionVal_def, P, r, Fin.univ_succ]
  linarith [congr_fun heq 1]

/-- Nontrivial separation witness on `Fin 2`: `antiOptValue < optValue` and
`antiOptQValue < optQValue`. -/
theorem exists_antiOptValue_lt_optValue_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ),
      antiOptValue P r (γ := 1 / 2) (by norm_num) (by norm_num) 0 <
        optValue P r (γ := 1 / 2) (by norm_num) (by norm_num) 0 ∧
      antiOptQValue P r (γ := 1 / 2) (by norm_num) (by norm_num) (0, 0) <
        optQValue P r (γ := 1 / 2) (by norm_num) (by norm_num) (0, 0) := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let r : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  have hanti : (0 : Fin 2 → ℝ) = antiOptValue P r (γ := 1 / 2) (by norm_num) (by norm_num) :=
    antiOptValue_unique P r (by norm_num) (by norm_num) (by ext s; simp [antiOptBellmanOp_apply,
      bellmanActionVal_def, P, r, Fin.univ_succ])
  have hopt : (fun _ : Fin 2 ↦ (2 : ℝ)) = optValue P r (γ := 1 / 2) (by norm_num)
      (by norm_num) := optValue_unique P r (by norm_num) (by norm_num) (by ext s; simp
    [optBellmanOp_apply, bellmanActionVal_def, P, r, Fin.univ_succ, PMF.pure_apply]; norm_num)
  refine ⟨P, r, by rw [← hanti, ← hopt]; norm_num, ?_⟩
  rw [antiOptQValue_eq_bellmanActionVal, optQValue_eq_bellmanActionVal, ← hanti, ← hopt]
  simp [bellmanActionVal_def, P, r, PMF.pure_apply]

/-- Sharpness witness on `Fin 2`: omitting state `1` from the sweep list breaks the
`γ`-contraction inequality for `optBellmanOp`. -/
theorem exists_not_norm_gaussSeidelSweep_sub_le_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ) (x y : Fin 2 → ℝ),
      (1 / 2 : ℝ) * ‖x - y‖ < ‖gaussSeidelSweep (optBellmanOp P r (1 / 2)) [0] x -
        gaussSeidelSweep (optBellmanOp P r (1 / 2)) [0] y‖ := by
  let P₀ : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let x : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 else 0
  refine ⟨P₀, 0, x, 0, ?_⟩
  have hxy : ‖x - (0 : Fin 2 → ℝ)‖ = 1 := by rw [sub_zero]; exact indicator_fin_two_norm
  have h1 : ‖(gaussSeidelSweep (optBellmanOp P₀ 0 (1 / 2)) [0] x -
      gaussSeidelSweep (optBellmanOp P₀ 0 (1 / 2)) [0] 0) 1‖ = 1 := by simp [x]
  linarith [h1 ▸ norm_le_pi_norm (gaussSeidelSweep (optBellmanOp P₀ 0 (1 / 2)) [0] x -
    gaussSeidelSweep (optBellmanOp P₀ 0 (1 / 2)) [0] 0) 1]

/-- Sharpness witness on `Fin 2`: omitting coordinate `1` from `gaussSeidelLM` breaks the
operator norm bound `‖gaussSeidelLM ops v‖ ≤ (1 / 2) * ‖v‖`. -/
theorem exists_not_norm_gaussSeidelLM_le_fin_two :
    ∃ (ops : List (Fin 2 × ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) (v : Fin 2 → ℝ),
      (∀ p ∈ ops, ∀ u : Fin 2 → ℝ, ‖p.2 u‖ ≤ (1 / 2 : ℝ) * ‖u‖) ∧
      (1 / 2 : ℝ) * ‖v‖ < ‖gaussSeidelLM ops v‖ := by
  let v : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 else 0
  refine ⟨[(0, 0)], v, fun p hp u ↦ by simp only [List.mem_singleton] at hp; subst hp; simp, ?_⟩
  have hv : ‖v‖ = 1 := indicator_fin_two_norm
  linarith [norm_le_pi_norm (gaussSeidelLM [(0, 0)] v) 1,
    show ‖gaussSeidelLM [(0, 0)] v 1‖ = 1 by simp [gaussSeidelLM_def, v]]
end FinTwoWitnesses

end ProbabilityTheory
end
end

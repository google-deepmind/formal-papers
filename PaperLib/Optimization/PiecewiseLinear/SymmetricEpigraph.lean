module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.Lattice

/-!
# Symmetric Absolute-Value Piecewise-Linear Functions and Epigraph KKT Exactness

Reusable convex-optimization and mixed-integer linear programming (MILP) infrastructure for
even (symmetric) quadratic and piecewise-linear functions of `|f|`, breakpoint-continuous
`K`-segment envelopes, symmetric two-inequality and multi-segment linear epigraph KKT exactness
under positive prices, and Big-$M$ directional flow decompositions reusing `Optimization.IsBinary`.

## Main declarations

- **Symmetric quadratic and linear absolute-value functions**: `Optimization.quadAbs`,
  `Optimization.quadAbs_def`, `Optimization.quadAbs_neg`, `Optimization.quadAbs_zero`,
  `Optimization.quadAbs_nonneg`, `Optimization.monotoneOn_quadAbs_Ici`,
  `Optimization.convexOn_quadAbs`, `Optimization.linearAbs`, `Optimization.linearAbs_def`,
  `Optimization.linearAbs_neg`, `Optimization.linearAbs_zero`, `Optimization.linearAbs_eq_max`,
  `Optimization.monotoneOn_linearAbs_Ici`, `Optimization.convexOn_linearAbs`,
  `Optimization.continuous_linearAbs`, `Optimization.quadAbs_ge_tangent`,
  `Optimization.quadAbs_eq_tangent_of_abs_eq`, `Optimization.quadAbs_le_secant`,
  `Optimization.quadAbs_eq_secant_of_abs_eq_left`,
  `Optimization.quadAbs_eq_secant_of_abs_eq_right`.
- **General `K`-segment symmetric piecewise-linear envelopes**: `Optimization.symmPwlMax`,
  `Optimization.symmPwlMax_def`, `Optimization.symmPwlMax_neg`, `Optimization.le_symmPwlMax`,
  `Optimization.symmPwlMax_le_iff`, `Optimization.exists_symmPwlMax_eq`,
  `Optimization.symmPwlMax_le_iff_signed`, `Optimization.convexOn_symmPwlMax`,
  `Optimization.monotoneOn_symmPwlMax_Ici`, `Optimization.continuous_symmPwlMax`,
  `Optimization.affineAbs_le_of_breakpoints`, `Optimization.symmPwlMax_eq_of_breakpoints`.
- **Symmetric linear and multi-segment epigraph KKT exactness**:
  `Optimization.IsSymmLinearEpigraph`, `Optimization.isSymmLinearEpigraph_def`,
  `Optimization.isSymmLinearEpigraph_iff`,
  `Optimization.isSymmLinearEpigraph_iff_linearAbs_le`,
  `Optimization.isSymmLinearEpigraph_linearAbs`,
  `Optimization.isSymmLinearEpigraph_neg_flow`, `Optimization.convex_isSymmLinearEpigraph`,
  `Optimization.IsSymmLinearEpigraphKKT`, `Optimization.isSymmLinearEpigraphKKT_def`,
  `Optimization.isSymmLinearEpigraphKKT_iff`,
  `Optimization.IsSymmLinearEpigraphKKT.eq_linearAbs_of_pos`,
  `Optimization.IsSymmLinearEpigraphKKT.eq_pos_branch_of_pos_flow`,
  `Optimization.IsSymmLinearEpigraphKKT.eq_neg_branch_of_neg_flow`,
  `Optimization.IsSymmLinearEpigraphKKT.not_of_neg_price`,
  `Optimization.IsSymmPwlEpigraph`, `Optimization.isSymmPwlEpigraph_def`,
  `Optimization.isSymmPwlEpigraph_iff`,
  `Optimization.isSymmPwlEpigraph_iff_symmPwlMax_le`,
  `Optimization.isSymmPwlEpigraph_symmPwlMax`, `Optimization.isSymmPwlEpigraph_neg_flow`,
  `Optimization.convex_isSymmPwlEpigraph`, `Optimization.IsSymmPwlEpigraphKKT`,
  `Optimization.isSymmPwlEpigraphKKT_def`, `Optimization.isSymmPwlEpigraphKKT_iff`,
  `Optimization.IsSymmPwlEpigraphKKT.eq_symmPwlMax_of_pos`,
  `Optimization.IsSymmPwlEpigraphKKT.not_of_neg_price`.
- **Big-$M$ directional flow decomposition**: `Optimization.IsDirectionalSplit`,
  `Optimization.isDirectionalSplit_def`, `Optimization.isDirectionalSplit_iff`,
  `Optimization.IsDirectionalSplit.mul_eq_zero`, `Optimization.IsDirectionalSplit.add_eq_abs`,
  `Optimization.IsDirectionalSplit.eq_max_zero`, `Optimization.exists_isDirectionalSplit_iff`.
-/

public section

namespace Optimization

/-! ### Symmetric quadratic and linear absolute-value functions -/

section QuadAndLinearAbs

/-- Symmetric quadratic function of `|f|`, defined by `a * |f| ^ 2 + b * |f| + c`. -/
@[expose]
def quadAbs (a b c f : ℝ) : ℝ := a * |f| ^ 2 + b * |f| + c

/-- Definitional unfolding lemma for `quadAbs`. -/
theorem quadAbs_def (a b c f : ℝ) : quadAbs a b c f = a * |f| ^ 2 + b * |f| + c := rfl

/-- Evenness of `quadAbs` under sign reversal of the flow argument. -/
@[simp, grind =]
theorem quadAbs_neg (a b c f : ℝ) : quadAbs a b c (-f) = quadAbs a b c f := by simp [quadAbs]

/-- Value of `quadAbs` at zero. -/
@[simp, grind =]
theorem quadAbs_zero (a b c : ℝ) : quadAbs a b c 0 = c := by simp [quadAbs]

/-- Nonnegativity of `quadAbs` when all coefficients `a`, `b`, `c` are nonnegative. -/
theorem quadAbs_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (f : ℝ) :
    0 ≤ quadAbs a b c f := by
  rw [quadAbs]
  linarith [mul_nonneg ha (sq_nonneg |f|), mul_nonneg hb (abs_nonneg f)]

/-- Monotonicity of `quadAbs a b c` on `[0, ∞)` when `0 ≤ a` and `0 ≤ b`. -/
theorem monotoneOn_quadAbs_Ici {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    MonotoneOn (quadAbs a b c) (Set.Ici 0) := by
  intro f₁ hf₁ f₂ hf₂ hle
  have hf₁' : 0 ≤ f₁ := Set.mem_Ici.mp hf₁
  have hf₂' : 0 ≤ f₂ := Set.mem_Ici.mp hf₂
  rw [quadAbs, quadAbs, abs_of_nonneg hf₁', abs_of_nonneg hf₂']
  have hsq : f₁ ^ 2 ≤ f₂ ^ 2 := sq_le_sq' (by linarith) hle
  linarith [mul_le_mul_of_nonneg_left hsq ha, mul_le_mul_of_nonneg_left hle hb]

/-- Symmetric affine function of `|f|`, defined by `α * |f| + β`. -/
@[expose]
def linearAbs (α β f : ℝ) : ℝ := α * |f| + β

/-- Definitional unfolding lemma for `linearAbs`. -/
theorem linearAbs_def (α β f : ℝ) : linearAbs α β f = α * |f| + β := rfl

/-- Evenness of `linearAbs` under sign reversal of the flow argument. -/
@[simp, grind =]
theorem linearAbs_neg (α β f : ℝ) : linearAbs α β (-f) = linearAbs α β f := by simp [linearAbs]

/-- Value of `linearAbs` at zero. -/
@[simp, grind =]
theorem linearAbs_zero (α β : ℝ) : linearAbs α β 0 = β := by simp [linearAbs]

/-- Two-branch maximum representation of `linearAbs α β f` when `0 ≤ α`. -/
theorem linearAbs_eq_max {α : ℝ} (hα : 0 ≤ α) (β f : ℝ) :
    linearAbs α β f = max (α * f + β) (-α * f + β) := by
  rw [linearAbs]
  rcases le_total 0 f with hf | hf
  · rw [abs_of_nonneg hf, max_eq_left]; nlinarith
  · rw [abs_of_nonpos hf, max_eq_right] <;> nlinarith

/-- Monotonicity of `linearAbs α β` on `[0, ∞)` when `0 ≤ α`. -/
theorem monotoneOn_linearAbs_Ici {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    MonotoneOn (linearAbs α β) (Set.Ici 0) := by
  intro f₁ hf₁ f₂ hf₂ hle
  rw [linearAbs, linearAbs, abs_of_nonneg hf₁, abs_of_nonneg hf₂]
  linarith [mul_le_mul_of_nonneg_left hle hα]

/-- Global convexity of `linearAbs α β` on `Set.univ` when `0 ≤ α`. -/
theorem convexOn_linearAbs {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ConvexOn ℝ Set.univ (linearAbs α β) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [linearAbs, smul_eq_mul]
  have habs : |s * x + t * y| ≤ s * |x| + t * |y| := by
    calc |s * x + t * y| ≤ |s * x| + |t * y| := abs_add_le _ _
      _ = |s| * |x| + |t| * |y| := by rw [abs_mul, abs_mul]
      _ = s * |x| + t * |y| := by rw [abs_of_nonneg hs, abs_of_nonneg ht]
  have hmul : α * |s * x + t * y| ≤ α * (s * |x| + t * |y|) :=
    mul_le_mul_of_nonneg_left habs hα
  have hβ : β = s * β + t * β := by
    calc β = (s + t) * β := by rw [hst, one_mul]
      _ = s * β + t * β := by ring
  linarith

/-- Continuity of `linearAbs α β` on `ℝ`. -/
theorem continuous_linearAbs (α β : ℝ) : Continuous (linearAbs α β) := by
  have hfun : linearAbs α β = fun f : ℝ ↦ α * |f| + β := rfl
  rw [hfun]; fun_prop

/-- Global convexity of `quadAbs a b c` on `Set.univ` when `0 ≤ a` and `0 ≤ b`. -/
theorem convexOn_quadAbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    ConvexOn ℝ Set.univ (quadAbs a b c) := by
  have hfun : quadAbs a b c = (fun f : ℝ ↦ a • (f ^ 2)) + linearAbs b c := by
    funext f; simp only [Pi.add_apply, quadAbs, linearAbs, sq_abs, smul_eq_mul]; ring
  rw [hfun]
  exact ((Even.convexOn_pow (by decide : Even 2)).smul ha).add (convexOn_linearAbs hb c)

/-- Global tangent lower bound for `quadAbs a b c` at radius `f₀` when `0 ≤ a`. -/
theorem quadAbs_ge_tangent {a : ℝ} (ha : 0 ≤ a) (b c f₀ f : ℝ) :
    (2 * a * f₀ + b) * |f| + (c - a * f₀ ^ 2) ≤ quadAbs a b c f := by
  rw [quadAbs]; linarith [mul_nonneg ha (sq_nonneg (|f| - f₀))]

/-- Exact agreement of `quadAbs a b c` with its tangent line when `|f| = f₀`. -/
theorem quadAbs_eq_tangent_of_abs_eq (a b c f₀ f : ℝ) (hf : |f| = f₀) :
    (2 * a * f₀ + b) * |f| + (c - a * f₀ ^ 2) = quadAbs a b c f := by
  rw [quadAbs, hf]; ring

/-- Secant upper bound for `quadAbs a b c` on `[f₁, f₂]` when `0 ≤ a` and `f₁ ≤ |f| ≤ f₂`. -/
theorem quadAbs_le_secant {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) {f₁ f₂ f : ℝ}
    (h1 : f₁ ≤ |f|) (h2 : |f| ≤ f₂) :
    quadAbs a b c f ≤ (a * (f₁ + f₂) + b) * |f| + (c - a * f₁ * f₂) := by
  rw [quadAbs]
  linarith [mul_nonneg ha (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

/-- Exact agreement of `quadAbs a b c` with its secant line at the left endpoint `|f| = f₁`. -/
theorem quadAbs_eq_secant_of_abs_eq_left (a b c f₁ f₂ f : ℝ) (hf : |f| = f₁) :
    quadAbs a b c f = (a * (f₁ + f₂) + b) * |f| + (c - a * f₁ * f₂) := by
  rw [quadAbs, hf]; ring

/-- Exact agreement of `quadAbs a b c` with its secant line at the right endpoint `|f| = f₂`. -/
theorem quadAbs_eq_secant_of_abs_eq_right (a b c f₁ f₂ f : ℝ) (hf : |f| = f₂) :
    quadAbs a b c f = (a * (f₁ + f₂) + b) * |f| + (c - a * f₁ * f₂) := by
  rw [quadAbs, hf]; ring

end QuadAndLinearAbs

/-! ### General `K`-segment symmetric piecewise-linear envelopes -/

section SymmPwlMax

/-- General `(K + 1)`-segment symmetric piecewise-linear function of `|f|`, defined as the
pointwise maximum `max_{k : Fin (K + 1)} (α k * |f| + β k)`. -/
@[expose]
def symmPwlMax {K : ℕ} (α β : Fin (K + 1) → ℝ) (f : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ α k * |f| + β k)

/-- Definitional unfolding lemma for `symmPwlMax`. -/
theorem symmPwlMax_def {K : ℕ} (α β : Fin (K + 1) → ℝ) (f : ℝ) :
    symmPwlMax α β f = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ α k * |f| + β k) :=
  rfl

/-- Evenness of `symmPwlMax` under sign reversal of the flow argument. -/
@[simp, grind =]
theorem symmPwlMax_neg {K : ℕ} (α β : Fin (K + 1) → ℝ) (f : ℝ) :
    symmPwlMax α β (-f) = symmPwlMax α β f := by
  simp [symmPwlMax]

/-- Every segment `k` lower-bounds `symmPwlMax α β f`. -/
theorem le_symmPwlMax {K : ℕ} (α β : Fin (K + 1) → ℝ) (f : ℝ) (k : Fin (K + 1)) :
    α k * |f| + β k ≤ symmPwlMax α β f :=
  Finset.le_sup' (fun j ↦ α j * |f| + β j) (Finset.mem_univ k)

/-- Upper-bound characterization of `symmPwlMax α β f`. -/
theorem symmPwlMax_le_iff {K : ℕ} (α β : Fin (K + 1) → ℝ) (f x : ℝ) :
    symmPwlMax α β f ≤ x ↔ ∀ k : Fin (K + 1), α k * |f| + β k ≤ x := by
  rw [symmPwlMax, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Attainment: `symmPwlMax α β f` equals `α k * |f| + β k` for some segment index `k`. -/
theorem exists_symmPwlMax_eq {K : ℕ} (α β : Fin (K + 1) → ℝ) (f : ℝ) :
    ∃ k : Fin (K + 1), symmPwlMax α β f = α k * |f| + β k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ α j * |f| + β j)
  exact ⟨k, hk⟩

/-- Signed linear inequality characterization of `symmPwlMax α β f ≤ x` when all slopes `α k` are
nonnegative: `symmPwlMax α β f ≤ x ↔ ∀ k, α k * f + β k ≤ x ∧ -α k * f + β k ≤ x`. -/
theorem symmPwlMax_le_iff_signed {K : ℕ} {α : Fin (K + 1) → ℝ} (hα : ∀ k, 0 ≤ α k)
    (β : Fin (K + 1) → ℝ) (f x : ℝ) :
    symmPwlMax α β f ≤ x ↔ ∀ k : Fin (K + 1), α k * f + β k ≤ x ∧ -α k * f + β k ≤ x := by
  rw [symmPwlMax_le_iff]
  refine forall_congr' fun k ↦ ?_
  have hmax : α k * |f| + β k = max (α k * f + β k) (-α k * f + β k) :=
    linearAbs_eq_max (hα k) (β k) f
  rw [hmax, max_le_iff]

/-- Global convexity of `symmPwlMax α β` on `Set.univ` when all slopes `α k` are nonnegative. -/
theorem convexOn_symmPwlMax {K : ℕ} {α : Fin (K + 1) → ℝ} (hα : ∀ k, 0 ≤ α k)
    (β : Fin (K + 1) → ℝ) :
    ConvexOn ℝ Set.univ (symmPwlMax α β) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [symmPwlMax_le_iff]
  intro k
  have hconv := (convexOn_linearAbs (hα k) (β k)).2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
  simp only [linearAbs, smul_eq_mul] at hconv
  have hkx := le_symmPwlMax α β x k
  have hky := le_symmPwlMax α β y k
  have hcomb : s * (α k * |x| + β k) + t * (α k * |y| + β k) ≤
      s * symmPwlMax α β x + t * symmPwlMax α β y :=
    add_le_add (mul_le_mul_of_nonneg_left hkx hs) (mul_le_mul_of_nonneg_left hky ht)
  exact le_trans hconv hcomb

/-- Monotonicity of `symmPwlMax α β` on `[0, ∞)` when all slopes `α k` are nonnegative. -/
theorem monotoneOn_symmPwlMax_Ici {K : ℕ} {α : Fin (K + 1) → ℝ} (hα : ∀ k, 0 ≤ α k)
    (β : Fin (K + 1) → ℝ) :
    MonotoneOn (symmPwlMax α β) (Set.Ici 0) := by
  intro f₁ hf₁ f₂ hf₂ hle
  rw [symmPwlMax_le_iff]
  intro k
  have hstep : α k * |f₁| + β k ≤ α k * |f₂| + β k :=
    monotoneOn_linearAbs_Ici (hα k) (β k) hf₁ hf₂ hle
  exact le_trans hstep (le_symmPwlMax α β f₂ k)

/-- Continuity of `symmPwlMax α β` on `ℝ` for arbitrary slopes `α` and intercepts `β`. -/
theorem continuous_symmPwlMax {K : ℕ} (α β : Fin (K + 1) → ℝ) :
    Continuous (symmPwlMax α β) := by
  classical
  have hgen : ∀ (s : Finset (Fin (K + 1))) (hs : s.Nonempty),
      Continuous (fun f : ℝ ↦ s.sup' hs (fun k ↦ α k * |f| + β k)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a t hat ih =>
      by_cases ht : t.Nonempty
      · have hfun : (fun f : ℝ ↦ (insert a t).sup' hs (fun k ↦ α k * |f| + β k)) =
            fun f : ℝ ↦ max (α a * |f| + β a) (t.sup' ht (fun k ↦ α k * |f| + β k)) := by
          funext f
          exact Finset.sup'_insert ht (fun k ↦ α k * |f| + β k)
        rw [hfun]
        exact (continuous_linearAbs (α a) (β a)).max (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        have hfun : (fun f : ℝ ↦ (insert a (∅ : Finset (Fin (K + 1)))).sup' hs
            (fun k ↦ α k * |f| + β k)) = fun f : ℝ ↦ α a * |f| + β a := by
          funext f
          exact Finset.sup'_singleton (fun k ↦ α k * |f| + β k)
        rw [hfun]
        exact continuous_linearAbs (α a) (β a)
  exact hgen Finset.univ Finset.univ_nonempty

private lemma affine_step_right {K : ℕ} {x : Fin (K + 2) → ℝ} {α β : Fin (K + 1) → ℝ}
    (hα : Monotone α)
    (hcont : ∀ i : Fin K,
      α i.castSucc * x i.succ.castSucc + β i.castSucc =
        α i.succ * x i.succ.castSucc + β i.succ)
    (i : Fin K) {r : ℝ} (hr : r ≤ x i.succ.castSucc) :
    α i.succ * r + β i.succ ≤ α i.castSucc * r + β i.castSucc := by
  have hslope : α i.castSucc ≤ α i.succ := hα (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
  have hmul : 0 ≤ (α i.succ - α i.castSucc) * (x i.succ.castSucc - r) :=
    mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hr)
  linarith [hcont i]

private lemma affine_step_left {K : ℕ} {x : Fin (K + 2) → ℝ} {α β : Fin (K + 1) → ℝ}
    (hα : Monotone α)
    (hcont : ∀ i : Fin K,
      α i.castSucc * x i.succ.castSucc + β i.castSucc =
        α i.succ * x i.succ.castSucc + β i.succ)
    (i : Fin K) {r : ℝ} (hr : x i.succ.castSucc ≤ r) :
    α i.castSucc * r + β i.castSucc ≤ α i.succ * r + β i.succ := by
  have hslope : α i.castSucc ≤ α i.succ := hα (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
  have hmul : 0 ≤ (α i.succ - α i.castSucc) * (r - x i.succ.castSucc) :=
    mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hr)
  linarith [hcont i]

private lemma affine_chain_right {K : ℕ} {x : Fin (K + 2) → ℝ} {α β : Fin (K + 1) → ℝ}
    (hx : Monotone x) (hα : Monotone α)
    (hcont : ∀ i : Fin K,
      α i.castSucc * x i.succ.castSucc + β i.castSucc =
        α i.succ * x i.succ.castSucc + β i.succ)
    {k : Fin (K + 1)} {r : ℝ} (hr : r ≤ x k.succ) :
    ∀ {j : Fin (K + 1)}, k ≤ j → α j * r + β j ≤ α k * r + β k := by
  intro j hkj
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = k.val + d :=
    Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hkj)
  induction d generalizing j with
  | zero =>
    have hjk : j = k := Fin.ext (by omega)
    rw [hjk]
  | succ d ih =>
    have hj_lt : k.val + d < K := by omega
    let i : Fin K := ⟨k.val + d, hj_lt⟩
    have hj_eq : j = i.succ := Fin.ext (by simp [i]; omega)
    have hki : k ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (by simp [i])
    have hx_le : x k.succ ≤ x i.succ.castSucc :=
      hx (Fin.le_iff_val_le_val.mpr (by simp [i]))
    have hstep := affine_step_right hα hcont i (le_trans hr hx_le)
    have hprev := ih hki (by simp [i])
    rw [hj_eq]
    exact le_trans hstep hprev

private lemma affine_chain_left {K : ℕ} {x : Fin (K + 2) → ℝ} {α β : Fin (K + 1) → ℝ}
    (hx : Monotone x) (hα : Monotone α)
    (hcont : ∀ i : Fin K,
      α i.castSucc * x i.succ.castSucc + β i.castSucc =
        α i.succ * x i.succ.castSucc + β i.succ)
    {k : Fin (K + 1)} {r : ℝ} (hr : x k.castSucc ≤ r) :
    ∀ {j : Fin (K + 1)}, j ≤ k → α j * r + β j ≤ α k * r + β k := by
  intro j hjk
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k.val = j.val + d :=
    Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hjk)
  induction d generalizing j with
  | zero =>
    have hjeq : j = k := Fin.ext (by omega)
    rw [hjeq]
  | succ d ih =>
    have hj_lt : j.val < K := by omega
    let i : Fin K := ⟨j.val, hj_lt⟩
    have hj_eq : j = i.castSucc := Fin.ext (by simp [i])
    have hik : i.succ ≤ k := Fin.le_iff_val_le_val.mpr (by simp [i]; omega)
    have hx_le : x i.succ.castSucc ≤ x k.castSucc :=
      hx (Fin.le_iff_val_le_val.mpr (by simp [i]; omega))
    have hstep := affine_step_left hα hcont i (le_trans hx_le hr)
    have hnext := ih hik (by simp [i]; omega)
    rw [hj_eq]
    exact le_trans hstep hnext

/-- Active-segment dominance for a breakpoint-continuous family of affine functions with
nondecreasing breakpoints `x` and nondecreasing slopes `α`: whenever
`x k.castSucc ≤ |f| ≤ x k.succ`, every segment `j : Fin (K + 1)` is bounded above by segment `k`. -/
theorem affineAbs_le_of_breakpoints {K : ℕ} {x : Fin (K + 2) → ℝ} {α β : Fin (K + 1) → ℝ}
    (hx : Monotone x) (hα : Monotone α)
    (hcont : ∀ i : Fin K,
      α i.castSucc * x i.succ.castSucc + β i.castSucc =
        α i.succ * x i.succ.castSucc + β i.succ)
    {k : Fin (K + 1)} {f : ℝ} (hlo : x k.castSucc ≤ |f|) (hhi : |f| ≤ x k.succ)
    (j : Fin (K + 1)) :
    α j * |f| + β j ≤ α k * |f| + β k := by
  rcases le_total j k with hjk | hkj
  · exact affine_chain_left hx hα hcont hlo hjk
  · exact affine_chain_right hx hα hcont hhi hkj

/-- General `K`-segment active-interval equivalence: for nondecreasing breakpoints `x`,
nondecreasing slopes `α`, and breakpoint-continuous intercepts `β`, whenever
`x k.castSucc ≤ |f| ≤ x k.succ`, the global maximum `symmPwlMax α β f` coincides with segment `k`,
`α k * |f| + β k`. -/
theorem symmPwlMax_eq_of_breakpoints {K : ℕ} {x : Fin (K + 2) → ℝ} {α β : Fin (K + 1) → ℝ}
    (hx : Monotone x) (hα : Monotone α)
    (hcont : ∀ i : Fin K,
      α i.castSucc * x i.succ.castSucc + β i.castSucc =
        α i.succ * x i.succ.castSucc + β i.succ)
    {k : Fin (K + 1)} {f : ℝ} (hlo : x k.castSucc ≤ |f|) (hhi : |f| ≤ x k.succ) :
    symmPwlMax α β f = α k * |f| + β k :=
  le_antisymm
    ((symmPwlMax_le_iff α β f _).mpr (affineAbs_le_of_breakpoints hx hα hcont hlo hhi))
    (le_symmPwlMax α β f k)

end SymmPwlMax

/-! ### Symmetric two-inequality and multi-segment epigraph KKT exactness -/

section SymmEpigraphKKT

/-- Two-inequality symmetric linear epigraph predicate: `α * f + β ≤ y` and `-α * f + β ≤ y`. -/
@[expose]
def IsSymmLinearEpigraph (α β f y : ℝ) : Prop :=
  α * f + β ≤ y ∧ -α * f + β ≤ y

theorem isSymmLinearEpigraph_def (α β f y : ℝ) :
    IsSymmLinearEpigraph α β f y = (α * f + β ≤ y ∧ -α * f + β ≤ y) := rfl

theorem isSymmLinearEpigraph_iff (α β f y : ℝ) :
    IsSymmLinearEpigraph α β f y ↔ α * f + β ≤ y ∧ -α * f + β ≤ y := Iff.rfl

/-- Equivalence between the two-inequality epigraph system and `linearAbs α β f ≤ y` when `0 ≤ α`.
-/
theorem isSymmLinearEpigraph_iff_linearAbs_le {α : ℝ} (hα : 0 ≤ α) (β f y : ℝ) :
    IsSymmLinearEpigraph α β f y ↔ linearAbs α β f ≤ y := by
  rw [isSymmLinearEpigraph_iff, linearAbs_eq_max hα β f, max_le_iff]

/-- The exact symmetric linear value `linearAbs α β f` satisfies `IsSymmLinearEpigraph` when
`0 ≤ α`. -/
theorem isSymmLinearEpigraph_linearAbs {α : ℝ} (hα : 0 ≤ α) (β f : ℝ) :
    IsSymmLinearEpigraph α β f (linearAbs α β f) :=
  (isSymmLinearEpigraph_iff_linearAbs_le hα β f _).mpr le_rfl

/-- Sign-reversal symmetry of `IsSymmLinearEpigraph` in the flow variable `f`. -/
theorem isSymmLinearEpigraph_neg_flow (α β f y : ℝ) :
    IsSymmLinearEpigraph α β (-f) y ↔ IsSymmLinearEpigraph α β f y := by
  simp only [isSymmLinearEpigraph_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Convexity of the symmetric linear epigraph set `{(f, y) | IsSymmLinearEpigraph α β f y}`. -/
theorem convex_isSymmLinearEpigraph (α β : ℝ) :
    Convex ℝ {q : ℝ × ℝ | IsSymmLinearEpigraph α β q.1 q.2} := by
  intro q₁ hq₁ q₂ hq₂ s t hs ht hst
  simp only [Set.mem_ofPred_eq, isSymmLinearEpigraph_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hq₁ hq₂ ⊢
  have hβ : β = s * β + t * β := by
    calc β = (s + t) * β := by rw [hst, one_mul]
      _ = s * β + t * β := by ring
  constructor
  · have hlin : α * (s * q₁.1 + t * q₂.1) + β = s * (α * q₁.1 + β) + t * (α * q₂.1 + β) := by
      linarith
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hq₁.1 hs) (mul_le_mul_of_nonneg_left hq₂.1 ht)
  · have hlin : -α * (s * q₁.1 + t * q₂.1) + β = s * (-α * q₁.1 + β) + t * (-α * q₂.1 + β) := by
      linarith
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hq₁.2 hs) (mul_le_mul_of_nonneg_left hq₂.2 ht)

/-- Karush–Kuhn–Tucker (KKT) optimality system for minimizing `p * y` subject to the symmetric
two-inequality linear epigraph `IsSymmLinearEpigraph α β f y`, with dual multipliers `μ₁, μ₂ ≥ 0`,
complementary slackness, and stationarity `μ₁ + μ₂ = p`. -/
@[expose]
def IsSymmLinearEpigraphKKT (α β f y p μ₁ μ₂ : ℝ) : Prop :=
  IsSymmLinearEpigraph α β f y ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧
    μ₁ * (α * f + β - y) = 0 ∧ μ₂ * (-α * f + β - y) = 0 ∧ μ₁ + μ₂ = p

theorem isSymmLinearEpigraphKKT_def (α β f y p μ₁ μ₂ : ℝ) :
    IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂ =
      (IsSymmLinearEpigraph α β f y ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧
        μ₁ * (α * f + β - y) = 0 ∧ μ₂ * (-α * f + β - y) = 0 ∧ μ₁ + μ₂ = p) := rfl

theorem isSymmLinearEpigraphKKT_iff (α β f y p μ₁ μ₂ : ℝ) :
    IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂ ↔
      IsSymmLinearEpigraph α β f y ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧
        μ₁ * (α * f + β - y) = 0 ∧ μ₂ * (-α * f + β - y) = 0 ∧ μ₁ + μ₂ = p := Iff.rfl

/-- Positive-price KKT exactness for the two-inequality symmetric epigraph: when `0 < p` and
`0 ≤ α`, any KKT point satisfies `y = linearAbs α β f` and lies on at least one of the two
signed branches `y = α * f + β` or `y = -α * f + β`. -/
theorem IsSymmLinearEpigraphKKT.eq_linearAbs_of_pos {α β f y p μ₁ μ₂ : ℝ}
    (hp : 0 < p) (hα : 0 ≤ α) (h : IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂) :
    y = linearAbs α β f ∧ (y = α * f + β ∨ y = -α * f + β) := by
  rcases h with ⟨hepi, hμ₁, hμ₂, hcs₁, hcs₂, hsum⟩
  have hbranch : y = α * f + β ∨ y = -α * f + β := by
    by_cases h1 : μ₁ = 0
    · have hzero : -α * f + β - y = 0 := (mul_eq_zero.mp hcs₂).resolve_left (by linarith)
      exact Or.inr (by linarith)
    · have hzero : α * f + β - y = 0 := (mul_eq_zero.mp hcs₁).resolve_left h1
      exact Or.inl (by linarith)
  have hle : linearAbs α β f ≤ y := (isSymmLinearEpigraph_iff_linearAbs_le hα β f y).mp hepi
  have hge : y ≤ linearAbs α β f := by
    rw [linearAbs_eq_max hα β f]
    rcases hbranch with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨le_antisymm hge hle, hbranch⟩

/-- Positive-flow branch selection under `0 < p`, `0 < α`, and `0 < f`: the positive branch is
strictly active (`y = α * f + β`) and the dual mass concentrates entirely on `μ₁ = p`, `μ₂ = 0`. -/
theorem IsSymmLinearEpigraphKKT.eq_pos_branch_of_pos_flow {α β f y p μ₁ μ₂ : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hf : 0 < f) (h : IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂) :
    y = α * f + β ∧ μ₂ = 0 ∧ μ₁ = p := by
  rcases h with ⟨hepi, hμ₁, hμ₂, hcs₁, hcs₂, hsum⟩
  have hstrict : -α * f + β < α * f + β := by nlinarith
  have hμ₂0 : μ₂ = 0 := (mul_eq_zero.mp hcs₂).resolve_right (by linarith [hepi.1])
  have hμ₁p : μ₁ = p := by linarith
  have hzero : α * f + β - y = 0 := (mul_eq_zero.mp hcs₁).resolve_left (by linarith)
  exact ⟨by linarith, hμ₂0, hμ₁p⟩

/-- Negative-flow branch selection under `0 < p`, `0 < α`, and `f < 0`: the negative branch is
strictly active (`y = -α * f + β`) and the dual mass concentrates entirely on `μ₂ = p`, `μ₁ = 0`. -/
theorem IsSymmLinearEpigraphKKT.eq_neg_branch_of_neg_flow {α β f y p μ₁ μ₂ : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hf : f < 0) (h : IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂) :
    y = -α * f + β ∧ μ₁ = 0 ∧ μ₂ = p := by
  rcases h with ⟨hepi, hμ₁, hμ₂, hcs₁, hcs₂, hsum⟩
  have hstrict : α * f + β < -α * f + β := by nlinarith
  have hμ₁0 : μ₁ = 0 := (mul_eq_zero.mp hcs₁).resolve_right (by linarith [hepi.2])
  have hμ₂p : μ₂ = p := by linarith
  have hzero : -α * f + β - y = 0 := (mul_eq_zero.mp hcs₂).resolve_left (by linarith)
  exact ⟨by linarith, hμ₁0, hμ₂p⟩

/-- Dual infeasibility under negative price `p < 0`: no KKT multipliers satisfy
`IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂`. -/
theorem IsSymmLinearEpigraphKKT.not_of_neg_price {α β f y p μ₁ μ₂ : ℝ} (hp : p < 0) :
    ¬ IsSymmLinearEpigraphKKT α β f y p μ₁ μ₂ := by
  intro ⟨_, hμ₁, hμ₂, _, _, hsum⟩; linarith

/-- Multi-segment `(K + 1)`-piece symmetric linear epigraph predicate: every segment `k` satisfies
both signed linear inequalities `α k * f + β k ≤ y` and `-α k * f + β k ≤ y`. -/
@[expose]
def IsSymmPwlEpigraph {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y : ℝ) : Prop :=
  ∀ k : Fin (K + 1), α k * f + β k ≤ y ∧ -α k * f + β k ≤ y

theorem isSymmPwlEpigraph_def {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y : ℝ) :
    IsSymmPwlEpigraph α β f y = ∀ k : Fin (K + 1), α k * f + β k ≤ y ∧ -α k * f + β k ≤ y := rfl

theorem isSymmPwlEpigraph_iff {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y : ℝ) :
    IsSymmPwlEpigraph α β f y ↔ ∀ k : Fin (K + 1), α k * f + β k ≤ y ∧ -α k * f + β k ≤ y :=
  Iff.rfl

/-- Equivalence between `IsSymmPwlEpigraph α β f y` and `symmPwlMax α β f ≤ y` when all slopes
`α k` are nonnegative. -/
theorem isSymmPwlEpigraph_iff_symmPwlMax_le {K : ℕ} {α : Fin (K + 1) → ℝ} (hα : ∀ k, 0 ≤ α k)
    (β : Fin (K + 1) → ℝ) (f y : ℝ) :
    IsSymmPwlEpigraph α β f y ↔ symmPwlMax α β f ≤ y :=
  (symmPwlMax_le_iff_signed hα β f y).symm

/-- The exact envelope value `symmPwlMax α β f` satisfies `IsSymmPwlEpigraph` when all slopes
`α k` are nonnegative. -/
theorem isSymmPwlEpigraph_symmPwlMax {K : ℕ} {α : Fin (K + 1) → ℝ} (hα : ∀ k, 0 ≤ α k)
    (β : Fin (K + 1) → ℝ) (f : ℝ) :
    IsSymmPwlEpigraph α β f (symmPwlMax α β f) :=
  (isSymmPwlEpigraph_iff_symmPwlMax_le hα β f _).mpr le_rfl

/-- Sign-reversal symmetry of `IsSymmPwlEpigraph` in the flow variable `f`. -/
theorem isSymmPwlEpigraph_neg_flow {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y : ℝ) :
    IsSymmPwlEpigraph α β (-f) y ↔ IsSymmPwlEpigraph α β f y := by
  simp only [isSymmPwlEpigraph_iff]
  exact forall_congr' fun k ↦ isSymmLinearEpigraph_neg_flow (α k) (β k) f y

/-- Convexity of the multi-segment symmetric epigraph set `{(f, y) | IsSymmPwlEpigraph α β f y}`.
-/
theorem convex_isSymmPwlEpigraph {K : ℕ} (α β : Fin (K + 1) → ℝ) :
    Convex ℝ {q : ℝ × ℝ | IsSymmPwlEpigraph α β q.1 q.2} := by
  intro q₁ hq₁ q₂ hq₂ s t hs ht hst k
  exact convex_isSymmLinearEpigraph (α k) (β k) (hq₁ k) (hq₂ k) hs ht hst

/-- Karush–Kuhn–Tucker (KKT) optimality system for minimizing `p * y` subject to the multi-segment
symmetric linear epigraph `IsSymmPwlEpigraph α β f y`, with dual multiplier vectors
`μ₁, μ₂ : Fin (K + 1) → ℝ`, complementary slackness on each signed constraint, and stationarity
`∑ k, (μ₁ k + μ₂ k) = p`. -/
@[expose]
def IsSymmPwlEpigraphKKT {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y p : ℝ)
    (μ₁ μ₂ : Fin (K + 1) → ℝ) : Prop :=
  IsSymmPwlEpigraph α β f y ∧
    (∀ k, 0 ≤ μ₁ k) ∧ (∀ k, 0 ≤ μ₂ k) ∧
    (∀ k, μ₁ k * (α k * f + β k - y) = 0) ∧
    (∀ k, μ₂ k * (-α k * f + β k - y) = 0) ∧
    ∑ k : Fin (K + 1), (μ₁ k + μ₂ k) = p

theorem isSymmPwlEpigraphKKT_def {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y p : ℝ)
    (μ₁ μ₂ : Fin (K + 1) → ℝ) :
    IsSymmPwlEpigraphKKT α β f y p μ₁ μ₂ =
      (IsSymmPwlEpigraph α β f y ∧ (∀ k, 0 ≤ μ₁ k) ∧ (∀ k, 0 ≤ μ₂ k) ∧
        (∀ k, μ₁ k * (α k * f + β k - y) = 0) ∧ (∀ k, μ₂ k * (-α k * f + β k - y) = 0) ∧
        ∑ k : Fin (K + 1), (μ₁ k + μ₂ k) = p) := rfl

theorem isSymmPwlEpigraphKKT_iff {K : ℕ} (α β : Fin (K + 1) → ℝ) (f y p : ℝ)
    (μ₁ μ₂ : Fin (K + 1) → ℝ) :
    IsSymmPwlEpigraphKKT α β f y p μ₁ μ₂ ↔
      IsSymmPwlEpigraph α β f y ∧ (∀ k, 0 ≤ μ₁ k) ∧ (∀ k, 0 ≤ μ₂ k) ∧
        (∀ k, μ₁ k * (α k * f + β k - y) = 0) ∧ (∀ k, μ₂ k * (-α k * f + β k - y) = 0) ∧
        ∑ k : Fin (K + 1), (μ₁ k + μ₂ k) = p := Iff.rfl

/-- Positive-price KKT exactness for the multi-segment symmetric epigraph: when `0 < p` and
`∀ k, 0 ≤ α k`, every KKT point satisfies `y = symmPwlMax α β f` and attains an active segment
`∃ k, y = α k * |f| + β k`. -/
theorem IsSymmPwlEpigraphKKT.eq_symmPwlMax_of_pos {K : ℕ} {α β : Fin (K + 1) → ℝ}
    {f y p : ℝ} {μ₁ μ₂ : Fin (K + 1) → ℝ}
    (hp : 0 < p) (hα : ∀ k, 0 ≤ α k) (h : IsSymmPwlEpigraphKKT α β f y p μ₁ μ₂) :
    y = symmPwlMax α β f ∧ ∃ k : Fin (K + 1), y = α k * |f| + β k := by
  rcases h with ⟨hepi, hμ₁, hμ₂, hcs₁, hcs₂, hsum⟩
  have hex : ∃ k : Fin (K + 1), 0 < μ₁ k + μ₂ k := by
    by_contra hnone
    push Not at hnone
    linarith [Finset.sum_nonpos (s := (Finset.univ : Finset (Fin (K + 1)))) fun k _ ↦ hnone k]
  obtain ⟨k, hkpos⟩ := hex
  have hk_tight : y = α k * f + β k ∨ y = -α k * f + β k := by
    by_cases h1 : μ₁ k = 0
    · have hzero : -α k * f + β k - y = 0 :=
        (mul_eq_zero.mp (hcs₂ k)).resolve_left (by linarith [hμ₂ k])
      exact Or.inr (by linarith)
    · have hzero : α k * f + β k - y = 0 := (mul_eq_zero.mp (hcs₁ k)).resolve_left h1
      exact Or.inl (by linarith)
  have hle_max : symmPwlMax α β f ≤ y := (isSymmPwlEpigraph_iff_symmPwlMax_le hα β f y).mp hepi
  have hy_le_k : y ≤ α k * |f| + β k := by
    have hmax : α k * |f| + β k = max (α k * f + β k) (-α k * f + β k) :=
      linearAbs_eq_max (hα k) (β k) f
    rw [hmax]
    rcases hk_tight with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨le_antisymm (le_trans hy_le_k (le_symmPwlMax α β f k)) hle_max,
    k, le_antisymm hy_le_k (le_trans (le_symmPwlMax α β f k) hle_max)⟩

/-- Dual infeasibility under negative price `p < 0`: no multiplier vectors satisfy
`IsSymmPwlEpigraphKKT α β f y p μ₁ μ₂`. -/
theorem IsSymmPwlEpigraphKKT.not_of_neg_price {K : ℕ} {α β : Fin (K + 1) → ℝ}
    {f y p : ℝ} {μ₁ μ₂ : Fin (K + 1) → ℝ} (hp : p < 0) :
    ¬ IsSymmPwlEpigraphKKT α β f y p μ₁ μ₂ := by
  intro ⟨_, hμ₁, hμ₂, _, _, hsum⟩
  have hnonneg : 0 ≤ ∑ k : Fin (K + 1), (μ₁ k + μ₂ k) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (hμ₁ k) (hμ₂ k)
  linarith

end SymmEpigraphKKT

/-! ### Big-$M$ directional flow decomposition -/

section DirectionalSplit

/-- Big-$M$ directional decomposition of a signed scalar flow `f` into nonnegative forward and
reverse parts `fPos, fNeg` gated by a binary direction indicator `u` (`IsBinary u`). -/
@[expose]
def IsDirectionalSplit (M f fPos fNeg u : ℝ) : Prop :=
  IsBinary u ∧ f = fPos - fNeg ∧ 0 ≤ fPos ∧ fPos ≤ M * u ∧ 0 ≤ fNeg ∧ fNeg ≤ M * (1 - u)

theorem isDirectionalSplit_def (M f fPos fNeg u : ℝ) :
    IsDirectionalSplit M f fPos fNeg u =
      (IsBinary u ∧ f = fPos - fNeg ∧ 0 ≤ fPos ∧ fPos ≤ M * u ∧ 0 ≤ fNeg ∧
        fNeg ≤ M * (1 - u)) := rfl

theorem isDirectionalSplit_iff (M f fPos fNeg u : ℝ) :
    IsDirectionalSplit M f fPos fNeg u ↔
      IsBinary u ∧ f = fPos - fNeg ∧ 0 ≤ fPos ∧ fPos ≤ M * u ∧ 0 ≤ fNeg ∧
        fNeg ≤ M * (1 - u) := Iff.rfl

/-- Complementarity of a Big-$M$ directional split: at least one of `fPos`, `fNeg` is zero. -/
theorem IsDirectionalSplit.mul_eq_zero {M f fPos fNeg u : ℝ}
    (h : IsDirectionalSplit M f fPos fNeg u) :
    fPos * fNeg = 0 := by
  rcases h with ⟨hu, _, hfPos0, hfPosM, hfNeg0, hfNegM⟩
  rcases hu with rfl | rfl
  · simp [le_antisymm (by simpa using hfPosM) hfPos0]
  · simp [le_antisymm (by simpa using hfNegM) hfNeg0]

/-- Exact absolute-value reconstruction: `fPos + fNeg = |f|` for any Big-$M$ directional split. -/
theorem IsDirectionalSplit.add_eq_abs {M f fPos fNeg u : ℝ}
    (h : IsDirectionalSplit M f fPos fNeg u) :
    fPos + fNeg = |f| := by
  rcases h with ⟨hu, hf, hfPos0, hfPosM, hfNeg0, hfNegM⟩
  rcases hu with rfl | rfl
  · have h0 : fPos = 0 := le_antisymm (by simpa using hfPosM) hfPos0
    rw [hf, h0, zero_sub, zero_add, abs_neg, abs_of_nonneg hfNeg0]
  · have h0 : fNeg = 0 := le_antisymm (by simpa using hfNegM) hfNeg0
    rw [hf, h0, sub_zero, add_zero, abs_of_nonneg hfPos0]

/-- Explicit positive-part and negative-part formulas for any Big-$M$ directional split. -/
theorem IsDirectionalSplit.eq_max_zero {M f fPos fNeg u : ℝ}
    (h : IsDirectionalSplit M f fPos fNeg u) :
    fPos = max f 0 ∧ fNeg = max (-f) 0 := by
  rcases h with ⟨hu, hf, hfPos0, hfPosM, hfNeg0, hfNegM⟩
  rcases hu with rfl | rfl
  · have h0 : fPos = 0 := le_antisymm (by simpa using hfPosM) hfPos0
    rw [hf, h0, zero_sub, neg_neg]
    exact ⟨(max_eq_right (neg_nonpos.mpr hfNeg0)).symm, (max_eq_left hfNeg0).symm⟩
  · have h0 : fNeg = 0 := le_antisymm (by simpa using hfNegM) hfNeg0
    rw [hf, h0, sub_zero]
    exact ⟨(max_eq_left hfPos0).symm, (max_eq_right (neg_nonpos.mpr hfPos0)).symm⟩

/-- Feasibility characterization for Big-$M$ directional splitting: a flow `f` admits a directional
split `(fPos, fNeg, u)` with capacity `M` if and only if `|f| ≤ M`. -/
theorem exists_isDirectionalSplit_iff (M f : ℝ) :
    (∃ fPos fNeg u, IsDirectionalSplit M f fPos fNeg u) ↔ |f| ≤ M := by
  constructor
  · rintro ⟨fPos, fNeg, u, h⟩
    have habs : fPos + fNeg = |f| := h.add_eq_abs
    rcases h with ⟨hu, _, hfPos0, hfPosM, hfNeg0, hfNegM⟩
    rcases hu with rfl | rfl
    · have h0 : fPos = 0 := le_antisymm (by simpa using hfPosM) hfPos0
      linarith
    · have h0 : fNeg = 0 := le_antisymm (by simpa using hfNegM) hfNeg0
      linarith
  · intro hfM
    rcases le_total 0 f with hf | hf
    · refine ⟨f, 0, 1, isBinary_one, by ring, hf, ?_, le_rfl, ?_⟩
      · rw [mul_one]; rwa [abs_of_nonneg hf] at hfM
      · simp
    · refine ⟨0, -f, 0, isBinary_zero, by ring, le_rfl, by simp, neg_nonneg.mpr hf, ?_⟩
      rw [sub_zero, mul_one]
      rwa [abs_of_nonpos hf] at hfM

end DirectionalSplit

end Optimization

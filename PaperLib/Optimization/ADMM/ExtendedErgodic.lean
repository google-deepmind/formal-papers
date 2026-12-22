module

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence

import Mathlib.Algebra.Order.Floor.Semiring
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
/-!
# Extended-Real ADMM and Ergodic $O(1/N)$ Convergence

Global ergodic convergence and $O(1/\varepsilon)$ iteration-complexity theory (following He and
Yuan, 2012) for the Alternating Direction Method of Multipliers (ADMM) when both objective terms
`f : H₁ → EReal` and `g : H₂ → EReal` are proper extended-real convex functions on real inner
product and Hilbert spaces `H₁`, `H₂`, `H₃`:

- **Extended-real `x`-subproblem optimality**: `ADMM.IsAdmmExtXMin`, `ADMM.isAdmmExtXMin_def`,
  `ADMM.isAdmmExtXMin_iff`, `ADMM.IsAdmmExtXMin.ne_top_of_ne_top`,
  `ADMM.isAdmmExtXMin_iff_augLagrangian`, `ADMM.isAdmmExtXMin_coe_iff`,
  `ADMM.subgrad_of_isAdmmExtXMin`, and `ADMM.isAdmmExtXMin_of_subgrad`.
- **Exact extended-real ADMM trajectories**: `ADMM.IsExactExtAdmmTraj`,
  `ADMM.isExactExtAdmmTraj_def`, `ADMM.isExactExtAdmmTraj_iff`, domain-finiteness accessors
  (`.x_ne_top`, `.z_ne_top`, `.ergodicAvg_x_ne_top`, `.ergodicAvg_z_ne_top`), and the real-valued
  bridge `ADMM.isExactExtAdmmTraj_coe_iff`.
- **Telescoping variational bounds and $O(1/N)$ / $O(1/\varepsilon)$ convergence**:
  `ADMM.ext_admm_step_variational_le`, `ADMM.ext_admm_ergodic_telescoping_le`,
  `ADMM.exact_ext_admm_ergodic_rate`, `ADMM.exact_ext_admm_admmLagrangian_le`,
  `ADMM.exact_ext_admm_eps_optimal`, and `ADMM.exact_ext_admm_exists_eps_optimal`.
- **Concrete witnesses and sharpness**: two-sided box plus half-line indicator ADMM witness
  (`ADMM.quadIccIci_isAdmmSaddlePoint`, `ADMM.quadIccIci_isAdmmExtXMin_iff`,
  `ADMM.quadIccIci_exact_ext_admm_witness`) and an extended-real non-convex sharpness
  counterexample (`ADMM.exists_isAdmmExtXMin_not_subgrad_nonconvex`).

## Main declarations

- `ADMM.IsAdmmExtXMin`, `ADMM.isAdmmExtXMin_def`, `ADMM.isAdmmExtXMin_iff`,
  `ADMM.IsAdmmExtXMin.ne_top_of_ne_top`, `ADMM.isAdmmExtXMin_iff_augLagrangian`,
  `ADMM.isAdmmExtXMin_coe_iff`, `ADMM.subgrad_of_isAdmmExtXMin`,
  `ADMM.isAdmmExtXMin_of_subgrad`.
- `ADMM.IsExactExtAdmmTraj`, `ADMM.isExactExtAdmmTraj_def`, `ADMM.isExactExtAdmmTraj_iff`,
  `ADMM.IsExactExtAdmmTraj.isAdmmExtXMin`, `ADMM.IsExactExtAdmmTraj.isAdmmZMin`,
  `ADMM.IsExactExtAdmmTraj.lam_succ_eq`, `ADMM.IsExactExtAdmmTraj.x_ne_top`,
  `ADMM.IsExactExtAdmmTraj.z_ne_top`, `ADMM.IsExactExtAdmmTraj.ergodicAvg_x_ne_top`,
  `ADMM.IsExactExtAdmmTraj.ergodicAvg_z_ne_top`, `ADMM.isExactExtAdmmTraj_coe_iff`.
- `ADMM.ext_admm_step_variational_le`, `ADMM.ext_admm_ergodic_telescoping_le`,
  `ADMM.exact_ext_admm_ergodic_rate`, `ADMM.exact_ext_admm_admmLagrangian_le`,
  `ADMM.exact_ext_admm_eps_optimal`, `ADMM.exact_ext_admm_exists_eps_optimal`.
- `ADMM.quadIccIci_isAdmmSaddlePoint`, `ADMM.quadIccIci_isAdmmExtXMin_iff`,
  `ADMM.quadIccIci_exact_ext_admm_witness`, `ADMM.exists_isAdmmExtXMin_not_subgrad_nonconvex`.

## References

* B. He and X. Yuan, "On the $O(1/n)$ convergence rate of the Douglas--Rachford alternating
  direction method", *SIAM Journal on Numerical Analysis* 50(2), 700--709, 2012.
* Ali Ghafelebashi, Meisam Razaviyayn, Maged Dessouky, *Congestion Reduction via Personalized
  Incentives*, arXiv:2204.07306 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace ADMM

/-! ### Extended-real `x`-subproblem optimality -/

section ExtSubproblems

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- ADMM `x`-subproblem minimizer predicate for extended-real `f : H₁ → EReal` at `(z, lam)`.
-/
def IsAdmmExtXMin (f : H₁ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (z : H₂) (lam : H₃) (x : H₁) : Prop :=
  ∀ y, f x + ((⟪lam, A x⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) ≤
    f y + ((⟪lam, A y⟫_ℝ + (ρ / 2) * ‖A y + B z - c‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `ADMM.IsAdmmExtXMin`. -/
theorem isAdmmExtXMin_def (f : H₁ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (z : H₂) (lam : H₃) (x : H₁) :
    IsAdmmExtXMin f A B c ρ z lam x ↔
      ∀ y, f x + ((⟪lam, A x⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) ≤
        f y + ((⟪lam, A y⟫_ℝ + (ρ / 2) * ‖A y + B z - c‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Logical characterization of `ADMM.IsAdmmExtXMin`. -/
@[simp, grind =]
theorem isAdmmExtXMin_iff {f : H₁ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} {z : H₂} {lam : H₃} {x : H₁} :
    IsAdmmExtXMin f A B c ρ z lam x ↔
      ∀ y, f x + ((⟪lam, A x⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) ≤
        f y + ((⟪lam, A y⟫_ℝ + (ρ / 2) * ‖A y + B z - c‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Any extended-real ADMM `x`-minimizer satisfies `f x ≠ ⊤` whenever `f y ≠ ⊤` for some `y`.
-/
theorem IsAdmmExtXMin.ne_top_of_ne_top {f : H₁ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} {z : H₂} {lam : H₃} {x y : H₁}
    (hmin : IsAdmmExtXMin f A B c ρ z lam x) (hy_top : f y ≠ ⊤) : f x ≠ ⊤ := by
  intro hx_top
  have hle := (isAdmmExtXMin_iff.mp hmin) y
  rw [hx_top, EReal.top_add_coe, top_le_iff] at hle
  rcases eq_or_ne (f y) ⊥ with hy_bot | hy_bot
  · rw [hy_bot, EReal.bot_add] at hle
    simp at hle
  · rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add] at hle
    exact EReal.coe_ne_top _ hle

/-- Equivalence between `ADMM.IsAdmmExtXMin` and minimizing `ADMM.admmAugLagrangian` in `x`
whenever `g z` is finite. -/
theorem isAdmmExtXMin_iff_augLagrangian {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} {z : H₂} {lam : H₃} {x : H₁}
    (hg_bot : g z ≠ ⊥) (hg_top : g z ≠ ⊤) :
    IsAdmmExtXMin f A B c ρ z lam x ↔
      ∀ y, admmAugLagrangian f g A B c ρ x z lam ≤
        admmAugLagrangian f g A B c ρ y z lam := by
  have hz_eq : g z = ((g z).toReal : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
  rw [isAdmmExtXMin_iff]
  refine forall_congr' fun y ↦ ?_
  rw [admmAugLagrangian_eq, admmAugLagrangian_eq, hz_eq]
  have hsplit : ∀ u : H₁, ⟪lam, A u + B z - c⟫_ℝ = ⟪lam, A u⟫_ℝ + ⟪lam, B z - c⟫_ℝ :=
    fun u ↦ by rw [show A u + B z - c = A u + (B z - c) by abel, inner_add_right]
  have hreorg : ∀ (u : H₁) (fu : EReal),
      fu + ((g z).toReal : EReal) +
          ((⟪lam, A u + B z - c⟫_ℝ + (ρ / 2) * ‖A u + B z - c‖ ^ 2 : ℝ) : EReal) =
        (fu + ((⟪lam, A u⟫_ℝ + (ρ / 2) * ‖A u + B z - c‖ ^ 2 : ℝ) : EReal)) +
          (((g z).toReal + ⟪lam, B z - c⟫_ℝ : ℝ) : EReal) := fun u fu ↦ by
    rw [hsplit u]
    induction fu with
    | bot => simp [EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe r => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hreorg x (f x), hreorg y (f y)]
  set k : ℝ := (g z).toReal + ⟪lam, B z - c⟫_ℝ
  constructor <;> intro h
  · exact add_le_add h le_rfl
  · have hadd := add_le_add h (le_rfl : ((-k : ℝ) : EReal) ≤ _)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hadd

/-- For a real-valued objective `f : H₁ → ℝ`, `ADMM.IsAdmmExtXMin` coincides with
`ADMM.IsAdmmXMin`. -/
theorem isAdmmExtXMin_coe_iff {f : H₁ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} {z : H₂} {lam : H₃} {x : H₁} :
    IsAdmmExtXMin (fun u ↦ (f u : EReal)) A B c ρ z lam x ↔
      IsAdmmXMin f A B c ρ z lam x := by
  simp only [isAdmmExtXMin_iff, isAdmmXMin_iff, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_assoc]

/-- First-order variational inequality for `ADMM.IsAdmmExtXMin` with `0 < ρ`, convex real
epigraph, and `∀ u, f u ≠ ⊥`: for every `y` with `f y ≠ ⊤`,
`(f x).toReal - (f y).toReal ≤ ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ`. -/
theorem subgrad_of_isAdmmExtXMin {f : H₁ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥) {z : H₂} {lam : H₃} {x y : H₁}
    (hmin : IsAdmmExtXMin f A B c ρ z lam x) (hy_top : f y ≠ ⊤) :
    (f x).toReal - (f y).toReal ≤ ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ := by
  have hx_top : f x ≠ ⊤ := hmin.ne_top_of_ne_top hy_top
  have hx_bot : f x ≠ ⊥ := hf_bot x
  set fx : ℝ := (f x).toReal
  set fy : ℝ := (f y).toReal
  set d : ℝ := fy - fx + ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ
  set q : ℝ := ‖A (y - x)‖ ^ 2
  suffices hd : 0 ≤ d by linarith
  by_contra hlt; push Not at hlt
  have hq_pos : 0 < ρ * q + 1 := by positivity
  set t : ℝ := min 1 (-d / (ρ * q + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hq_pos)
  set u : H₁ := (1 - t) • x + t • y
  have hu_le : f u ≤ (((1 - t) * fx + t * fy : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hf_conv hx_top hy_top
      (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
  have hu_diff : u - x = t • (y - x) := by
    simp only [u, sub_smul, one_smul, smul_sub]; abel
  have hAu : A u = A x + t • A (y - x) := by
    rw [← map_smul, ← hu_diff, map_sub, add_sub_cancel]
  have hAu_res : A u + B z - c = (A x + B z - c) + t • A (y - x) := by
    rw [hAu]; abel
  have hmin_u := (isAdmmExtXMin_iff.mp hmin) u
  have hfx_eq : f x = (fx : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  rw [hfx_eq, ← EReal.coe_add] at hmin_u
  have hupper : f u + ((⟪lam, A u⟫_ℝ + (ρ / 2) * ‖A u + B z - c‖ ^ 2 : ℝ) : EReal) ≤
      (((1 - t) * fx + t * fy + ⟪lam, A u⟫_ℝ +
        (ρ / 2) * ‖A u + B z - c‖ ^ 2 : ℝ) : EReal) := by
    have h1 := add_le_add hu_le
      (le_rfl : ((⟪lam, A u⟫_ℝ + (ρ / 2) * ‖A u + B z - c‖ ^ 2 : ℝ) : EReal) ≤ _)
    simpa only [← EReal.coe_add, add_assoc] using h1
  have hreal := EReal.coe_le_coe_iff.mp (hmin_u.trans hupper)
  rw [hAu_res, hAu, inner_add_right, real_inner_smul_right, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hreal
  have hd_eq : t * d = t * (fy - fx) + t * ⟪lam, A (y - x)⟫_ℝ +
      ρ * (t * ⟪A x + B z - c, A (y - x)⟫_ℝ) := by
    dsimp only [d]; rw [inner_add_left, real_inner_smul_left]; ring
  have hcomb : 0 ≤ t * d + (ρ / 2) * t ^ 2 * q := by
    dsimp only [q]; linarith
  have htc : t * (ρ * q + 1) ≤ -d := (le_div_iff₀ hq_pos).mp (min_le_right _ _)
  have hneg : d + (ρ / 2) * t * q < 0 := by nlinarith [show 0 ≤ ρ * t * q by positivity]
  have hmul : t * d + (ρ / 2) * t ^ 2 * q = t * (d + (ρ / 2) * t * q) := by ring
  nlinarith

/-- Sufficiency of the first-order variational inequality for `ADMM.IsAdmmExtXMin` when
`0 ≤ ρ` and `f x` is finite. -/
theorem isAdmmExtXMin_of_subgrad {f : H₁ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} (hρ : 0 ≤ ρ) (hf_bot : ∀ u, f u ≠ ⊥)
    {z : H₂} {lam : H₃} {x : H₁} (hx_top : f x ≠ ⊤)
    (hsub : ∀ y, f y ≠ ⊤ →
      (f x).toReal - (f y).toReal ≤ ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ) :
    IsAdmmExtXMin f A B c ρ z lam x := by
  rw [isAdmmExtXMin_iff]
  intro y
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_coe]; exact le_top
  · have hsub_y := hsub y hy_top
    rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hy_top (hf_bot y),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hAdiff : A y = A x + A (y - x) := by rw [map_sub]; abel
    have hAres : A y + B z - c = (A x + B z - c) + A (y - x) := by rw [hAdiff]; abel
    rw [hAres, hAdiff, inner_add_right, norm_add_sq_real]
    rw [inner_add_left, real_inner_smul_left] at hsub_y
    have hq : 0 ≤ (ρ / 2) * ‖A (y - x)‖ ^ 2 := by positivity
    linarith

end ExtSubproblems

/-! ### Exact extended-real ADMM trajectories -/

section ExtTrajectories

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Trajectory predicate for exact ADMM with extended-real objectives `f : H₁ → EReal` and
`g : H₂ → EReal`: at every step `k`, `x (k + 1)` solves the extended-real `x`-subproblem at
`(z k, lam k)`, `z (k + 1)` solves the `z`-subproblem at `(x (k + 1), lam k)`, and
`lam (k + 1)` is the dual ascent update. -/
def IsExactExtAdmmTraj (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : ℕ → H₁) (z : ℕ → H₂) (lam : ℕ → H₃) : Prop :=
  ∀ k : ℕ,
    IsAdmmExtXMin f A B c ρ (z k) (lam k) (x (k + 1)) ∧
      IsAdmmZMin g A B c ρ (x (k + 1)) (lam k) (z (k + 1)) ∧
      lam (k + 1) = admmDualUpdate A B c ρ (x (k + 1)) (z (k + 1)) (lam k)

/-- Definitional unfolding of `ADMM.IsExactExtAdmmTraj`. -/
theorem isExactExtAdmmTraj_def (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : ℕ → H₁) (z : ℕ → H₂) (lam : ℕ → H₃) :
    IsExactExtAdmmTraj f g A B c ρ x z lam ↔
      ∀ k : ℕ,
        IsAdmmExtXMin f A B c ρ (z k) (lam k) (x (k + 1)) ∧
          IsAdmmZMin g A B c ρ (x (k + 1)) (lam k) (z (k + 1)) ∧
          lam (k + 1) = admmDualUpdate A B c ρ (x (k + 1)) (z (k + 1)) (lam k) :=
  Iff.rfl

/-- Logical characterization of `ADMM.IsExactExtAdmmTraj`. -/
@[simp, grind =]
theorem isExactExtAdmmTraj_iff {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃} :
    IsExactExtAdmmTraj f g A B c ρ x z lam ↔
      ∀ k : ℕ,
        IsAdmmExtXMin f A B c ρ (z k) (lam k) (x (k + 1)) ∧
          IsAdmmZMin g A B c ρ (x (k + 1)) (lam k) (z (k + 1)) ∧
          lam (k + 1) = admmDualUpdate A B c ρ (x (k + 1)) (z (k + 1)) (lam k) :=
  Iff.rfl

/-- Extract the extended-real `x`-subproblem optimality condition at step `k`. -/
theorem IsExactExtAdmmTraj.isAdmmExtXMin {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam) (k : ℕ) :
    IsAdmmExtXMin f A B c ρ (z k) (lam k) (x (k + 1)) :=
  (isExactExtAdmmTraj_iff.mp htraj k).1

/-- Extract the `z`-subproblem optimality condition at step `k`. -/
theorem IsExactExtAdmmTraj.isAdmmZMin {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam) (k : ℕ) :
    IsAdmmZMin g A B c ρ (x (k + 1)) (lam k) (z (k + 1)) :=
  (isExactExtAdmmTraj_iff.mp htraj k).2.1

/-- Extract the dual multiplier update formula at step `k`. -/
theorem IsExactExtAdmmTraj.lam_succ_eq {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam) (k : ℕ) :
    lam (k + 1) = lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) := by
  rw [(isExactExtAdmmTraj_iff.mp htraj k).2.2, admmDualUpdate_def]

/-- Along `IsExactExtAdmmTraj`, if `f u ≠ ⊤` for some `u`, every iterate `x (k + 1)` satisfies
`f (x (k + 1)) ≠ ⊤`. -/
theorem IsExactExtAdmmTraj.x_ne_top {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam) {u : H₁} (hu_top : f u ≠ ⊤)
    (k : ℕ) :
    f (x (k + 1)) ≠ ⊤ :=
  (htraj.isAdmmExtXMin k).ne_top_of_ne_top hu_top

/-- Along `IsExactExtAdmmTraj`, if `g w ≠ ⊤` for some `w`, every iterate `z (k + 1)` satisfies
`g (z (k + 1)) ≠ ⊤`. -/
theorem IsExactExtAdmmTraj.z_ne_top {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam) {w : H₂} (hw_top : g w ≠ ⊤)
    (k : ℕ) :
    g (z (k + 1)) ≠ ⊤ :=
  (htraj.isAdmmZMin k).ne_top_of_ne_top hw_top

/-- Along `IsExactExtAdmmTraj`, when `f` has convex real epigraph and nonempty effective domain,
the ergodic average `ergodicAvg x N` (`0 < N`) satisfies `f (ergodicAvg x N) ≠ ⊤`. -/
theorem IsExactExtAdmmTraj.ergodicAvg_x_ne_top {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    {u : H₁} (hu_top : f u ≠ ⊤) {N : ℕ} (hN : 0 < N) :
    f (ergodicAvg x N) ≠ ⊤ :=
  ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hf_conv) hN
    fun k _ ↦ htraj.x_ne_top hu_top k

/-- Along `IsExactExtAdmmTraj`, when `g` has convex real epigraph and nonempty effective domain,
the ergodic average `ergodicAvg z N` (`0 < N`) satisfies `g (ergodicAvg z N) ≠ ⊤`. -/
theorem IsExactExtAdmmTraj.ergodicAvg_z_ne_top {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    {w : H₂} (hw_top : g w ≠ ⊤) {N : ℕ} (hN : 0 < N) :
    g (ergodicAvg z N) ≠ ⊤ :=
  ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hg_conv) hN
    fun k _ ↦ htraj.z_ne_top hw_top k

/-- Equivalence between `IsExactExtAdmmTraj` for a real-valued `f : H₁ → ℝ` and exact
`IsInexactAdmmTraj` (with zero perturbations). -/
theorem isExactExtAdmmTraj_coe_iff {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃} :
    IsExactExtAdmmTraj (fun u ↦ (f u : EReal)) g A B c ρ x z lam ↔
      IsInexactAdmmTraj f g A B c ρ x z z (fun _ ↦ 0) lam := by
  simp only [isExactExtAdmmTraj_iff, isInexactAdmmTraj_iff, isAdmmExtXMin_coe_iff,
    isInexactZUpdate_zero_err, and_true]

end ExtTrajectories

/-! ### Telescoping variational inequality and ergodic convergence -/

section Telescoping

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private lemma ext_admm_step_inner_identity {ρ : ℝ} (hρ : ρ ≠ 0) (v μ r q d : H₃) :
    ⟪(v + μ) - ρ • d, q - r⟫_ℝ + ⟪v + μ, -q⟫_ℝ + ⟪μ, r⟫_ℝ =
      (1 / (2 * ρ)) * (‖v - ρ • r‖ ^ 2 - ‖v‖ ^ 2) +
        (ρ / 2) * (‖q - d‖ ^ 2 - ‖q‖ ^ 2) -
        (ρ / 2) * ‖r - d‖ ^ 2 := by
  have hnr : ‖ρ • r‖ ^ 2 = ρ ^ 2 * ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [norm_sub_sq_real v (ρ • r), hnr, norm_sub_sq_real q d, norm_sub_sq_real r d]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm d q, real_inner_comm d r]
  field_simp [hρ]
  ring

/-- **One-step extended-real ADMM variational inequality**: along an exact extended-real ADMM
trajectory with `0 < ρ` and proper convex-epigraph `f` and `g`, for any primally feasible
reference `(xStar, zStar)` with `f xStar ≠ ⊤`, `g zStar ≠ ⊤`, and any dual vector `μ : H₃`, the
one-step Lagrangian directional residual is bounded by the telescoping Lyapunov difference
minus the primal augmentation damping term. -/
theorem ext_admm_step_variational_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} (hfeas : A xStar + B zStar = c)
    (hxStar_top : f xStar ≠ ⊤) (hzStar_top : g zStar ≠ ⊤)
    (μ : H₃) (k : ℕ) :
    (f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ ≤
      (1 / (2 * ρ)) * (‖lam k - μ‖ ^ 2 - ‖lam (k + 1) - μ‖ ^ 2) +
        (ρ / 2) * (‖B (z k - zStar)‖ ^ 2 - ‖B (z (k + 1) - zStar)‖ ^ 2) -
        (ρ / 2) * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by
  have hx_sub := subgrad_of_isAdmmExtXMin hρ hf_conv hf_bot (htraj.isAdmmExtXMin k) hxStar_top
  have hz_sub := subgrad_of_isAdmmZMin hρ hg_conv hg_bot (htraj.isAdmmZMin k) hzStar_top
  set v : H₃ := lam (k + 1) - μ
  set r : H₃ := A (x (k + 1)) + B (z (k + 1)) - c
  set q : H₃ := B (z (k + 1) - zStar)
  set d : H₃ := B (z (k + 1) - z k)
  have hlam_eq := htraj.lam_succ_eq k
  have hr_zk : A (x (k + 1)) + B (z k) - c = r - d := by
    dsimp only [r, d]; rw [map_sub]; abel
  have hAx : A (xStar - x (k + 1)) = q - r := by
    dsimp only [q, r]; rw [map_sub, map_sub, ← hfeas]; abel
  have hBz_star : B (zStar - z (k + 1)) = -q := by
    dsimp only [q]; rw [map_sub, map_sub, neg_sub]
  have hlam_x : lam k + ρ • (A (x (k + 1)) + B (z k) - c) = (v + μ) - ρ • d := by
    dsimp only [v]; rw [hr_zk, smul_sub, sub_add_cancel, hlam_eq]; abel
  have hlam_z : lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) = v + μ := by
    dsimp only [v]; rw [hlam_eq]; abel
  have hv_sub : lam k - μ = v - ρ • r := by
    dsimp only [v, r]; rw [hlam_eq]; abel
  have hq_sub : B (z k - zStar) = q - d := by
    dsimp only [q, d]; rw [map_sub, map_sub, map_sub]; abel
  rw [hlam_x, hAx] at hx_sub
  rw [hlam_z, hBz_star] at hz_sub
  have hsum : (f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal -
        (g zStar).toReal + ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ ≤
      ⟪(v + μ) - ρ • d, q - r⟫_ℝ + ⟪v + μ, -q⟫_ℝ + ⟪μ, r⟫_ℝ := by
    dsimp only [r]; linarith
  refine hsum.trans_eq ?_
  rw [ext_admm_step_inner_identity hρ.ne' v μ r q d, ← hv_sub, ← hq_sub, ← hr_zk]

/-- **Ergodic extended-real ADMM telescoping bound** (He & Yuan, 2012): for every `0 < N`, any
feasible reference `(xStar, zStar)` with `f xStar ≠ ⊤` and `g zStar ≠ ⊤`, and any dual multiplier
`μ : H₃`, the ergodic averages `ergodicAvg x N` and `ergodicAvg z N` satisfy the $1/N$-telescoped
variational inequality. -/
theorem ext_admm_ergodic_telescoping_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} (hfeas : A xStar + B zStar = c)
    (hxStar_top : f xStar ≠ ⊤) (hzStar_top : g zStar ≠ ⊤)
    (μ : H₃) {N : ℕ} (hN : 0 < N) :
    (f (ergodicAvg x N)).toReal - (f xStar).toReal + (g (ergodicAvg z N)).toReal -
        (g zStar).toReal + ⟪μ, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ ≤
      ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set φ : ℕ → ℝ := fun k ↦ (1 / (2 * ρ)) * ‖lam k - μ‖ ^ 2 + (ρ / 2) * ‖B (z k - zStar)‖ ^ 2
  have hstep : ∀ k ∈ Finset.range N,
      (f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal - (g zStar).toReal +
          ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ ≤
        φ k - φ (k + 1) := by
    intro k _
    have hvar := ext_admm_step_variational_le hρ hf_conv hf_bot hg_conv hg_bot htraj hfeas
      hxStar_top hzStar_top μ k
    have hdamp : 0 ≤ (ρ / 2) * ‖A (x (k + 1)) + B (z k) - c‖ ^ 2 := by positivity
    dsimp only [φ]
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub' φ N] at hsum
  have hφN_nonneg : 0 ≤ φ N := by dsimp only [φ]; positivity
  have hsum_le : ∑ k ∈ Finset.range N,
      ((f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ) ≤ φ 0 := by
    linarith
  have hf_jensen : (f (ergodicAvg x N)).toReal ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (f (x (k + 1))).toReal :=
    convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hf_conv hf_bot) hN
      fun k _ ↦ htraj.x_ne_top hxStar_top k
  have hg_jensen : (g (ergodicAvg z N)).toReal ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (z (k + 1))).toReal :=
    convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hg_conv hg_bot) hN
      fun k _ ↦ htraj.z_ne_top hzStar_top k
  have hinner_avg : ⟪μ, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ := by
    conv_lhs =>
      rw [map_ergodicAvg A, map_ergodicAvg B, ← ergodicAvg_const hN c, ← ergodicAvg_add,
        ← ergodicAvg_sub, ergodicAvg_def, real_inner_smul_right, inner_sum]
  have hconst_avg : ∀ a : ℝ, (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, a = a := fun a ↦ by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul]
  have havg_lhs : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ((f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ) =
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (f (x (k + 1))).toReal) - (f xStar).toReal +
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g (z (k + 1))).toReal) - (g zStar).toReal +
        ⟪μ, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, hconst_avg,
      hinner_avg]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  rw [havg_lhs] at hmul
  dsimp only [φ] at hmul
  rw [div_eq_inv_mul]
  linarith

end Telescoping

/-! ### Ergodic $O(1/N)$ convergence rates and $O(1/\varepsilon)$ iteration complexity -/

section ConvergenceRates

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private lemma ext_lagrangian_gap_nonneg_of_saddle {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {xBar : H₁} {zBar : H₂} (hxBar_top : f xBar ≠ ⊤) (hzBar_top : g zBar ≠ ⊤) :
    0 ≤ (f xBar).toReal + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
      ((f xStar).toReal + (g zStar).toReal) := by
  have hpf := hsad.primal_feasible hf_bot hg_bot hdom
  have hle := (isAdmmSaddlePoint_iff.mp hsad).2 xBar zBar
  rw [admmLagrangian_of_feasible _ _ hpf.2.2.2.2, admmLagrangian_def,
    ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1,
    ← EReal.coe_toReal hxBar_top (hf_bot xBar), ← EReal.coe_toReal hzBar_top (hg_bot zBar)] at hle
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

private lemma ext_saddle_ergodic_bounds_of_dual_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {xBar : H₁} {zBar : H₂} (hxBar_top : f xBar ≠ ⊤) (hzBar_top : g zBar ≠ ⊤)
    {K₀ K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (h_at_star : (f xBar).toReal - (f xStar).toReal + (g zBar).toReal - (g zStar).toReal +
      ⟪lamStar, A xBar + B zBar - c⟫_ℝ ≤ K₀)
    (h_ball : ∀ μ : H₃, ‖μ - lamStar‖ ≤ 1 →
      (f xBar).toReal - (f xStar).toReal + (g zBar).toReal - (g zStar).toReal +
        ⟪μ, A xBar + B zBar - c⟫_ℝ ≤ K₁) :
    (0 ≤ (f xBar).toReal + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
        ((f xStar).toReal + (g zStar).toReal) ∧
      (f xBar).toReal + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
        ((f xStar).toReal + (g zStar).toReal) ≤ K₀) ∧
    ‖A xBar + B zBar - c‖ ≤ K₁ ∧
    |(f xBar).toReal + (g zBar).toReal - (f xStar).toReal - (g zStar).toReal| ≤
      K₀ + ‖lamStar‖ * K₁ := by
  set rBar : H₃ := A xBar + B zBar - c
  have hnonneg := ext_lagrangian_gap_nonneg_of_saddle hf_bot hg_bot hdom hsad hxBar_top hzBar_top
  have hupper : (f xBar).toReal + (g zBar).toReal + ⟪lamStar, rBar⟫_ℝ -
      ((f xStar).toReal + (g zStar).toReal) ≤ K₀ := by
    dsimp only [rBar]; linarith
  have hres : ‖rBar‖ ≤ K₁ := by
    by_cases hr : rBar = 0
    · simpa [hr] using hK₁
    · have hr_pos : 0 < ‖rBar‖ := norm_pos_iff.mpr hr
      set μ : H₃ := lamStar + ‖rBar‖⁻¹ • rBar
      have hμ_diff : μ - lamStar = ‖rBar‖⁻¹ • rBar := by dsimp only [μ]; abel
      have hμ_norm : ‖μ - lamStar‖ ≤ 1 := by
        rw [hμ_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      have hμ_inner : ⟪μ, rBar⟫_ℝ = ⟪lamStar, rBar⟫_ℝ + ‖rBar‖ := by
        dsimp only [μ]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ hr_pos.ne']
      have hb := h_ball μ hμ_norm
      rw [hμ_inner] at hb
      linarith
  have hcs1 : -⟪lamStar, rBar⟫_ℝ ≤ ‖lamStar‖ * ‖rBar‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm lamStar rBar)
  have hcs2 : ⟪lamStar, rBar⟫_ℝ ≤ ‖lamStar‖ * ‖rBar‖ := real_inner_le_norm lamStar rBar
  have hmul : ‖lamStar‖ * ‖rBar‖ ≤ ‖lamStar‖ * K₁ :=
    mul_le_mul_of_nonneg_left hres (norm_nonneg lamStar)
  exact ⟨⟨hnonneg, hupper⟩, hres, abs_le.mpr ⟨by linarith, by linarith⟩⟩

omit [InnerProductSpace ℝ H₃] in
private lemma norm_sub_sq_le_add_one_sq {lam₀ lamStar μ : H₃} (hμ : ‖μ - lamStar‖ ≤ 1) :
    ‖lam₀ - μ‖ ^ 2 ≤ (‖lam₀ - lamStar‖ + 1) ^ 2 := by
  have htri : ‖lam₀ - μ‖ ≤ ‖lam₀ - lamStar‖ + 1 := by
    calc ‖lam₀ - μ‖ = ‖(lam₀ - lamStar) - (μ - lamStar)‖ := by congr 1; abel
      _ ≤ ‖lam₀ - lamStar‖ + ‖μ - lamStar‖ := norm_sub_le _ _
      _ ≤ ‖lam₀ - lamStar‖ + 1 := by linarith
  nlinarith [norm_nonneg (lam₀ - μ), norm_nonneg (lam₀ - lamStar)]

/-- **Ergodic $O(1/N)$ convergence rate of exact extended-real ADMM** (He & Yuan, 2012):
given a saddle point `(xStar, zStar, lamStar)` of `admmLagrangian` for proper convex-epigraph
`f : H₁ → EReal` and `g : H₂ → EReal`, for every `0 < N` the ergodic averages
`(ergodicAvg x N, ergodicAvg z N)` stay in the effective domains of `f` and `g` and satisfy
$O(1/N)$ bounds in Lagrangian optimality gap, primal feasibility residual, and objective gap. -/
theorem exact_ext_admm_ergodic_rate {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    (hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let gap : ℝ :=
      (f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal +
        ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ -
        ((f xStar).toReal + (g zStar).toReal)
    f (ergodicAvg x N) ≠ ⊤ ∧ g (ergodicAvg z N) ≠ ⊤ ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      ‖A (ergodicAvg x N) + B (ergodicAvg z N) - c‖ ≤ D₀Plus / (N : ℝ) ∧
      |(f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal -
          (f xStar).toReal - (g zStar).toReal| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  have hpf := hsad.primal_feasible hf_bot hg_bot hdom
  have hx_top := htraj.ergodicAvg_x_ne_top hf_conv hpf.2.1 hN
  have hz_top := htraj.ergodicAvg_z_ne_top hg_conv hpf.2.2.2.1 hN
  set D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  have hD₀Plus_nonneg : 0 ≤ D₀Plus / (N : ℝ) := by dsimp only [D₀Plus]; positivity
  have htele : ∀ μ : H₃,
      (f (ergodicAvg x N)).toReal - (f xStar).toReal + (g (ergodicAvg z N)).toReal -
          (g zStar).toReal + ⟪μ, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ ≤
        ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) :=
    fun μ ↦ ext_admm_ergodic_telescoping_le hρ hf_conv hf_bot hg_conv hg_bot htraj
      hpf.2.2.2.2 hpf.2.1 hpf.2.2.2.1 μ hN
  have hbnds := ext_saddle_ergodic_bounds_of_dual_le hf_bot hg_bot hdom hsad hx_top hz_top
    hD₀Plus_nonneg (htele lamStar) fun μ hμ ↦ (htele μ).trans <| by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have hsq := norm_sub_sq_le_add_one_sq (lam₀ := lam 0) hμ
      have hcoeff : 0 ≤ 1 / (2 * ρ) := by positivity
      dsimp only [D₀Plus]
      nlinarith
  refine ⟨hx_top, hz_top, hbnds.1, hbnds.2.1, hbnds.2.2.trans_eq ?_⟩
  ring

/-- `EReal` `admmLagrangian` form of the exact extended-real ADMM ergodic optimality bound:
`admmLagrangian f g A B c xStar zStar lamStar ≤ admmLagrangian f g A B c (ergodicAvg x N)
(ergodicAvg z N) lamStar ≤ admmLagrangian f g A B c xStar zStar lamStar + D₀ / N`. -/
theorem exact_ext_admm_admmLagrangian_le {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    (hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    admmLagrangian f g A B c xStar zStar lamStar ≤
        admmLagrangian f g A B c (ergodicAvg x N) (ergodicAvg z N) lamStar ∧
      admmLagrangian f g A B c (ergodicAvg x N) (ergodicAvg z N) lamStar ≤
        admmLagrangian f g A B c xStar zStar lamStar + ((D₀ / (N : ℝ) : ℝ) : EReal) := by
  dsimp only
  have hpf := hsad.primal_feasible hf_bot hg_bot hdom
  have hrate := exact_ext_admm_ergodic_rate hρ hf_conv hf_bot hg_conv hg_bot hdom htraj hsad hN
  refine ⟨(isAdmmSaddlePoint_iff.mp hsad).2 _ _, ?_⟩
  rw [admmLagrangian_def, admmLagrangian_of_feasible _ _ hpf.2.2.2.2,
    ← EReal.coe_toReal hrate.1 (hf_bot _), ← EReal.coe_toReal hrate.2.1 (hg_bot _),
    ← EReal.coe_toReal hpf.2.1 hpf.1, ← EReal.coe_toReal hpf.2.2.2.1 hpf.2.2.1]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hrate.2.2.1.2]

/-- **$O(1/\varepsilon)$ iteration complexity of exact extended-real ADMM**: for every accuracy
`ε > 0` and every `N > 0` satisfying `max D₀ (max D₀Plus (D₀ + ‖lamStar‖ * D₀Plus)) / ε ≤ N`,
the ergodic averages `(ergodicAvg x N, ergodicAvg z N)` achieve `ε`-optimality in Lagrangian gap,
primal feasibility residual, and objective value gap. -/
theorem exact_ext_admm_eps_optimal {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    (hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {ε : ℝ} (hε : 0 < ε) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let C : ℝ := max D₀ (max D₀Plus (D₀ + ‖lamStar‖ * D₀Plus))
    ∀ N : ℕ, 0 < N → C / ε ≤ (N : ℝ) →
      let xBar : H₁ := ergodicAvg x N
      let zBar : H₂ := ergodicAvg z N
      f xBar ≠ ⊤ ∧ g zBar ≠ ⊤ ∧
        (0 ≤ (f xBar).toReal + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
            ((f xStar).toReal + (g zStar).toReal) ∧
          (f xBar).toReal + (g zBar).toReal + ⟪lamStar, A xBar + B zBar - c⟫_ℝ -
            ((f xStar).toReal + (g zStar).toReal) ≤ ε) ∧
        ‖A xBar + B zBar - c‖ ≤ ε ∧
        |(f xBar).toReal + (g zBar).toReal - (f xStar).toReal - (g zStar).toReal| ≤ ε := by
  dsimp only
  intro N hN hdiv
  have hCN : max
      ((1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2)
      (max
        ((1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2)
        ((1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2 +
          ‖lamStar‖ * ((1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
            (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2))) ≤ ε * (N : ℝ) := by
    have hdiv' := (div_le_iff₀ hε).mp hdiv
    linarith
  have hrate := exact_ext_admm_ergodic_rate hρ hf_conv hf_bot hg_conv hg_bot hdom htraj hsad hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  have hD₀_div : D₀ / (N : ℝ) ≤ ε :=
    (div_le_iff₀ hN_pos).mpr ((le_max_left _ _).trans hCN)
  have hD₀Plus_div : D₀Plus / (N : ℝ) ≤ ε :=
    (div_le_iff₀ hN_pos).mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hCN)
  have hObj_div : (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) ≤ ε :=
    (div_le_iff₀ hN_pos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hCN)
  exact ⟨hrate.1, hrate.2.1, ⟨hrate.2.2.1.1, hrate.2.2.1.2.trans hD₀_div⟩,
    hrate.2.2.2.1.trans hD₀Plus_div, hrate.2.2.2.2.trans hObj_div⟩

/-- Explicit $O(1/\varepsilon)$ threshold corollary: with `N₀ = Nat.floor (C / ε) + 1`, we have
`0 < N₀` and every `N ≥ N₀` achieves `ε`-optimality in Lagrangian gap, primal feasibility
residual, and objective value gap. -/
theorem exact_ext_admm_exists_eps_optimal {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    (hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactExtAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {ε : ℝ} (hε : 0 < ε) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let C : ℝ := max D₀ (max D₀Plus (D₀ + ‖lamStar‖ * D₀Plus))
    let N₀ : ℕ := Nat.floor (C / ε) + 1
    0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        f (ergodicAvg x N) ≠ ⊤ ∧ g (ergodicAvg z N) ≠ ⊤ ∧
          (0 ≤ (f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal +
              ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ -
              ((f xStar).toReal + (g zStar).toReal) ∧
            (f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal +
              ⟪lamStar, A (ergodicAvg x N) + B (ergodicAvg z N) - c⟫_ℝ -
              ((f xStar).toReal + (g zStar).toReal) ≤ ε) ∧
          ‖A (ergodicAvg x N) + B (ergodicAvg z N) - c‖ ≤ ε ∧
          |(f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal -
              (f xStar).toReal - (g zStar).toReal| ≤ ε := by
  dsimp only
  refine ⟨Nat.succ_pos _, fun N hN ↦ ?_⟩
  set D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
  set C : ℝ := max D₀ (max D₀Plus (D₀ + ‖lamStar‖ * D₀Plus))
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) hN
  have hlt : C / ε < ((Nat.floor (C / ε) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (C / ε)
  have hle_N : C / ε ≤ (N : ℝ) := hlt.le.trans (Nat.cast_le.mpr hN)
  exact exact_ext_admm_eps_optimal hρ hf_conv hf_bot hg_conv hg_bot hdom htraj hsad hε N hN_pos
    hle_N

end ConvergenceRates

/-! ### Concrete witnesses and sharpness counterexample -/

section Witnesses

/-- Concrete saddle-point witness on `ℝ` for the two-sided extended-real objective
`f x = VariationalAnalysis.charIndicator (Set.Icc 0 2) x + ((x ^ 2 : ℝ) : EReal)` and
`g z = VariationalAnalysis.charIndicator (Set.Ici 1) z`, with `A = id`, `B = -id`, and `c = 0`:
`(1, 1, -2)` is an `IsAdmmSaddlePoint`. -/
theorem quadIccIci_isAdmmSaddlePoint :
    IsAdmmSaddlePoint
      (fun x : ℝ ↦
        VariationalAnalysis.charIndicator (Set.Icc (0 : ℝ) 2) x + ((x ^ 2 : ℝ) : EReal))
      (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) 1 1 (-2) := by
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h1_ici : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr le_rfl
  refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
  · simp [admmLagrangian_def]
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · by_cases hz : z ∈ Set.Ici (1 : ℝ)
      · have hz1 : (1 : ℝ) ≤ z := hz
        rw [admmLagrangian_def, admmLagrangian_def,
          VariationalAnalysis.charIndicator_of_mem h1_icc,
          VariationalAnalysis.charIndicator_of_mem h1_ici,
          VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hz]
        simp only [zero_add, add_zero, ContinuousLinearMap.id_apply, neg_apply, sub_zero,
          RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg (x - 1)]
      · simp only [admmLagrangian_def, VariationalAnalysis.charIndicator_of_mem hx, zero_add,
          VariationalAnalysis.charIndicator_of_notMem hz,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe, le_top]
    · simp only [admmLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.top_add_coe,
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _), le_top]

/-- Closed-form `x`-minimizer characterization on `ℝ` for
`f x = VariationalAnalysis.charIndicator (Set.Icc 0 2) x + ((x ^ 2 : ℝ) : EReal)`,
`A = id`, `B = -id`, `c = 0`, and `0 < ρ`:
`IsAdmmExtXMin ↔ x = min 2 (max 0 ((ρ * z - lam) / (2 + ρ)))`. -/
theorem quadIccIci_isAdmmExtXMin_iff {ρ : ℝ} (hρ : 0 < ρ) (z lam x : ℝ) :
    IsAdmmExtXMin
        (fun t : ℝ ↦ VariationalAnalysis.charIndicator (Set.Icc (0 : ℝ) 2) t +
          ((t ^ 2 : ℝ) : EReal))
        (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) ρ z lam x ↔
      x = min 2 (max 0 ((ρ * z - lam) / (2 + ρ))) := by
  set m : ℝ := (ρ * z - lam) / (2 + ρ)
  set x₀ : ℝ := min 2 (max 0 m)
  have hx₀_icc : x₀ ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hden : 2 + ρ ≠ 0 := by positivity
  have hsq_id : ∀ u : ℝ,
      u ^ 2 + lam * u + (ρ / 2) * (u - z) ^ 2 =
        ((2 + ρ) / 2) * (u - m) ^ 2 +
          ((ρ / 2) * z ^ 2 - ((2 + ρ) / 2) * m ^ 2) := fun u ↦ by
    dsimp only [m]; field_simp; ring
  have hopt_ineq : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 ≤ (x₀ - m) * (u - x₀) := by
    intro u hu
    rcases le_or_gt m 0 with hm0 | hm0
    · have hx0 : x₀ = 0 := by
        dsimp only [x₀]; rw [max_eq_left hm0]; norm_num
      rw [hx0, zero_sub, sub_zero]
      exact mul_nonneg (neg_nonneg.mpr hm0) hu.1
    · rcases le_or_gt m 2 with hm2 | hm2
      · have hxm : x₀ = m := by
          dsimp only [x₀]; rw [max_eq_right hm0.le, min_eq_right hm2]
        rw [hxm, sub_self, zero_mul]
      · have hx2 : x₀ = 2 := by
          dsimp only [x₀]; rw [max_eq_right hm0.le, min_eq_left hm2.le]
        rw [hx2]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm2.le) (sub_nonpos.mpr hu.2)
  constructor
  · intro hmin
    have hne : VariationalAnalysis.charIndicator (Set.Icc (0 : ℝ) 2) x₀ +
        ((x₀ ^ 2 : ℝ) : EReal) ≠ ⊤ := by
      rw [VariationalAnalysis.charIndicator_of_mem hx₀_icc, zero_add]
      exact EReal.coe_ne_top _
    have hx_top := hmin.ne_top_of_ne_top hne
    have hx_icc : x ∈ Set.Icc (0 : ℝ) 2 := by
      by_contra hx_not
      rw [VariationalAnalysis.charIndicator_of_notMem hx_not, EReal.top_add_coe] at hx_top
      exact hx_top rfl
    have hle := (isAdmmExtXMin_iff.mp hmin) x₀
    rw [VariationalAnalysis.charIndicator_of_mem hx_icc,
      VariationalAnalysis.charIndicator_of_mem hx₀_icc, zero_add, zero_add] at hle
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
      RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff,
      Real.norm_eq_abs, sq_abs] at hle
    have hx_eq_id := hsq_id x
    have hx₀_eq_id := hsq_id x₀
    have hsq_le : (x - m) ^ 2 ≤ (x₀ - m) ^ 2 := by nlinarith
    have hdiff_sq : (x - m) ^ 2 - (x₀ - m) ^ 2 =
        (x - x₀) ^ 2 + 2 * ((x₀ - m) * (x - x₀)) := by ring
    have hpos_prod := hopt_ineq x hx_icc
    have hx_eq : (x - x₀) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx_eq (sq_nonneg _)))
  · rintro rfl
    rw [isAdmmExtXMin_iff]
    intro y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 2
    · rw [VariationalAnalysis.charIndicator_of_mem hx₀_icc,
        VariationalAnalysis.charIndicator_of_mem hy, zero_add, zero_add]
      simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
        RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff,
        Real.norm_eq_abs, sq_abs]
      have hx₀_eq_id := hsq_id x₀
      have hy_eq_id := hsq_id y
      have hdiff_sq : (y - m) ^ 2 - (x₀ - m) ^ 2 =
          (y - x₀) ^ 2 + 2 * ((x₀ - m) * (y - x₀)) := by ring
      have hpos_prod := hopt_ineq y hy
      have hsq_le : (x₀ - m) ^ 2 ≤ (y - m) ^ 2 := by nlinarith [sq_nonneg (y - x₀)]
      nlinarith
    · rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.top_add_coe, EReal.top_add_coe]
      exact le_top

/-- Concrete infinite-horizon exact extended-real ADMM witness on `ℝ` for
`f x = charIndicator (Icc 0 2) x + ((x ^ 2 : ℝ) : EReal)` and `g = charIndicator (Ici 1)`,
starting from `(z₀, lam₀) = (0, 0)` with `ρ = 1`: `(1, 1, -2)` is an `IsAdmmSaddlePoint`,
the first two iterates are `(0, 1, -1)` and `(2 / 3, 1, -4 / 3)`, and the ergodic averages
satisfy the $O(1/N)$ rates and explicit `O(1/ε)` complexity threshold. -/
theorem quadIccIci_exact_ext_admm_witness :
    let A := ContinuousLinearMap.id ℝ ℝ
    let B := -ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → EReal := fun t ↦
      VariationalAnalysis.charIndicator (Set.Icc (0 : ℝ) 2) t + ((t ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
    ∃ (x z lam : ℕ → ℝ),
      z 0 = 0 ∧ lam 0 = 0 ∧
      IsExactExtAdmmTraj f g A B 0 1 x z lam ∧
      IsAdmmSaddlePoint f g A B 0 1 1 (-2) ∧
      (x 1 = 0 ∧ z 1 = 1 ∧ lam 1 = -1) ∧
      (x 2 = 2 / 3 ∧ z 2 = 1 ∧ lam 2 = -(4 / 3)) ∧
      (∀ {N : ℕ}, 0 < N →
        f (ergodicAvg x N) ≠ ⊤ ∧ g (ergodicAvg z N) ≠ ⊤ ∧
        ‖A (ergodicAvg x N) + B (ergodicAvg z N) - 0‖ ≤ 5 / (N : ℝ) ∧
        |(f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal - 1| ≤ (25 / 2) / (N : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ N : ℕ, Nat.floor ((25 / 2 : ℝ) / ε) + 1 ≤ N →
        ‖A (ergodicAvg x N) + B (ergodicAvg z N) - 0‖ ≤ ε ∧
        |(f (ergodicAvg x N)).toReal + (g (ergodicAvg z N)).toReal - 1| ≤ ε) := by
  dsimp only
  let A := ContinuousLinearMap.id ℝ ℝ
  let B := -ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → EReal := fun t ↦
    VariationalAnalysis.charIndicator (Set.Icc (0 : ℝ) 2) t + ((t ^ 2 : ℝ) : EReal)
  let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
  let stepX : ℝ × ℝ → ℝ := fun p ↦ min 2 (max 0 ((p.1 - p.2) / 3))
  let stepZ : ℝ → ℝ → ℝ := fun xNext lamk ↦ max 1 (xNext + lamk)
  let step : ℝ × ℝ → ℝ × ℝ := fun p ↦
    let xNext := stepX p
    let zNext := stepZ xNext p.2
    (zNext, admmDualUpdate A B 0 1 xNext zNext p.2)
  let state : ℕ → ℝ × ℝ := fun k ↦ step^[k] (0, 0)
  let x : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k + 1 => stepX (state k)
  let z : ℕ → ℝ := fun k ↦ (state k).1
  let lam : ℕ → ℝ := fun k ↦ (state k).2
  have htraj : IsExactExtAdmmTraj f g A B 0 1 x z lam := by
    intro k
    have hstate : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k (0, 0)
    have hz : z (k + 1) = stepZ (x (k + 1)) (lam k) := congrArg Prod.fst hstate
    have hlam : lam (k + 1) = admmDualUpdate A B 0 1 (x (k + 1)) (z (k + 1)) (lam k) := by
      rw [hz]; exact congrArg Prod.snd hstate
    refine ⟨?_, ?_, hlam⟩
    · rw [quadIccIci_isAdmmExtXMin_iff one_pos]
      change stepX (state k) = min 2 (max 0 (((1 : ℝ) * (state k).1 - (state k).2) / (2 + 1)))
      dsimp only [stepX]
      ring_nf
    · rw [quadIci_isAdmmZMin_iff one_pos]
      simpa [inv_one, stepZ] using hz
  have h1 : x 1 = 0 ∧ z 1 = 1 ∧ lam 1 = -1 := by
    have hx1 : x 1 = 0 := by norm_num [x, state, stepX]
    have hs1 : state 1 = (1, -1) := by
      change step (0, 0) = (1, -1)
      simp only [step, stepX, stepZ, admmDualUpdate_def, A, B, ContinuousLinearMap.id_apply,
        neg_apply, sub_zero, one_smul]
      norm_num
    exact ⟨hx1, congrArg Prod.fst hs1, congrArg Prod.snd hs1⟩
  have h2 : x 2 = 2 / 3 ∧ z 2 = 1 ∧ lam 2 = -(4 / 3) := by
    have hs1 : state 1 = (1, -1) := by
      change step (0, 0) = (1, -1)
      simp only [step, stepX, stepZ, admmDualUpdate_def, A, B, ContinuousLinearMap.id_apply,
        neg_apply, sub_zero, one_smul]
      norm_num
    have hx2 : x 2 = 2 / 3 := by
      change stepX (state 1) = 2 / 3
      rw [hs1]; dsimp only [stepX]; norm_num
    have hs2 : state 2 = (1, -(4 / 3)) := by
      change step (step (0, 0)) = (1, -(4 / 3))
      have hst1 : step (0, 0) = (1, -1) := hs1
      rw [hst1]
      simp only [step, stepX, stepZ, admmDualUpdate_def, A, B, ContinuousLinearMap.id_apply,
        neg_apply, sub_zero, one_smul]
      norm_num
    exact ⟨hx2, congrArg Prod.fst hs2, congrArg Prod.snd hs2⟩
  have hf_eq : ∀ t : ℝ, f t = if t ∈ Set.Icc (0 : ℝ) 2 then ((t ^ 2 : ℝ) : EReal) else ⊤ := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 2
    · simp [f, ht]
    · dsimp only [f]
      rw [VariationalAnalysis.charIndicator_of_notMem ht, EReal.top_add_coe,
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, hf_eq] at hp hq ⊢
    by_cases hp_icc : p.1 ∈ Set.Icc (0 : ℝ) 2
    · by_cases hq_icc : q.1 ∈ Set.Icc (0 : ℝ) 2
      · have hmem : (a • p + b • q).1 ∈ Set.Icc (0 : ℝ) 2 :=
          (convex_Icc (0 : ℝ) 2) hp_icc hq_icc ha hb hab
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_icc h)] at hp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_icc h)] at hq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
        rw [EReal.coe_le_coe_iff] at hp hq ⊢
        simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          at hp hq ⊢
        have hdiff : (a * p.1 + b * q.1) ^ 2 + a * b * (p.1 - q.1) ^ 2 =
            a * p.1 ^ 2 + b * q.1 ^ 2 := by
          have h1 : (a * p.1 + b * q.1) ^ 2 + a * b * (p.1 - q.1) ^ 2 =
              a * (a + b) * p.1 ^ 2 + b * (a + b) * q.1 ^ 2 := by ring
          rw [h1, hab, mul_one, mul_one]
        have hcomb : 0 ≤ a * b * (p.1 - q.1) ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_icc), top_le_iff] at hq
        exact absurd hq (EReal.coe_ne_top _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_icc), top_le_iff] at hp
      exact absurd hp (EReal.coe_ne_top _)
  have hf_bot : ∀ u, f u ≠ ⊥ := fun u ↦ by
    rw [hf_eq u]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]; exact EReal.coe_ne_bot _
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]; exact top_ne_bot
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Ici 1)
  have hg_bot : ∀ w, g w ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot _
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hdom : ∃ x₀ z₀, f x₀ ≠ ⊤ ∧ g z₀ ≠ ⊤ :=
    ⟨1, 1, (by simp only [f, VariationalAnalysis.charIndicator_of_mem h1_icc, zero_add, one_pow]
               exact EReal.coe_ne_top _),
      (by simp [g])⟩
  have hf1 : (f 1).toReal = 1 := by simp [f, h1_icc]
  have hg1 : (g 1).toReal = 0 := by simp [g]
  have hD0 : (1 / (2 * (1 : ℝ))) * ‖lam 0 - (-2 : ℝ)‖ ^ 2 +
      ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2 = 5 / 2 := by
    change (1 / (2 * (1 : ℝ))) * ‖(0 : ℝ) - (-2 : ℝ)‖ ^ 2 +
      ((1 : ℝ) / 2) * ‖B ((0 : ℝ) - 1)‖ ^ 2 = 5 / 2
    simp only [B, neg_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have hD0Plus : (1 / (2 * (1 : ℝ))) * (‖lam 0 - (-2 : ℝ)‖ + 1) ^ 2 +
      ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2 = 5 := by
    change (1 / (2 * (1 : ℝ))) * (‖(0 : ℝ) - (-2 : ℝ)‖ + 1) ^ 2 +
      ((1 : ℝ) / 2) * ‖B ((0 : ℝ) - 1)‖ ^ 2 = 5
    simp only [B, neg_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have hlam_norm : ‖(-2 : ℝ)‖ = 2 := by norm_num
  refine ⟨x, z, lam, rfl, rfl, htraj, quadIccIci_isAdmmSaddlePoint, h1, h2, ?_, ?_⟩
  · intro N hN
    have hrate := exact_ext_admm_ergodic_rate one_pos hf_conv hf_bot hg_conv hg_bot hdom htraj
      quadIccIci_isAdmmSaddlePoint hN
    dsimp only at hrate
    refine ⟨hrate.1, hrate.2.1, hrate.2.2.2.1.trans_eq (by rw [hD0Plus]), ?_⟩
    have hobj := hrate.2.2.2.2
    rw [hf1, hg1, hD0, hD0Plus, hlam_norm] at hobj
    norm_num at hobj
    exact hobj
  · intro ε hε N hN
    have hex := exact_ext_admm_exists_eps_optimal one_pos hf_conv hf_bot hg_conv hg_bot hdom
      htraj quadIccIci_isAdmmSaddlePoint hε
    dsimp only at hex
    have hC : max
        ((1 / (2 * (1 : ℝ))) * ‖lam 0 - (-2 : ℝ)‖ ^ 2 + ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2)
        (max
          ((1 / (2 * (1 : ℝ))) * (‖lam 0 - (-2 : ℝ)‖ + 1) ^ 2 +
            ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2)
          ((1 / (2 * (1 : ℝ))) * ‖lam 0 - (-2 : ℝ)‖ ^ 2 + ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2 +
            ‖(-2 : ℝ)‖ *
              ((1 / (2 * (1 : ℝ))) * (‖lam 0 - (-2 : ℝ)‖ + 1) ^ 2 +
                ((1 : ℝ) / 2) * ‖B (z 0 - 1)‖ ^ 2))) = 25 / 2 := by
      rw [hD0, hD0Plus, hlam_norm]; norm_num
    rw [hC] at hex
    have hres := hex.2 N hN
    rw [hf1, hg1] at hres
    refine ⟨hres.2.2.2.1, ?_⟩
    simpa only [sub_zero] using hres.2.2.2.2

/-- Sharpness counterexample for epigraph convexity in `ADMM.subgrad_of_isAdmmExtXMin`: on `ℝ`,
the proper non-convex extended-real function `f t = if t = 0 then 0 else if t = 2 then -1 else ⊤`
satisfies `∀ u, f u ≠ ⊥`, `f 2 ≠ ⊤`, and `IsAdmmExtXMin` at `x = 0` (`z = 0, lam = 0, ρ = 1`),
yet has non-convex epigraph and violates the convex variational inequality at `y = 2`. -/
theorem exists_isAdmmExtXMin_not_subgrad_nonconvex :
    ∃ (f : ℝ → EReal),
      (∀ u, f u ≠ ⊥) ∧
      f 2 ≠ ⊤ ∧
      ¬ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      IsAdmmExtXMin f (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) 0 1 0 0 0 ∧
      ¬ ((f 0).toReal - (f 2).toReal ≤
        ⟪(0 : ℝ) + (1 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ) 0 +
            (-ContinuousLinearMap.id ℝ ℝ) 0 - 0),
          (ContinuousLinearMap.id ℝ ℝ) (2 - 0)⟫_ℝ) := by
  let f : ℝ → EReal :=
    fun t ↦ if t = 0 then 0 else if t = 2 then ((-1 : ℝ) : EReal) else ⊤
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [f]
    split_ifs
    · exact EReal.zero_ne_bot
    · exact EReal.coe_ne_bot (-1)
    · exact top_ne_bot
  · dsimp only [f]
    rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact EReal.coe_ne_top (-1)
  · intro hconv
    have h0 : (0, (0 : ℝ)) ∈ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by simp [f]
    have h2 : (2, (-1 : ℝ)) ∈ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by simp [f]
    have hmid := hconv h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
    have hmid1 : f 1 ≤ ((-1 / 2 : ℝ) : EReal) := by
      convert hmid using 2 <;> norm_num
    have hf1 : f 1 = ⊤ := by simp [f]
    rw [hf1, top_le_iff] at hmid1
    exact EReal.coe_ne_top _ hmid1
  · rw [isAdmmExtXMin_iff]
    intro y
    simp only [ContinuousLinearMap.id_apply, neg_apply, neg_zero, add_zero, sub_zero,
      RCLike.inner_apply, conj_trivial, mul_zero, zero_pow two_ne_zero, Real.norm_eq_abs, sq_abs]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, zero_add, EReal.coe_zero]
    dsimp only [f]
    split_ifs with hy0 hy2
    · subst hy0; norm_num
    · subst hy2
      rw [← EReal.coe_add, EReal.coe_nonneg]
      norm_num
    · rw [EReal.top_add_coe]; exact le_top
  · have hf0 : f 0 = 0 := by simp [f]
    have hf2 : f 2 = ((-1 : ℝ) : EReal) := by simp [f]
    rw [hf0, hf2, EReal.toReal_zero, EReal.toReal_coe]
    simp

end Witnesses

end ADMM

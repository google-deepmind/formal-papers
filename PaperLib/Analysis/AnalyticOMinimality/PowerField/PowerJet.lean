module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PowerDiff
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Power-Polynomial Jets, Ray Taylor Bounds, and Uniform Vanishing Orders

This module builds the jet calculus and uniform vanishing-order engine for smooth `PowerVar`
manifolds in `(-1, 1)^n × (1/2, 2)^m`:

- `Real.dirTangentDerivPoly`, `Real.rayPoly`, `Real.iteratedDeriv_evalPowerPolyVec_comp_chart_ray`:
  exact polynomial formulas for all 1D iterated directional derivatives along rays in a
  real-analytic local graph chart `Ψ`, avoiding `iteratedFDeriv` multilinear-norm bookkeeping.
- `Real.VanishesToOrder`, `Real.exists_pow_bound_of_iterTangentDeriv_zero`:
  if all iterated tangent derivations of order `≤ k` vanish at `Ψ u₀`, then
  `|f (Ψ u)| ≤ M * ‖u - u₀‖ ^ (k + 1)` on a closed ball around `u₀`.
- `Real.exists_uniform_ball_sup_exponent_bound_analytic`:
  uniform polynomial lower bound on ball suprema of any `ℝ_an`-definable function via
  `Real.exists_uniform_puiseux_exponent_bound_analytic`.
- `Real.exists_uniform_vanishing_order_of_smooth`, `Real.exists_uniform_vanishing_order_dichotomy`:
  uniform Gabrielov–Łojasiewicz vanishing-order bound `K₀` on smooth `PowerVar` pieces.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### 1. Directional Tangent Derivations and Ray Derivative Polynomials -/

/-- Directional tangent derivation along `w : Fin d → ℝ` on a `{H = 0}` smooth chart. -/
noncomputable def dirTangentDerivPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (f : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  ∑ j : Fin d, MvPolynomial.C (w j) * tangentDerivPoly exps e H j f

lemma dirTangentDerivPoly_def {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    dirTangentDerivPoly exps e H w f =
      ∑ j : Fin d, MvPolynomial.C (w j) * tangentDerivPoly exps e H j f := rfl

lemma evalPowerPolyVec_dirTangentDerivPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (dirTangentDerivPoly exps e H w f) z =
      ∑ j : Fin d, w j * evalPowerPolyVec exps (tangentDerivPoly exps e H j f) z := by
  simp only [dirTangentDerivPoly_def, evalPowerPolyVec_def, evalPowerPoly_def, map_sum, map_mul,
    MvPolynomial.eval_C]

lemma tangentDerivPoly_C_mul {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d) (a : ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j (MvPolynomial.C a * P) =
      MvPolynomial.C a * tangentDerivPoly exps e H j P := by
  rw [tangentDerivPoly_mul, tangentDerivPoly_C, zero_mul, zero_add]

lemma tangentDerivPoly_sum {n m s c d : ℕ} {ι : Type*} (S : Finset ι)
    (exps : Fin s → ℝ) (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (P : ι → MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j (∑ i ∈ S, P i) =
      ∑ i ∈ S, tangentDerivPoly exps e H j (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using tangentDerivPoly_C exps e H j 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tangentDerivPoly_add, ih]

lemma dirTangentDerivPoly_C {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ) (a : ℝ) :
    dirTangentDerivPoly exps e H w (MvPolynomial.C a) = 0 := by
  simp [dirTangentDerivPoly_def, tangentDerivPoly_C]

lemma dirTangentDerivPoly_add {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    dirTangentDerivPoly exps e H w (P + Q) =
      dirTangentDerivPoly exps e H w P + dirTangentDerivPoly exps e H w Q := by
  simp only [dirTangentDerivPoly_def, tangentDerivPoly_add, mul_add, Finset.sum_add_distrib]

lemma dirTangentDerivPoly_mul {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    dirTangentDerivPoly exps e H w (P * Q) =
      dirTangentDerivPoly exps e H w P * Q + P * dirTangentDerivPoly exps e H w Q := by
  simp only [dirTangentDerivPoly_def, tangentDerivPoly_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring

lemma dirTangentDerivPoly_sum {n m s c d : ℕ} {ι : Type*} (S : Finset ι)
    (exps : Fin s → ℝ) (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (P : ι → MvPolynomial (PowerVar n m s) ℝ) :
    dirTangentDerivPoly exps e H w (∑ i ∈ S, P i) =
      ∑ i ∈ S, dirTangentDerivPoly exps e H w (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using dirTangentDerivPoly_C exps e H w 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dirTangentDerivPoly_add, ih]

/-- Numerator polynomial for the `k`-th derivative along the ray `τ ↦ u₀ + τ • w`:
`(iteratedDeriv k (f ∘ Ψ ∘ ray)) t = eval (rayPoly k w f) / (eval Δ)^(2 * k)`. -/
noncomputable def rayPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ) :
    ℕ → MvPolynomial (PowerVar n m s) ℝ → MvPolynomial (PowerVar n m s) ℝ
  | 0, f => f
  | k + 1, f =>
    jacDetPoly exps e H * dirTangentDerivPoly exps e H w (rayPoly exps e H w k f) -
      MvPolynomial.C ((2 * k : ℕ) : ℝ) *
        dirTangentDerivPoly exps e H w (jacDetPoly exps e H) * rayPoly exps e H w k f

@[simp] lemma rayPoly_zero {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    rayPoly exps e H w 0 f = f := rfl

@[simp] lemma rayPoly_succ {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (w : Fin d → ℝ) (k : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    rayPoly exps e H w (k + 1) f =
      jacDetPoly exps e H * dirTangentDerivPoly exps e H w (rayPoly exps e H w k f) -
        MvPolynomial.C ((2 * k : ℕ) : ℝ) *
          dirTangentDerivPoly exps e H w (jacDetPoly exps e H) * rayPoly exps e H w k f := rfl

lemma hasDerivAt_evalPowerPolyVec_comp_chart_ray_dir {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {u₀ w : Fin d → ℝ} {t : ℝ} (ht : u₀ + t • w ∈ U)
    (hΨ_diff : DifferentiableAt ℝ Ψ (u₀ + t • w))
    (hΨ_pos : Ψ (u₀ + t • w) ∈ posYDomain n m)
    (hΨ_free : ∀ u' ∈ U, ∀ j' : Fin d, Ψ u' (e (Sum.inr j')) = u' j')
    (hΨ_H : ∀ u' ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u') = 0)
    (hdet : evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w)) ≠ 0)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    HasDerivAt (fun τ ↦ evalPowerPolyVec exps f (Ψ (u₀ + τ • w)))
      (evalPowerPolyVec exps (dirTangentDerivPoly exps e H w f) (Ψ (u₀ + t • w)) /
        evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w))) t := by
  have hd := hasDerivAt_evalPowerPolyVec_comp_chart_ray exps e H hU ht hΨ_diff hΨ_pos
    hΨ_free hΨ_H hdet f
  refine hd.congr_deriv ?_
  rw [evalPowerPolyVec_dirTangentDerivPoly, Finset.sum_div]

/-- Exact rational-polynomial formula for every `k`-th directional derivative along a ray
`τ ↦ u₀ + τ • w` lying inside a smooth graph chart `Ψ`. -/
theorem iteratedDeriv_evalPowerPolyVec_comp_chart_ray {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {u₀ w : Fin d → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI_sub : ∀ τ ∈ I, u₀ + τ • w ∈ U)
    (hΨ_diff : ∀ u ∈ U, DifferentiableAt ℝ Ψ u)
    (hΨ_pos : ∀ u ∈ U, Ψ u ∈ posYDomain n m)
    (hΨ_free : ∀ u ∈ U, ∀ j : Fin d, Ψ u (e (Sum.inr j)) = u j)
    (hΨ_H : ∀ u ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u) = 0)
    (hΨ_det : ∀ u ∈ U, evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) ≠ 0)
    (f : MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) :
    ∀ t ∈ I, iteratedDeriv k (fun τ ↦ evalPowerPolyVec exps f (Ψ (u₀ + τ • w))) t =
      evalPowerPolyVec exps (rayPoly exps e H w k f) (Ψ (u₀ + t • w)) /
        (evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w))) ^ (2 * k) := by
  induction k with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro t ht
    have hmem : I ∈ 𝓝 t := hI.mem_nhds ht
    have hEq : iteratedDeriv k (fun τ ↦ evalPowerPolyVec exps f (Ψ (u₀ + τ • w))) =ᶠ[𝓝 t]
        fun τ ↦ evalPowerPolyVec exps (rayPoly exps e H w k f) (Ψ (u₀ + τ • w)) /
          (evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + τ • w))) ^ (2 * k) :=
      Filter.eventually_of_mem hmem ih
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    have hu : u₀ + t • w ∈ U := hI_sub t ht
    have hq : evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w)) ≠ 0 := hΨ_det _ hu
    have hP : HasDerivAt
        (fun τ ↦ evalPowerPolyVec exps (rayPoly exps e H w k f) (Ψ (u₀ + τ • w)))
        (evalPowerPolyVec exps (dirTangentDerivPoly exps e H w (rayPoly exps e H w k f))
          (Ψ (u₀ + t • w)) /
          evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w))) t :=
      hasDerivAt_evalPowerPolyVec_comp_chart_ray_dir exps e H hU hu (hΨ_diff _ hu)
        (hΨ_pos _ hu) hΨ_free hΨ_H hq _
    have hΔ : HasDerivAt
        (fun τ ↦ evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + τ • w)))
        (evalPowerPolyVec exps (dirTangentDerivPoly exps e H w (jacDetPoly exps e H))
          (Ψ (u₀ + t • w)) /
          evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w))) t :=
      hasDerivAt_evalPowerPolyVec_comp_chart_ray_dir exps e H hU hu (hΨ_diff _ hu)
        (hΨ_pos _ hu) hΨ_free hΨ_H hq _
    have hQ := hΔ.pow (2 * k)
    have hdiv : HasDerivAt
        (fun τ ↦ evalPowerPolyVec exps (rayPoly exps e H w k f) (Ψ (u₀ + τ • w)) /
          (evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + τ • w))) ^ (2 * k)) _ t :=
      hP.div hQ (pow_ne_zero (2 * k) hq)
    rw [hdiv.deriv]
    simp only [rayPoly_succ, evalPowerPolyVec_sub, evalPowerPolyVec_mul, evalPowerPolyVec_C]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.cast_zero, pow_zero, zero_mul, sub_zero, mul_one,
        Nat.zero_add]
      field_simp [hq]
      ring
    | succ k' =>
      have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      rw [hsub]
      have hexp1 : 2 * (k' + 1) = 2 * k' + 2 := by omega
      have hexp2 : 2 * (k' + 2) = 2 * k' + 4 := by omega
      rw [hexp1, hexp2]
      field_simp [hq]
      ring

/-- A family of `PowerVar` polynomials depending continuously and finitely-linearly on a direction
vector `w : Fin d → ℝ`. -/
def IsPolyInW {n m s d : ℕ}
    (Φ : (Fin d → ℝ) → MvPolynomial (PowerVar n m s) ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → (Fin d → ℝ) → ℝ)
    (P : ι → MvPolynomial (PowerVar n m s) ℝ),
    (∀ i, Continuous (c i)) ∧ ∀ w, Φ w = ∑ i : ι, MvPolynomial.C (c i w) * P i

lemma isPolyInW_def {n m s d : ℕ}
    (Φ : (Fin d → ℝ) → MvPolynomial (PowerVar n m s) ℝ) :
    IsPolyInW Φ =
      (∃ (ι : Type) (_ : Fintype ι) (c : ι → (Fin d → ℝ) → ℝ)
        (P : ι → MvPolynomial (PowerVar n m s) ℝ),
        (∀ i, Continuous (c i)) ∧ ∀ w, Φ w = ∑ i : ι, MvPolynomial.C (c i w) * P i) := rfl

lemma isPolyInW_const {n m s d : ℕ} (f : MvPolynomial (PowerVar n m s) ℝ) :
    IsPolyInW (fun _ : Fin d → ℝ ↦ f) :=
  ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ f, fun _ ↦ continuous_const,
    fun _ ↦ by simp⟩

lemma isPolyInW_sub {n m s d : ℕ}
    {Φ₁ Φ₂ : (Fin d → ℝ) → MvPolynomial (PowerVar n m s) ℝ}
    (h₁ : IsPolyInW Φ₁) (h₂ : IsPolyInW Φ₂) :
    IsPolyInW (fun w ↦ Φ₁ w - Φ₂ w) := by
  rcases h₁ with ⟨ι₁, _, c₁, P₁, hc₁, hΦ₁⟩
  rcases h₂ with ⟨ι₂, _, c₂, P₂, hc₂, hΦ₂⟩
  refine ⟨ι₁ ⊕ ι₂, inferInstance,
    Sum.elim c₁ (fun i w ↦ -c₂ i w), Sum.elim P₁ P₂, ?_, fun w ↦ ?_⟩
  · rintro (i | i)
    · exact hc₁ i
    · exact (hc₂ i).neg
  · dsimp only
    rw [Fintype.sum_sum_type, hΦ₁ w, hΦ₂ w, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_neg]

lemma isPolyInW_mul {n m s d : ℕ}
    {Φ₁ Φ₂ : (Fin d → ℝ) → MvPolynomial (PowerVar n m s) ℝ}
    (h₁ : IsPolyInW Φ₁) (h₂ : IsPolyInW Φ₂) :
    IsPolyInW (fun w ↦ Φ₁ w * Φ₂ w) := by
  rcases h₁ with ⟨ι₁, _, c₁, P₁, hc₁, hΦ₁⟩
  rcases h₂ with ⟨ι₂, _, c₂, P₂, hc₂, hΦ₂⟩
  refine ⟨ι₁ × ι₂, inferInstance,
    fun p w ↦ c₁ p.1 w * c₂ p.2 w, fun p ↦ P₁ p.1 * P₂ p.2,
    fun p ↦ (hc₁ p.1).mul (hc₂ p.2), fun w ↦ ?_⟩
  dsimp only
  rw [hΦ₁ w, hΦ₂ w, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

lemma isPolyInW_dirTangentDerivPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Φ : (Fin d → ℝ) → MvPolynomial (PowerVar n m s) ℝ} (hΦ : IsPolyInW Φ) :
    IsPolyInW (fun w ↦ dirTangentDerivPoly exps e H w (Φ w)) := by
  rcases hΦ with ⟨ι, _, cF, P, hcF, hEq⟩
  refine ⟨Fin d × ι, inferInstance,
    fun p w ↦ w p.1 * cF p.2 w,
    fun p ↦ tangentDerivPoly exps e H p.1 (P p.2),
    fun p ↦ (continuous_apply p.1).mul (hcF p.2), fun w ↦ ?_⟩
  dsimp only
  rw [dirTangentDerivPoly_def, hEq w, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tangentDerivPoly_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tangentDerivPoly_C_mul, map_mul, mul_assoc]

lemma isPolyInW_rayPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    IsPolyInW (fun w ↦ rayPoly exps e H w k f) := by
  induction k with
  | zero => exact isPolyInW_const f
  | succ k ih =>
    refine isPolyInW_sub
      (isPolyInW_mul (isPolyInW_const (jacDetPoly exps e H))
        (isPolyInW_dirTangentDerivPoly exps e H ih))
      (isPolyInW_mul
        (isPolyInW_mul (isPolyInW_const (MvPolynomial.C ((2 * k : ℕ) : ℝ)))
          (isPolyInW_dirTangentDerivPoly exps e H (isPolyInW_const (jacDetPoly exps e H))))
        ih)

lemma continuousOn_evalPowerPolyVec_rayPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {S : Set (Fin d → ℝ)}
    (hΨ_cont : ContinuousOn Ψ S) (hΨ_pos : ∀ u ∈ S, Ψ u ∈ posYDomain n m)
    (k : ℕ) (f : MvPolynomial (PowerVar n m s) ℝ) :
    ContinuousOn
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        evalPowerPolyVec exps (rayPoly exps e H p.1 k f) (Ψ p.2))
      (Set.univ ×ˢ S) := by
  rcases isPolyInW_rayPoly exps e H k f with ⟨ι, _, cF, P, hcF, hEq⟩
  have hfun : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        evalPowerPolyVec exps (rayPoly exps e H p.1 k f) (Ψ p.2)) =
      fun p ↦ ∑ i : ι, cF i p.1 * evalPowerPolyVec exps (P i) (Ψ p.2) := by
    ext ⟨w, u⟩
    have hEqw : rayPoly exps e H w k f = ∑ i : ι, MvPolynomial.C (cF i w) * P i := hEq w
    dsimp only
    rw [hEqw]
    simp only [evalPowerPolyVec_def, evalPowerPoly_def, map_sum, map_mul, MvPolynomial.eval_C]
  rw [hfun]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  refine ((hcF i).comp continuous_fst).continuousOn.mul ?_
  exact (continuousOn_evalPowerPolyVec exps (P i)).comp
    (hΨ_cont.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
    fun p hp ↦ hΨ_pos p.2 hp.2

/-! ### 2. Vanishing Order and Taylor Ray Bound -/

/-- `f` vanishes to tangent order `r` at `z₀` if every iterated tangent derivation of length `≤ r`
evaluates to `0` at `z₀`. -/
def VanishesToOrder {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (z₀ : Fin (n + m) → ℝ) (r : ℕ) (f : MvPolynomial (PowerVar n m s) ℝ) : Prop :=
  ∀ α : List (Fin d), α.length ≤ r →
    evalPowerPolyVec exps (iterTangentDerivPoly exps e H α f) z₀ = 0

lemma vanishesToOrder_def {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (z₀ : Fin (n + m) → ℝ) (r : ℕ) (f : MvPolynomial (PowerVar n m s) ℝ) :
    VanishesToOrder exps e H z₀ r f =
      (∀ α : List (Fin d), α.length ≤ r →
        evalPowerPolyVec exps (iterTangentDerivPoly exps e H α f) z₀ = 0) := rfl

lemma iterTangentDerivPoly_add {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (α : List (Fin d))
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H α (P + Q) =
      iterTangentDerivPoly exps e H α P + iterTangentDerivPoly exps e H α Q := by
  induction α with
  | nil => rfl
  | cons j α ih => simp only [iterTangentDerivPoly_cons, ih, tangentDerivPoly_add]

lemma iterTangentDerivPoly_sub {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (α : List (Fin d))
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H α (P - Q) =
      iterTangentDerivPoly exps e H α P - iterTangentDerivPoly exps e H α Q := by
  induction α with
  | nil => rfl
  | cons j α ih => simp only [iterTangentDerivPoly_cons, ih, tangentDerivPoly_sub]

lemma iterTangentDerivPoly_C_mul {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (α : List (Fin d)) (a : ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H α (MvPolynomial.C a * P) =
      MvPolynomial.C a * iterTangentDerivPoly exps e H α P := by
  induction α with
  | nil => rfl
  | cons j α ih => simp only [iterTangentDerivPoly_cons, ih, tangentDerivPoly_C_mul]

lemma iterTangentDerivPoly_sum {n m s c d : ℕ} {ι : Type*} (S : Finset ι)
    (exps : Fin s → ℝ) (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (α : List (Fin d))
    (P : ι → MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H α (∑ i ∈ S, P i) =
      ∑ i ∈ S, iterTangentDerivPoly exps e H α (P i) := by
  induction α with
  | nil => rfl
  | cons j α ih => simp only [iterTangentDerivPoly_cons, ih, tangentDerivPoly_sum]

lemma vanishesToOrder_mono {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {f : MvPolynomial (PowerVar n m s) ℝ}
    (hf : VanishesToOrder exps e H z₀ r₂ f) :
    VanishesToOrder exps e H z₀ r₁ f :=
  fun α hα ↦ hf α (hα.trans hr)

lemma vanishesToOrder_add {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ} {P Q : MvPolynomial (PowerVar n m s) ℝ}
    (hP : VanishesToOrder exps e H z₀ r P) (hQ : VanishesToOrder exps e H z₀ r Q) :
    VanishesToOrder exps e H z₀ r (P + Q) := fun α hα ↦ by
  rw [iterTangentDerivPoly_add, evalPowerPolyVec_add, hP α hα, hQ α hα, add_zero]

lemma vanishesToOrder_sub {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ} {P Q : MvPolynomial (PowerVar n m s) ℝ}
    (hP : VanishesToOrder exps e H z₀ r P) (hQ : VanishesToOrder exps e H z₀ r Q) :
    VanishesToOrder exps e H z₀ r (P - Q) := fun α hα ↦ by
  rw [iterTangentDerivPoly_sub, evalPowerPolyVec_sub, hP α hα, hQ α hα, sub_zero]

lemma vanishesToOrder_C_mul {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ} (a : ℝ) {P : MvPolynomial (PowerVar n m s) ℝ}
    (hP : VanishesToOrder exps e H z₀ r P) :
    VanishesToOrder exps e H z₀ r (MvPolynomial.C a * P) := fun α hα ↦ by
  rw [iterTangentDerivPoly_C_mul, evalPowerPolyVec_mul, hP α hα, mul_zero]

lemma vanishesToOrder_sum {n m s c d : ℕ} {ι : Type*} (S : Finset ι)
    {exps : Fin s → ℝ} {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ} {P : ι → MvPolynomial (PowerVar n m s) ℝ}
    (hP : ∀ i ∈ S, VanishesToOrder exps e H z₀ r (P i)) :
    VanishesToOrder exps e H z₀ r (∑ i ∈ S, P i) := fun α hα ↦ by
  rw [iterTangentDerivPoly_sum, evalPowerPolyVec_def, evalPowerPoly_def, map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hP i hi α hα

lemma vanishesToOrder_tangentDerivPoly {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ} (j : Fin d) {f : MvPolynomial (PowerVar n m s) ℝ}
    (hf : VanishesToOrder exps e H z₀ (r + 1) f) :
    VanishesToOrder exps e H z₀ r (tangentDerivPoly exps e H j f) := fun α hα ↦ by
  have hlen : (α ++ [j]).length ≤ r + 1 := by simp; omega
  have heq : iterTangentDerivPoly exps e H (α ++ [j]) f =
      iterTangentDerivPoly exps e H α (tangentDerivPoly exps e H j f) := by
    rw [iterTangentDerivPoly_append]; rfl
  rw [← heq]
  exact hf (α ++ [j]) hlen

lemma vanishesToOrder_dirTangentDerivPoly {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ} (w : Fin d → ℝ)
    {f : MvPolynomial (PowerVar n m s) ℝ}
    (hf : VanishesToOrder exps e H z₀ (r + 1) f) :
    VanishesToOrder exps e H z₀ r (dirTangentDerivPoly exps e H w f) := by
  rw [dirTangentDerivPoly_def]
  exact vanishesToOrder_sum Finset.univ fun j _ ↦
    vanishesToOrder_C_mul (w j) (vanishesToOrder_tangentDerivPoly j hf)

lemma vanishesToOrder_mul_right {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} {r : ℕ}
    (Q : MvPolynomial (PowerVar n m s) ℝ) {P : MvPolynomial (PowerVar n m s) ℝ}
    (hP : VanishesToOrder exps e H z₀ r P) :
    VanishesToOrder exps e H z₀ r (Q * P) := by
  induction r generalizing Q P with
  | zero =>
    intro α hα
    obtain rfl : α = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hα)
    have hP0 : evalPowerPolyVec exps P z₀ = 0 := by
      simpa only [iterTangentDerivPoly_nil] using hP [] (Nat.zero_le 0)
    rw [iterTangentDerivPoly_nil, evalPowerPolyVec_mul, hP0, mul_zero]
  | succ r ih =>
    intro α hα
    rcases List.eq_nil_or_concat α with rfl | ⟨β, j, rfl⟩
    · have hP0 : evalPowerPolyVec exps P z₀ = 0 := by
        simpa only [iterTangentDerivPoly_nil] using hP [] (Nat.zero_le _)
      rw [iterTangentDerivPoly_nil, evalPowerPolyVec_mul, hP0, mul_zero]
    · have hβ : β.length ≤ r := by simp at hα; omega
      rw [List.concat_eq_append]
      have h1 : iterTangentDerivPoly exps e H (β ++ [j]) (Q * P) =
          iterTangentDerivPoly exps e H β (tangentDerivPoly exps e H j (Q * P)) := by
        rw [iterTangentDerivPoly_append]; rfl
      rw [h1, tangentDerivPoly_mul, iterTangentDerivPoly_add, evalPowerPolyVec_add]
      have hP_r : VanishesToOrder exps e H z₀ r P :=
        vanishesToOrder_mono (Nat.le_succ r) hP
      have hDP_r : VanishesToOrder exps e H z₀ r (tangentDerivPoly exps e H j P) :=
        vanishesToOrder_tangentDerivPoly j hP
      rw [ih (tangentDerivPoly exps e H j Q) hP_r β hβ, ih Q hDP_r β hβ, add_zero]

lemma vanishesToOrder_rayPoly {n m s c d : ℕ} {exps : Fin s → ℝ}
    {e : Fin c ⊕ Fin d ≃ Fin (n + m)}
    {H : Fin c → MvPolynomial (PowerVar n m s) ℝ}
    {z₀ : Fin (n + m) → ℝ} (w : Fin d → ℝ) (k r : ℕ)
    {f : MvPolynomial (PowerVar n m s) ℝ}
    (hf : VanishesToOrder exps e H z₀ (k + r) f) :
    VanishesToOrder exps e H z₀ r (rayPoly exps e H w k f) := by
  induction k generalizing r with
  | zero =>
    simpa only [Nat.zero_add, rayPoly_zero] using hf
  | succ k ih =>
    rw [rayPoly_succ]
    have h1 : VanishesToOrder exps e H z₀ (r + 1) (rayPoly exps e H w k f) :=
      ih (r + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 r] using hf)
    have h2 : VanishesToOrder exps e H z₀ r (rayPoly exps e H w k f) :=
      vanishesToOrder_mono (Nat.le_succ r) h1
    exact vanishesToOrder_sub
      (vanishesToOrder_mul_right _ (vanishesToOrder_dirTangentDerivPoly w h1))
      (vanishesToOrder_mul_right _ h2)

/-- **Taylor Ray Bound**: if `f` vanishes to tangent order `k` at `Ψ u₀` on an analytic chart `Ψ`,
then `|f (Ψ u)| ≤ M * ‖u - u₀‖ ^ (k + 1)` on a closed ball around `u₀`. -/
theorem exists_pow_bound_of_iterTangentDeriv_zero {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {u₀ : Fin d → ℝ} (hu₀ : u₀ ∈ U)
    (hΨ_an : ∀ u ∈ U, AnalyticAt ℝ Ψ u)
    (hΨ_pos : ∀ u ∈ U, Ψ u ∈ posYDomain n m)
    (hΨ_free : ∀ u ∈ U, ∀ j : Fin d, Ψ u (e (Sum.inr j)) = u j)
    (hΨ_H : ∀ u ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u) = 0)
    (hΨ_det : ∀ u ∈ U, evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) ≠ 0)
    (k : ℕ) (f : MvPolynomial (PowerVar n m s) ℝ)
    (hvan : VanishesToOrder exps e H (Ψ u₀) k f) :
    ∃ δ > 0, ∃ M ≥ 0, Metric.closedBall u₀ δ ⊆ U ∧
      ∀ u ∈ Metric.closedBall u₀ δ,
        |evalPowerPolyVec exps f (Ψ u)| ≤ M * ‖u - u₀‖ ^ (k + 1) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have h2δ_sub : Metric.closedBall u₀ (2 * δ) ⊆ U := fun u hu ↦
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by dsimp only [δ]; linarith))
  have hδ_sub : Metric.closedBall u₀ δ ⊆ U := fun u hu ↦
    h2δ_sub (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu).trans (by linarith)))
  have hΨ_diff : ∀ u ∈ U, DifferentiableAt ℝ Ψ u := fun u hu ↦ (hΨ_an u hu).differentiableAt
  have hΨ_cont_δ : ContinuousOn Ψ (Metric.closedBall u₀ δ) :=
    fun u hu ↦ (hΨ_diff u (hδ_sub hu)).continuousAt.continuousWithinAt
  let K : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    Metric.closedBall (0 : Fin d → ℝ) 1 ×ˢ Metric.closedBall u₀ δ
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Fin d → ℝ) 1).prod (isCompact_closedBall u₀ δ)
  let Q : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
    |evalPowerPolyVec exps (rayPoly exps e H p.1 (k + 1) f) (Ψ p.2) /
      (evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ p.2)) ^ (2 * (k + 1))|
  have hQ_cont : ContinuousOn Q K := by
    have hnum : ContinuousOn
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          evalPowerPolyVec exps (rayPoly exps e H p.1 (k + 1) f) (Ψ p.2)) K :=
      (continuousOn_evalPowerPolyVec_rayPoly exps e H hΨ_cont_δ
        (fun u hu ↦ hΨ_pos u (hδ_sub hu)) (k + 1) f).mono fun p hp ↦ ⟨trivial, hp.2⟩
    have hΨ_snd : ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Ψ p.2) K :=
      hΨ_cont_δ.comp continuous_snd.continuousOn fun p hp ↦ hp.2
    have hden : ContinuousOn
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ p.2)) ^ (2 * (k + 1))) K :=
      ((continuousOn_evalPowerPolyVec exps (jacDetPoly exps e H)).comp
        hΨ_snd fun p hp ↦ hΨ_pos p.2 (hδ_sub hp.2)).pow (2 * (k + 1))
    exact (hnum.div hden fun p hp ↦ pow_ne_zero _ (hΨ_det p.2 (hδ_sub hp.2))).abs
  have hK_ne : K.Nonempty := ⟨(0, u₀), Metric.mem_closedBall_self zero_le_one,
    Metric.mem_closedBall_self hδ.le⟩
  obtain ⟨p_max, _, hp_max⟩ := hK_compact.exists_isMaxOn hK_ne hQ_cont
  let C : ℝ := max (Q p_max) 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hQ_le : ∀ p ∈ K, Q p ≤ C := fun p hp ↦ (hp_max hp).trans (le_max_left _ _)
  let M : ℝ := C / (Nat.factorial k : ℝ)
  have hM_nonneg : 0 ≤ M := div_nonneg hC_nonneg (Nat.cast_nonneg _)
  refine ⟨δ, hδ, M, hM_nonneg, hδ_sub, fun u hu ↦ ?_⟩
  by_cases hu_eq : u = u₀
  · subst hu_eq
    have h0 : evalPowerPolyVec exps f (Ψ u) = 0 := by
      simpa only [iterTangentDerivPoly_nil] using hvan [] (Nat.zero_le k)
    rw [h0, abs_zero, sub_self, norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
  · let r : ℝ := ‖u - u₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hu_eq)
    have hr_le : r ≤ δ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu
    let w : Fin d → ℝ := r⁻¹ • (u - u₀)
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hw_mem : w ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hw_norm]
    have hu_ray : u₀ + r • w = u := by
      simp only [w, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
    let I : Set ℝ := Set.Ioo (-δ) (r + δ)
    have hI_open : IsOpen I := isOpen_Ioo
    have hI_sub : ∀ τ ∈ I, u₀ + τ • w ∈ U := fun τ hτ ↦ by
      refine h2δ_sub ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hw_norm, mul_one, abs_le]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2, hr_le]⟩
    have hIcc_sub_I : Set.Icc (0 : ℝ) r ⊆ I := fun τ hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    let g : ℝ → ℝ := fun τ ↦ evalPowerPolyVec exps f (Ψ (u₀ + τ • w))
    have hg_an : ∀ τ ∈ I, AnalyticAt ℝ g τ := fun τ hτ ↦ by
      have haff : AnalyticAt ℝ (fun t : ℝ ↦ u₀ + t • w) τ :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hΨaff : AnalyticAt ℝ (Ψ ∘ fun t : ℝ ↦ u₀ + t • w) τ :=
        (hΨ_an (u₀ + τ • w) (hI_sub τ hτ)).comp_of_eq haff rfl
      exact (analyticAt_evalPowerPolyVec exps f (hΨ_pos _ (hI_sub τ hτ))).comp_of_eq hΨaff rfl
    have hg_cd : ContDiffOn ℝ (k + 1) g (Set.Icc 0 r) := fun τ hτ ↦
      ((hg_an τ (hIcc_sub_I hτ)).contDiffAt.of_le le_top).contDiffWithinAt
    have hderiv_eq : ∀ j : ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) r,
        iteratedDerivWithin j g (Set.Icc 0 r) τ =
          evalPowerPolyVec exps (rayPoly exps e H w j f) (Ψ (u₀ + τ • w)) /
            (evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + τ • w))) ^ (2 * j) := by
      intro j τ hτ
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr_pos)
        ((hg_an τ (hIcc_sub_I hτ)).contDiffAt.of_le le_top) hτ]
      exact iteratedDeriv_evalPowerPolyVec_comp_chart_ray exps e H hU hI_open hI_sub
        hΨ_diff hΨ_pos hΨ_free hΨ_H hΨ_det f j τ (hIcc_sub_I hτ)
    have htaylor_zero : taylorWithinEval g k (Set.Icc 0 r) 0 r = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hderiv_eq j 0 ⟨le_rfl, hr_pos.le⟩, zero_smul, add_zero]
      have hvan_j : VanishesToOrder exps e H (Ψ u₀) 0 (rayPoly exps e H w j f) :=
        vanishesToOrder_rayPoly w j 0
          (vanishesToOrder_mono (by omega) hvan)
      have hnum0 : evalPowerPolyVec exps (rayPoly exps e H w j f) (Ψ u₀) = 0 := by
        simpa only [iterTangentDerivPoly_nil] using hvan_j [] (Nat.zero_le 0)
      simp [hnum0]
    have hbound : ∀ τ ∈ Set.Icc (0 : ℝ) r,
        ‖iteratedDerivWithin (k + 1) g (Set.Icc 0 r) τ‖ ≤ C := fun τ hτ ↦ by
      rw [hderiv_eq (k + 1) τ hτ, Real.norm_eq_abs]
      refine hQ_le (w, u₀ + τ • w) ⟨hw_mem, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hw_norm, mul_one, abs_of_nonneg hτ.1]
      exact hτ.2.trans hr_le
    have hrem := taylor_mean_remainder_bound hg_cd ⟨hr_pos.le, le_rfl⟩ hbound
    rw [htaylor_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hrem
    have hgr : g r = evalPowerPolyVec exps f (Ψ u) := by simp only [g, hu_ray]
    rw [← hgr]
    calc |g r| ≤ C * r ^ (k + 1) / (Nat.factorial k : ℝ) := hrem
      _ = M * ‖u - u₀‖ ^ (k + 1) := by simp only [M, r]; ring

/-! ### 3. Uniform Ball-Sup Exponent Bound in `ℝ_an` -/

lemma isDefFun_extend_zero_of_definable {D : OMinimalStructure} {N : ℕ}
    {V : Set (Fin N → ℝ)} [DecidablePred (· ∈ V)] {g : (Fin N → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) :
    D.IsDefinableFun Set.univ (fun z ↦ if z ∈ V then g z else 0) := by
  have hV : D.IsDefinable V := hg.definable_domain
  have hV' : D.IsDefinable {w : Fin (N + 1) → ℝ | Fin.init w ∈ V} :=
    OMinimalStructure.isDef_preimage_map (OMinimalStructure.isDef_map_init D N) hV
  have h0 : D.IsDefinable {w : Fin (N + 1) → ℝ | w (Fin.last N) = 0} :=
    OMinimalStructure.isDef_fun_eq (OMinimalStructure.isDef_fun_last D N)
      (OMinimalStructure.isDef_fun_const D (N + 1) 0)
  refine (hg.union (hV'.compl.inter h0)).of_eq (Set.ext fun w ↦ ?_)
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, Set.mem_univ, true_and]
  by_cases hmem : Fin.init w ∈ V <;> simp [hmem]

/-- Domain of the ball-supremum function `(z₀, r) ↦ sup {|g z| : z ∈ V, dist z z₀ ≤ r}`:
pairs `(z₀, r)` with `r > 0` where `V ∩ closedBall z₀ r` is nonempty and `|g|` is bounded on it. -/
def ballSupDomain {N : ℕ} (V : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) :
    Set (Fin (N + 1) → ℝ) :=
  {p | 0 < p (Fin.last N) ∧
    (∃ z ∈ V, ∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) ∧
    ∃ B : ℝ, ∀ z ∈ V, (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) → |g z| ≤ B}

lemma ballSupDomain_def {N : ℕ} (V : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) :
    ballSupDomain V g =
      {p | 0 < p (Fin.last N) ∧
        (∃ z ∈ V, ∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) ∧
        ∃ B : ℝ, ∀ z ∈ V, (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) → |g z| ≤ B} :=
  rfl

/-- Ball supremum `sup {|g z| : z ∈ V, dist z z₀ ≤ r}` as a function on `Fin (N + 1) → ℝ`. -/
noncomputable def ballSupVal {N : ℕ} (V : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (p : Fin (N + 1) → ℝ) : ℝ :=
  sSup {a : ℝ | ∃ z ∈ V, (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) ∧ a = |g z|}

lemma ballSupVal_def {N : ℕ} (V : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (p : Fin (N + 1) → ℝ) :
    ballSupVal V g p =
      sSup {a : ℝ | ∃ z ∈ V, (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) ∧ a = |g z|} :=
  rfl

lemma isDefinable_ballSup_helper {D : OMinimalStructure} {N : ℕ}
    {V : Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) :
    D.IsDefinable {q : Fin ((N + 1) + 1) → ℝ |
      ∀ z ∈ V, (∀ k : Fin N, |z k - q k.castSucc.castSucc| ≤ q (Fin.last N).castSucc) →
        |g z| ≤ q (Fin.last (N + 1))} ∧
    D.IsDefinable {q : Fin ((N + 1) + 1) → ℝ |
      ∃ z ∈ V, (∀ k : Fin N, |z k - q k.castSucc.castSucc| ≤ q (Fin.last N).castSucc) ∧
        q (Fin.last (N + 1)) < |g z|} := by
  classical
  have hV : D.IsDefinable V := hg.definable_domain
  let g₀ : (Fin N → ℝ) → ℝ := fun z ↦ if z ∈ V then g z else 0
  have hg₀ : D.IsDefinableFun Set.univ g₀ := isDefFun_extend_zero_of_definable hg
  let M : ℕ := (N + 1) + 1
  let mapZ : (Fin (M + N) → ℝ) → (Fin N → ℝ) := fun w k ↦ w (Fin.natAdd M k)
  have hmapZ : D.IsDefinableMap Set.univ mapZ :=
    OMinimalStructure.isDefinableMap_iff.mpr ⟨OMinimalStructure.IsDefinable.univ D (M + N),
      fun k ↦ OMinimalStructure.isDef_fun_proj D (Fin.natAdd M k)⟩
  have hZ_V : D.IsDefinable {w : Fin (M + N) → ℝ | mapZ w ∈ V} :=
    OMinimalStructure.isDef_preimage_map hmapZ hV
  have hgZ : D.IsDefinableFun Set.univ (fun w : Fin (M + N) → ℝ ↦ g₀ (mapZ w)) :=
    hg₀.comp_map hmapZ fun _ _ ↦ Set.mem_univ _
  have hdist : D.IsDefinable {w : Fin (M + N) → ℝ |
      ∀ k : Fin N, |w (Fin.natAdd M k) - w (Fin.castAdd N k.castSucc.castSucc)| ≤
        w (Fin.castAdd N (Fin.last N).castSucc)} := by
    have hcoord : ∀ k : Fin N, D.IsDefinable {w : Fin (M + N) → ℝ |
        |w (Fin.natAdd M k) - w (Fin.castAdd N k.castSucc.castSucc)| ≤
          w (Fin.castAdd N (Fin.last N).castSucc)} := fun k ↦ by
      have hdiff := (OMinimalStructure.isDef_fun_proj D (Fin.natAdd M k)).sub
        (OMinimalStructure.isDef_fun_proj D (Fin.castAdd N k.castSucc.castSucc))
      have hr := OMinimalStructure.isDef_fun_proj D (Fin.castAdd N (Fin.last N).castSucc)
      exact (OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_le hr.neg hdiff)
        (OMinimalStructure.isDef_fun_le hdiff hr)).of_eq (Set.ext fun _ ↦ abs_le.symm)
    exact (OMinimalStructure.isDef_iInter_fin hcoord).of_eq (Set.ext fun w ↦ by
      simp only [mem_iInter, mem_ofPred_eq])
  have hB_le : D.IsDefinable {w : Fin (M + N) → ℝ |
      |g₀ (mapZ w)| ≤ w (Fin.castAdd N (Fin.last (N + 1)))} := by
    have hB := OMinimalStructure.isDef_fun_proj D (Fin.castAdd N (Fin.last (N + 1)))
    exact (OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_fun_le hB.neg hgZ)
      (OMinimalStructure.isDef_fun_le hgZ hB)).of_eq (Set.ext fun _ ↦ abs_le.symm)
  have hB_lt : D.IsDefinable {w : Fin (M + N) → ℝ |
      w (Fin.castAdd N (Fin.last (N + 1))) < |g₀ (mapZ w)|} := by
    have hB := OMinimalStructure.isDef_fun_proj D (Fin.castAdd N (Fin.last (N + 1)))
    exact (OMinimalStructure.isDef_or
      (OMinimalStructure.isDef_fun_lt hB hgZ)
      (OMinimalStructure.isDef_fun_lt hB hgZ.neg)).of_eq (Set.ext fun _ ↦ lt_abs.symm)
  constructor
  · have hbody : D.IsDefinable {w : Fin (M + N) → ℝ |
        (mapZ w ∈ V ∧ ∀ k : Fin N,
          |w (Fin.natAdd M k) - w (Fin.castAdd N k.castSucc.castSucc)| ≤
            w (Fin.castAdd N (Fin.last N).castSucc)) →
          |g₀ (mapZ w)| ≤ w (Fin.castAdd N (Fin.last (N + 1)))} :=
      OMinimalStructure.isDef_imp (OMinimalStructure.isDef_and hZ_V hdist) hB_le
    refine hbody.compl.exists_append.compl.of_eq (Set.ext fun q ↦ ?_)
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_not, Fin.append_left, Fin.append_right,
      mapZ]
    constructor
    · intro h z hz hdz
      have h1 := h z ⟨hz, hdz⟩
      simpa only [g₀, hz, ↓reduceIte] using h1
    · intro h z ⟨hz, hdz⟩
      simpa only [g₀, hz, ↓reduceIte] using h z hz hdz
  · have hbody : D.IsDefinable {w : Fin (M + N) → ℝ |
        (mapZ w ∈ V ∧ ∀ k : Fin N,
          |w (Fin.natAdd M k) - w (Fin.castAdd N k.castSucc.castSucc)| ≤
            w (Fin.castAdd N (Fin.last N).castSucc)) ∧
          w (Fin.castAdd N (Fin.last (N + 1))) < |g₀ (mapZ w)|} :=
      OMinimalStructure.isDef_and (OMinimalStructure.isDef_and hZ_V hdist) hB_lt
    refine hbody.exists_append.of_eq (Set.ext fun q ↦ ?_)
    simp only [mem_ofPred_eq, Fin.append_left, Fin.append_right, mapZ]
    constructor
    · rintro ⟨z, ⟨hz, hdz⟩, hlt⟩
      exact ⟨z, hz, hdz, by simpa only [g₀, hz, ↓reduceIte] using hlt⟩
    · rintro ⟨z, hz, hdz, hlt⟩
      exact ⟨z, ⟨hz, hdz⟩, by simpa only [g₀, hz, ↓reduceIte] using hlt⟩

lemma isDefinableFun_ballSupVal {D : OMinimalStructure} {N : ℕ}
    {V : Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) :
    D.IsDefinableFun (ballSupDomain V g) (ballSupVal V g) := by
  have hV : D.IsDefinable V := hg.definable_domain
  obtain ⟨hAllLe, hExLt⟩ := isDefinable_ballSup_helper hg
  have hDom : D.IsDefinable (ballSupDomain V g) := by
    have hrPos : D.IsDefinable {p : Fin (N + 1) → ℝ | 0 < p (Fin.last N)} :=
      OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D (N + 1) 0)
        (OMinimalStructure.isDef_fun_last D N)
    have hNonempty : D.IsDefinable {p : Fin (N + 1) → ℝ |
        ∃ z ∈ V, ∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)} := by
      let mapZ : (Fin ((N + 1) + N) → ℝ) → (Fin N → ℝ) := fun w k ↦ w (Fin.natAdd (N + 1) k)
      have hmapZ : D.IsDefinableMap Set.univ mapZ :=
        OMinimalStructure.isDefinableMap_iff.mpr
          ⟨OMinimalStructure.IsDefinable.univ D ((N + 1) + N),
           fun k ↦ OMinimalStructure.isDef_fun_proj D (Fin.natAdd (N + 1) k)⟩
      have hZ_V : D.IsDefinable {w : Fin ((N + 1) + N) → ℝ | mapZ w ∈ V} :=
        OMinimalStructure.isDef_preimage_map hmapZ hV
      have hdist : D.IsDefinable {w : Fin ((N + 1) + N) → ℝ |
          ∀ k : Fin N, |w (Fin.natAdd (N + 1) k) - w (Fin.castAdd N k.castSucc)| ≤
            w (Fin.castAdd N (Fin.last N))} := by
        have hcoord : ∀ k : Fin N, D.IsDefinable {w : Fin ((N + 1) + N) → ℝ |
            |w (Fin.natAdd (N + 1) k) - w (Fin.castAdd N k.castSucc)| ≤
              w (Fin.castAdd N (Fin.last N))} := fun k ↦ by
          have hdiff := (OMinimalStructure.isDef_fun_proj D (Fin.natAdd (N + 1) k)).sub
            (OMinimalStructure.isDef_fun_proj D (Fin.castAdd N k.castSucc))
          have hr := OMinimalStructure.isDef_fun_proj D (Fin.castAdd N (Fin.last N))
          exact (OMinimalStructure.isDef_and
            (OMinimalStructure.isDef_fun_le hr.neg hdiff)
            (OMinimalStructure.isDef_fun_le hdiff hr)).of_eq (Set.ext fun w ↦ by
            simp only [mem_ofPred_eq, abs_le])
        exact (OMinimalStructure.isDef_iInter_fin hcoord).of_eq (Set.ext fun w ↦ by
          simp only [mem_iInter, mem_ofPred_eq])
      exact (OMinimalStructure.isDef_and hZ_V hdist).exists_append.of_eq (Set.ext fun p ↦ by
        simp only [mem_ofPred_eq, Fin.append_left, Fin.append_right, mapZ])
    have hBdd : D.IsDefinable {p : Fin (N + 1) → ℝ |
        ∃ B : ℝ, ∀ z ∈ V, (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) → |g z| ≤ B} :=
      OMinimalStructure.isDef_exists (hAllLe.of_eq (Set.ext fun q ↦ by
        simp only [mem_ofPred_eq, Fin.init]))
    exact (OMinimalStructure.isDef_and hrPos (OMinimalStructure.isDef_and hNonempty hBdd)).of_eq
      (by ext p; rfl)
  have hDom' : D.IsDefinable {q : Fin ((N + 1) + 1) → ℝ | Fin.init q ∈ ballSupDomain V g} :=
    OMinimalStructure.isDef_preimage_map (OMinimalStructure.isDef_map_init D (N + 1)) hDom
  have hLeast : D.IsDefinable {q : Fin ((N + 1) + 1) → ℝ |
      ∀ y' : ℝ, y' < q (Fin.last (N + 1)) →
        ∃ z ∈ V, (∀ k : Fin N, |z k - q k.castSucc.castSucc| ≤ q (Fin.last N).castSucc) ∧
          y' < |g z|} := by
    let mapP : (Fin (((N + 1) + 1) + 1) → ℝ) → (Fin ((N + 1) + 1) → ℝ) :=
      fun r ↦ Fin.snoc (Fin.init (Fin.init r)) (r (Fin.last ((N + 1) + 1)))
    have hmapP : D.IsDefinableMap Set.univ mapP :=
      OMinimalStructure.isDef_map_snoc
        ((OMinimalStructure.isDef_map_init D (N + 1)).comp
          (OMinimalStructure.isDef_map_init D ((N + 1) + 1)) fun _ _ ↦ trivial)
        (OMinimalStructure.isDef_fun_last D ((N + 1) + 1))
    have hlt_y : D.IsDefinable {r : Fin (((N + 1) + 1) + 1) → ℝ |
        r (Fin.last ((N + 1) + 1)) < r (Fin.last (N + 1)).castSucc} :=
      OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_last D ((N + 1) + 1))
        (OMinimalStructure.isDef_fun_proj D (Fin.last (N + 1)).castSucc)
    have hEx_r : D.IsDefinable {r : Fin (((N + 1) + 1) + 1) → ℝ | mapP r ∈
        {q : Fin ((N + 1) + 1) → ℝ |
          ∃ z ∈ V, (∀ k : Fin N, |z k - q k.castSucc.castSucc| ≤ q (Fin.last N).castSucc) ∧
            q (Fin.last (N + 1)) < |g z|}} :=
      OMinimalStructure.isDef_preimage_map hmapP hExLt
    refine OMinimalStructure.isDef_forall
      ((OMinimalStructure.isDef_imp hlt_y hEx_r).of_eq (Set.ext fun r ↦ ?_))
    simp only [mem_ofPred_eq, mapP, Fin.init, Fin.snoc_last, Fin.snoc_castSucc]
  refine (OMinimalStructure.isDef_and hDom' (OMinimalStructure.isDef_and hAllLe hLeast)).of_eq
    (Set.ext fun q ↦ ?_)
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hqDom ↦ ?_
  let S : Set ℝ := {a : ℝ | ∃ z ∈ V,
    (∀ k : Fin N, |z k - (Fin.init q) k.castSucc| ≤ (Fin.init q) (Fin.last N)) ∧ a = |g z|}
  have hSne : S.Nonempty := by
    rcases hqDom.2.1 with ⟨z, hz, hdz⟩
    exact ⟨|g z|, z, hz, hdz, rfl⟩
  have hSbdd : BddAbove S := by
    rcases hqDom.2.2 with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, hdz, rfl⟩
    exact hB z hz hdz
  have hinit_k : ∀ k : Fin N, q k.castSucc.castSucc = (Fin.init q) k.castSucc := fun _ ↦ rfl
  have hinit_l : q (Fin.last N).castSucc = (Fin.init q) (Fin.last N) := rfl
  simp only [hinit_k, hinit_l]
  constructor
  · rintro ⟨hUp, hLow⟩
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have hlt' : ballSupVal V g (Fin.init q) < q (Fin.last (N + 1)) := not_le.mp hlt
      rcases hLow (ballSupVal V g (Fin.init q)) hlt' with ⟨z, hz, hdz, hzlt⟩
      have hle : |g z| ≤ ballSupVal V g (Fin.init q) :=
        le_csSup hSbdd ⟨z, hz, hdz, rfl⟩
      linarith
    · refine csSup_le hSne ?_
      rintro _ ⟨z, hz, hdz, rfl⟩
      exact hUp z hz hdz
  · intro hEq
    rw [hEq, ballSupVal_def]
    refine ⟨fun z hz hdz ↦ le_csSup hSbdd ⟨z, hz, hdz, rfl⟩, fun y' hy' ↦ ?_⟩
    obtain ⟨a, ⟨z, hz, hdz, rfl⟩, hay⟩ := exists_lt_of_lt_csSup hSne hy'
    exact ⟨z, hz, hdz, hay⟩

/-- **Uniform Ball-Sup Exponent Bound in `ℝ_an`**: for any `ℝ_an`-definable set `V ⊆ ℝ^N` and
`ℝ_an`-definable function `g` on `V`, there is a single `K₀ : ℕ` such that at every closure point
`z₀` of `V ∩ {g ≠ 0}` where `g` is locally bounded on `V`, `sup_{V ∩ B(z₀, r)} |g| ≥ c · r^{K₀}`
for all sufficiently small `r > 0`. -/
theorem exists_uniform_ball_sup_exponent_bound_analytic {N : ℕ}
    {V : Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hg : analyticOMinimalStructure.IsDefinableFun V g) :
    ∃ K₀ : ℕ, ∀ z₀ : Fin N → ℝ,
      z₀ ∈ closure (V ∩ {z | g z ≠ 0}) →
      (∃ δ₀ > 0, ∃ B : ℝ, ∀ z ∈ V, dist z z₀ ≤ δ₀ → |g z| ≤ B) →
      ∃ c > 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∃ z ∈ V, dist z z₀ ≤ r ∧ c * r ^ K₀ ≤ |g z| := by
  obtain ⟨K₀, hK₀⟩ := exists_uniform_puiseux_exponent_bound_analytic
    (isDefinableFun_ballSupVal hg)
  refine ⟨K₀, fun z₀ hz₀ hloc ↦ ?_⟩
  rcases hloc with ⟨δ₀, hδ₀, B, hB⟩
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Fin.snoc z₀ r ∈ ballSupDomain V g ∧ 0 < ballSupVal V g (Fin.snoc z₀ r) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀) fun r hr ↦ ?_
    obtain ⟨z₁, ⟨hz₁V, hz₁_ne⟩, hz₁_ball⟩ := Metric.mem_closure_iff.mp hz₀ r hr.1
    have hz₁_le : ∀ k : Fin N, |z₁ k - z₀ k| ≤ r := fun k ↦ by
      have hd : dist z₁ z₀ ≤ r := (dist_comm z₀ z₁ ▸ hz₁_ball).le
      simpa only [Real.dist_eq] using (dist_pi_le_iff hr.1.le).mp hd k
    have hdom : Fin.snoc z₀ r ∈ ballSupDomain V g := by
      refine ⟨by simpa only [Fin.snoc_last] using hr.1,
        ⟨z₁, hz₁V, by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hz₁_le⟩,
        B, fun z hz hdz ↦ hB z hz ?_⟩
      rw [dist_pi_le_iff hδ₀.le]
      intro k
      have hk := hdz k
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hk
      exact hk.trans hr.2.le
    refine ⟨hdom, ?_⟩
    let p : Fin (N + 1) → ℝ := Fin.snoc z₀ r
    have hSbdd : BddAbove {a : ℝ | ∃ z ∈ V,
        (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) ∧
          a = |g z|} := by
      rcases hdom.2.2 with ⟨B', hB'⟩
      refine ⟨B', ?_⟩
      rintro _ ⟨z, hz, hdz, rfl⟩
      exact hB' z hz hdz
    have hpos : 0 < |g z₁| := abs_pos.mpr hz₁_ne
    have hle : |g z₁| ≤ ballSupVal V g p :=
      le_csSup hSbdd ⟨z₁, hz₁V, by simpa only [p, Fin.snoc_castSucc, Fin.snoc_last] using hz₁_le,
        rfl⟩
    exact hpos.trans_le hle
  obtain ⟨q, c, hqK, hc, hlim⟩ := hK₀ z₀ hev
  refine ⟨c / 4, by positivity, ?_⟩
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hr ↦ hr.2
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, c / 2 < ballSupVal V g (Fin.snoc z₀ r) / r ^ (q : ℝ) :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hev, h1, h2, h3] with r hr_ev hr1 hdiv hrpos
  have hrq_pos : 0 < r ^ (q : ℝ) := Real.rpow_pos_of_pos hrpos _
  have hpow_le : r ^ K₀ ≤ r ^ (q : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hrpos hr1.le hqK
  have hsup_gt : (c / 4) * r ^ K₀ < ballSupVal V g (Fin.snoc z₀ r) := by
    have hgt1 : (c / 2) * r ^ (q : ℝ) < ballSupVal V g (Fin.snoc z₀ r) :=
      (lt_div_iff₀ hrq_pos).mp hdiv
    have hlt2 : (c / 4) * r ^ K₀ < (c / 2) * r ^ (q : ℝ) := by
      calc (c / 4) * r ^ K₀ ≤ (c / 4) * r ^ (q : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < (c / 2) * r ^ (q : ℝ) := by nlinarith
    exact hlt2.trans hgt1
  let p : Fin (N + 1) → ℝ := Fin.snoc z₀ r
  have hSne : {a : ℝ | ∃ z ∈ V,
      (∀ k : Fin N, |z k - p k.castSucc| ≤ p (Fin.last N)) ∧
        a = |g z|}.Nonempty := by
    rcases hr_ev.1.2.1 with ⟨z, hz, hdz⟩
    exact ⟨|g z|, z, hz, hdz, rfl⟩
  obtain ⟨_, ⟨z, hzV, hdz, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hSne hsup_gt
  refine ⟨z, hzV, ?_, hgt.le⟩
  rw [dist_pi_le_iff hrpos.le]
  intro k
  simpa only [p, Fin.snoc_castSucc, Fin.snoc_last, Real.dist_eq] using hdz k

/-! ### 4. Uniform Vanishing Order on Smooth Power Pieces -/

/-- If `f ∘ Ψ = 0` identically on an open set `U` in a graph chart for `{H = 0}`, then every
iterated tangent derivation `iterTangentDerivPoly α f` vanishes on `Ψ '' U`. -/
lemma evalPowerPolyVec_iterTangentDerivPoly_eq_zero_of_eq_zero_on_chart {n m s c d : ℕ}
    (exps : Fin s → ℝ) (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U)
    (hΨ_diff : ∀ u ∈ U, DifferentiableAt ℝ Ψ u)
    (hΨ_pos : ∀ u ∈ U, Ψ u ∈ posYDomain n m)
    (hΨ_free : ∀ u ∈ U, ∀ j : Fin d, Ψ u (e (Sum.inr j)) = u j)
    (hΨ_H : ∀ u ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u) = 0)
    (f : MvPolynomial (PowerVar n m s) ℝ)
    (hf0 : ∀ u ∈ U, evalPowerPolyVec exps f (Ψ u) = 0)
    (α : List (Fin d)) :
    ∀ u ∈ U, evalPowerPolyVec exps (iterTangentDerivPoly exps e H α f) (Ψ u) = 0 := by
  induction α with
  | nil => exact hf0
  | cons j α ih =>
    intro u hu
    rw [iterTangentDerivPoly_cons]
    obtain ⟨D, hD_deriv, hD_eq⟩ := hasDerivAt_evalPowerPolyVec_comp_chart exps e H hU hu
      (hΨ_diff u hu) (hΨ_pos u hu) hΨ_free hΨ_H j (iterTangentDerivPoly exps e H α f)
    have hγ_cont : ContinuousAt (fun t : ℝ ↦ Function.update u j t) (u j) :=
      (continuous_pi fun j' ↦ by
        by_cases hjj : j' = j
        · subst hjj; simpa only [Function.update_self] using continuous_id'
        · simpa only [Function.update_of_ne hjj] using continuous_const).continuousAt
    have hγ_nhds : ∀ᶠ t in 𝓝 (u j), Function.update u j t ∈ U :=
      hγ_cont.eventually
        (Filter.eventually_of_mem (by simpa only [Function.update_eq_self] using hU.mem_nhds hu)
          fun _ h ↦ h)
    have hev : (fun t ↦ evalPowerPolyVec exps (iterTangentDerivPoly exps e H α f)
        (Ψ (Function.update u j t))) =ᶠ[𝓝 (u j)] fun _ ↦ (0 : ℝ) :=
      hγ_nhds.mono fun t ht ↦ ih _ ht
    have hD0 : D = 0 :=
      hD_deriv.unique ((hasDerivAt_const (u j) (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [← hD_eq, hD0, mul_zero]

/-- **Uniform Vanishing-Order Theorem on Smooth Power Pieces**: for any `ℝ_an`-definable subset
`V ⊆ closedPowerBox n m` contained in `{H = 0, Δ ≠ 0}` and relatively open in `{H = 0}`, and any
`PowerVar` polynomial `F`, there is a single `K₀ : ℕ` such that vanishing to tangent order `K₀`
at `z₀ ∈ V` forces `F` (and all its iterated tangent derivations) to vanish identically on a
neighborhood of `z₀` in `V`. -/
theorem exists_uniform_vanishing_order_of_smooth {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {V : Set (Fin (n + m) → ℝ)}
    (hV_def : analyticOMinimalStructure.IsDefinable V)
    (hV_box : V ⊆ closedPowerBox n m)
    (hV_H : ∀ z ∈ V, ∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0)
    (hV_det : ∀ z ∈ V, evalPowerPolyVec exps (jacDetPoly exps e H) z ≠ 0)
    (hV_open : ∀ z₀ ∈ V, ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
      ∀ z ∈ W, (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) → z ∈ V)
    (F : MvPolynomial (PowerVar n m s) ℝ) :
    ∃ K₀ : ℕ, ∀ z₀ ∈ V, VanishesToOrder exps e H z₀ K₀ F →
      ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
        ∀ z ∈ W ∩ V, ∀ α : List (Fin d),
          evalPowerPolyVec exps (iterTangentDerivPoly exps e H α F) z = 0 := by
  have hF_def : analyticOMinimalStructure.IsDefinableFun V (evalPowerPolyVec exps F) :=
    (isDefinableFun_evalPowerPolyVec_analytic exps F).mono hV_def hV_box
  obtain ⟨K₀, hK₀⟩ := exists_uniform_ball_sup_exponent_bound_analytic hF_def
  refine ⟨K₀, fun z₀ hz₀ hvan ↦ ?_⟩
  have hz₀_pos : z₀ ∈ posYDomain n m := closedPowerBox_subset_posYDomain n m (hV_box hz₀)
  obtain ⟨Ψ, U, W_ch, hU_open, hW_ch_open, hu₀_U, hz₀_W_ch, hW_ch_pos, hΨ_an, hΨ_u₀,
    hΨ_props, hW_ch_inv⟩ :=
    exists_analytic_chart_of_jacDet_ne_zero exps e H hz₀_pos (hV_H z₀ hz₀) (hV_det z₀ hz₀)
  have hΨ_pos : ∀ u ∈ U, Ψ u ∈ posYDomain n m := fun u hu ↦ hW_ch_pos (hΨ_props u hu).1
  have hΨ_free : ∀ u ∈ U, ∀ j : Fin d, Ψ u (e (Sum.inr j)) = u j := fun u hu ↦ (hΨ_props u hu).2.1
  have hΨ_H : ∀ u ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u) = 0 :=
    fun u hu ↦ (hΨ_props u hu).2.2.1
  have hΨ_det : ∀ u ∈ U, evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) ≠ 0 :=
    fun u hu ↦ (hΨ_props u hu).2.2.2
  have hvan' : VanishesToOrder exps e H (Ψ (fun j ↦ z₀ (e (Sum.inr j)))) K₀ F := by
    rwa [hΨ_u₀]
  obtain ⟨δ, hδ, M, hM, hδ_sub, hpow_bd⟩ :=
    exists_pow_bound_of_iterTangentDeriv_zero exps e H hU_open hu₀_U hΨ_an hΨ_pos hΨ_free
      hΨ_H hΨ_det K₀ F hvan'
  have hnot_cl : z₀ ∉ closure (V ∩ {z | evalPowerPolyVec exps F z ≠ 0}) := by
    intro hcl
    have hcont : ContinuousAt (evalPowerPolyVec exps F) z₀ :=
      (differentiableAt_evalPowerPolyVec exps F hz₀_pos).continuousAt
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
    have hloc : ∃ δ₀ > 0, ∃ B : ℝ, ∀ z ∈ V, dist z z₀ ≤ δ₀ → |evalPowerPolyVec exps F z| ≤ B :=
      ⟨δ₁ / 2, by positivity, |evalPowerPolyVec exps F z₀| + 1, fun z _ hdz ↦ by
        have hlt : dist (evalPowerPolyVec exps F z) (evalPowerPolyVec exps F z₀) < 1 :=
          hbd₁ (lt_of_le_of_lt hdz (by linarith))
        rw [Real.dist_eq] at hlt
        linarith [(abs_sub_abs_le_abs_sub _ _).trans hlt.le]⟩
    obtain ⟨c_bd, hc_bd, hev⟩ := hK₀ z₀ hcl hloc
    obtain ⟨ε_W, hε_W, hball_W⟩ := Metric.isOpen_iff.mp hW_ch_open z₀ hz₀_W_ch
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε_W :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_W) fun _ hr ↦ hr.2
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun _ hr ↦ hr.2
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < c_bd / (M + 1) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (div_pos hc_bd (by linarith))) fun _ hr ↦ hr.2
    have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have hall := hev.and (h1.and (h2.and (h3.and h4)))
    obtain ⟨r, ⟨z, hzV, hdz, hlow⟩, hrW, hrδ, hrM, hrpos⟩ := hall.exists
    have hzW : z ∈ W_ch := hball_W (lt_of_le_of_lt hdz hrW)
    obtain ⟨huU, hΨu⟩ := hW_ch_inv z hzW (hV_H z hzV)
    let u : Fin d → ℝ := fun j ↦ z (e (Sum.inr j))
    let u₀ : Fin d → ℝ := fun j ↦ z₀ (e (Sum.inr j))
    have hu_dist : ‖u - u₀‖ ≤ r := by
      rw [← dist_eq_norm, dist_pi_le_iff hrpos.le]
      intro j
      exact (dist_pi_le_iff hrpos.le).mp hdz (e (Sum.inr j))
    have hu_mem : u ∈ Metric.closedBall u₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hu_dist.trans hrδ.le
    have hup : |evalPowerPolyVec exps F z| ≤ M * r ^ (K₀ + 1) := by
      rw [← hΨu]
      exact (hpow_bd u hu_mem).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_dist (K₀ + 1)) hM)
    have hMr : M * r < c_bd := by
      have h1' : r * (M + 1) < c_bd := (lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp hrM
      nlinarith
    have hpow_pos : 0 < r ^ K₀ := pow_pos hrpos K₀
    have hlt_contra : M * r ^ (K₀ + 1) < c_bd * r ^ K₀ := by
      rw [pow_succ']
      calc M * (r * r ^ K₀) = (M * r) * r ^ K₀ := by ring
        _ < c_bd * r ^ K₀ := mul_lt_mul_of_pos_right hMr hpow_pos
    linarith
  have hnot_cl' : ¬ ∀ W, IsOpen W → z₀ ∈ W →
      (W ∩ (V ∩ {z | evalPowerPolyVec exps F z ≠ 0})).Nonempty :=
    fun h ↦ hnot_cl (_root_.mem_closure_iff.mpr h)
  push Not at hnot_cl'
  obtain ⟨W₁, hW₁_open, hz₀_W₁, hW₁_disj⟩ := hnot_cl'
  obtain ⟨W₂, hW₂_open, hz₀_W₂, hW₂_V⟩ := hV_open z₀ hz₀
  let W_int : Set (Fin (n + m) → ℝ) := W₁ ∩ W₂ ∩ W_ch
  have hW_int_open : IsOpen W_int := (hW₁_open.inter hW₂_open).inter hW_ch_open
  have hz₀_W_int : z₀ ∈ W_int := ⟨⟨hz₀_W₁, hz₀_W₂⟩, hz₀_W_ch⟩
  let U₀ : Set (Fin d → ℝ) := U ∩ Ψ ⁻¹' W_int
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hU_nhd : U ∈ 𝓝 u := hU_open.mem_nhds hu.1
    have hΨ_cont : ContinuousAt Ψ u := (hΨ_an u hu.1).differentiableAt.continuousAt
    exact Filter.inter_mem hU_nhd (hΨ_cont.preimage_mem_nhds (hW_int_open.mem_nhds hu.2))
  have hF0_U₀ : ∀ u ∈ U₀, evalPowerPolyVec exps F (Ψ u) = 0 := fun u hu ↦ by
    have hΨ_W₁ : Ψ u ∈ W₁ := hu.2.1.1
    have hΨ_W₂ : Ψ u ∈ W₂ := hu.2.1.2
    have hΨ_V : Ψ u ∈ V := hW₂_V (Ψ u) hΨ_W₂ (hΨ_H u hu.1)
    by_contra hne
    have hmem : Ψ u ∈ W₁ ∩ (V ∩ {z | evalPowerPolyVec exps F z ≠ 0}) :=
      ⟨hΨ_W₁, hΨ_V, hne⟩
    rw [hW₁_disj] at hmem
    exact hmem
  have hiter0 : ∀ α : List (Fin d), ∀ u ∈ U₀,
      evalPowerPolyVec exps (iterTangentDerivPoly exps e H α F) (Ψ u) = 0 := fun α ↦
    evalPowerPolyVec_iterTangentDerivPoly_eq_zero_of_eq_zero_on_chart exps e H hU₀_open
      (fun u hu ↦ (hΨ_an u hu.1).differentiableAt)
      (fun u hu ↦ hΨ_pos u hu.1)
      (fun u hu ↦ hΨ_free u hu.1)
      (fun u hu ↦ hΨ_H u hu.1) F hF0_U₀ α
  refine ⟨W_int, hW_int_open, hz₀_W_int, fun z ⟨hzW, hzV⟩ α ↦ ?_⟩
  obtain ⟨huU, hΨu⟩ := hW_ch_inv z hzW.2 (hV_H z hzV)
  have huU₀ : (fun j : Fin d ↦ z (e (Sum.inr j))) ∈ U₀ :=
    ⟨huU, by simp only [mem_preimage, hΨu]; exact hzW⟩
  rw [← hΨu]
  exact hiter0 α _ huU₀

/-- **Smooth Vanishing-Order Dichotomy**: for any smooth `ℝ_an`-definable piece `V` and polynomial
`F`, there exists a uniform `K₀ : ℕ` such that at every zero `z₀ ∈ V` of `F`, either `F` vanishes
to tangent order `K₀` at `z₀` (hence identically near `z₀` on `V`), or there is a minimal
derivative `β` of length `< K₀` and direction `j : Fin d` such that `D_β F (z₀) = 0` while
`D_j (D_β F) (z₀) ≠ 0`. -/
theorem exists_uniform_vanishing_order_dichotomy {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {V : Set (Fin (n + m) → ℝ)}
    (hV_def : analyticOMinimalStructure.IsDefinable V)
    (hV_box : V ⊆ closedPowerBox n m)
    (hV_H : ∀ z ∈ V, ∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0)
    (hV_det : ∀ z ∈ V, evalPowerPolyVec exps (jacDetPoly exps e H) z ≠ 0)
    (hV_open : ∀ z₀ ∈ V, ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
      ∀ z ∈ W, (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) → z ∈ V)
    (F : MvPolynomial (PowerVar n m s) ℝ) :
    ∃ K₀ : ℕ, ∀ z₀ ∈ V, evalPowerPolyVec exps F z₀ = 0 →
      (VanishesToOrder exps e H z₀ K₀ F ∧
        ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
          ∀ z ∈ W ∩ V, ∀ α : List (Fin d),
            evalPowerPolyVec exps (iterTangentDerivPoly exps e H α F) z = 0) ∨
      ∃ (β : List (Fin d)) (j : Fin d), β.length < K₀ ∧
        evalPowerPolyVec exps (iterTangentDerivPoly exps e H β F) z₀ = 0 ∧
        evalPowerPolyVec exps
          (tangentDerivPoly exps e H j (iterTangentDerivPoly exps e H β F)) z₀ ≠ 0 := by
  classical
  obtain ⟨K₀, hK₀⟩ := exists_uniform_vanishing_order_of_smooth exps e H hV_def hV_box
    hV_H hV_det hV_open F
  refine ⟨K₀, fun z₀ hz₀ hF₀ ↦ ?_⟩
  by_cases hvan : VanishesToOrder exps e H z₀ K₀ F
  · exact Or.inl ⟨hvan, hK₀ z₀ hz₀ hvan⟩
  · right
    simp only [vanishesToOrder_def, not_forall] at hvan
    rcases hvan with ⟨α₀, hα₀_le, hα₀_ne⟩
    have hex : ∃ l : ℕ, ∃ α : List (Fin d), α.length = l ∧
        evalPowerPolyVec exps (iterTangentDerivPoly exps e H α F) z₀ ≠ 0 :=
      ⟨α₀.length, α₀, rfl, hα₀_ne⟩
    let l₀ : ℕ := Nat.find hex
    have hl₀_le : l₀ ≤ K₀ := (Nat.find_min' hex ⟨α₀, rfl, hα₀_ne⟩).trans hα₀_le
    obtain ⟨α, hα_len, hα_ne⟩ := Nat.find_spec hex
    cases α with
    | nil => exact False.elim (hα_ne hF₀)
    | cons j β =>
      have hβ_lt : β.length < l₀ := by simp only [List.length_cons] at hα_len; omega
      have hβ_zero : evalPowerPolyVec exps (iterTangentDerivPoly exps e H β F) z₀ = 0 := by
        by_contra hne
        exact Nat.find_min hex hβ_lt ⟨β, rfl, hne⟩
      exact ⟨β, j, lt_of_lt_of_le hβ_lt hl₀_le, hβ_zero, by
        simpa only [iterTangentDerivPoly_cons] using hα_ne⟩

end Real

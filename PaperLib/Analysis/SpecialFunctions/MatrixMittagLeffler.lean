module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.Analysis.Complex.HadamardOrderTwo
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope

/-!
# Banach-Algebra and Matrix Mittag-Leffler Functions

Develops $E_{\alpha, \beta}(A)$ and $E_\alpha(A) = E_{\alpha, 1}(A)$ on topological and complete
real normed unital algebras (`NormedAlgebra.mittagLeffler`, `NormedAlgebra.mittagLefflerOne`),
covering real square matrices `Matrix n n ℝ` via a single canonical definition: series
convergence, $\|E_{\alpha, \beta}(A)\| \le \max(1, \|1\|) E_{\alpha, \beta}(\|A\|)$, continuity,
parameter-shift recurrences, fractional power-kernel derivatives, Bochner Laplace transforms
$\int_0^\infty e^{-st} t^{\beta-1} E_{\alpha,\beta}(t^\alpha A)\,dt =
s^{\alpha-\beta}(s^\alpha I - A)^{-1}$, matrix peeling, growth order
`Complex.orderLE_mittagLefflerOne`, and complex/matrix zeros for $\alpha \in (1/2, 1)$.

## Main declarations

- `NormedAlgebra.mittagLeffler`, `NormedAlgebra.mittagLefflerOne`.
- `NormedAlgebra.hasDerivAt_mittagLefflerOne_smul_rpow`,
  `NormedAlgebra.hasDerivAt_rpow_smul_mittagLeffler`,
  `NormedAlgebra.integral_exp_neg_mul_rpow_mul_mittagLeffler`,
  `NormedAlgebra.integral_exp_neg_mul_mittagLefflerOne`.
- `Matrix.transpose_mittagLeffler`, `Matrix.mittagLeffler_hasSum`,
  `Matrix.continuous_mittagLeffler`, `Matrix.mul_mittagLeffler_add_left`,
  `Matrix.commute_self_mittagLeffler`, `Matrix.hasDerivAt_rpow_smul_mittagLeffler_mulVec`,
  `Matrix.hasDerivAt_mittagLefflerOne_smul_rpow_mulVec`,
  `Matrix.forall_dotProduct_pow_mulVec_eq_zero_of_mittagLeffler`,
  `Matrix.forall_mulVec_pow_eq_zero_of_mittagLeffler`,
  `Matrix.integral_exp_neg_mul_rpow_mul_mittagLeffler`,
  `Matrix.integral_exp_neg_mul_mittagLefflerOne`.
- `Complex.toMatrixFinTwo`, `Complex.orderLE_mittagLefflerOne`,
  `Complex.exists_mittagLefflerOne_eq_zero`, `Matrix.exists_mittagLefflerOne_fin_two_eq_zero`.

## References

* Ilyasse Lamrani, Hanaa Zitane, Delfim F. M. Torres, *Controllability and observability of
  tempered fractional differential systems*, arXiv:2412.05349 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NormedAlgebra

section Definitions

private lemma summable_rpow_div_Gamma_abs {α : ℝ} (hα : 0 < α) (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k / |Real.Gamma (α * k + β)| := by
  refine (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β : ℂ) hR).congr
    fun k ↦ ?_
  have hG : Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)) = (Real.Gamma (α * k + β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [hG, Complex.norm_real, Real.norm_eq_abs]

private lemma summable_norm_mittagLeffler_bound {α : ℝ} (hα : 0 < α) (β : ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ |Real.Gamma (α * k + β)|⁻¹ * R ^ k := by
  simpa only [div_eq_inv_mul] using summable_rpow_div_Gamma_abs hα β hR

private lemma norm_pow_le_max_one {𝒜 : Type*} [NormedRing 𝒜] (A : 𝒜) (k : ℕ) :
    ‖A ^ k‖ ≤ max 1 ‖(1 : 𝒜)‖ * ‖A‖ ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    exact (norm_pow_le' A (Nat.succ_pos k)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left 1 ‖(1 : 𝒜)‖))

section Topological

variable {𝒜 : Type*} [Ring 𝒜] [TopologicalSpace 𝒜] [Algebra ℝ 𝒜]

/-- Two-parameter Mittag-Leffler series $E_{\alpha, \beta}(A) = \sum_{k=0}^\infty
\frac{1}{\Gamma(\alpha k + \beta)} A^k$ in a topological real algebra. -/
noncomputable def mittagLeffler (α β : ℝ) (A : 𝒜) : 𝒜 :=
  ∑' k : ℕ, (Real.Gamma (α * k + β))⁻¹ • A ^ k

/-- Definitional unfolding of `NormedAlgebra.mittagLeffler`. -/
theorem mittagLeffler_def (α β : ℝ) (A : 𝒜) :
    mittagLeffler α β A = ∑' k : ℕ, (Real.Gamma (α * k + β))⁻¹ • A ^ k := by
  rfl

/-- One-parameter Mittag-Leffler series $E_\alpha(A) = E_{\alpha, 1}(A)$ in a topological real
algebra. -/
noncomputable def mittagLefflerOne (α : ℝ) (A : 𝒜) : 𝒜 :=
  mittagLeffler α 1 A

/-- Definitional unfolding of `NormedAlgebra.mittagLefflerOne`. -/
theorem mittagLefflerOne_def (α : ℝ) (A : 𝒜) :
    mittagLefflerOne α A = mittagLeffler α 1 A := by
  rfl

/-- Evaluation at zero: $E_{\alpha, \beta}(0) = \Gamma(\beta)^{-1} \cdot 1$. -/
@[simp, grind =]
theorem mittagLeffler_zero (α β : ℝ) :
    mittagLeffler α β (0 : 𝒜) = (Real.Gamma β)⁻¹ • (1 : 𝒜) := by
  rw [mittagLeffler_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- Evaluation at zero: $E_\alpha(0) = 1$. -/
@[simp, grind =]
theorem mittagLefflerOne_zero (α : ℝ) :
    mittagLefflerOne α (0 : 𝒜) = (1 : 𝒜) := by
  simp [mittagLefflerOne_def]

/-- Exponential reduction $E_{1, 1}(A) = \exp(A)$ in any topological real algebra. -/
@[simp]
theorem mittagLeffler_one_one [IsTopologicalRing 𝒜] (A : 𝒜) :
    mittagLeffler 1 1 A = NormedSpace.exp A := by
  rw [mittagLeffler_def, NormedSpace.exp_eq_tsum ℝ]
  congr 1; ext k
  have hk : Real.Gamma ((1 : ℝ) * (k : ℝ) + 1) = (Nat.factorial k : ℝ) := by
    rw [one_mul, Real.Gamma_nat_eq_factorial]
  rw [hk]

/-- Exponential reduction $E_1(A) = \exp(A)$ in any topological real algebra. -/
@[simp]
theorem mittagLefflerOne_one [IsTopologicalRing 𝒜] (A : 𝒜) :
    mittagLefflerOne 1 A = NormedSpace.exp A :=
  mittagLeffler_one_one A

end Topological

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]

/-- Norm summability of the Banach-algebra Mittag-Leffler series for $\alpha > 0$. -/
theorem summable_norm_mittagLeffler_term {α : ℝ} (hα : 0 < α) (β : ℝ) (A : 𝒜) :
    Summable fun k : ℕ ↦ ‖(Real.Gamma (α * k + β))⁻¹ • A ^ k‖ := by
  have hbound : Summable fun k : ℕ ↦
      max 1 ‖(1 : 𝒜)‖ * (|Real.Gamma (α * k + β)|⁻¹ * ‖A‖ ^ k) :=
    (summable_norm_mittagLeffler_bound hα β (norm_nonneg A)).mul_left (max 1 ‖(1 : 𝒜)‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    |Real.Gamma (α * k + β)|⁻¹ * ‖A ^ k‖ ≤
        |Real.Gamma (α * k + β)|⁻¹ * (max 1 ‖(1 : 𝒜)‖ * ‖A‖ ^ k) :=
      mul_le_mul_of_nonneg_left (norm_pow_le_max_one A k) (by positivity)
    _ = max 1 ‖(1 : 𝒜)‖ * (|Real.Gamma (α * k + β)|⁻¹ * ‖A‖ ^ k) := by ring

/-- Norm domination $\|E_{\alpha, \beta}(A)\| \le \max(1, \|1\|) E_{\alpha, \beta}(\|A\|)$
for $\alpha > 0$ and $\beta > 0$. -/
theorem norm_mittagLeffler_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (A : 𝒜) :
    ‖mittagLeffler α β A‖ ≤ max 1 ‖(1 : 𝒜)‖ * Real.mittagLeffler α β ‖A‖ := by
  have hsum_real := (Real.hasSum_mittagLeffler hα β ‖A‖).mul_left (max 1 ‖(1 : 𝒜)‖)
  have hterm : ∀ k : ℕ, ‖(Real.Gamma (α * k + β))⁻¹ • A ^ k‖ ≤
      max 1 ‖(1 : 𝒜)‖ * (‖A‖ ^ k / Real.Gamma (α * k + β)) := fun k ↦ by
    have hG : 0 < Real.Gamma (α * k + β) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hG]
    calc
      (Real.Gamma (α * k + β))⁻¹ * ‖A ^ k‖ ≤
          (Real.Gamma (α * k + β))⁻¹ * (max 1 ‖(1 : 𝒜)‖ * ‖A‖ ^ k) :=
        mul_le_mul_of_nonneg_left (norm_pow_le_max_one A k) (by positivity)
      _ = max 1 ‖(1 : 𝒜)‖ * (‖A‖ ^ k / Real.Gamma (α * k + β)) := by
        rw [div_eq_inv_mul]; ring
  rw [mittagLeffler_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_mittagLeffler_term hα β A)).trans <|
    (Summable.tsum_le_tsum hterm (summable_norm_mittagLeffler_term hα β A)
      hsum_real.summable).trans_eq hsum_real.tsum_eq

private lemma hasDerivAt_rpow_smul_alg {γ : ℝ} {A : 𝒜} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ γ • A) (γ • (t ^ (γ - 1) • A)) t := by
  simpa [mul_smul] using (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).smul_const A

end Definitions

section Analytic

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- Unconditional series convergence of `NormedAlgebra.mittagLeffler` for $\alpha > 0$. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : 𝒜) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • A ^ k) (mittagLeffler α β A) :=
  (summable_norm_mittagLeffler_term hα β A).of_norm.hasSum

/-- Continuity of $A \mapsto E_{\alpha, \beta}(A)$ on a complete real normed algebra for
$\alpha > 0$. -/
theorem continuous_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Continuous (mittagLeffler α β : 𝒜 → 𝒜) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  let R : ℝ := ‖A₀‖ + 1
  have hu : TendstoUniformlyOn
      (fun (s : Finset ℕ) (A : 𝒜) ↦ ∑ k ∈ s, (Real.Gamma (α * k + β))⁻¹ • A ^ k)
      (mittagLeffler α β) atTop (Metric.ball 0 R) := by
    refine tendstoUniformlyOn_tsum
      ((summable_norm_mittagLeffler_bound hα β (R := R) (by positivity)).mul_left
        (max 1 ‖(1 : 𝒜)‖))
      fun k A hA ↦ ?_
    have hAR : ‖A‖ ≤ R := (mem_ball_zero_iff.mp hA).le
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      |Real.Gamma (α * k + β)|⁻¹ * ‖A ^ k‖ ≤
          |Real.Gamma (α * k + β)|⁻¹ * (max 1 ‖(1 : 𝒜)‖ * ‖A‖ ^ k) :=
        mul_le_mul_of_nonneg_left (norm_pow_le_max_one A k) (by positivity)
      _ ≤ |Real.Gamma (α * k + β)|⁻¹ * (max 1 ‖(1 : 𝒜)‖ * R ^ k) := by gcongr
      _ = max 1 ‖(1 : 𝒜)‖ * (|Real.Gamma (α * k + β)|⁻¹ * R ^ k) := by ring
  have hcontOn : ContinuousOn (mittagLeffler α β : 𝒜 → 𝒜) (Metric.ball 0 R) := by
    have hfin : ∀ s : Finset ℕ, Continuous fun A : 𝒜 ↦
        ∑ k ∈ s, (Real.Gamma (α * k + β))⁻¹ • A ^ k := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k s hks ih =>
        have hstep : Continuous fun A : 𝒜 ↦
            (Real.Gamma (α * k + β))⁻¹ • A ^ k +
              ∑ j ∈ s, (Real.Gamma (α * j + β))⁻¹ • A ^ j :=
          ((continuous_pow k).const_smul (Real.Gamma (α * k + β))⁻¹).add ih
        simpa only [Finset.sum_insert hks] using hstep
    exact hu.continuousOn ((Eventually.of_forall fun s ↦ (hfin s).continuousOn).frequently)
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

/-- Compatibility of `NormedAlgebra.mittagLeffler` with continuous $\mathbb{R}$-algebra
homomorphisms for $\alpha > 0$. -/
theorem continuous_algHom_map_mittagLeffler {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] (φ : 𝒜 →ₐ[ℝ] ℬ) (hφ : Continuous φ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (A : 𝒜) :
    φ (mittagLeffler α β A) = mittagLeffler α β (φ A) := by
  let L : 𝒜 →L[ℝ] ℬ := ⟨φ.toLinearMap, hφ⟩
  refine ((hasSum_mittagLeffler hα β A).mapL L).unique ?_
  refine (hasSum_mittagLeffler hα β (φ A)).congr_fun fun k ↦ ?_
  change φ ((Real.Gamma (α * k + β))⁻¹ • A ^ k) = (Real.Gamma (α * k + β))⁻¹ • (φ A) ^ k
  rw [map_smul, map_pow]

/-- Commutation invariance: if $A$ commutes with $B$, then $E_{\alpha, \beta}(A)$ commutes
with $B$ for $\alpha > 0$. -/
theorem commute_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) {A B : 𝒜} (hAB : Commute A B) :
    Commute (mittagLeffler α β A) B := by
  have hleft : HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • (A ^ k * B))
      (mittagLeffler α β A * B) := by
    simpa only [smul_mul_assoc] using (hasSum_mittagLeffler hα β A).mul_right B
  have hright : HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • (B * A ^ k))
      (B * mittagLeffler α β A) := by
    simpa only [mul_smul_comm] using (hasSum_mittagLeffler hα β A).mul_left B
  exact hleft.unique (hright.congr_fun fun k ↦ by rw [(hAB.pow_left k).eq])

/-- Self-commutation: $A$ commutes with $E_{\alpha, \beta}(A)$ for $\alpha > 0$. -/
theorem commute_self_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : 𝒜) :
    Commute A (mittagLeffler α β A) :=
  (commute_mittagLeffler hα β (Commute.refl A)).symm

/-- Parameter-shift recurrence $A E_{\alpha, \alpha + \beta}(A) = E_{\alpha, \beta}(A) -
\Gamma(\beta)^{-1} \cdot 1$ for $\alpha > 0$. -/
theorem mul_mittagLeffler_add_left {α : ℝ} (hα : 0 < α) (β : ℝ) (A : 𝒜) :
    A * mittagLeffler α (α + β) A = mittagLeffler α β A - (Real.Gamma β)⁻¹ • (1 : 𝒜) := by
  have htail := (hasSum_mittagLeffler hα β A).summable.tsum_eq_zero_add
  rw [← mittagLeffler_def] at htail
  have h0 : (Real.Gamma (α * (0 : ℕ) + β))⁻¹ • A ^ 0 = (Real.Gamma β)⁻¹ • (1 : 𝒜) := by simp
  have hshift : HasSum (fun k : ℕ ↦ (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + β))⁻¹ • A ^ (k + 1))
      (A * mittagLeffler α (α + β) A) := by
    refine ((hasSum_mittagLeffler hα (α + β) A).mul_left A).congr_fun fun k ↦ ?_
    rw [mul_smul_comm, ← pow_succ', show α * ((k + 1 : ℕ) : ℝ) + β = α * (k : ℝ) + (α + β) by
      push_cast; ring]
  rw [htail, h0, hshift.tsum_eq]
  abel

/-- Fractional power-kernel derivative on $(0, \infty)$: for $\alpha > 0$, $\beta > 1$, and
$t > 0$, $\frac{d}{dt}\bigl(t^{\beta - 1} E_{\alpha, \beta}(t^\alpha A)\bigr)
= t^{\beta - 2} E_{\alpha, \beta - 1}(t^\alpha A)$. -/
theorem hasDerivAt_rpow_smul_mittagLeffler {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) (A : 𝒜)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (β - 1) • mittagLeffler α β (s ^ α • A))
      (t ^ (β - 2) • mittagLeffler α (β - 1) (t ^ α • A)) t := by
  let a : ℝ := t / 2
  let b : ℝ := 2 * t
  have ha : 0 < a := half_pos ht
  have ht_mem : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let f : ℕ → ℝ → 𝒜 := fun k s ↦ (Real.Gamma (α * k + β))⁻¹ • (s ^ (α * k + β - 1) • A ^ k)
  let f' : ℕ → ℝ → 𝒜 := fun k s ↦
    (Real.Gamma (α * k + (β - 1)))⁻¹ • (s ^ (α * k + β - 2) • A ^ k)
  have hf : ∀ k s, s ∈ Set.Ioo a b → HasDerivAt (f k) (f' k s) s := fun k s hs ↦ by
    have hs0 : 0 < s := ha.trans hs.1
    have hpow_pos : 0 < α * k + (β - 1) := by positivity
    have hGp : Real.Gamma (α * k + (β - 1)) ≠ 0 := (Real.Gamma_pos_of_pos hpow_pos).ne'
    have hG : Real.Gamma (α * k + β) = (α * k + (β - 1)) * Real.Gamma (α * k + (β - 1)) := by
      rw [← Real.Gamma_add_one hpow_pos.ne']; congr 1; ring
    have hd := (hasDerivAt_rpow_smul_alg (γ := α * k + β - 1) (A := A ^ k) hs0).const_smul
      (Real.Gamma (α * k + β))⁻¹
    refine hd.congr_deriv ?_
    dsimp only [f']
    rw [smul_smul, smul_smul, smul_smul (Real.Gamma (α * k + (β - 1)))⁻¹]
    congr 1
    rw [hG, show α * k + β - 1 - 1 = α * k + β - 2 by ring,
      show α * k + β - 1 = α * k + (β - 1) by ring]
    field_simp [hpow_pos.ne', hGp]
  let Cpow : ℝ := max (a ^ (β - 2)) (b ^ (β - 2))
  let u : ℕ → ℝ := fun k ↦
    (Cpow * max 1 ‖(1 : 𝒜)‖) * (|Real.Gamma (α * k + (β - 1))|⁻¹ * ((b ^ α) * ‖A‖) ^ k)
  have hu : Summable u :=
    (summable_norm_mittagLeffler_bound hα (β - 1) (R := b ^ α * ‖A‖) (by positivity)).mul_left _
  have hf' : ∀ k s, s ∈ Set.Ioo a b → ‖f' k s‖ ≤ u k := fun k s hs ↦ by
    have hs0 : 0 < s := ha.trans hs.1
    have hsb : s ≤ b := hs.2.le
    have hsplit : s ^ (α * k + β - 2) = s ^ (β - 2) * (s ^ α) ^ k := by
      rw [← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]; congr 1; ring
    have hsβ : s ^ (β - 2) ≤ Cpow := by
      rcases le_or_gt (β - 2) 0 with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos ha hs.1.le hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hs0.le hsb hgt.le).trans (le_max_right _ _)
    have hsα : (s ^ α) ^ k ≤ (b ^ α) ^ k :=
      pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hs0.le hsb hα.le) k
    dsimp only [f', u]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _), hsplit, mul_pow]
    calc
      |Real.Gamma (α * k + (β - 1))|⁻¹ * ((s ^ (β - 2) * (s ^ α) ^ k) * ‖A ^ k‖) ≤
          |Real.Gamma (α * k + (β - 1))|⁻¹ *
            ((Cpow * (b ^ α) ^ k) * (max 1 ‖(1 : 𝒜)‖ * ‖A‖ ^ k)) := by
        gcongr; exact norm_pow_le_max_one A k
      _ = (Cpow * max 1 ‖(1 : 𝒜)‖) * (|Real.Gamma (α * k + (β - 1))|⁻¹ *
            ((b ^ α) ^ k * ‖A‖ ^ k)) := by ring
  have hsum_t : Summable fun k : ℕ ↦ f k t := by
    have hs_eq : (fun k : ℕ ↦ f k t) =
        fun k : ℕ ↦ t ^ (β - 1) • ((Real.Gamma (α * k + β))⁻¹ • (t ^ α • A) ^ k) := by
      ext k; dsimp only [f]
      rw [smul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
      simp only [smul_smul]; congr 1
      rw [show α * k + β - 1 = (β - 1) + α * k by ring, Real.rpow_add ht]; ring
    rw [hs_eq]
    exact ((hasSum_mittagLeffler hα β (t ^ α • A)).const_smul (t ^ (β - 1))).summable
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hf hf'
    ht_mem hsum_t ht_mem
  have hfun_eq : (fun s : ℝ ↦ ∑' k : ℕ, f k s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ s ^ (β - 1) • mittagLeffler α β (s ^ α • A) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    have hs0 : 0 < s := ha.trans hs.1
    rw [← ((hasSum_mittagLeffler hα β (s ^ α • A)).const_smul (s ^ (β - 1))).tsum_eq]
    congr 1; ext k; dsimp only [f]
    rw [smul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs0.le]
    simp only [smul_smul]; congr 1
    rw [show α * k + β - 1 = (β - 1) + α * k by ring, Real.rpow_add hs0]; ring
  refine (hderiv.congr_of_eventuallyEq hfun_eq.symm).congr_deriv ?_
  rw [← ((hasSum_mittagLeffler hα (β - 1) (t ^ α • A)).const_smul (t ^ (β - 2))).tsum_eq]
  congr 1; ext k; dsimp only [f']
  rw [smul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
  simp only [smul_smul]; congr 1
  rw [show α * k + β - 2 = (β - 2) + α * k by ring, Real.rpow_add ht]; ring

/-- One-parameter Mittag-Leffler fractional power-kernel derivative on $(0, \infty)$: for
$\alpha > 0$ and $t > 0$,
$\frac{d}{dt} E_\alpha(t^\alpha A) = t^{\alpha - 1} E_{\alpha, \alpha}(t^\alpha A) A$. -/
theorem hasDerivAt_mittagLefflerOne_smul_rpow {α : ℝ} (hα : 0 < α) (A : 𝒜) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ mittagLefflerOne α (s ^ α • A))
      (t ^ (α - 1) • (mittagLeffler α α (t ^ α • A) * A)) t := by
  let a : ℝ := t / 2
  let b : ℝ := 2 * t
  have ha : 0 < a := half_pos ht
  have ht_mem : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let g : ℕ → ℝ → 𝒜 := fun k s ↦ (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ •
    (s ^ (α * ((k + 1 : ℕ) : ℝ)) • A ^ (k + 1))
  let g' : ℕ → ℝ → 𝒜 := fun k s ↦ (Real.Gamma (α * (k : ℝ) + α))⁻¹ •
    (s ^ (α * (k : ℝ) + α - 1) • A ^ (k + 1))
  have hg : ∀ k s, s ∈ Set.Ioo a b → HasDerivAt (g k) (g' k s) s := fun k s hs ↦ by
    have hs0 : 0 < s := ha.trans hs.1
    have hpow_pos : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hGp : Real.Gamma (α * ((k + 1 : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hpow_pos).ne'
    have hG : Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) =
        (α * ((k + 1 : ℕ) : ℝ)) * Real.Gamma (α * ((k + 1 : ℕ) : ℝ)) :=
      Real.Gamma_add_one hpow_pos.ne'
    have hd := (hasDerivAt_rpow_smul_alg (γ := α * ((k + 1 : ℕ) : ℝ))
      (A := A ^ (k + 1)) hs0).const_smul (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1))⁻¹
    refine hd.congr_deriv ?_
    dsimp only [g']
    rw [smul_smul, smul_smul, smul_smul (Real.Gamma (α * (k : ℝ) + α))⁻¹]
    congr 1
    have hpow' : α * (k : ℝ) + α ≠ 0 := by positivity
    have hGp' : Real.Gamma (α * (k : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hG, show α * ((k + 1 : ℕ) : ℝ) = α * (k : ℝ) + α by push_cast; ring]
    field_simp [hpow', hGp']
  let Cpow : ℝ := max (a ^ (α - 1)) (b ^ (α - 1)) * (max 1 ‖(1 : 𝒜)‖ * ‖A‖)
  let u : ℕ → ℝ := fun k ↦ Cpow * (|Real.Gamma (α * k + α)|⁻¹ * (b ^ α * ‖A‖) ^ k)
  have hu : Summable u :=
    (summable_norm_mittagLeffler_bound hα α (R := b ^ α * ‖A‖) (by positivity)).mul_left Cpow
  have hg' : ∀ k s, s ∈ Set.Ioo a b → ‖g' k s‖ ≤ u k := fun k s hs ↦ by
    have hs0 : 0 < s := ha.trans hs.1
    have hsb : s ≤ b := hs.2.le
    have hsplit : s ^ (α * (k : ℝ) + α - 1) = s ^ (α - 1) * (s ^ α) ^ k := by
      rw [← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]; congr 1; ring
    have hsα1 : s ^ (α - 1) ≤ max (a ^ (α - 1)) (b ^ (α - 1)) := by
      rcases le_or_gt (α - 1) 0 with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos ha hs.1.le hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hs0.le hsb hgt.le).trans (le_max_right _ _)
    have hsαk : (s ^ α) ^ k ≤ (b ^ α) ^ k :=
      pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hs0.le hsb hα.le) k
    have hAk : ‖A ^ (k + 1)‖ ≤ (max 1 ‖(1 : 𝒜)‖ * ‖A‖) * ‖A‖ ^ k := by
      rw [pow_succ]
      exact (norm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_right (norm_pow_le_max_one A k) (norm_nonneg A)).trans_eq (by ring)
    dsimp only [g', u, Cpow]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _), hsplit, mul_pow]
    calc
      |Real.Gamma (α * (k : ℝ) + α)|⁻¹ * ((s ^ (α - 1) * (s ^ α) ^ k) * ‖A ^ (k + 1)‖) ≤
          |Real.Gamma (α * (k : ℝ) + α)|⁻¹ * ((max (a ^ (α - 1)) (b ^ (α - 1)) * (b ^ α) ^ k) *
            ((max 1 ‖(1 : 𝒜)‖ * ‖A‖) * ‖A‖ ^ k)) := by gcongr
      _ = (max (a ^ (α - 1)) (b ^ (α - 1)) * (max 1 ‖(1 : 𝒜)‖ * ‖A‖)) *
            (|Real.Gamma (α * (k : ℝ) + α)|⁻¹ * ((b ^ α) ^ k * ‖A‖ ^ k)) := by ring
  have hsum_t : Summable fun k : ℕ ↦ g k t := by
    have hs_eq : (fun k : ℕ ↦ g k t) = fun k : ℕ ↦
        (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ • (t ^ α • A) ^ (k + 1) := by
      ext k; dsimp only [g]
      rw [smul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
    rw [hs_eq]
    exact (hasSum_mittagLeffler hα 1 (t ^ α • A)).summable.comp_injective (add_left_injective 1)
  have hderiv := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    ht_mem hsum_t ht_mem).const_add (1 : 𝒜)
  have hfun_eq : (fun s : ℝ ↦ (1 : 𝒜) + ∑' k : ℕ, g k s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ mittagLefflerOne α (s ^ α • A) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    have hs0 : 0 < s := ha.trans hs.1
    have hsplit := (hasSum_mittagLeffler hα 1 (s ^ α • A)).summable.tsum_eq_zero_add
    rw [← mittagLeffler_def, ← mittagLefflerOne_def] at hsplit
    rw [hsplit, show (Real.Gamma (α * (0 : ℕ) + 1))⁻¹ • (s ^ α • A) ^ 0 = (1 : 𝒜) by simp]
    congr 1; congr 1; ext k; dsimp only [g]
    rw [smul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs0.le]
  refine (hderiv.congr_of_eventuallyEq hfun_eq.symm).congr_deriv ?_
  rw [← (((hasSum_mittagLeffler hα α (t ^ α • A)).mul_right A).const_smul (t ^ (α - 1))).tsum_eq]
  congr 1; ext k; dsimp only [g']
  rw [smul_mul_assoc, smul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
  simp only [smul_smul, smul_mul_assoc]
  rw [pow_succ]
  congr 1
  rw [show α * (k : ℝ) + α - 1 = (α - 1) + α * (k : ℝ) by ring, Real.rpow_add ht]; ring

end Analytic

section Laplace

private noncomputable def mlAlgLaplaceTerm {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (α β s : ℝ) (A : 𝒜) (k : ℕ) (t : ℝ) : 𝒜 :=
  ((Real.exp (-s * t) * t ^ (α * k + β - 1)) / Real.Gamma (α * k + β)) • A ^ k

private lemma mlAlgLaplaceTerm_eq_on {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] {α β s : ℝ}
    (A : 𝒜) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (k : ℕ) :
    mlAlgLaplaceTerm α β s A k t =
      (Real.exp (-s * t) * t ^ (β - 1)) • ((Real.Gamma (α * k + β))⁻¹ • (t ^ α • A) ^ k) := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [mlAlgLaplaceTerm]
  rw [smul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le]
  simp only [smul_smul, div_eq_mul_inv]; congr 1
  rw [show α * k + β - 1 = (β - 1) + α * k by ring, Real.rpow_add ht0]; ring

private lemma integrableOn_mlAlgLaplaceTerm {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (A : 𝒜) (k : ℕ) :
    IntegrableOn (mlAlgLaplaceTerm α β s A k) (Ioi 0) := by
  have hpos : 0 < α * (k : ℝ) + β := by positivity
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (α * k + β - 1))
      (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (α * k + β - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (α * k + β - 1)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(α * k + β - 1)))) (fun t ht ↦ ?_)
      measurableSet_Ioi
    have hs_c : s ^ (-(α * k + β - 1)) * s ^ (α * k + β - 1) = 1 := by
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le]
    linear_combination Real.exp (-s * t) * t ^ (α * k + β - 1) * hs_c
  exact (hbase.div_const (Real.Gamma (α * k + β))).smul_const (A ^ k)

private lemma integral_exp_neg_mul_rpow_div_Gamma {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (α * k + β - 1) /
        Real.Gamma (α * k + β)) = s ^ (-β) * (s ^ (-α)) ^ k := by
  have hpos : 0 < α * (k : ℝ) + β := by positivity
  have hG : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos hpos
  have hrew : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (α * k + β - 1) /
        Real.Gamma (α * k + β)) = (Real.Gamma (α * (k : ℝ) + β))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (α * (k : ℝ) + β - 1) * Real.exp (-(s * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [neg_mul]; ring
  rw [hrew, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs, mul_comm ((1 / s) ^ _),
    ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul, one_div, Real.inv_rpow hs.le,
    Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast, Real.rpow_neg hs.le,
    Real.rpow_neg hs.le, mul_inv, inv_pow]
  ring

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- Resolvent invertibility for $s^\alpha \cdot 1 - A$ when $s > 0$, $\alpha \in \mathbb{R}$,
and $\|A\| < s^\alpha$. -/
theorem isUnit_rpow_smul_one_sub {α s : ℝ} (hs : 0 < s) (A : 𝒜) (hAs : ‖A‖ < s ^ α) :
    IsUnit (s ^ α • (1 : 𝒜) - A) := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hnorm : ‖s ^ (-α) • A‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), Real.rpow_neg hs.le,
      inv_mul_eq_div, div_lt_one hsα]; exact hAs
  let u : 𝒜ˣ := Units.oneSub (s ^ (-α) • A) hnorm
  have hsc : s ^ (-α) • (s ^ α • (1 : 𝒜) - A) = u.val := by
    rw [Units.val_oneSub, smul_sub, smul_smul, ← Real.rpow_add hs, neg_add_cancel,
      Real.rpow_zero, one_smul]
  have h1 : (s ^ (-α) • (↑u⁻¹ : 𝒜)) * (s ^ α • (1 : 𝒜) - A) = 1 := by
    rw [smul_mul_assoc, ← mul_smul_comm, hsc, u.inv_mul]
  have h2 : (s ^ α • (1 : 𝒜) - A) * (s ^ (-α) • (↑u⁻¹ : 𝒜)) = 1 := by
    rw [mul_smul_comm, ← smul_mul_assoc, hsc, u.mul_inv]
  exact ⟨⟨s ^ α • (1 : 𝒜) - A, s ^ (-α) • ↑u⁻¹, h2, h1⟩, rfl⟩

private lemma inverse_rpow_smul_one_sub_hasSum {α s : ℝ} (hs : 0 < s) (A : 𝒜)
    (hAs : ‖A‖ < s ^ α) :
    HasSum (fun k : ℕ ↦ (s ^ (-α)) ^ k • A ^ k)
      (s ^ α • Ring.inverse (s ^ α • (1 : 𝒜) - A)) := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  let x : 𝒜 := s ^ (-α) • A
  have hnorm : ‖x‖ < 1 := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), Real.rpow_neg hs.le,
      inv_mul_eq_div, div_lt_one hsα]; exact hAs
  let u : 𝒜ˣ := Units.oneSub x hnorm
  have hu : (u : 𝒜) = 1 - x := Units.val_oneSub _ _
  have hsum_x : Summable fun k : ℕ ↦ x ^ k :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg x) hnorm).mul_left
      (max 1 ‖(1 : 𝒜)‖)) fun k ↦ norm_pow_le_max_one x k
  have htele : ∀ N : ℕ, (1 - x) * ∑ k ∈ Finset.range N, x ^ k = 1 - x ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hxN : Tendsto (fun N : ℕ ↦ x ^ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_pow_le_max_one x) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hnorm).const_mul _
  have hone_eq : (1 - x) * (∑' k : ℕ, x ^ k) = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.mul hsum_x.hasSum.tendsto_sum_nat)
      (by simp_rw [htele]; simpa using tendsto_const_nhds.sub hxN)
  have hSu : (∑' k : ℕ, x ^ k) = (↑u⁻¹ : 𝒜) := by
    calc ∑' k : ℕ, x ^ k = ((↑u⁻¹ : 𝒜) * (1 - x)) * ∑' k : ℕ, x ^ k := by
          rw [← hu, u.inv_mul, one_mul]
      _ = (↑u⁻¹ : 𝒜) := by rw [mul_assoc, hone_eq, mul_one]
  have hgeom : HasSum (fun n : ℕ ↦ x ^ n) (↑u⁻¹ : 𝒜) := hSu ▸ hsum_x.hasSum
  have hscale : s ^ α • (1 - x) = s ^ α • (1 : 𝒜) - A := by
    dsimp [x]
    rw [smul_sub, smul_smul, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_smul]
  obtain ⟨v, hv⟩ := isUnit_rpow_smul_one_sub (α := α) hs A hAs
  have hv_eq : s ^ α • Ring.inverse (s ^ α • (1 : 𝒜) - A) = (↑u⁻¹ : 𝒜) := by
    rw [← hv, Ring.inverse_unit]
    have hprod : (1 - x) * (s ^ α • (↑v⁻¹ : 𝒜)) = 1 := by
      rw [mul_smul_comm, ← smul_mul_assoc, hscale, ← hv, v.mul_inv]
    calc s ^ α • (↑v⁻¹ : 𝒜) = (↑u⁻¹ * ↑u) * (s ^ α • (↑v⁻¹ : 𝒜)) := by rw [u.inv_mul, one_mul]
      _ = (↑u⁻¹ : 𝒜) := by rw [mul_assoc, hu, hprod, mul_one]
  rw [hv_eq]
  exact hgeom.congr_fun fun k ↦ (smul_pow _ _ _).symm

private lemma integral_mlAlgLaplaceTerm {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (A : 𝒜) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), mlAlgLaplaceTerm α β s A k t) =
      s ^ (-β) • ((s ^ (-α)) ^ k • A ^ k) := by
  change (∫ t in Ioi (0 : ℝ),
    ((Real.exp (-s * t) * t ^ (α * k + β - 1)) / Real.Gamma (α * k + β)) • A ^ k) = _
  rw [integral_smul_const, integral_exp_neg_mul_rpow_div_Gamma hα hβ hs k, smul_smul]

omit [CompleteSpace 𝒜] in
private lemma summable_integral_norm_mlAlgLaplaceTerm {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (A : 𝒜) (hAs : ‖A‖ < s ^ α) :
    Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖mlAlgLaplaceTerm α β s A k t‖ := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hgeo : Summable fun k : ℕ ↦ (s ^ (-β) * max 1 ‖(1 : 𝒜)‖) * (‖A‖ / s ^ α) ^ k :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hsα).mpr hAs)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeo
  have hG : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
  have hcon : ∀ t ∈ Ioi (0 : ℝ), ‖mlAlgLaplaceTerm α β s A k t‖ =
      (Real.exp (-s * t) * t ^ (α * k + β - 1) / Real.Gamma (α * k + β)) * ‖A ^ k‖ := fun t ht ↦ by
    dsimp only [mlAlgLaplaceTerm]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)) hG.le)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_mul_const,
    integral_exp_neg_mul_rpow_div_Gamma hα hβ hs k]
  calc
    (s ^ (-β) * (s ^ (-α)) ^ k) * ‖A ^ k‖ ≤
        (s ^ (-β) * (s ^ (-α)) ^ k) * (max 1 ‖(1 : 𝒜)‖ * ‖A‖ ^ k) :=
      mul_le_mul_of_nonneg_left (norm_pow_le_max_one A k) (by positivity)
    _ = (s ^ (-β) * max 1 ‖(1 : 𝒜)‖) * (‖A‖ / s ^ α) ^ k := by
      rw [Real.rpow_neg hs.le α, inv_pow, div_pow]; ring

/-- Half-line Bochner integrability of the damped Mittag-Leffler power kernel for
$\alpha, \beta, s > 0$ and $\|A\| < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (A : 𝒜) (hAs : ‖A‖ < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-s * t) * t ^ (β - 1)) •
      mittagLeffler α β (t ^ α • A)) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → 𝒜 := mlAlgLaplaceTerm α β s A
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ integrableOn_mlAlgLaplaceTerm hα hβ hs A k
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    summable_integral_norm_mlAlgLaplaceTerm hα hβ hs A hAs
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.exp (-s * t) * t ^ (β - 1)) •
      mittagLeffler α β (t ^ α • A)) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((Continuous.continuousOn (by fun_prop)).mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')).smul ?_
    exact (continuous_mittagLeffler hα β).comp_continuousOn
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').smul
        continuousOn_const)
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖(Real.exp (-s * t) * t ^ (β - 1)) •
      mittagLeffler α β (t ^ α • A)‖ₑ) ≤ᵐ[μ] fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hsm : HasSum (fun k : ℕ ↦ F k t)
        ((Real.exp (-s * t) * t ^ (β - 1)) • mittagLeffler α β (t ^ α • A)) :=
      ((hasSum_mittagLeffler hα β (t ^ α • A)).const_smul _).congr_fun
        fun k ↦ mlAlgLaplaceTerm_eq_on A ht k
    rw [← hsm.tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ := by
    dsimp only [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int k).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- Exact Bochner Laplace transform of the Banach-algebra Mittag-Leffler power kernel for
$\alpha, \beta, s > 0$ and $\|A\| < s^\alpha$:
$\int_0^\infty e^{-s t} t^{\beta - 1} E_{\alpha, \beta}(t^\alpha A)\,dt =
s^{\alpha - \beta} (s^\alpha \cdot 1 - A)^{-1}$. -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (A : 𝒜) (hAs : ‖A‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) * t ^ (β - 1)) •
        mittagLeffler α β (t ^ α • A)) =
      s ^ (α - β) • Ring.inverse (s ^ α • (1 : 𝒜) - A) := by
  let F : ℕ → ℝ → 𝒜 := mlAlgLaplaceTerm α β s A
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_mlAlgLaplaceTerm hα hβ hs A k)
    (summable_integral_norm_mlAlgLaplaceTerm hα hβ hs A hAs)
  have hint_eq : (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) * t ^ (β - 1)) •
        mittagLeffler α β (t ^ α • A)) =
      ∫ t in Ioi (0 : ℝ), (∑' k : ℕ, F k t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      (((hasSum_mittagLeffler hα β (t ^ α • A)).const_smul _).congr_fun
        fun k ↦ mlAlgLaplaceTerm_eq_on A ht k).tsum_eq.symm
  have hgeom := (inverse_rpow_smul_one_sub_hasSum hs A hAs).const_smul (s ^ (-β))
  rw [funext (integral_mlAlgLaplaceTerm hα hβ hs A)] at htsum
  rw [hint_eq, htsum.unique hgeom, smul_smul, ← Real.rpow_add hs, show -β + α = α - β by ring]

/-- Exact Bochner Laplace transform of $E_\alpha(t^\alpha A)$ for $\alpha, s > 0$ and
$\|A\| < s^\alpha$. -/
theorem integral_exp_neg_mul_mittagLefflerOne {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (A : 𝒜)
    (hAs : ‖A‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • mittagLefflerOne α (t ^ α • A)) =
      s ^ (α - 1) • Ring.inverse (s ^ α • (1 : 𝒜) - A) := by
  simpa only [sub_self, Real.rpow_zero, mul_one, mittagLefflerOne_def] using
    integral_exp_neg_mul_rpow_mul_mittagLeffler hα zero_lt_one hs A hAs

end Laplace

end NormedAlgebra

namespace Matrix

section MatrixAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Transpose equivariance: $E_{\alpha, \beta}(A^\top) = E_{\alpha, \beta}(A)^\top$. -/
theorem transpose_mittagLeffler (α β : ℝ) (A : Matrix n n ℝ) :
    NormedAlgebra.mittagLeffler α β Aᵀ = (NormedAlgebra.mittagLeffler α β A)ᵀ := by
  simp_rw [NormedAlgebra.mittagLeffler_def, transpose_tsum, transpose_smul, transpose_pow]

/-- Transpose equivariance: $E_\alpha(A^\top) = E_\alpha(A)^\top$. -/
theorem transpose_mittagLefflerOne (α : ℝ) (A : Matrix n n ℝ) :
    NormedAlgebra.mittagLefflerOne α Aᵀ = (NormedAlgebra.mittagLefflerOne α A)ᵀ :=
  transpose_mittagLeffler α 1 A

/-- Series convergence of `NormedAlgebra.mittagLeffler` in `Matrix n n ℝ` for $\alpha > 0$. -/
theorem mittagLeffler_hasSum {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • A ^ k)
      (NormedAlgebra.mittagLeffler α β A) :=
  open scoped Matrix.Norms.L2Operator in NormedAlgebra.hasSum_mittagLeffler hα β A

/-- Continuity of $A \mapsto E_{\alpha, \beta}(A)$ on $M_n(\mathbb{R})$ for $\alpha > 0$. -/
theorem continuous_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Continuous (NormedAlgebra.mittagLeffler α β : Matrix n n ℝ → Matrix n n ℝ) :=
  open scoped Matrix.Norms.L2Operator in NormedAlgebra.continuous_mittagLeffler hα β

/-- Continuity of $t \mapsto E_{\alpha, \beta}(t^\alpha A)$ on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_mittagLeffler_rpow_smul {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    ContinuousOn (fun t : ℝ ↦ NormedAlgebra.mittagLeffler α β (t ^ α • A)) (Ici 0) :=
  (continuous_mittagLeffler hα β).comp_continuousOn
    ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le).smul continuousOn_const)

/-- Matrix parameter-shift recurrence
$A E_{\alpha, \alpha + \beta}(A) = E_{\alpha, \beta}(A) - \Gamma(\beta)^{-1} I$ for
$\alpha > 0$. -/
theorem mul_mittagLeffler_add_left {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    A * NormedAlgebra.mittagLeffler α (α + β) A =
      NormedAlgebra.mittagLeffler α β A - (Real.Gamma β)⁻¹ • (1 : Matrix n n ℝ) :=
  open scoped Matrix.Norms.L2Operator in NormedAlgebra.mul_mittagLeffler_add_left hα β A

/-- Matrix self-commutation: $A E_{\alpha, \beta}(A) = E_{\alpha, \beta}(A) A$ for $\alpha > 0$. -/
theorem commute_self_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    Commute A (NormedAlgebra.mittagLeffler α β A) :=
  open scoped Matrix.Norms.L2Operator in NormedAlgebra.commute_self_mittagLeffler hα β A

section L2Helpers

open scoped Matrix.Norms.L2Operator

private noncomputable def mulVecRightCLM (v : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℝ ↦ M *ᵥ v
      map_add' := fun _ _ ↦ add_mulVec _ _ _
      map_smul' := fun _ _ ↦ smul_mulVec _ _ _ }

private lemma hasDerivAt_rpow_smul_ml_mulVec_l2 {α β : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (A : Matrix n n ℝ) (v : n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (s ^ (β - 1) • NormedAlgebra.mittagLeffler α β (s ^ α • A)) *ᵥ v)
      ((t ^ (β - 2) • NormedAlgebra.mittagLeffler α (β - 1) (t ^ α • A)) *ᵥ v) t :=
  (mulVecRightCLM v).hasFDerivAt.comp_hasDerivAt t
    (NormedAlgebra.hasDerivAt_rpow_smul_mittagLeffler hα hβ A ht)

private lemma hasDerivAt_mlOne_smul_rpow_mulVec_l2 {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (v : n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ NormedAlgebra.mittagLefflerOne α (s ^ α • A) *ᵥ v)
      ((t ^ (α - 1) • (NormedAlgebra.mittagLeffler α α (t ^ α • A) * A)) *ᵥ v) t :=
  (mulVecRightCLM v).hasFDerivAt.comp_hasDerivAt t
    (NormedAlgebra.hasDerivAt_mittagLefflerOne_smul_rpow hα A ht)

private lemma summable_abs_dotProduct_pow {α : ℝ} (hα : 0 < α) (β : ℝ)
    (A : Matrix n n ℝ) (v w : n → ℝ) :
    Summable fun k : ℕ ↦ |(Real.Gamma (α * k + β))⁻¹ * (w ⬝ᵥ (A ^ k *ᵥ v))| := by
  let L : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℝ ↦ w ⬝ᵥ (M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hs : Summable fun k : ℕ ↦ ‖(Real.Gamma (α * k + β))⁻¹ • A ^ k‖ :=
    NormedAlgebra.summable_norm_mittagLeffler_term hα β A
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hs.mul_left ‖L‖)
  have hL : (Real.Gamma (α * k + β))⁻¹ * (w ⬝ᵥ (A ^ k *ᵥ v)) =
      L ((Real.Gamma (α * k + β))⁻¹ • A ^ k) := by
    change _ = w ⬝ᵥ (((Real.Gamma (α * k + β))⁻¹ • A ^ k) *ᵥ v)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hL, ← Real.norm_eq_abs]
  exact L.le_opNorm _

end L2Helpers

/-- Matrix-vector derivative of $s \mapsto (s^{\beta - 1} E_{\alpha, \beta}(s^\alpha A)) v$ on
$(0, \infty)$ for $\alpha > 0$ and $\beta > 1$. -/
theorem hasDerivAt_rpow_smul_mittagLeffler_mulVec {α β : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (A : Matrix n n ℝ) (v : n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (s ^ (β - 1) • NormedAlgebra.mittagLeffler α β (s ^ α • A)) *ᵥ v)
      ((t ^ (β - 2) • NormedAlgebra.mittagLeffler α (β - 1) (t ^ α • A)) *ᵥ v) t :=
  hasDerivAt_rpow_smul_ml_mulVec_l2 hα hβ A v ht

/-- Matrix-vector derivative of $s \mapsto E_\alpha(s^\alpha A) v$ on $(0, \infty)$ for
$\alpha > 0$. -/
theorem hasDerivAt_mittagLefflerOne_smul_rpow_mulVec {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (v : n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ NormedAlgebra.mittagLefflerOne α (s ^ α • A) *ᵥ v)
      ((t ^ (α - 1) • (NormedAlgebra.mittagLeffler α α (t ^ α • A) * A)) *ᵥ v) t :=
  hasDerivAt_mlOne_smul_rpow_mulVec_l2 hα A v ht

section LaplaceMatrix

open scoped Matrix.Norms.L2Operator

/-- Exact Bochner Laplace transform of the matrix Mittag-Leffler power kernel for
$\alpha, \beta, s > 0$ and $\|A\|_2 < s^\alpha$:
$\int_0^\infty e^{-s t} t^{\beta - 1} E_{\alpha, \beta}(t^\alpha A)\,dt =
s^{\alpha - \beta} (s^\alpha I - A)^{-1}$. -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (A : Matrix n n ℝ) (hAs : ‖A‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) * t ^ (β - 1)) •
        NormedAlgebra.mittagLeffler α β (t ^ α • A)) =
      s ^ (α - β) • (s ^ α • (1 : Matrix n n ℝ) - A)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact NormedAlgebra.integral_exp_neg_mul_rpow_mul_mittagLeffler hα hβ hs A hAs

/-- Exact Bochner Laplace transform of $E_\alpha(t^\alpha A)$ for $\alpha, s > 0$ and
$\|A\|_2 < s^\alpha$. -/
theorem integral_exp_neg_mul_mittagLefflerOne {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (A : Matrix n n ℝ) (hAs : ‖A‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) •
        NormedAlgebra.mittagLefflerOne α (t ^ α • A)) =
      s ^ (α - 1) • (s ^ α • (1 : Matrix n n ℝ) - A)⁻¹ := by
  simpa only [sub_self, Real.rpow_zero, mul_one, NormedAlgebra.mittagLefflerOne_def] using
    integral_exp_neg_mul_rpow_mul_mittagLeffler hα zero_lt_one hs A hAs

end LaplaceMatrix

/-- Linear-functional peeling principle for matrix Mittag-Leffler series: if $\alpha, \beta > 0$,
$\delta > 0$, and $w \cdot (E_{\alpha, \beta}(t^\alpha A) v) = 0$ for all $t \in (0, \delta)$,
then $w \cdot (A^k v) = 0$ for all $k \in \mathbb{N}$. -/
theorem forall_dotProduct_pow_mulVec_eq_zero_of_mittagLeffler {α β δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 < δ) {A : Matrix n n ℝ} {v w : n → ℝ}
    (hzero : ∀ t ∈ Ioo 0 δ, w ⬝ᵥ (NormedAlgebra.mittagLeffler α β (t ^ α • A) *ᵥ v) = 0) :
    ∀ k : ℕ, w ⬝ᵥ (A ^ k *ᵥ v) = 0 := by
  let L : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℝ ↦ w ⬝ᵥ (M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul] }
  let a : ℕ → ℝ := fun k ↦ (Real.Gamma (α * k + β))⁻¹ * (w ⬝ᵥ (A ^ k *ᵥ v))
  have ha_sum : ∀ x : ℝ, HasSum (fun k : ℕ ↦ a k * x ^ k)
      (w ⬝ᵥ (NormedAlgebra.mittagLeffler α β (x • A) *ᵥ v)) := fun x ↦ by
    refine ((mittagLeffler_hasSum hα β (x • A)).mapL L).congr_fun fun k ↦ ?_
    change a k * x ^ k = w ⬝ᵥ (((Real.Gamma (α * k + β))⁻¹ • (x • A) ^ k) *ᵥ v)
    rw [smul_pow, smul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    dsimp only [a]; ring
  have hg_zero : ∀ x ∈ Ioo 0 (δ ^ α), (∑' k : ℕ, a k * x ^ k) = 0 := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have ht0 : 0 < x ^ (1 / α) := Real.rpow_pos_of_pos hx0 _
    have htδ : x ^ (1 / α) < δ := by
      have h1 : x ^ (1 / α) < (δ ^ α) ^ (1 / α) := Real.rpow_lt_rpow hx0.le hx.2 (by positivity)
      rwa [← Real.rpow_mul hδ.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h1
    have hta : (x ^ (1 / α)) ^ α = x := by
      rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hv := hzero (x ^ (1 / α)) ⟨ht0, htδ⟩
    rw [hta] at hv
    exact (ha_sum x).tsum_eq.trans hv
  have ha_abs1 : Summable fun k : ℕ ↦ |a k| :=
    summable_abs_dotProduct_pow hα β A v w
  have ha_zero : ∀ k : ℕ, a k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      by_contra hm
      let b₀ : ℝ := min (δ ^ α) 1
      have hb₀ : 0 < b₀ := lt_min (Real.rpow_pos_of_pos hδ α) zero_lt_one
      let C : ℝ := ∑' j : ℕ, |a (j + 1 + m)|
      have hC_sum : Summable fun j : ℕ ↦ |a (j + 1 + m)| :=
        ha_abs1.comp_injective ((add_left_injective m).comp (add_left_injective 1))
      have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ abs_nonneg _
      have hle_on : ∀ x ∈ Ioo 0 b₀, |a m| ≤ x * C := by
        intro x hx
        have hx0 : 0 < x := hx.1
        have hx1 : x < 1 := hx.2.trans_le (min_le_right _ _)
        have hsx : Summable fun k : ℕ ↦ a k * x ^ k :=
          Summable.of_norm_bounded ha_abs1 fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
        have htail_m : ∑' k : ℕ, a (k + m) * x ^ (k + m) = 0 := by
          have hsp := hsx.sum_add_tsum_nat_add m
          have hpre : ∑ k ∈ Finset.range m, a k * x ^ k = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), zero_mul]
          rw [hpre, zero_add] at hsp
          exact hsp.trans (hg_zero x ⟨hx0, hx.2.trans_le (min_le_left _ _)⟩)
        have htail_eq := (hsx.comp_injective (add_left_injective m)).tsum_eq_zero_add
        dsimp only [Function.comp_apply] at htail_eq
        rw [htail_eq] at htail_m
        have hs_rem : Summable fun j : ℕ ↦ a (j + 1 + m) * x ^ j :=
          Summable.of_norm_bounded hC_sum fun j ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
        have hfac : ∑' j : ℕ, a (j + 1 + m) * x ^ (j + 1 + m) =
            x ^ m * (x * ∑' j : ℕ, a (j + 1 + m) * x ^ j) := by
          rw [← hs_rem.tsum_mul_left, ← (hs_rem.mul_left x).tsum_mul_left]
          congr 1; ext j
          rw [show j + 1 + m = m + (1 + j) by ring, pow_add, pow_add, pow_one]; ring
        rw [zero_add, hfac, mul_comm (a m) (x ^ m), ← mul_add] at htail_m
        have heq_neg : a m = -(x * ∑' j : ℕ, a (j + 1 + m) * x ^ j) :=
          eq_neg_of_add_eq_zero_left
            ((mul_eq_zero.mp htail_m).resolve_left (pow_ne_zero m hx0.ne'))
        rw [heq_neg, abs_neg, abs_mul, abs_of_pos hx0]
        refine mul_le_mul_of_nonneg_left ?_ hx0.le
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hs_rem.norm).trans ?_
        simp_rw [Real.norm_eq_abs]
        exact hs_rem.abs.tsum_le_tsum (fun j ↦ by
          rw [abs_mul, abs_pow, abs_of_pos hx0]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)) hC_sum
      let x : ℝ := min (b₀ / 2) (|a m| / (2 * (C + 1)))
      have hx_mem : x ∈ Ioo 0 b₀ :=
        ⟨lt_min (half_pos hb₀) (div_pos (abs_pos.mpr hm) (by positivity)),
          (min_le_left _ _).trans_lt (half_lt_self hb₀)⟩
      have hbad : |a m| ≤ x * C := hle_on x hx_mem
      have hlt : x * C < |a m| := by
        have h2 : |a m| / (2 * (C + 1)) * C < |a m| := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_pos.mpr hm]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_nn).trans_lt h2
      linarith
  intro k
  have hGk : Real.Gamma (α * k + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  exact (mul_eq_zero.mp (ha_zero k)).resolve_left (inv_ne_zero hGk)

/-- Matrix-vector peeling principle: if $\alpha, \beta, \delta > 0$ and
$C (E_{\alpha, \beta}(t^\alpha A) v) = 0$ for all $t \in (0, \delta)$, then $(C A^k) v = 0$
for all $k \in \mathbb{N}$. -/
theorem forall_mulVec_pow_eq_zero_of_mittagLeffler {p : Type*} {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) {A : Matrix n n ℝ} {C : Matrix p n ℝ} {v : n → ℝ}
    (hzero : ∀ t ∈ Ioo 0 δ, C *ᵥ (NormedAlgebra.mittagLeffler α β (t ^ α • A) *ᵥ v) = 0) :
    ∀ k : ℕ, (C * A ^ k) *ᵥ v = 0 := by
  intro k
  rw [← Matrix.mulVec_mulVec]
  ext i
  exact forall_dotProduct_pow_mulVec_eq_zero_of_mittagLeffler hα hβ hδ
    (fun t ht ↦ congrFun (hzero t ht) i) k

end MatrixAPI

end Matrix

namespace Complex

section ZerosAndOrder

open Asymptotics Bornology

private lemma gamma_alpha_mul_add_one_ge {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-3) * Real.exp ((α * k) * Real.log (α * k) - α * k) ≤
      Real.Gamma (α * k + 1) := by
  set u : ℝ := α * k + 1
  have hu_ge1 : 1 ≤ u := by dsimp [u]; linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) k)]
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hst : 0 < Real.log (Real.Gamma u) -
      ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2) := by
    simpa using TauCeti.sum_stirlingTerm_lt_log_Gamma_sub 0 hu_pos
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
  have hlog_ge : (α * k) * Real.log (α * k) - α * k - 3 ≤ Real.log (Real.Gamma u) := by
    have hk_pos : 0 < α * k := mul_pos hα (by exact_mod_cast hk)
    have h1 : (α * k) * Real.log (α * k) ≤ (u - 1 / 2) * Real.log u := calc
      (α * k) * Real.log (α * k) ≤ (α * k) * Real.log u :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hk_pos (by dsimp [u]; linarith)) hk_pos.le
      _ ≤ (u - 1 / 2) * Real.log u :=
        mul_le_mul_of_nonneg_right (by dsimp [u]; linarith) (Real.log_nonneg hu_ge1)
    dsimp [u] at hst ⊢; linarith
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log (Real.Gamma_pos_of_pos hu_pos), sub_eq_add_neg ((α * k) * Real.log _ - _),
    Real.exp_add, mul_comm] at hexp
  exact hexp

private lemma div_rpow_le_exp_div_exp_one {y C : ℝ} (hy : 0 < y) (hC : 0 < C) :
    (C / y) ^ y ≤ Real.exp (C / Real.exp 1) := by
  rw [Real.rpow_def_of_pos (div_pos hC hy), Real.exp_le_exp]
  have hle := Real.log_le_sub_one_of_pos (div_pos hC (mul_pos (Real.exp_pos 1) hy))
  have hlog_eq : Real.log (C / y) = Real.log (C / (Real.exp 1 * y)) + 1 := by
    rw [show C / y = C / (Real.exp 1 * y) * Real.exp 1 by
        field_simp [(Real.exp_pos 1).ne', hy.ne'],
      Real.log_mul (div_pos hC (mul_pos (Real.exp_pos 1) hy)).ne' (Real.exp_pos 1).ne',
      Real.log_exp]
  rw [hlog_eq]
  have h1 : Real.log (C / (Real.exp 1 * y)) + 1 ≤ C / (Real.exp 1 * y) := by linarith
  refine (mul_le_mul_of_nonneg_right h1 hy.le).trans_eq ?_
  field_simp [(Real.exp_pos 1).ne', hy.ne']

private lemma norm_mittagLefflerOne_le {α : ℝ} (hα : 0 < α) {z : ℂ} (hz1 : 1 ≤ ‖z‖) :
    ‖Complex.mittagLefflerOne (α : ℂ) z‖ ≤
      1 + ((2 * Real.exp α * ‖z‖) ^ (1 / α) / α + 2) * Real.exp 3 * Real.exp (‖z‖ ^ (1 / α)) +
        2 * Real.exp 3 := by
  set r : ℝ := ‖z‖
  have hr : 0 < r := zero_lt_one.trans_le hz1
  have hreal : Summable fun k : ℕ ↦ r ^ k / Real.Gamma (α * k + 1) :=
    (Real.hasSum_mittagLeffler hα 1 r).summable
  have hr_ml : ‖Complex.mittagLefflerOne (α : ℂ) z‖ ≤ ∑' k : ℕ, r ^ k / Real.Gamma (α * k + 1) := by
    have hnorm : Summable fun k : ℕ ↦ ‖z ^ k / Complex.Gamma ((α : ℂ) * k + 1)‖ :=
      Complex.summable_norm_mittagLeffler_term (by simpa using hα) 1 z
    rw [Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]
    refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun k ↦ ?_) hreal)
    have hG : Complex.Gamma ((α : ℂ) * k + 1) = (Real.Gamma (α * k + 1) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    rw [norm_div, norm_pow, hG, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  let M : ℝ := (2 * Real.exp α * r) ^ (1 / α)
  let N : ℕ := Nat.ceil (M / α) + 1
  have hsplit : (∑' k : ℕ, r ^ k / Real.Gamma (α * k + 1)) =
      (∑ k ∈ Finset.range N, r ^ k / Real.Gamma (α * k + 1)) +
        ∑' m : ℕ, r ^ (m + N) / Real.Gamma (α * ((m + N : ℕ) : ℝ) + 1) := by
    rw [← hreal.sum_add_tsum_nat_add N]
  have hterm_le : ∀ k : ℕ, 1 ≤ k → r ^ k / Real.Gamma (α * k + 1) ≤
      Real.exp 3 * (r * Real.exp α / (α * k) ^ α) ^ k := fun k hk ↦ by
    have hk0 : 0 < α * k := mul_pos hα (by exact_mod_cast hk)
    have hst := gamma_alpha_mul_add_one_ge hα hk
    have hexp_eq : Real.exp ((α * k) * Real.log (α * k) - α * k) =
        ((α * k) ^ α / Real.exp α) ^ k := by
      symm; rw [div_pow, ← Real.rpow_natCast ((α * k) ^ α), ← Real.rpow_mul hk0.le,
        Real.rpow_def_of_pos hk0, ← Real.exp_natCast_mul, ← Real.exp_sub]; congr 1; ring
    rw [hexp_eq] at hst
    calc
      r ^ k / Real.Gamma (α * k + 1) ≤ r ^ k / (Real.exp (-3) * ((α * k) ^ α / Real.exp α) ^ k) :=
        div_le_div_of_nonneg_left (pow_nonneg hr.le k) (by positivity) hst
      _ = Real.exp 3 * (r * Real.exp α / (α * k) ^ α) ^ k := by
        rw [div_eq_mul_inv, mul_inv, Real.exp_neg, inv_inv, ← inv_pow, inv_div,
          mul_left_comm, ← mul_pow, mul_div_assoc]
  have hhead : (∑ k ∈ Finset.range N, r ^ k / Real.Gamma (α * k + 1)) ≤
      1 + ((M / α + 2) * Real.exp 3 * Real.exp (r ^ (1 / α))) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos _), Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, pow_zero, div_one]
    refine add_le_add le_rfl ?_
    have hterm_head : ∀ k ∈ Finset.Ico 1 N,
        r ^ k / Real.Gamma (α * k + 1) ≤ Real.exp 3 * Real.exp (r ^ (1 / α)) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk0 : 0 < α * k := mul_pos hα (by exact_mod_cast hk1)
      let C : ℝ := Real.exp 1 * r ^ (1 / α)
      have hC : 0 < C := by positivity
      have hCα : C ^ α = Real.exp α * r := by
        dsimp [C]
        rw [Real.mul_rpow (Real.exp_pos 1).le (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le, one_div_mul_cancel hα.ne', Real.rpow_one, Real.exp_one_rpow]
      have hpow_eq : (r * Real.exp α / (α * k) ^ α) ^ k = (C / (α * k)) ^ (α * k) := by
        rw [mul_comm r (Real.exp α), ← hCα, ← Real.div_rpow hC.le hk0.le,
          ← Real.rpow_natCast ((C / (α * k)) ^ α), ← Real.rpow_mul (div_nonneg hC.le hk0.le)]
      calc
        r ^ k / Real.Gamma (α * k + 1) ≤ Real.exp 3 * (r * Real.exp α / (α * k) ^ α) ^ k :=
          hterm_le k hk1
        _ = Real.exp 3 * (C / (α * k)) ^ (α * k) := by rw [hpow_eq]
        _ ≤ Real.exp 3 * Real.exp (C / Real.exp 1) :=
          mul_le_mul_of_nonneg_left (div_rpow_le_exp_div_exp_one hk0 hC) (Real.exp_pos 3).le
        _ = Real.exp 3 * Real.exp (r ^ (1 / α)) := by
          dsimp [C]; rw [mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
    refine (Finset.sum_le_sum hterm_head).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((N - 1 : ℕ) : ℝ) ≤ M / α + 2 := by
      have hN : (N : ℝ) ≤ M / α + 2 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ M / α by positivity); dsimp [N]; push_cast; linarith
      exact (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hN
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have htail : (∑' m : ℕ, r ^ (m + N) / Real.Gamma (α * ((m + N : ℕ) : ℝ) + 1)) ≤
      2 * Real.exp 3 := by
    have hterm_tail : ∀ m : ℕ, r ^ (m + N) / Real.Gamma (α * ((m + N : ℕ) : ℝ) + 1) ≤
        Real.exp 3 * (1 / 2 : ℝ) ^ m := fun m ↦ by
      have hm1 : 1 ≤ m + N := by omega
      have hmN_ge : M ≤ α * ((m + N : ℕ) : ℝ) := by
        have hceil : M / α ≤ (N : ℝ) := (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
        have hmn : (N : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m
        exact ((div_le_iff₀ hα).mp (hceil.trans hmn)).trans_eq (mul_comm _ _)
      have hpow_ge : 2 * Real.exp α * r ≤ (α * ((m + N : ℕ) : ℝ)) ^ α := by
        have h1 : M ^ α ≤ (α * ((m + N : ℕ) : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) hmN_ge hα.le
        dsimp [M] at h1
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
      have hratio : r * Real.exp α / (α * ((m + N : ℕ) : ℝ)) ^ α ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hα (by exact_mod_cast hm1)) α) two_pos]
        linarith
      calc
        r ^ (m + N) / Real.Gamma (α * ((m + N : ℕ) : ℝ) + 1) ≤
            Real.exp 3 * (r * Real.exp α / (α * ((m + N : ℕ) : ℝ)) ^ α) ^ (m + N) :=
          hterm_le (m + N) hm1
        _ ≤ Real.exp 3 * (1 / 2 : ℝ) ^ (m + N) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (Real.exp_pos 3).le
        _ ≤ Real.exp 3 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right m N))
          (Real.exp_pos 3).le
    have hgeom_eq : (∑' m : ℕ, Real.exp 3 * (1 / 2 : ℝ) ^ m) = 2 * Real.exp 3 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
    exact ((hreal.comp_injective (add_left_injective N)).tsum_le_tsum hterm_tail
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)).trans_eq hgeom_eq
  linarith [hr_ml, hsplit, hhead, htail]

/-- Exponential-order bound for the complex one-parameter Mittag-Leffler function: for any
$\alpha > 0$, `Complex.mittagLefflerOne α` has growth order at most $1 / \alpha$. -/
theorem orderLE_mittagLefflerOne {α : ℝ} (hα : 0 < α) :
    TauCeti.OrderLE (Complex.mittagLefflerOne (α : ℂ)) (1 / α) := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  let C₀ : ℝ := (2 * Real.exp α) ^ (1 / α) / α
  let K : ℝ := 1 + (C₀ + 2) * Real.exp 3 + 2 * Real.exp 3
  have hO2 : (fun z : ℂ ↦ Complex.mittagLefflerOne (α : ℂ) z) =O[cobounded ℂ]
      fun z : ℂ ↦ Real.exp (2 * ‖z‖ ^ (1 / α)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
    filter_upwards
      [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with z hz1
    have h1_le : (1 : ℝ) ≤ Real.exp (2 * ‖z‖ ^ (1 / α)) := Real.one_le_exp (by positivity)
    have h2_le : 2 * Real.exp 3 ≤ 2 * Real.exp 3 * Real.exp (2 * ‖z‖ ^ (1 / α)) :=
      le_mul_of_one_le_right (by positivity) h1_le
    have hu_exp : ‖z‖ ^ (1 / α) ≤ Real.exp (‖z‖ ^ (1 / α)) := by
      linarith [Real.add_one_le_exp (‖z‖ ^ (1 / α))]
    have hone_exp : (1 : ℝ) ≤ Real.exp (‖z‖ ^ (1 / α)) :=
      Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) _)
    have hC_eq : (2 * Real.exp α * ‖z‖) ^ (1 / α) / α = C₀ * ‖z‖ ^ (1 / α) := by
      dsimp only [C₀]
      rw [Real.mul_rpow (by positivity) (norm_nonneg z), div_mul_eq_mul_div, mul_div_right_comm]
    have hmid : ((2 * Real.exp α * ‖z‖) ^ (1 / α) / α + 2) * Real.exp 3 * Real.exp (‖z‖ ^ (1 / α)) ≤
        (C₀ + 2) * Real.exp 3 * Real.exp (2 * ‖z‖ ^ (1 / α)) := by
      rw [hC_eq, two_mul, Real.exp_add]
      calc (C₀ * ‖z‖ ^ (1 / α) + 2) * Real.exp 3 * Real.exp (‖z‖ ^ (1 / α))
          ≤ (C₀ * Real.exp (‖z‖ ^ (1 / α)) + 2 * Real.exp (‖z‖ ^ (1 / α))) *
              Real.exp 3 * Real.exp (‖z‖ ^ (1 / α)) := by gcongr; linarith [hone_exp]
        _ = (C₀ + 2) * Real.exp 3 * (Real.exp (‖z‖ ^ (1 / α)) * Real.exp (‖z‖ ^ (1 / α))) := by
              ring
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖Complex.mittagLefflerOne (α : ℂ) z‖
        ≤ 1 + ((2 * Real.exp α * ‖z‖) ^ (1 / α) / α + 2) * Real.exp 3 * Real.exp (‖z‖ ^ (1 / α)) +
            2 * Real.exp 3 := norm_mittagLefflerOne_le hα hz1
      _ ≤ Real.exp (2 * ‖z‖ ^ (1 / α)) + (C₀ + 2) * Real.exp 3 * Real.exp (2 * ‖z‖ ^ (1 / α)) +
            2 * Real.exp 3 * Real.exp (2 * ‖z‖ ^ (1 / α)) :=
          add_le_add (add_le_add h1_le hmid) h2_le
      _ = K * Real.exp (2 * ‖z‖ ^ (1 / α)) := by dsimp only [K]; ring
  exact hO2.trans (TauCeti.isBigO_exp_mul_norm_rpow 2 hA')

/-- For every $\alpha \in (1/2, 1)$, the entire Mittag-Leffler function $E_\alpha$ vanishes at
some point $\zeta \in \mathbb{C}$. -/
theorem exists_mittagLefflerOne_eq_zero {α : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1) :
    ∃ ζ : ℂ, Complex.mittagLefflerOne (α : ℂ) ζ = 0 := by
  by_contra hne
  push Not at hne
  have hα_pos : 0 < α := by linarith
  have hord : TauCeti.OrderLE (Complex.mittagLefflerOne (α : ℂ)) 2 :=
    (orderLE_mittagLefflerOne hα_pos).mono (by rw [div_le_iff₀ hα_pos]; linarith)
  obtain ⟨q₀, q₁, q₂, hquad⟩ := exists_eq_cexp_quadratic_of_orderLE_two_ne_zero
    (Complex.differentiable_mittagLefflerOne (by simpa using hα_pos)) hord hne
  have hq₂ : q₂ = 0 := by
    by_contra hq2_ne
    let A' : ℝ := (1 / α + 2) / 2
    have h12 : 1 / α < 2 := (div_lt_iff₀ hα_pos).mpr (by linarith)
    have hA1 : 1 / α < A' := by dsimp [A']; linarith
    have hO := (orderLE_mittagLefflerOne hα_pos).isBigO hA1
    let w : ℂ := Complex.exp (-(Complex.I * ((q₂.arg / 2 : ℝ) : ℂ)))
    have hw_sq : q₂ * w ^ 2 = (‖q₂‖ : ℂ) := by
      dsimp [w]
      rw [← exp_natCast_mul, show (2 : ℕ) * -(Complex.I * ((q₂.arg / 2 : ℝ) : ℂ)) =
          -(Complex.I * (q₂.arg : ℂ)) by push_cast; ring]
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I q₂]
      rw [mul_assoc, ← Complex.exp_add, mul_comm (q₂.arg : ℂ) Complex.I, add_neg_cancel,
        Complex.exp_zero, mul_one]
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [show -(Complex.I * ((q₂.arg / 2 : ℝ) : ℂ)) = ((-q₂.arg / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
      (hO.comp_tendsto ((tendsto_mul_right_cobounded (show w ≠ 0 by
        dsimp [w]; exact Complex.exp_ne_zero _)).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)))
    have hbig : ∀ᶠ r : ℝ in atTop,
        Real.exp (q₀.re + (q₁ * w).re * r + ‖q₂‖ * r ^ 2) ≤ C * Real.exp (r ^ A') := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), hC] with r hr hrC
      have hev : ‖Complex.mittagLefflerOne (α : ℂ) (w * (r : ℂ))‖ ≤
          C * ‖Real.exp (‖w * (r : ℂ)‖ ^ A')‖ := by
        dsimp at hrC; rwa [mul_comm (r : ℂ) w] at hrC
      have hnorm_wr : ‖w * (r : ℂ)‖ = r := by
        rw [norm_mul, hw_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hr]
      have hlhs : ‖Complex.mittagLefflerOne (α : ℂ) (w * (r : ℂ))‖ =
          Real.exp (q₀.re + (q₁ * w).re * r + ‖q₂‖ * r ^ 2) := by
        rw [hquad, Complex.norm_exp]; congr 1
        rw [mul_pow, ← mul_assoc q₁, ← mul_assoc q₂, hw_sq, ← Complex.ofReal_pow]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
      rwa [hlhs, hnorm_wr, Real.norm_of_nonneg (Real.exp_pos _).le] at hev
    have hdiv : Tendsto (fun r : ℝ ↦ q₀.re + (q₁ * w).re * r + ‖q₂‖ * r ^ 2 - r ^ A')
        atTop atTop := by
      have hA_gt : (0 : ℝ) < 2 - A' := by dsimp [A']; linarith
      have hfac : (fun r : ℝ ↦ r ^ 2 * (‖q₂‖ + (q₁ * w).re * r⁻¹ + q₀.re * (r ^ 2)⁻¹ -
          r ^ (-(2 - A')))) =ᶠ[atTop] fun r : ℝ ↦
            q₀.re + (q₁ * w).re * r + ‖q₂‖ * r ^ 2 - r ^ A' := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have h1 : r ^ 2 * r⁻¹ = r := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
        have h2 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')
        have h3 : r ^ 2 * r ^ (-(2 - A')) = r ^ A' := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; ring
        calc r ^ 2 * (‖q₂‖ + (q₁ * w).re * r⁻¹ + q₀.re * (r ^ 2)⁻¹ - r ^ (-(2 - A')))
            = q₀.re * (r ^ 2 * (r ^ 2)⁻¹) + (q₁ * w).re * (r ^ 2 * r⁻¹) + ‖q₂‖ * r ^ 2 -
                r ^ 2 * r ^ (-(2 - A')) := by ring
          _ = q₀.re + (q₁ * w).re * r + ‖q₂‖ * r ^ 2 - r ^ A' := by rw [h1, h2, h3, mul_one]
      have hq2_pos : 0 < ‖q₂‖ := norm_pos_iff.mpr hq2_ne
      have h1 : Tendsto (fun r : ℝ ↦ ‖q₂‖ + (q₁ * w).re * r⁻¹ + q₀.re * (r ^ 2)⁻¹ -
          r ^ (-(2 - A'))) atTop (𝓝 (‖q₂‖ + (q₁ * w).re * 0 + q₀.re * 0 - 0)) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).add
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (by decide))))).sub (tendsto_rpow_neg_atTop hA_gt)
      exact Tendsto.congr' hfac
        ((tendsto_pow_atTop (by decide)).atTop_mul_pos hq2_pos (by simpa using h1))
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp
      ((hdiv.eventually_gt_atTop (Real.log (max C 1))).and hbig)
    have hlog := Real.exp_lt_exp.mpr (hr₀ r₀ le_rfl).1
    rw [Real.exp_log (by positivity), Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] at hlog
    linarith [(hr₀ r₀ le_rfl).2,
      mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos (r₀ ^ A')).le]
  obtain ⟨C₁, hC₁, C₂, hC₂, hLY⟩ :=
    Real.exists_two_sided_mittagLefflerOne_neg_bound hα_pos le_rfl hα1
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hneg_eq : ∀ χ ≥ 0,
      Real.exp (q₀.re - q₁.re * χ) = Real.mittagLefflerOne α (-χ) := fun χ hχ ↦ by
    have hml_pos : 0 < Real.mittagLefflerOne α (-χ) :=
      lt_of_lt_of_le (by positivity) (hLY α ⟨le_rfl, le_rfl⟩ χ hχ).1
    have hnorm_eq : ‖Complex.mittagLefflerOne (α : ℂ) ((-χ : ℝ) : ℂ)‖ =
        Real.mittagLefflerOne α (-χ) := by
      rw [← Complex.ofReal_mittagLefflerOne, Complex.norm_real, Real.norm_of_nonneg hml_pos.le]
    rw [← hnorm_eq, hquad, hq₂, zero_mul, add_zero, Complex.norm_exp]
    congr 1; simp [sub_eq_add_neg]
  rcases le_or_gt q₁.re 0 with hre | hre
  · have hbound_low : ∀ χ ≥ 0, Real.exp q₀.re ≤ C₂ / (Real.Gamma (1 - α) * (1 + χ)) :=
      fun χ hχ ↦ ((Real.exp_le_exp.mpr (by nlinarith)).trans_eq
        (hneg_eq χ hχ)).trans (hLY α ⟨le_rfl, le_rfl⟩ χ hχ).2
    have htend : Tendsto (fun χ : ℝ ↦ C₂ / (Real.Gamma (1 - α) * (1 + χ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop hG_pos)
    obtain ⟨χ, hχ0, hχ⟩ := (eventually_ge_atTop (0 : ℝ)).and
      (htend.eventually_lt_const (Real.exp_pos q₀.re)) |>.exists
    linarith [hbound_low χ hχ0]
  · have hbound_high : ∀ χ ≥ 0,
        C₁ / Real.Gamma (1 - α) ≤ (1 + χ) * Real.exp (q₀.re - q₁.re * χ) := fun χ hχ ↦ by
      have h1 := (hLY α ⟨le_rfl, le_rfl⟩ χ hχ).1
      rw [← hneg_eq χ hχ, div_mul_eq_div_div, div_le_iff₀ (by positivity)] at h1; linarith
    have htend : Tendsto (fun χ : ℝ ↦ (1 + χ) * Real.exp (q₀.re - q₁.re * χ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun χ : ℝ ↦ Real.exp (-q₁.re * χ)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hre))).congr fun χ ↦ by simp
      have h2 : Tendsto (fun χ : ℝ ↦ χ * Real.exp (-q₁.re * χ)) atTop (𝓝 0) := by
        have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hre)).const_mul (q₁.re)⁻¹
        rw [mul_zero] at hcomp
        refine hcomp.congr fun χ ↦ ?_
        dsimp only [Function.comp_apply, id_eq]; rw [pow_one, neg_mul]; field_simp [hre.ne']
      have hmul : Tendsto (fun χ : ℝ ↦
          Real.exp q₀.re * (Real.exp (-q₁.re * χ) + χ * Real.exp (-q₁.re * χ))) atTop (𝓝 0) := by
        simpa [add_zero, mul_zero] using (h1.add h2).const_mul (Real.exp q₀.re)
      exact hmul.congr fun χ ↦ by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    obtain ⟨χ, hχ0, hχ⟩ := (eventually_ge_atTop (0 : ℝ)).and
      (htend.eventually_lt_const (div_pos hC₁ hG_pos)) |>.exists
    linarith [hbound_high χ hχ0]

/-- Realification algebra embedding $\mathbb{C} \hookrightarrow M_2(\mathbb{R})$ sending
$a + b i$ to $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$. -/
@[expose] noncomputable def toMatrixFinTwo : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => z.re | 0, 1 => -z.im | 1, 0 => z.im | 1, 1 => z.re
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  commutes' r := by ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Continuity of `Complex.toMatrixFinTwo`. -/
theorem continuous_toMatrixFinTwo : Continuous toMatrixFinTwo :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [toMatrixFinTwo] <;> fun_prop

end ZerosAndOrder

end Complex

namespace Matrix

/-- Realification commutes with `NormedAlgebra.mittagLeffler`: for $\alpha > 0$,
$E_{\alpha, \beta}(\iota(z)) = \iota(E_{\alpha, \beta}(z))$. -/
theorem mittagLeffler_toMatrixFinTwo {α : ℝ} (hα : 0 < α) (β : ℝ) (z : ℂ) :
    NormedAlgebra.mittagLeffler α β (Complex.toMatrixFinTwo z) =
      Complex.toMatrixFinTwo (Complex.mittagLeffler (α : ℂ) (β : ℂ) z) := by
  let L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ⟨Complex.toMatrixFinTwo.toLinearMap, Complex.continuous_toMatrixFinTwo⟩
  have hsum := ((Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (β : ℂ) z).mapL L)
  rw [NormedAlgebra.mittagLeffler_def]
  refine (tsum_congr fun k ↦ ?_).trans hsum.tsum_eq
  have hG : Complex.Gamma ((α : ℂ) * k + (β : ℂ)) = (Real.Gamma (α * k + β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  change (Real.Gamma (α * k + β))⁻¹ • (Complex.toMatrixFinTwo z) ^ k =
    Complex.toMatrixFinTwo (z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ)))
  rw [hG, div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, map_pow]

/-- Realification commutes with `NormedAlgebra.mittagLefflerOne`: for $\alpha > 0$,
$E_\alpha(\iota(z)) = \iota(E_\alpha(z))$. -/
theorem mittagLefflerOne_toMatrixFinTwo {α : ℝ} (hα : 0 < α) (z : ℂ) :
    NormedAlgebra.mittagLefflerOne α (Complex.toMatrixFinTwo z) =
      Complex.toMatrixFinTwo (Complex.mittagLefflerOne (α : ℂ) z) :=
  mittagLeffler_toMatrixFinTwo hα 1 z

/-- For every $\alpha \in (1/2, 1)$, there exists a $2 \times 2$ real matrix $A$ such that
$E_\alpha(A) = 0$. -/
theorem exists_mittagLefflerOne_fin_two_eq_zero {α : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, NormedAlgebra.mittagLefflerOne α A = 0 :=
  let ⟨ζ, hζ⟩ := Complex.exists_mittagLefflerOne_eq_zero hα0 hα1
  ⟨Complex.toMatrixFinTwo ζ, by rw [mittagLefflerOne_toMatrixFinTwo (by linarith), hζ, map_zero]⟩

/-- Separation witness in $M_2(\mathbb{R})$ for $\alpha \in (1/2, 1)$: there exist matrices with
invertible $E_\alpha(A)$ and matrices with identically zero $E_\alpha(A') = 0$. -/
theorem exists_isUnit_and_eq_zero_mittagLefflerOne_fin_two {α : ℝ} (hα0 : 1 / 2 < α)
    (hα1 : α < 1) :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit (NormedAlgebra.mittagLefflerOne α A₁) ∧ NormedAlgebra.mittagLefflerOne α A₂ = 0 :=
  let ⟨A₂, hA₂⟩ := exists_mittagLefflerOne_fin_two_eq_zero hα0 hα1
  ⟨0, A₂, by simp, hA₂⟩

end Matrix

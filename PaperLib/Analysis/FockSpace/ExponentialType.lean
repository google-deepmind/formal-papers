module

public import PaperLib.Analysis.FockSpace.MultiPartialDeriv
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Entire Functions of Exponential Type and Derivative-Norm Banach Spaces

This module develops the multivariate exponential-type class $\mathcal{E}_d$, the derivative-type
norms $q_r(U) = \sup_{\alpha \in \mathbb{N}_0^d} |\partial^\alpha U(0)| / r^{|\alpha|}$, and
the complex Banach spaces $E_r^{(d)} = \{ U \in \mathcal{O}(\mathbb{C}^d) : q_r(U) < \infty \}$
on $\mathbb{C}^d$, together with their one-variable specializations (`IsExponentialType1`,
`derivTypeNorm1`, `conjMirror`) and 1D-to-2D lifting identities.

## Main declarations

* `Complex.IsExponentialType`, `Complex.IsExponentialType1`, `Complex.isExponentialType1_iff_comp`,
  `Complex.derivTypeNorm`, `Complex.HasFiniteDerivTypeNorm`, `Complex.derivTypeNorm1`,
  `Complex.HasFiniteDerivTypeNorm1`, `Complex.derivTypeNorm1_eq_derivTypeNorm`,
  `Complex.conjMirror`: exponential-type predicates, derivative-type norms $q_r$, and the
  conjugate-mirror involution $g^*(z) = \overline{g(\overline{z})}$.
* `Complex.ExponentialTypeSpace`, `Complex.exponentialTypeEquivLp`: the Banach space $E_r^{(d)}$
  equipped with `NormedAddCommGroup`, `NormedSpace ℂ`, and `CompleteSpace`, together with its
  surjective linear isometry `ExponentialTypeSpace d r ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℕ ↦ ℂ) ∞`.
* `Complex.isExponentialType_iff_exists_hasFiniteDerivTypeNorm`,
  `Complex.isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1`,
  `Complex.norm_le_derivTypeNorm_mul_exp`, `Complex.hasFiniteDerivTypeNorm_of_exp_bound`,
  `Complex.derivTypeNorm_le_of_exp_bound`, `Complex.hasFiniteDerivTypeNorm_multiPartialDeriv`,
  `Complex.derivTypeNorm_multiPartialDeriv_le`, `Complex.hasFiniteDerivTypeNorm_mul`,
  `Complex.derivTypeNorm_mul_le`, `Complex.taylorPoly`, `Complex.taylorPoly1`,
  `Complex.derivTypeNorm_sub_taylorPoly_le`, `Complex.tendsto_derivTypeNorm_sub_taylorPoly`:
  characterization $\mathcal{E}_d = \bigcup_{r > 0} E_r^{(d)}$, differentiation and product
  estimates, and Taylor-polynomial approximation in $q_s$ for $s > r$.
* `Complex.ExponentialTypeSpace.instNontrivial`, `Complex.not_isExponentialType1_exp_sq`:
  non-vacuity witness $z \mapsto \exp(\sum_j z_j)$ and negative witness $z \mapsto \exp(z^2)$.

## References

* Jan Wiegerinck, *A Laplace transform of irregular growth*, arXiv:2511.00275 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Complex


/-! ### Exponential Type and Derivative-Type Seminorms -/

section DerivTypeNorm

/-- An entire function `U : (Fin d → ℂ) → ℂ` is of *exponential type* if there exist constants
`C, a > 0` such that `‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)` for all `z : Fin d → ℂ`. -/
def IsExponentialType {d : ℕ} (U : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ U ∧ ∃ C > 0, ∃ a > 0, ∀ z, ‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)

/-- Definitional unfolding of `Complex.IsExponentialType`. -/
theorem isExponentialType_def {d : ℕ} (U : (Fin d → ℂ) → ℂ) :
    IsExponentialType U ↔
      Differentiable ℂ U ∧ ∃ C > 0, ∃ a > 0, ∀ z, ‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖) := by
  rw [IsExponentialType]

/-- Every function of exponential type is entire. -/
theorem IsExponentialType.differentiable {d : ℕ} {U : (Fin d → ℂ) → ℂ}
    (hU : IsExponentialType U) : Differentiable ℂ U := hU.1

/-- One-variable entire function of exponential type ($H(1) = \mathcal{E}_1$). -/
def IsExponentialType1 (h : ℂ → ℂ) : Prop :=
  Differentiable ℂ h ∧ ∃ C > 0, ∃ a > 0, ∀ z, ‖h z‖ ≤ C * Real.exp (a * ‖z‖)

/-- Definitional unfolding of `Complex.IsExponentialType1`. -/
theorem isExponentialType1_def (h : ℂ → ℂ) :
    IsExponentialType1 h ↔
      Differentiable ℂ h ∧ ∃ C > 0, ∃ a > 0, ∀ z, ‖h z‖ ≤ C * Real.exp (a * ‖z‖) := by
  rw [IsExponentialType1]

/-- Every 1D function of exponential type is entire. -/
theorem IsExponentialType1.differentiable {h : ℂ → ℂ} (hh : IsExponentialType1 h) :
    Differentiable ℂ h := hh.1

/-- `IsExponentialType1 h` is equivalent to `IsExponentialType (fun z : Fin 1 → ℂ ↦ h (z 0))`. -/
theorem isExponentialType1_iff_comp (h : ℂ → ℂ) :
    IsExponentialType1 h ↔ IsExponentialType (fun z : Fin 1 → ℂ ↦ h (z 0)) := by
  constructor
  · rintro ⟨hd, C, hC, a, ha, hb⟩
    exact ⟨hd.comp (differentiable_apply 0), C, hC, a, ha, fun z ↦ by simpa using hb (z 0)⟩
  · rintro ⟨hd, C, hC, a, ha, hb⟩
    exact ⟨hd.comp (differentiable_pi.mpr fun _ ↦ differentiable_id),
      C, hC, a, ha, fun w ↦ by simpa using hb (fun _ ↦ w)⟩

/-- The derivative-type seminorm
$q_r(U) = \sup_{\alpha \in \mathbb{N}_0^d} |\partial^\alpha U(0)| / r^{|\alpha|}$. -/
noncomputable def derivTypeNorm {d : ℕ} (r : ℝ) (U : (Fin d → ℂ) → ℂ) : ℝ :=
  ⨆ α : Fin d → ℕ, ‖multiPartialDeriv α U 0‖ / r ^ (∑ j, α j)

/-- Definitional unfolding of `Complex.derivTypeNorm`. -/
theorem derivTypeNorm_def {d : ℕ} (r : ℝ) (U : (Fin d → ℂ) → ℂ) :
    derivTypeNorm r U = ⨆ α : Fin d → ℕ, ‖multiPartialDeriv α U 0‖ / r ^ (∑ j, α j) := by
  rw [derivTypeNorm]

/-- Predicate asserting that `U : (Fin d → ℂ) → ℂ` is entire and has finite `derivTypeNorm r U`,
defining membership in $E_r^{(d)}$. -/
def HasFiniteDerivTypeNorm {d : ℕ} (r : ℝ) (U : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ U ∧ BddAbove (Set.range fun α : Fin d → ℕ ↦
    ‖multiPartialDeriv α U 0‖ / r ^ (∑ j, α j))

/-- Definitional unfolding of `Complex.HasFiniteDerivTypeNorm`. -/
theorem hasFiniteDerivTypeNorm_def {d : ℕ} (r : ℝ) (U : (Fin d → ℂ) → ℂ) :
    HasFiniteDerivTypeNorm r U ↔
      Differentiable ℂ U ∧ BddAbove (Set.range fun α : Fin d → ℕ ↦
        ‖multiPartialDeriv α U 0‖ / r ^ (∑ j, α j)) := by rw [HasFiniteDerivTypeNorm]

/-- One-variable derivative-type seminorm $q_r(h) = \sup_{n \ge 0} |h^{(n)}(0)| / r^n$. -/
noncomputable def derivTypeNorm1 (r : ℝ) (h : ℂ → ℂ) : ℝ :=
  ⨆ n : ℕ, ‖iteratedDeriv n h 0‖ / r ^ n

/-- Definitional unfolding of `Complex.derivTypeNorm1`. -/
theorem derivTypeNorm1_def (r : ℝ) (h : ℂ → ℂ) :
    derivTypeNorm1 r h = ⨆ n : ℕ, ‖iteratedDeriv n h 0‖ / r ^ n := by rw [derivTypeNorm1]

/-- Predicate asserting that `h : ℂ → ℂ` is entire and has finite `derivTypeNorm1 r h`. -/
def HasFiniteDerivTypeNorm1 (r : ℝ) (h : ℂ → ℂ) : Prop :=
  Differentiable ℂ h ∧ BddAbove (Set.range fun n : ℕ ↦ ‖iteratedDeriv n h 0‖ / r ^ n)

/-- Definitional unfolding of `Complex.HasFiniteDerivTypeNorm1`. -/
theorem hasFiniteDerivTypeNorm1_def (r : ℝ) (h : ℂ → ℂ) :
    HasFiniteDerivTypeNorm1 r h ↔
      Differentiable ℂ h ∧ BddAbove (Set.range fun n : ℕ ↦ ‖iteratedDeriv n h 0‖ / r ^ n) := by
  rw [HasFiniteDerivTypeNorm1]

/-- For entire `h : ℂ → ℂ`, `derivTypeNorm1 r h` equals
`derivTypeNorm r (fun z : Fin 1 → ℂ ↦ h (z 0))`. -/
theorem derivTypeNorm1_eq_derivTypeNorm (r : ℝ) {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    derivTypeNorm1 r h = derivTypeNorm r (fun z : Fin 1 → ℂ ↦ h (z 0)) := by
  rw [derivTypeNorm1_def, derivTypeNorm_def]
  have hd : Differentiable ℂ (fun z : Fin 1 → ℂ ↦ h (z 0)) := hh.comp (differentiable_apply 0)
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.iSup_comp]
  refine iSup_congr fun n ↦ ?_
  have hmp := multiPartialDeriv_fin_one ((Equiv.funUnique (Fin 1) ℕ).symm n) _ hd 0
  simp only [Pi.zero_apply, Fin.sum_univ_one] at hmp ⊢; rw [hmp]; rfl

/-- `HasFiniteDerivTypeNorm1 r h` is equivalent to
`HasFiniteDerivTypeNorm r (fun z : Fin 1 → ℂ ↦ h (z 0))`. -/
theorem hasFiniteDerivTypeNorm1_iff_comp (r : ℝ) (h : ℂ → ℂ) :
    HasFiniteDerivTypeNorm1 r h ↔ HasFiniteDerivTypeNorm r (fun z : Fin 1 → ℂ ↦ h (z 0)) := by
  have hdiff : Differentiable ℂ h ↔ Differentiable ℂ (fun z : Fin 1 → ℂ ↦ h (z 0)) :=
    ⟨fun hh ↦ hh.comp (differentiable_apply 0), fun hH ↦
      hH.comp (differentiable_pi.mpr fun _ ↦ differentiable_id)⟩
  constructor
  · rintro ⟨hh, ⟨M, hM⟩⟩; have hd := hdiff.mp hh
    refine ⟨hd, ⟨M, ?_⟩⟩; rintro _ ⟨α, rfl⟩; dsimp only
    rw [multiPartialDeriv_fin_one α _ hd 0, Fin.sum_univ_one]; exact hM ⟨α 0, rfl⟩
  · rintro ⟨hd, ⟨M, hM⟩⟩
    refine ⟨hdiff.mpr hd, ⟨M, ?_⟩⟩; rintro _ ⟨n, rfl⟩
    have h1 := hM ⟨fun _ ↦ n, rfl⟩; dsimp only at h1 ⊢
    rw [multiPartialDeriv_fin_one (fun _ ↦ n) _ hd 0, Fin.sum_univ_one] at h1; exact h1

/-- The derivative-type seminorm of the zero function is `0`. -/
@[simp, grind =]
theorem derivTypeNorm_zero {d : ℕ} (r : ℝ) : derivTypeNorm r (0 : (Fin d → ℂ) → ℂ) = 0 := by
  rw [derivTypeNorm_def]; simp

/-- The zero function has finite derivative-type norm for every `r : ℝ`. -/
theorem hasFiniteDerivTypeNorm_zero {d : ℕ} (r : ℝ) :
    HasFiniteDerivTypeNorm r (0 : (Fin d → ℂ) → ℂ) :=
  ⟨differentiable_const 0, ⟨0, by rintro _ ⟨α, rfl⟩; simp⟩⟩

/-- When `0 < r`, `derivTypeNorm r U` is nonnegative. -/
theorem derivTypeNorm_nonneg {d : ℕ} {r : ℝ} (hr : 0 < r) (U : (Fin d → ℂ) → ℂ) :
    0 ≤ derivTypeNorm r U := by
  rw [derivTypeNorm_def]
  exact Real.iSup_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)

/-- Pointwise derivative bound from `derivTypeNorm r U`:
`‖multiPartialDeriv α U 0‖ ≤ derivTypeNorm r U * r ^ (∑ j, α j)`. -/
theorem norm_multiPartialDeriv_zero_le {d : ℕ} {r : ℝ} (hr : 0 < r) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (α : Fin d → ℕ) :
    ‖multiPartialDeriv α U 0‖ ≤ derivTypeNorm r U * r ^ (∑ j, α j) := by
  rw [← div_le_iff₀ (pow_pos hr _), derivTypeNorm_def]; exact le_ciSup hU.2 α

/-- Pointwise 1D derivative bound from `derivTypeNorm1 r h`:
`‖iteratedDeriv n h 0‖ ≤ derivTypeNorm1 r h * r ^ n`. -/
theorem norm_iteratedDeriv_zero_le {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : HasFiniteDerivTypeNorm1 r h) (n : ℕ) :
    ‖iteratedDeriv n h 0‖ ≤ derivTypeNorm1 r h * r ^ n := by
  rw [← div_le_iff₀ (pow_pos hr n), derivTypeNorm1_def]; exact le_ciSup hh.2 n

/-- Upper-bound characterization of `derivTypeNorm r U` for `0 < r`. -/
theorem derivTypeNorm_le_iff {d : ℕ} {r M : ℝ} (hr : 0 < r) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) :
    derivTypeNorm r U ≤ M ↔ ∀ α : Fin d → ℕ, ‖multiPartialDeriv α U 0‖ ≤ M * r ^ (∑ j, α j) := by
  rw [derivTypeNorm_def, ciSup_le_iff hU.2]
  exact ⟨fun h α ↦ (div_le_iff₀ (pow_pos hr _)).mp (h α),
    fun h α ↦ (div_le_iff₀ (pow_pos hr _)).mpr (h α)⟩

/-- Construct `HasFiniteDerivTypeNorm r U` and bound `derivTypeNorm r U ≤ M` from uniform
derivative estimates `‖multiPartialDeriv α U 0‖ ≤ M * r ^ (∑ j, α j)`. -/
theorem hasFiniteDerivTypeNorm_and_le_of_bound {d : ℕ} {r M : ℝ} (hr : 0 < r)
    {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U)
    (hM : ∀ α : Fin d → ℕ, ‖multiPartialDeriv α U 0‖ ≤ M * r ^ (∑ j, α j)) :
    HasFiniteDerivTypeNorm r U ∧ derivTypeNorm r U ≤ M := by
  refine ⟨⟨hU, ⟨M, by rintro _ ⟨α, rfl⟩; exact (div_le_iff₀ (pow_pos hr _)).mpr (hM α)⟩⟩, ?_⟩
  rw [derivTypeNorm_def]; exact ciSup_le fun α ↦ (div_le_iff₀ (pow_pos hr _)).mpr (hM α)

private lemma norm_add_bound {d : ℕ} {r : ℝ} (hr : 0 < r) {U V : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm r V) (α : Fin d → ℕ) :
    ‖multiPartialDeriv α (U + V) 0‖ ≤ (derivTypeNorm r U + derivTypeNorm r V) * r ^ (∑ j, α j) := by
  rw [multiPartialDeriv_add α hU.1 hV.1, Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_multiPartialDeriv_zero_le hr hU α) (norm_multiPartialDeriv_zero_le hr hV α))

/-- Subadditivity of `HasFiniteDerivTypeNorm`. -/
theorem hasFiniteDerivTypeNorm_add {d : ℕ} {r : ℝ} (hr : 0 < r) {U V : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm r V) :
    HasFiniteDerivTypeNorm r (U + V) :=
  (hasFiniteDerivTypeNorm_and_le_of_bound hr (hU.1.add hV.1) (norm_add_bound hr hU hV)).1

/-- Triangle inequality for `derivTypeNorm`:
`derivTypeNorm r (U + V) ≤ derivTypeNorm r U + derivTypeNorm r V`. -/
theorem derivTypeNorm_add_le {d : ℕ} {r : ℝ} (hr : 0 < r) {U V : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm r V) :
    derivTypeNorm r (U + V) ≤ derivTypeNorm r U + derivTypeNorm r V :=
  (hasFiniteDerivTypeNorm_and_le_of_bound hr (hU.1.add hV.1) (norm_add_bound hr hU hV)).2

/-- Closure of `HasFiniteDerivTypeNorm` under scalar multiplication. -/
theorem hasFiniteDerivTypeNorm_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (c : ℂ) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) : HasFiniteDerivTypeNorm r (c • U) := by
  refine (hasFiniteDerivTypeNorm_and_le_of_bound hr (hU.1.const_smul c)
    (M := ‖c‖ * derivTypeNorm r U) fun α ↦ ?_).1
  rw [multiPartialDeriv_const_smul, Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_multiPartialDeriv_zero_le hr hU α) (norm_nonneg c)

/-- Homogeneity of `derivTypeNorm`: `derivTypeNorm r (c • U) = ‖c‖ * derivTypeNorm r U`. -/
theorem derivTypeNorm_smul {d : ℕ} (r : ℝ) (c : ℂ) (U : (Fin d → ℂ) → ℂ) :
    derivTypeNorm r (c • U) = ‖c‖ * derivTypeNorm r U := by
  rw [derivTypeNorm_def, derivTypeNorm_def, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine iSup_congr fun α ↦ ?_
  rw [multiPartialDeriv_const_smul, Pi.smul_apply, norm_smul, mul_div_assoc]

/-- Closure of `HasFiniteDerivTypeNorm` under negation. -/
theorem hasFiniteDerivTypeNorm_neg {d : ℕ} {r : ℝ} (hr : 0 < r) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) : HasFiniteDerivTypeNorm r (-U) := by
  simpa using hasFiniteDerivTypeNorm_smul hr (-1 : ℂ) hU

/-- Invariance of `derivTypeNorm` under negation. -/
@[simp]
theorem derivTypeNorm_neg {d : ℕ} (r : ℝ) (U : (Fin d → ℂ) → ℂ) :
    derivTypeNorm r (-U) = derivTypeNorm r U := by
  rw [derivTypeNorm_def, derivTypeNorm_def]; simp [multiPartialDeriv_neg]

/-- Closure of `HasFiniteDerivTypeNorm` under subtraction. -/
theorem hasFiniteDerivTypeNorm_sub {d : ℕ} {r : ℝ} (hr : 0 < r) {U V : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm r V) :
    HasFiniteDerivTypeNorm r (U - V) := by
  rw [sub_eq_add_neg]; exact hasFiniteDerivTypeNorm_add hr hU (hasFiniteDerivTypeNorm_neg hr hV)

private lemma norm_mono_bound {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (α : Fin d → ℕ) :
    ‖multiPartialDeriv α U 0‖ ≤ derivTypeNorm r U * s ^ (∑ j, α j) :=
  (norm_multiPartialDeriv_zero_le hr hU α).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrs _) (derivTypeNorm_nonneg hr U))

/-- Antitonicity of `HasFiniteDerivTypeNorm` in the radius parameter `r`. -/
theorem hasFiniteDerivTypeNorm_mono {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) : HasFiniteDerivTypeNorm s U :=
  (hasFiniteDerivTypeNorm_and_le_of_bound (hr.trans_le hrs) hU.1 (norm_mono_bound hr hrs hU)).1

/-- Antitonicity of `derivTypeNorm`: for `0 < r ≤ s`, `derivTypeNorm s U ≤ derivTypeNorm r U`. -/
theorem derivTypeNorm_mono {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) :
    derivTypeNorm s U ≤ derivTypeNorm r U :=
  (hasFiniteDerivTypeNorm_and_le_of_bound (hr.trans_le hrs) hU.1 (norm_mono_bound hr hrs hU)).2

/-- Positive definiteness of `derivTypeNorm r` on `E_r^{(d)}`: if `derivTypeNorm r U = 0`,
then `U = 0`. -/
theorem eq_zero_of_derivTypeNorm_eq_zero {d : ℕ} {r : ℝ} (hr : 0 < r) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (h0 : derivTypeNorm r U = 0) : U = 0 := by
  ext z
  have hzero (α : Fin d → ℕ) : multiPartialDeriv α U 0 = 0 :=
    norm_le_zero_iff.mp (by simpa [h0] using norm_multiPartialDeriv_zero_le hr hU α)
  exact ((hasSum_multiPartialDeriv_zero hU.1 z).congr_fun fun α ↦ by simp [hzero α]).unique
    hasSum_zero

/-! ### Conjugate Mirror Involution and 1D-to-2D Lifting -/

/-- The conjugate-mirror involution $g^*(z) = \overline{g(\overline{z})}$ on `ℂ → ℂ`. -/
@[expose] def conjMirror (g : ℂ → ℂ) (z : ℂ) : ℂ := starRingEnd ℂ (g (starRingEnd ℂ z))

/-- Definitional unfolding of `Complex.conjMirror`. -/
theorem conjMirror_def (g : ℂ → ℂ) :
    conjMirror g = fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z)) := rfl

/-- Evaluation formula for `Complex.conjMirror`. -/
@[simp, grind =]
theorem conjMirror_apply (g : ℂ → ℂ) (z : ℂ) :
    conjMirror g z = starRingEnd ℂ (g (starRingEnd ℂ z)) := rfl

/-- `conjMirror` is an involution. -/
@[simp]
theorem conjMirror_conjMirror (g : ℂ → ℂ) : conjMirror (conjMirror g) = g := by
  ext z; simp [conjMirror]

/-- `conjMirror` preserves entireness. -/
theorem differentiable_conjMirror {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (conjMirror g) := fun z ↦
  differentiableAt_conj_conj_iff.mpr (hg (starRingEnd ℂ z))

/-- Iterated derivatives of `conjMirror g`:
`iteratedDeriv n (conjMirror g) z = starRingEnd ℂ (iteratedDeriv n g (starRingEnd ℂ z))`. -/
theorem iteratedDeriv_conjMirror (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (conjMirror g) z = starRingEnd ℂ (iteratedDeriv n g (starRingEnd ℂ z)) := by
  induction n generalizing z with
  | zero => simp [conjMirror]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (conjMirror g) =
        (starRingEnd ℂ) ∘ (iteratedDeriv n g) ∘ (starRingEnd ℂ) := funext ih
    rw [hfun, deriv_conj_conj]; rfl

/-- `conjMirror` preserves the 1D derivative-type seminorm `derivTypeNorm1 r`. -/
@[simp]
theorem derivTypeNorm1_conjMirror (r : ℝ) (g : ℂ → ℂ) :
    derivTypeNorm1 r (conjMirror g) = derivTypeNorm1 r g := by
  rw [derivTypeNorm1_def, derivTypeNorm1_def]
  exact iSup_congr fun n ↦ by rw [iteratedDeriv_conjMirror, map_zero, RingHomIsometric.norm_map]

/-- `conjMirror` preserves `HasFiniteDerivTypeNorm1 r`. -/
@[simp]
theorem hasFiniteDerivTypeNorm1_conjMirror_iff (r : ℝ) (g : ℂ → ℂ) :
    HasFiniteDerivTypeNorm1 r (conjMirror g) ↔ HasFiniteDerivTypeNorm1 r g := by
  have hnorm : (fun n : ℕ ↦ ‖iteratedDeriv n (conjMirror g) 0‖ / r ^ n) =
      fun n : ℕ ↦ ‖iteratedDeriv n g 0‖ / r ^ n := by
    ext n; rw [iteratedDeriv_conjMirror, map_zero, RingHomIsometric.norm_map]
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨by simpa only [conjMirror_conjMirror] using differentiable_conjMirror hd, hnorm ▸ hb⟩
  · rintro ⟨hd, hb⟩; exact ⟨differentiable_conjMirror hd, hnorm.symm ▸ hb⟩

/-- `conjMirror` preserves `IsExponentialType1`. -/
@[simp]
theorem isExponentialType1_conjMirror_iff (g : ℂ → ℂ) :
    IsExponentialType1 (conjMirror g) ↔ IsExponentialType1 g := by
  constructor
  · rintro ⟨hd, C, hC, a, ha, hb⟩
    exact ⟨by simpa only [conjMirror_conjMirror] using differentiable_conjMirror hd, C, hC, a, ha,
      fun z ↦ by simpa only [conjMirror_apply, starRingEnd_self_apply,
        RingHomIsometric.norm_map] using hb (starRingEnd ℂ z)⟩
  · rintro ⟨hd, C, hC, a, ha, hb⟩
    exact ⟨differentiable_conjMirror hd, C, hC, a, ha, fun z ↦ by
      simpa only [conjMirror_apply, RingHomIsometric.norm_map] using hb (starRingEnd ℂ z)⟩

private lemma multiPartialDeriv_liftCoord (i : Fin 2) (α : Fin 2 → ℕ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    multiPartialDeriv α (fun z : Fin 2 → ℂ ↦ f (z i)) =
      if α (1 - i) = 0 then (fun z ↦ iteratedDeriv (α i) f (z i))
      else (0 : (Fin 2 → ℂ) → ℂ) := by
  let g : Fin 2 → ℂ → ℂ := fun j ↦ if j = i then f else fun _ ↦ 1
  have hfun : (fun z : Fin 2 → ℂ ↦ f (z i)) = fun z : Fin 2 → ℂ ↦ ∏ j : Fin 2, g j (z j) := by
    ext z; fin_cases i <;> simp [g, Fin.prod_univ_two]
  rw [hfun, multiPartialDeriv_prod α fun j ↦ by
    dsimp [g]; split_ifs; exacts [hf, differentiable_const 1]]
  ext z; fin_cases i <;> simp only [Fin.prod_univ_two, g, Fin.isValue]
  · cases h1 : α 1 with
    | zero => simp [h1]
    | succ k => simp [h1, iteratedDeriv_const]
  · cases h0 : α 0 with
    | zero => simp [h0]
    | succ k => simp [h0, iteratedDeriv_const]

private lemma norm_liftCoord_bound (i : Fin 2) {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) (α : Fin 2 → ℕ) :
    ‖multiPartialDeriv α (fun z : Fin 2 → ℂ ↦ f (z i)) 0‖ ≤
      derivTypeNorm1 r f * r ^ (∑ j, α j) := by
  rw [multiPartialDeriv_liftCoord i α hf.1]
  split_ifs with h
  · have hsum : ∑ j, α j = α i := by fin_cases i <;> simp [Fin.sum_univ_two] at h ⊢ <;> omega
    simp only [Pi.zero_apply, hsum]; exact norm_iteratedDeriv_zero_le hr hf (α i)
  · simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr.le n))
      (pow_nonneg hr.le _)

/-- Lifting `f : ℂ → ℂ` to `z ↦ f (z 0)` on `ℂ²` preserves `HasFiniteDerivTypeNorm r`. -/
theorem hasFiniteDerivTypeNorm_lift0 {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) :
    HasFiniteDerivTypeNorm r (fun z : Fin 2 → ℂ ↦ f (z 0)) :=
  (hasFiniteDerivTypeNorm_and_le_of_bound hr (hf.1.comp (differentiable_apply 0))
    (norm_liftCoord_bound 0 hr hf)).1

/-- Lifting `f : ℂ → ℂ` to `z ↦ f (z 0)` on `ℂ²` preserves `derivTypeNorm r` exactly. -/
theorem derivTypeNorm_lift0 {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) :
    derivTypeNorm r (fun z : Fin 2 → ℂ ↦ f (z 0)) = derivTypeNorm1 r f := by
  have hfin := hasFiniteDerivTypeNorm_lift0 hr hf
  refine le_antisymm
    (hasFiniteDerivTypeNorm_and_le_of_bound hr hfin.1 (norm_liftCoord_bound 0 hr hf)).2 ?_
  rw [derivTypeNorm1_def]
  refine ciSup_le fun n ↦ ?_
  have hle := norm_multiPartialDeriv_zero_le hr hfin ![n, 0]
  rw [multiPartialDeriv_liftCoord 0 ![n, 0] hf.1] at hle
  simp only [Fin.isValue, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte,
    Pi.zero_apply, Fin.sum_univ_two, add_zero] at hle
  exact (div_le_iff₀ (pow_pos hr n)).mpr hle

/-- Lifting `f : ℂ → ℂ` to `z ↦ f (z 1)` on `ℂ²` preserves `HasFiniteDerivTypeNorm r`. -/
theorem hasFiniteDerivTypeNorm_lift1 {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) :
    HasFiniteDerivTypeNorm r (fun z : Fin 2 → ℂ ↦ f (z 1)) :=
  (hasFiniteDerivTypeNorm_and_le_of_bound hr (hf.1.comp (differentiable_apply 1))
    (norm_liftCoord_bound 1 hr hf)).1

/-- Lifting `f : ℂ → ℂ` to `z ↦ f (z 1)` on `ℂ²` preserves `derivTypeNorm r` exactly. -/
theorem derivTypeNorm_lift1 {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) :
    derivTypeNorm r (fun z : Fin 2 → ℂ ↦ f (z 1)) = derivTypeNorm1 r f := by
  have hfin := hasFiniteDerivTypeNorm_lift1 hr hf
  refine le_antisymm
    (hasFiniteDerivTypeNorm_and_le_of_bound hr hfin.1 (norm_liftCoord_bound 1 hr hf)).2 ?_
  rw [derivTypeNorm1_def]
  refine ciSup_le fun n ↦ ?_
  have hle := norm_multiPartialDeriv_zero_le hr hfin ![0, n]
  rw [multiPartialDeriv_liftCoord 1 ![0, n] hf.1] at hle
  simp only [Fin.isValue, sub_self, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    Pi.zero_apply, Fin.sum_univ_two, zero_add] at hle
  exact (div_le_iff₀ (pow_pos hr n)).mpr hle

/-- Negating the argument preserves `HasFiniteDerivTypeNorm1 r`. -/
theorem hasFiniteDerivTypeNorm1_comp_neg {r : ℝ} {f : ℂ → ℂ} (hf : HasFiniteDerivTypeNorm1 r f) :
    HasFiniteDerivTypeNorm1 r (fun w ↦ f (-w)) := by
  refine ⟨hf.1.comp differentiable_neg, ?_⟩
  obtain ⟨M, hM⟩ := hf.2; refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  exact hM ⟨n, rfl⟩

/-- Negating the argument preserves `derivTypeNorm1 r` exactly. -/
theorem derivTypeNorm1_comp_neg (r : ℝ) (f : ℂ → ℂ) :
    derivTypeNorm1 r (fun w ↦ f (-w)) = derivTypeNorm1 r f := by
  rw [derivTypeNorm1_def, derivTypeNorm1_def]
  refine iSup_congr fun n ↦ ?_
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]

/-- Lifting `f : ℂ → ℂ` to `z ↦ f (-(z 1))` on `ℂ²` preserves `HasFiniteDerivTypeNorm r`. -/
theorem hasFiniteDerivTypeNorm_lift1_neg {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) :
    HasFiniteDerivTypeNorm r (fun z : Fin 2 → ℂ ↦ f (-(z 1))) :=
  hasFiniteDerivTypeNorm_lift1 hr (hasFiniteDerivTypeNorm1_comp_neg hf)

/-- Lifting `f : ℂ → ℂ` to `z ↦ f (-(z 1))` on `ℂ²` preserves `derivTypeNorm r` exactly. -/
theorem derivTypeNorm_lift1_neg {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : HasFiniteDerivTypeNorm1 r f) :
    derivTypeNorm r (fun z : Fin 2 → ℂ ↦ f (-(z 1))) = derivTypeNorm1 r f := by
  rw [derivTypeNorm_lift1 hr (hasFiniteDerivTypeNorm1_comp_neg hf), derivTypeNorm1_comp_neg]

end DerivTypeNorm

/-! ### The Banach Space `ExponentialTypeSpace d r` and Isometry with `ℓ^∞` -/

section BanachSpace

/-- The space $E_r^{(d)}$ of entire functions `U : (Fin d → ℂ) → ℂ` with finite derivative-type
norm `derivTypeNorm r U`. -/
@[expose] def ExponentialTypeSpace (d : ℕ) (r : ℝ) : Type :=
  {U : (Fin d → ℂ) → ℂ // HasFiniteDerivTypeNorm r U}

namespace ExponentialTypeSpace

/-- Underlying entire function coercion for `ExponentialTypeSpace d r`. -/
instance instCoeFun (d : ℕ) (r : ℝ) :
    CoeFun (ExponentialTypeSpace d r) (fun _ ↦ (Fin d → ℂ) → ℂ) := ⟨Subtype.val⟩

/-- Extensionality for `ExponentialTypeSpace d r` by equality of underlying functions. -/
@[ext]
theorem ext {d : ℕ} {r : ℝ} {U V : ExponentialTypeSpace d r} (h : ∀ z, U z = V z) : U = V :=
  Subtype.ext (funext h)

/-- Every element of `ExponentialTypeSpace d r` is entire. -/
theorem differentiable {d : ℕ} {r : ℝ} (U : ExponentialTypeSpace d r) :
    Differentiable ℂ (U : (Fin d → ℂ) → ℂ) := U.property.1

/-- Every element of `ExponentialTypeSpace d r` satisfies `HasFiniteDerivTypeNorm r`. -/
theorem hasFiniteDerivTypeNorm {d : ℕ} {r : ℝ} (U : ExponentialTypeSpace d r) :
    HasFiniteDerivTypeNorm r (U : (Fin d → ℂ) → ℂ) := U.property

/-- Zero element of `ExponentialTypeSpace d r`. -/
instance instZero {d : ℕ} {r : ℝ} : Zero (ExponentialTypeSpace d r) :=
  ⟨⟨0, hasFiniteDerivTypeNorm_zero r⟩⟩

/-- Coercion of `0 : ExponentialTypeSpace d r`. -/
@[simp] theorem coe_zero {d : ℕ} {r : ℝ} :
    ((0 : ExponentialTypeSpace d r) : (Fin d → ℂ) → ℂ) = 0 := rfl

variable {d : ℕ} {r : ℝ} [hr : Fact (0 < r)]

/-- Addition on `ExponentialTypeSpace d r`. -/
instance instAdd : Add (ExponentialTypeSpace d r) :=
  ⟨fun U V ↦ ⟨U.val + V.val, hasFiniteDerivTypeNorm_add hr.out U.property V.property⟩⟩

/-- Negation on `ExponentialTypeSpace d r`. -/
instance instNeg : Neg (ExponentialTypeSpace d r) :=
  ⟨fun U ↦ ⟨-U.val, hasFiniteDerivTypeNorm_neg hr.out U.property⟩⟩

/-- Subtraction on `ExponentialTypeSpace d r`. -/
instance instSub : Sub (ExponentialTypeSpace d r) :=
  ⟨fun U V ↦ ⟨U.val - V.val, hasFiniteDerivTypeNorm_sub hr.out U.property V.property⟩⟩

/-- Complex scalar multiplication on `ExponentialTypeSpace d r`. -/
instance instSMul : SMul ℂ (ExponentialTypeSpace d r) :=
  ⟨fun c U ↦ ⟨c • U.val, hasFiniteDerivTypeNorm_smul hr.out c U.property⟩⟩

/-- Natural-number scalar multiplication on `ExponentialTypeSpace d r`. -/
instance instNSMul : SMul ℕ (ExponentialTypeSpace d r) := ⟨fun n U ↦ (n : ℂ) • U⟩

/-- Integer scalar multiplication on `ExponentialTypeSpace d r`. -/
instance instZSMul : SMul ℤ (ExponentialTypeSpace d r) := ⟨fun n U ↦ (n : ℂ) • U⟩

/-- Coercion of addition in `ExponentialTypeSpace d r`. -/
@[simp] theorem coe_add (U V : ExponentialTypeSpace d r) :
    ((U + V : ExponentialTypeSpace d r) : (Fin d → ℂ) → ℂ) = U.val + V.val := rfl

/-- Coercion of negation in `ExponentialTypeSpace d r`. -/
@[simp] theorem coe_neg (U : ExponentialTypeSpace d r) :
    ((-U : ExponentialTypeSpace d r) : (Fin d → ℂ) → ℂ) = -U.val := rfl

/-- Coercion of subtraction in `ExponentialTypeSpace d r`. -/
@[simp] theorem coe_sub (U V : ExponentialTypeSpace d r) :
    ((U - V : ExponentialTypeSpace d r) : (Fin d → ℂ) → ℂ) = U.val - V.val := rfl

/-- Coercion of scalar multiplication in `ExponentialTypeSpace d r`. -/
@[simp] theorem coe_smul (c : ℂ) (U : ExponentialTypeSpace d r) :
    ((c • U : ExponentialTypeSpace d r) : (Fin d → ℂ) → ℂ) = c • U.val := rfl

/-- Additive commutative group structure on `ExponentialTypeSpace d r`. -/
instance instAddCommGroup : AddCommGroup (ExponentialTypeSpace d r) :=
  Function.Injective.addCommGroup Subtype.val Subtype.val_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun U n ↦ funext fun z ↦ by change (n : ℂ) * U.val z = n • U.val z; rw [nsmul_eq_mul])
    (fun U n ↦ funext fun z ↦ by change (n : ℂ) * U.val z = n • U.val z; rw [zsmul_eq_mul])

/-- `NormedAddCommGroup` structure on `ExponentialTypeSpace d r` induced by `derivTypeNorm r`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ExponentialTypeSpace d r) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun U ↦ derivTypeNorm r U.val
      map_zero' := derivTypeNorm_zero r
      add_le' := fun U V ↦ derivTypeNorm_add_le hr.out U.property V.property
      neg' := fun U ↦ derivTypeNorm_neg r U.val
      eq_zero_of_map_eq_zero' := fun U h0 ↦
        Subtype.ext (eq_zero_of_derivTypeNorm_eq_zero hr.out U.property h0) }

/-- The norm on `ExponentialTypeSpace d r` equals `derivTypeNorm r`. -/
@[simp] theorem norm_eq (U : ExponentialTypeSpace d r) : ‖U‖ = derivTypeNorm r U.val := rfl

/-- Complex vector space structure on `ExponentialTypeSpace d r`. -/
instance instModule : Module ℂ (ExponentialTypeSpace d r) :=
  Function.Injective.module ℂ
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    Subtype.val_injective (fun _ _ ↦ rfl)

/-- `NormedSpace ℂ` structure on `ExponentialTypeSpace d r`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (ExponentialTypeSpace d r) where
  norm_smul_le c U := (derivTypeNorm_smul r c U.val).le

end ExponentialTypeSpace

private lemma hasSum_prod_pow_div_factorial {d : ℕ} (x : Fin d → ℝ) (hx : ∀ j, 0 ≤ x j) :
    HasSum (fun α : Fin d → ℕ ↦ ∏ j, x j ^ α j / ((α j).factorial : ℝ))
      (Real.exp (∑ j, x j)) := by
  have h1 (j : Fin d) : HasSum (fun n : ℕ ↦ x j ^ n / (n.factorial : ℝ)) (Real.exp (x j)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (x j)
  have hnorm (j : Fin d) : Summable (fun n : ℕ ↦ ‖x j ^ n / (n.factorial : ℝ)‖) :=
    (h1 j).summable.congr fun n ↦
      (Real.norm_of_nonneg (div_nonneg (pow_nonneg (hx j) n) (Nat.cast_nonneg _))).symm
  simpa only [Real.exp_sum] using TauCeti.hasSum_prod_of_summable_norm h1 hnorm

private lemma synth_series_props {d : ℕ} {r : ℝ} (hr : 0 < r)
    (a : lp (fun _ : Fin d → ℕ ↦ ℂ) ∞) :
    let c : (Fin d → ℕ) → ℂ :=
      fun α ↦ a α * (r : ℂ) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℂ)
    let U : (Fin d → ℂ) → ℂ := fun z ↦ ∑' α : Fin d → ℕ, (∏ j, z j ^ α j) * c α
    Differentiable ℂ U ∧
    (∀ α : Fin d → ℕ, multiPartialDeriv α U 0 = a α * (r : ℂ) ^ (∑ j, α j)) := by
  intro c U
  have hsumm (ρ : Fin d → ℝ) (hρ : ∀ j, 0 ≤ ρ j) :
      Summable (fun α : Fin d → ℕ ↦ (∏ j, ρ j ^ α j) * ‖c α‖) := by
    have hexp := (hasSum_prod_pow_div_factorial (fun j ↦ r * ρ j)
      (fun j ↦ mul_nonneg hr.le (hρ j))).summable.mul_left ‖a‖
    refine Summable.of_nonneg_of_le
      (fun α ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hρ j) _) (norm_nonneg _))
      (fun α ↦ ?_) hexp
    have hca : ‖c α‖ = ‖a α‖ * r ^ (∑ j, α j) / (∏ j, ((α j).factorial : ℝ)) := by
      dsimp [c]; rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.le]
      congr 1; rw [← Nat.cast_prod, Complex.norm_natCast, Nat.cast_prod]
    rw [hca, show (∏ j, ρ j ^ α j) * (‖a α‖ * r ^ (∑ j, α j) / (∏ j, ((α j).factorial : ℝ))) =
        ‖a α‖ * ∏ j, (r * ρ j) ^ α j / ((α j).factorial : ℝ) by
      rw [Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
      simp_rw [mul_pow]; rw [Finset.prod_mul_distrib]; ring]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a α)
      (Finset.prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg (mul_nonneg hr.le (hρ j)) _)
        (Nat.cast_nonneg _))
  have hdiff : Differentiable ℂ U := fun z ↦ by
    let R : Fin d → ℝ := fun j ↦ ‖z j‖ + 1
    have hR (j : Fin d) : 0 < R j := by dsimp [R]; linarith [norm_nonneg (z j)]
    obtain ⟨M, hM⟩ := (hsumm R fun j ↦ (hR j).le).tendsto_cofinite_zero.bddAbove_range_of_cofinite
    have hdiff_on : DifferentiableOn ℂ U (univ.pi fun j ↦ ball (0 : ℂ) ‖(R j : ℂ)‖) := by
      have hcM (α : Fin d → ℕ) : ‖(∏ j, (R j : ℂ) ^ α j) • c α‖ ≤ M := by
        rw [show ‖(∏ j, (R j : ℂ) ^ α j) • c α‖ = (∏ j, R j ^ α j) * ‖c α‖ by
          simp [norm_prod, Real.norm_of_nonneg (hR _).le]]
        exact hM ⟨α, rfl⟩
      simpa only [U, smul_eq_mul] using differentiableOn_monomial_tsum_of_norm_smul_le hcM
    exact hdiff_on.differentiableAt ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).mem_nhds
      fun j _ ↦ by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hR j).le]; dsimp [R]; linarith)
  have hreinh : IsCompleteReinhardt (univ : Set (Fin d → ℂ)) := by
    rw [isCompleteReinhardt_iff]; intro _ _ _ _; trivial
  have hcoeff : holomorphicTaylorCoeff U 0 = c := by
    obtain ⟨_, _, huniq⟩ := existsUnique_hasSum_monomial_of_isCompleteReinhardt (f := U)
      (U := univ) ⟨0, mem_univ 0⟩ isOpen_univ hreinh hdiff.differentiableOn
    have h1 : ∀ z ∈ (univ : Set (Fin d → ℂ)),
        HasSum (fun α : Fin d → ℕ ↦ (∏ j, z j ^ α j) • holomorphicTaylorCoeff U 0 α) (U z) :=
      fun _ hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ hreinh
        hdiff.differentiableOn hz
    have h2 : ∀ z ∈ (univ : Set (Fin d → ℂ)),
        HasSum (fun α : Fin d → ℕ ↦ (∏ j, z j ^ α j) • c α) (U z) := fun z _ ↦ by
      simpa only [smul_eq_mul] using (Summable.of_norm
        ((hsumm (fun j ↦ ‖z j‖) (fun _ ↦ norm_nonneg _)).congr fun α ↦ by simp [norm_prod])).hasSum
    exact (huniq _ h1).trans (huniq _ h2).symm
  refine ⟨hdiff, fun α ↦ ?_⟩
  rw [multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hdiff α, hcoeff]
  have hfac : (∏ j, (α j).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (α j))
  exact mul_div_cancel₀ _ hfac

/-- **Surjective linear isometry between `ExponentialTypeSpace d r` ($E_r^{(d)}$) and
`lp (fun _ : Fin d → ℕ ↦ ℂ) ∞`.**
The forward map sends `U` to `α ↦ multiPartialDeriv α U 0 / r ^ (∑ j, α j)`, and its inverse
synthesizes the entire Taylor series
`z ↦ ∑' α, (a α * r ^ (∑ j, α j) / (∏ j, (α j)!)) * ∏ j, z j ^ α j`. -/
noncomputable def exponentialTypeEquivLp (d : ℕ) (r : ℝ) [hr : Fact (0 < r)] :
    ExponentialTypeSpace d r ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℕ ↦ ℂ) ∞ where
  toFun U := ⟨fun α ↦ multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j), by
    rw [memℓp_infty_iff]; refine ⟨derivTypeNorm r U.val, ?_⟩
    rintro _ ⟨α, rfl⟩; dsimp only
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr.out.le]
    exact (div_le_iff₀ (pow_pos hr.out _)).mpr (norm_multiPartialDeriv_zero_le hr.out U.property α)⟩
  invFun a :=
    ⟨fun z ↦ ∑' α : Fin d → ℕ,
      (a α * (r : ℂ) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j, by
      obtain ⟨hdiff, hderiv⟩ := synth_series_props hr.out a
      have hU_eq : (fun z : Fin d → ℂ ↦ ∑' α : Fin d → ℕ,
          (a α * (r : ℂ) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j) =
          fun z : Fin d → ℂ ↦ ∑' α : Fin d → ℕ,
            (∏ j, z j ^ α j) * (a α * (r : ℂ) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℂ)) := by
        ext z; exact tsum_congr fun α ↦ mul_comm _ _
      rw [hU_eq]
      refine (hasFiniteDerivTypeNorm_and_le_of_bound hr.out hdiff (M := ‖a‖) fun α ↦ ?_).1
      rw [hderiv α, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.out.le]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a α)
        (pow_nonneg hr.out.le _)⟩
  left_inv U := by
    ext z
    change (∑' α : Fin d → ℕ,
      ((multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j)) * (r : ℂ) ^ (∑ j, α j) /
        (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j) = U.val z
    rw [show (fun α : Fin d → ℕ ↦
        ((multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j)) * (r : ℂ) ^ (∑ j, α j) /
          (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j) =
        fun α ↦ (multiPartialDeriv α U.val 0 / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j by
      ext α; rw [div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.out.ne'))]]
    exact (hasSum_multiPartialDeriv_zero U.property.1 z).tsum_eq
  right_inv a := by
    ext α
    obtain ⟨_, hderiv⟩ := synth_series_props hr.out a
    change multiPartialDeriv α (fun z : Fin d → ℂ ↦ ∑' β : Fin d → ℕ,
        (a β * (r : ℂ) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℂ)) * ∏ j, z j ^ β j) 0 /
        (r : ℂ) ^ (∑ j, α j) = a α
    rw [show (fun z : Fin d → ℂ ↦ ∑' β : Fin d → ℕ,
        (a β * (r : ℂ) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℂ)) * ∏ j, z j ^ β j) =
        fun z : Fin d → ℂ ↦ ∑' β : Fin d → ℕ,
          (∏ j, z j ^ β j) * (a β * (r : ℂ) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℂ)) by
        ext z; exact tsum_congr fun β ↦ mul_comm _ _,
      hderiv α, mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.out.ne'))]
  map_add' U V := by
    ext α
    change multiPartialDeriv α (U.val + V.val) 0 / (r : ℂ) ^ (∑ j, α j) =
      multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j) +
      multiPartialDeriv α V.val 0 / (r : ℂ) ^ (∑ j, α j)
    rw [multiPartialDeriv_add α U.property.1 V.property.1, Pi.add_apply, add_div]
  map_smul' c U := by
    ext α
    change multiPartialDeriv α (c • U.val) 0 / (r : ℂ) ^ (∑ j, α j) =
      c * (multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j))
    rw [multiPartialDeriv_const_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  norm_map' U := by
    rw [lp.norm_eq_ciSup, ExponentialTypeSpace.norm_eq, derivTypeNorm_def]
    refine iSup_congr fun α ↦ ?_
    change ‖multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j)‖ =
      ‖multiPartialDeriv α U.val 0‖ / r ^ (∑ j, α j)
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr.out.le]

/-- Forward evaluation formula for `Complex.exponentialTypeEquivLp`. -/
@[simp]
theorem exponentialTypeEquivLp_apply (d : ℕ) (r : ℝ) [Fact (0 < r)]
    (U : ExponentialTypeSpace d r) (α : Fin d → ℕ) :
    exponentialTypeEquivLp d r U α = multiPartialDeriv α U.val 0 / (r : ℂ) ^ (∑ j, α j) := by
  rw [exponentialTypeEquivLp]; rfl

/-- Inverse evaluation formula for `Complex.exponentialTypeEquivLp`. -/
@[simp]
theorem exponentialTypeEquivLp_symm_apply (d : ℕ) (r : ℝ) [Fact (0 < r)]
    (a : lp (fun _ : Fin d → ℕ ↦ ℂ) ∞) (z : Fin d → ℂ) :
    ((exponentialTypeEquivLp d r).symm a : (Fin d → ℂ) → ℂ) z =
      ∑' α : Fin d → ℕ,
        (a α * (r : ℂ) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j := by
  rw [exponentialTypeEquivLp]; rfl

/-- Completeness of `ExponentialTypeSpace d r` ($E_r^{(d)}$) for `r > 0`, transferred across
`exponentialTypeEquivLp d r`. -/
instance ExponentialTypeSpace.instCompleteSpace (d : ℕ) (r : ℝ) [Fact (0 < r)] :
    CompleteSpace (ExponentialTypeSpace d r) :=
  (completeSpace_congr (e := (exponentialTypeEquivLp d r).toHomeomorph.toEquiv)
    (exponentialTypeEquivLp d r).isometry.isUniformEmbedding).mpr inferInstance

end BanachSpace

/-! ### Characterization, Derivative, Product, and Taylor-Truncation Bounds -/

section Bounds

/-- Pointwise exponential growth bound from `derivTypeNorm r U`:
`‖U z‖ ≤ derivTypeNorm r U * Real.exp (r * ∑ j, ‖z j‖)`. -/
theorem norm_le_derivTypeNorm_mul_exp {d : ℕ} {r : ℝ} (hr : 0 < r) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (z : Fin d → ℂ) :
    ‖U z‖ ≤ derivTypeNorm r U * Real.exp (r * ∑ j, ‖z j‖) := by
  have hsum := hasSum_multiPartialDeriv_zero hU.1 z
  have hexp := (hasSum_prod_pow_div_factorial (fun j ↦ r * ‖z j‖)
    (fun j ↦ mul_nonneg hr.le (norm_nonneg _))).mul_left (derivTypeNorm r U)
  have hbound (α : Fin d → ℕ) :
      ‖(multiPartialDeriv α U 0 / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j‖ ≤
        derivTypeNorm r U * ∏ j, (r * ‖z j‖) ^ α j / ((α j).factorial : ℝ) := by
    rw [norm_mul, norm_div, norm_prod, norm_prod]
    simp only [Complex.norm_natCast, norm_pow]
    rw [← show (derivTypeNorm r U * r ^ (∑ j, α j)) / (∏ j, ((α j).factorial : ℝ)) *
        (∏ j, ‖z j‖ ^ α j) = derivTypeNorm r U * ∏ j, (r * ‖z j‖) ^ α j / ((α j).factorial : ℝ) by
      rw [Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
      simp_rw [mul_pow]; rw [Finset.prod_mul_distrib]; ring]
    gcongr; exact norm_multiPartialDeriv_zero_le hr hU α
  have hsn : Summable (fun α : Fin d → ℕ ↦
      ‖(multiPartialDeriv α U 0 / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hexp.summable
  rw [← hsum.tsum_eq, Finset.mul_sum]
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hbound hexp.summable).trans_eq hexp.tsum_eq)

private lemma norm_multiPartialDeriv_zero_le_of_exp_bound {d : ℕ} {U : (Fin d → ℂ) → ℂ}
    {C a : ℝ} (hU : Differentiable ℂ U) (hC : 0 ≤ C) (ha : 0 < a)
    (hbound : ∀ z, ‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)) (α : Fin d → ℕ) :
    ‖multiPartialDeriv α U 0‖ ≤ C * (Real.exp 1 * a) ^ (∑ j, α j) := by
  have hε (ε : ℝ) (hε : 0 < ε) :
      ‖multiPartialDeriv α U 0‖ ≤
        C * Real.exp (a * (d : ℝ) * ε) * (Real.exp 1 * a) ^ (∑ j, α j) := by
    let R : Fin d → ℝ := fun j ↦ if α j = 0 then ε else (α j : ℝ) / a
    have hR (j : Fin d) : 0 < R j := by
      dsimp [R]; split_ifs with h0
      exacts [hε, div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) ha]
    have htorus : ∀ ζ ∈ univ.pi (fun j ↦ sphere (0 : ℂ) (R j)),
        ‖U ζ‖ ≤ C * Real.exp (a * ∑ j, R j) := fun ζ hζ ↦ by
      rw [← Finset.sum_congr rfl fun j _ ↦ by
        simpa only [mem_sphere_zero_iff_norm] using hζ j trivial]
      exact hbound ζ
    have hcauchy := norm_holomorphicTaylorCoeff_le (c := 0) isOpen_univ hU.differentiableOn
      hR (subset_univ _) htorus α
    rw [multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hU α, norm_mul,
      ← Nat.cast_prod, Complex.norm_natCast, Nat.cast_prod]
    have hsum_R : a * ∑ j, R j ≤ (∑ j, (α j : ℝ)) + a * (d : ℝ) * ε := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin d, a * R j
          ≤ ∑ j : Fin d, ((α j : ℝ) + a * ε) := Finset.sum_le_sum fun j _ ↦ by
            dsimp [R]; split_ifs with h0
            · simp [h0]
            · rw [mul_div_cancel₀ _ ha.ne']; linarith [mul_pos ha hε]
        _ = (∑ j : Fin d, (α j : ℝ)) + a * (d : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
    have hprod_le : (∏ j, ((α j).factorial : ℝ)) * (∏ j, (R j)⁻¹ ^ α j) ≤ a ^ (∑ j, α j) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (inv_nonneg.mpr (hR j).le) _)) fun j _ ↦ ?_
      dsimp [R]; split_ifs with h0
      · simp [h0]
      · have hfac : ((α j).factorial : ℝ) ≤ (α j : ℝ) ^ α j := by
          exact_mod_cast Nat.factorial_le_pow _
        have hpos : (0 : ℝ) < (α j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [inv_div, div_pow]
        exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq
          (mul_div_cancel₀ _ (pow_ne_zero _ hpos.ne'))
    calc (∏ j, ((α j).factorial : ℝ)) * ‖holomorphicTaylorCoeff U 0 α‖
        ≤ (∏ j, ((α j).factorial : ℝ)) * (C * Real.exp (a * ∑ j, R j) * ∏ j, (R j)⁻¹ ^ α j) :=
          mul_le_mul_of_nonneg_left hcauchy (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = C * Real.exp (a * ∑ j, R j) * ((∏ j, ((α j).factorial : ℝ)) * ∏ j, (R j)⁻¹ ^ α j) := by
          ring
      _ ≤ C * Real.exp ((∑ j, (α j : ℝ)) + a * (d : ℝ) * ε) * a ^ (∑ j, α j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_R) hC) hprod_le
            (by positivity) (by positivity)
      _ = C * Real.exp (a * (d : ℝ) * ε) * (Real.exp 1 * a) ^ (∑ j, α j) := by
          rw [Real.exp_add, show Real.exp (∑ j : Fin d, (α j : ℝ)) = Real.exp 1 ^ (∑ j, α j) by
            rw [← Real.exp_natCast_mul, mul_one, Nat.cast_sum], mul_pow]; ring
  have htend : Tendsto (fun n : ℕ ↦
      C * Real.exp (a * (d : ℝ) * (1 / ((n : ℝ) + 1))) * (Real.exp 1 * a) ^ (∑ j, α j))
      atTop (𝓝 (C * (Real.exp 1 * a) ^ (∑ j, α j))) := by
    have h0 := (((Real.continuous_exp.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (a * (d : ℝ)))).const_mul C).mul_const
      ((Real.exp 1 * a) ^ (∑ j, α j))
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, mul_one] using h0
  exact ge_of_tendsto' htend fun n ↦ hε (1 / ((n : ℝ) + 1)) (by positivity)

/-- If `U` is entire and satisfies `‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)` with `C ≥ 0` and
`a > 0`, then `U ∈ E_{e a}^{(d)}`. -/
theorem hasFiniteDerivTypeNorm_of_exp_bound {d : ℕ} {U : (Fin d → ℂ) → ℂ} {C a : ℝ}
    (hU : Differentiable ℂ U) (hC : 0 ≤ C) (ha : 0 < a)
    (hbound : ∀ z, ‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)) :
    HasFiniteDerivTypeNorm (Real.exp 1 * a) U :=
  (hasFiniteDerivTypeNorm_and_le_of_bound (mul_pos (Real.exp_pos 1) ha) hU
    (norm_multiPartialDeriv_zero_le_of_exp_bound hU hC ha hbound)).1

/-- Quantitative Cauchy estimate: if `‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)` with `C ≥ 0` and
`a > 0`, then `derivTypeNorm (Real.exp 1 * a) U ≤ C`. -/
theorem derivTypeNorm_le_of_exp_bound {d : ℕ} {U : (Fin d → ℂ) → ℂ} {C a : ℝ}
    (hU : Differentiable ℂ U) (hC : 0 ≤ C) (ha : 0 < a)
    (hbound : ∀ z, ‖U z‖ ≤ C * Real.exp (a * ∑ j, ‖z j‖)) :
    derivTypeNorm (Real.exp 1 * a) U ≤ C :=
  (hasFiniteDerivTypeNorm_and_le_of_bound (mul_pos (Real.exp_pos 1) ha) hU
    (norm_multiPartialDeriv_zero_le_of_exp_bound hU hC ha hbound)).2

/-- **Characterization of exponential-type entire functions**:
$\mathcal{E}_d = \bigcup_{r > 0} E_r^{(d)}$. -/
theorem isExponentialType_iff_exists_hasFiniteDerivTypeNorm {d : ℕ} (U : (Fin d → ℂ) → ℂ) :
    IsExponentialType U ↔ ∃ r > 0, HasFiniteDerivTypeNorm r U := by
  constructor
  · rintro ⟨hU, C, hC, a, ha, hb⟩
    exact ⟨Real.exp 1 * a, mul_pos (Real.exp_pos 1) ha,
      hasFiniteDerivTypeNorm_of_exp_bound hU hC.le ha hb⟩
  · rintro ⟨r, hr, hU⟩
    refine ⟨hU.1, derivTypeNorm r U + 1, by linarith [derivTypeNorm_nonneg hr U], r, hr, fun z ↦ ?_⟩
    exact (norm_le_derivTypeNorm_mul_exp hr hU z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- **One-variable characterization of exponential-type entire functions**:
$H(1) = \bigcup_{r > 0} E_r^{(1)}$. -/
theorem isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 (h : ℂ → ℂ) :
    IsExponentialType1 h ↔ ∃ r > 0, HasFiniteDerivTypeNorm1 r h := by
  rw [isExponentialType1_iff_comp, isExponentialType_iff_exists_hasFiniteDerivTypeNorm]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦ (hasFiniteDerivTypeNorm1_iff_comp r h).symm

private lemma norm_mpd_bound {d : ℕ} {r : ℝ} (hr : 0 < r) {U : (Fin d → ℂ) → ℂ}
    (hU : HasFiniteDerivTypeNorm r U) (α β : Fin d → ℕ) :
    ‖multiPartialDeriv β (multiPartialDeriv α U) 0‖ ≤
      (r ^ (∑ j, α j) * derivTypeNorm r U) * r ^ (∑ j, β j) := by
  rw [← multiPartialDeriv_add_index β α hU.1]
  have hle := norm_multiPartialDeriv_zero_le hr hU (β + α)
  rw [show ∑ j, (β + α) j = (∑ j, β j) + ∑ j, α j by simp [Finset.sum_add_distrib], pow_add] at hle
  linarith

/-- Closure of `E_r^{(d)}` under mixed partial differentiation. -/
theorem hasFiniteDerivTypeNorm_multiPartialDeriv {d : ℕ} {r : ℝ} (hr : 0 < r)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (α : Fin d → ℕ) :
    HasFiniteDerivTypeNorm r (multiPartialDeriv α U) :=
  (hasFiniteDerivTypeNorm_and_le_of_bound hr (differentiable_multiPartialDeriv α hU.1)
    (norm_mpd_bound hr hU α)).1

/-- Derivative bound in `E_r^{(d)}`:
`derivTypeNorm r (multiPartialDeriv α U) ≤ r ^ (∑ j, α j) * derivTypeNorm r U`. -/
theorem derivTypeNorm_multiPartialDeriv_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (α : Fin d → ℕ) :
    derivTypeNorm r (multiPartialDeriv α U) ≤ r ^ (∑ j, α j) * derivTypeNorm r U :=
  (hasFiniteDerivTypeNorm_and_le_of_bound hr (differentiable_multiPartialDeriv α hU.1)
    (norm_mpd_bound hr hU α)).2

private lemma norm_multiPartialDeriv_mul_zero_le {d : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {U V : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm s V)
    (α : Fin d → ℕ) :
    ‖multiPartialDeriv α (U * V) 0‖ ≤
      derivTypeNorm r U * derivTypeNorm s V * (r + s) ^ (∑ j, α j) := by
  rw [multiPartialDeriv_mul α hU.1 hV.1, Finset.sum_apply]
  have hbinom : ∑ β ∈ multiIndexIic α,
      ((∏ j, (α j).choose (β j) : ℕ) : ℝ) * r ^ (∑ j, β j) * s ^ (∑ j, (α - β) j) =
      (r + s) ^ (∑ j, α j) := by
    rw [← Finset.prod_pow_eq_pow_sum, show (∏ j : Fin d, (r + s) ^ α j) =
        ∏ j : Fin d, ∑ k ∈ Finset.range (α j + 1), ((α j).choose k : ℝ) * r ^ k * s ^ (α j - k) by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.prod_univ_sum, multiIndexIic_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Pi.sub_apply]
  calc ‖∑ β ∈ multiIndexIic α, (((∏ j, (α j).choose (β j) : ℕ) : ℂ) •
          (multiPartialDeriv β U * multiPartialDeriv (α - β) V)) 0‖
      ≤ ∑ β ∈ multiIndexIic α, ‖(((∏ j, (α j).choose (β j) : ℕ) : ℂ) •
          (multiPartialDeriv β U * multiPartialDeriv (α - β) V)) 0‖ := norm_sum_le _ _
    _ ≤ ∑ β ∈ multiIndexIic α, ((∏ j, (α j).choose (β j) : ℕ) : ℝ) *
          ((derivTypeNorm r U * r ^ (∑ j, β j)) * (derivTypeNorm s V * s ^ (∑ j, (α - β) j))) :=
        Finset.sum_le_sum fun β _ ↦ by
          simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_multiPartialDeriv_zero_le hr hU β)
            (norm_multiPartialDeriv_zero_le hs hV (α - β)) (norm_nonneg _)
            (mul_nonneg (derivTypeNorm_nonneg hr U) (pow_nonneg hr.le _))) (Nat.cast_nonneg _)
    _ = derivTypeNorm r U * derivTypeNorm s V * ∑ β ∈ multiIndexIic α,
          ((∏ j, (α j).choose (β j) : ℕ) : ℝ) * r ^ (∑ j, β j) * s ^ (∑ j, (α - β) j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = derivTypeNorm r U * derivTypeNorm s V * (r + s) ^ (∑ j, α j) := by rw [hbinom]

/-- Product membership: if `U ∈ E_r^{(d)}` and `V ∈ E_s^{(d)}`, then `U * V ∈ E_{r + s}^{(d)}`. -/
theorem hasFiniteDerivTypeNorm_mul {d : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {U V : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm s V) :
    HasFiniteDerivTypeNorm (r + s) (U * V) :=
  (hasFiniteDerivTypeNorm_and_le_of_bound (add_pos hr hs) (hU.1.mul hV.1)
    (norm_multiPartialDeriv_mul_zero_le hr hs hU hV)).1

/-- Product bound: `derivTypeNorm (r + s) (U * V) ≤ derivTypeNorm r U * derivTypeNorm s V`. -/
theorem derivTypeNorm_mul_le {d : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {U V : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) (hV : HasFiniteDerivTypeNorm s V) :
    derivTypeNorm (r + s) (U * V) ≤ derivTypeNorm r U * derivTypeNorm s V :=
  (hasFiniteDerivTypeNorm_and_le_of_bound (add_pos hr hs) (hU.1.mul hV.1)
    (norm_multiPartialDeriv_mul_zero_le hr hs hU hV)).2

private lemma norm_iterDeriv_bound {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : HasFiniteDerivTypeNorm1 r h) (k n : ℕ) :
    ‖iteratedDeriv n (iteratedDeriv k h) 0‖ / r ^ n ≤ r ^ k * derivTypeNorm1 r h := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  have hle := norm_iteratedDeriv_zero_le hr hh (n + k)
  rw [pow_add] at hle; exact (div_le_iff₀ (pow_pos hr n)).mpr (by linarith)

/-- One-variable derivative closure in $E_r^{(1)}$. -/
theorem hasFiniteDerivTypeNorm1_iteratedDeriv {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : HasFiniteDerivTypeNorm1 r h) (k : ℕ) : HasFiniteDerivTypeNorm1 r (iteratedDeriv k h) :=
  ⟨(hh.1.contDiff (n := ⊤)).differentiable_iteratedDeriv k (by simp),
    ⟨r ^ k * derivTypeNorm1 r h, by rintro _ ⟨n, rfl⟩; exact norm_iterDeriv_bound hr hh k n⟩⟩

/-- One-variable derivative bound:
`derivTypeNorm1 r (iteratedDeriv k h) ≤ r ^ k * derivTypeNorm1 r h`. -/
theorem derivTypeNorm1_iteratedDeriv_le {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : HasFiniteDerivTypeNorm1 r h) (k : ℕ) :
    derivTypeNorm1 r (iteratedDeriv k h) ≤ r ^ k * derivTypeNorm1 r h := by
  rw [derivTypeNorm1_def]; exact ciSup_le fun n ↦ norm_iterDeriv_bound hr hh k n

/-- One-variable product closure: if `f ∈ E_r^{(1)}` and `g ∈ E_s^{(1)}`, then
`f * g ∈ E_{r + s}^{(1)}`. -/
theorem hasFiniteDerivTypeNorm1_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f g : ℂ → ℂ} (hf : HasFiniteDerivTypeNorm1 r f) (hg : HasFiniteDerivTypeNorm1 s g) :
    HasFiniteDerivTypeNorm1 (r + s) (f * g) := by
  rw [hasFiniteDerivTypeNorm1_iff_comp] at hf hg ⊢; exact hasFiniteDerivTypeNorm_mul hr hs hf hg

/-- One-variable product bound:
`derivTypeNorm1 (r + s) (f * g) ≤ derivTypeNorm1 r f * derivTypeNorm1 s g`. -/
theorem derivTypeNorm1_mul_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f g : ℂ → ℂ} (hf : HasFiniteDerivTypeNorm1 r f) (hg : HasFiniteDerivTypeNorm1 s g) :
    derivTypeNorm1 (r + s) (f * g) ≤ derivTypeNorm1 r f * derivTypeNorm1 s g := by
  rw [derivTypeNorm1_eq_derivTypeNorm (r + s) (hf.1.mul hg.1),
    derivTypeNorm1_eq_derivTypeNorm r hf.1, derivTypeNorm1_eq_derivTypeNorm s hg.1]
  exact derivTypeNorm_mul_le hr hs
    ((hasFiniteDerivTypeNorm1_iff_comp r f).mp hf) ((hasFiniteDerivTypeNorm1_iff_comp s g).mp hg)

/-! ### Taylor Polynomial Truncation -/

/-- The finset of multi-indices `α : Fin d → ℕ` with total degree `∑ j, α j ≤ m`. -/
def multiIndexDegreeLE (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j ≤ m

/-- Definitional unfolding of `Complex.multiIndexDegreeLE`. -/
theorem multiIndexDegreeLE_def (d m : ℕ) :
    multiIndexDegreeLE d m =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j ≤ m := by
  rw [multiIndexDegreeLE]

/-- Membership characterization of `Complex.multiIndexDegreeLE`. -/
@[simp, grind =]
theorem mem_multiIndexDegreeLE {d m : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexDegreeLE d m ↔ ∑ j, α j ≤ m := by
  simp only [multiIndexDegreeLE, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun h j ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h

/-- The degree-`m` multivariate Taylor polynomial of `U : (Fin d → ℂ) → ℂ` at the origin:
$$P_m(z) = \sum_{|\alpha| \le m} \frac{\partial^\alpha U(0)}{\alpha!} z^\alpha.$$ -/
noncomputable def taylorPoly {d : ℕ} (m : ℕ) (U : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ multiIndexDegreeLE d m,
    (multiPartialDeriv α U 0 / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j

/-- Definitional unfolding of `Complex.taylorPoly`. -/
theorem taylorPoly_def {d : ℕ} (m : ℕ) (U : (Fin d → ℂ) → ℂ) :
    taylorPoly m U = fun z ↦ ∑ α ∈ multiIndexDegreeLE d m,
      (multiPartialDeriv α U 0 / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j := by
  ext z; rw [taylorPoly]

/-- The degree-`m` univariate Taylor polynomial of `h : ℂ → ℂ` at the origin:
$$p_m(z) = \sum_{n = 0}^m \frac{h^{(n)}(0)}{n!} z^n.$$ -/
noncomputable def taylorPoly1 (m : ℕ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (m + 1), (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n

/-- Definitional unfolding of `Complex.taylorPoly1`. -/
theorem taylorPoly1_def (m : ℕ) (h : ℂ → ℂ) :
    taylorPoly1 m h = fun z ↦
      ∑ n ∈ Finset.range (m + 1), (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n := by
  ext z; rw [taylorPoly1]

/-- Every multivariate Taylor polynomial `taylorPoly m U` is entire. -/
theorem differentiable_taylorPoly {d : ℕ} (m : ℕ) (U : (Fin d → ℂ) → ℂ) :
    Differentiable ℂ (taylorPoly m U) := by
  rw [taylorPoly_def]; fun_prop

/-- Every univariate Taylor polynomial `taylorPoly1 m h` is entire. -/
theorem differentiable_taylorPoly1 (m : ℕ) (h : ℂ → ℂ) : Differentiable ℂ (taylorPoly1 m h) := by
  rw [taylorPoly1_def]; fun_prop

/-- Mixed partial derivatives of `taylorPoly m U` at the origin agree with `multiPartialDeriv α U 0`
for `∑ j, α j ≤ m` and vanish for `∑ j, α j > m`. -/
theorem multiPartialDeriv_taylorPoly_zero {d : ℕ} (m : ℕ) (U : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) :
    multiPartialDeriv α (taylorPoly m U) 0 =
      if ∑ j, α j ≤ m then multiPartialDeriv α U 0 else 0 := by
  rw [taylorPoly_def, show (fun z : Fin d → ℂ ↦ ∑ β ∈ multiIndexDegreeLE d m,
      (multiPartialDeriv β U 0 / (∏ j, (β j).factorial : ℂ)) * ∏ j, z j ^ β j) =
      ∑ β ∈ multiIndexDegreeLE d m, (multiPartialDeriv β U 0 / (∏ j, (β j).factorial : ℂ)) •
        fun z : Fin d → ℂ ↦ ∏ j, z j ^ β j by ext z; simp [Finset.sum_apply],
    multiPartialDeriv_finsetSum _ α fun β _ ↦ by fun_prop, Finset.sum_apply]
  simp only [multiPartialDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    multiPartialDeriv_monomial_zero]
  split_ifs with hα
  · rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte]
      have hfac : (∏ j, (α j).factorial : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (α j))
      exact div_mul_cancel₀ _ hfac
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hnot; exact (hnot (mem_multiIndexDegreeLE.mpr hα)).elim
  · exact Finset.sum_eq_zero fun β hβ ↦ by
      have hne : α ≠ β := fun heq ↦ hα (heq ▸ mem_multiIndexDegreeLE.mp hβ); simp [hne]

/-- Every multivariate Taylor polynomial `taylorPoly m U` has finite derivative-type norm for
every `r > 0`. -/
theorem hasFiniteDerivTypeNorm_taylorPoly {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    (U : (Fin d → ℂ) → ℂ) : HasFiniteDerivTypeNorm r (taylorPoly m U) := by
  let f : (Fin d → ℕ) → ℝ := fun β ↦ ‖multiPartialDeriv β U 0‖ / r ^ (∑ j, β j)
  refine ⟨differentiable_taylorPoly m U, ⟨∑ β ∈ multiIndexDegreeLE d m, f β, ?_⟩⟩
  rintro _ ⟨α, rfl⟩; dsimp only; rw [multiPartialDeriv_taylorPoly_zero]
  split_ifs with hα
  · exact Finset.single_le_sum (f := f) (fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
      (mem_multiIndexDegreeLE.mpr hα)
  · simp only [norm_zero, zero_div]
    exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)

/-- Iterated derivatives of `taylorPoly1 m h` at the origin agree with `iteratedDeriv k h 0`
for `k ≤ m` and vanish for `k > m`. -/
theorem iteratedDeriv_taylorPoly1_zero (m : ℕ) (h : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (taylorPoly1 m h) 0 = if k ≤ m then iteratedDeriv k h 0 else 0 := by
  rw [taylorPoly1_def, iteratedDeriv_fun_sum (fun _ _ ↦ by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    · intro _ _ hnk; simp [Ne.symm hnk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · exact Finset.sum_eq_zero fun n hn ↦ by
      have hne : k ≠ n := fun heq ↦ hk (heq ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hn))
      simp [hne]

/-- Every univariate Taylor polynomial `taylorPoly1 m h` has finite 1D derivative-type norm for
every `r > 0`. -/
theorem hasFiniteDerivTypeNorm1_taylorPoly1 {r : ℝ} (hr : 0 < r) (m : ℕ) (h : ℂ → ℂ) :
    HasFiniteDerivTypeNorm1 r (taylorPoly1 m h) := by
  let f : ℕ → ℝ := fun n ↦ ‖iteratedDeriv n h 0‖ / r ^ n
  refine ⟨differentiable_taylorPoly1 m h, ⟨∑ n ∈ Finset.range (m + 1), f n, ?_⟩⟩
  rintro _ ⟨k, rfl⟩; dsimp only; rw [iteratedDeriv_taylorPoly1_zero]
  split_ifs with hk
  · exact Finset.single_le_sum (f := f) (fun n _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr.le n))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · simp only [norm_zero, zero_div]
    exact Finset.sum_nonneg fun n _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr.le n)

/-- **Taylor polynomial truncation error bound**:
for `0 < r < s` and `U ∈ E_r^{(d)}`,
`derivTypeNorm s (U - taylorPoly m U) ≤ derivTypeNorm r U * (r / s) ^ (m + 1)`. -/
theorem derivTypeNorm_sub_taylorPoly_le {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r < s) (m : ℕ)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) :
    derivTypeNorm s (U - taylorPoly m U) ≤ derivTypeNorm r U * (r / s) ^ (m + 1) := by
  have hs : 0 < s := hr.trans hrs
  refine (hasFiniteDerivTypeNorm_and_le_of_bound hs (hU.1.sub (differentiable_taylorPoly m U))
    fun α ↦ ?_).2
  rw [multiPartialDeriv_sub α hU.1 (differentiable_taylorPoly m U), Pi.sub_apply,
    multiPartialDeriv_taylorPoly_zero]
  split_ifs with hα
  · rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (derivTypeNorm_nonneg hr U)
      (pow_nonneg (div_nonneg hr.le hs.le) _)) (pow_nonneg hs.le _)
  · rw [sub_zero]
    have hq_le : (r / s) ^ (∑ j, α j) ≤ (r / s) ^ (m + 1) := pow_le_pow_of_le_one
      (div_nonneg hr.le hs.le) ((div_le_one hs).mpr hrs.le) (Nat.lt_of_not_ge hα)
    calc ‖multiPartialDeriv α U 0‖
        ≤ derivTypeNorm r U * r ^ (∑ j, α j) := norm_multiPartialDeriv_zero_le hr hU α
      _ = derivTypeNorm r U * (r / s) ^ (∑ j, α j) * s ^ (∑ j, α j) := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      _ ≤ derivTypeNorm r U * (r / s) ^ (m + 1) * s ^ (∑ j, α j) := by
          gcongr; exact derivTypeNorm_nonneg hr U

/-- Convergence of Taylor polynomials in `derivTypeNorm s` for `s > r > 0`:
`derivTypeNorm s (U - taylorPoly m U) → 0` as `m → ∞`. -/
theorem tendsto_derivTypeNorm_sub_taylorPoly {d : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    {U : (Fin d → ℂ) → ℂ} (hU : HasFiniteDerivTypeNorm r U) :
    Tendsto (fun m : ℕ ↦ derivTypeNorm s (U - taylorPoly m U)) atTop (𝓝 0) := by
  have hs : 0 < s := hr.trans hrs
  have htend : Tendsto (fun m : ℕ ↦ derivTypeNorm r U * (r / s) ^ (m + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hs.le)
        ((div_lt_one hs).mpr hrs)).comp (tendsto_add_atTop_nat 1)).const_mul (derivTypeNorm r U)
  exact squeeze_zero (fun _ ↦ derivTypeNorm_nonneg hs _)
    (fun m ↦ derivTypeNorm_sub_taylorPoly_le hr hrs m hU) htend

/-- **Univariate Taylor polynomial truncation error bound**:
for `0 < r < s` and `h ∈ E_r^{(1)}`,
`derivTypeNorm1 s (h - taylorPoly1 m h) ≤ derivTypeNorm1 r h * (r / s) ^ (m + 1)`. -/
theorem derivTypeNorm1_sub_taylorPoly1_le {r s : ℝ} (hr : 0 < r) (hrs : r < s) (m : ℕ)
    {h : ℂ → ℂ} (hh : HasFiniteDerivTypeNorm1 r h) :
    derivTypeNorm1 s (h - taylorPoly1 m h) ≤ derivTypeNorm1 r h * (r / s) ^ (m + 1) := by
  have hcomp : (fun z : Fin 1 → ℂ ↦ taylorPoly1 m h (z 0)) =
      taylorPoly m (fun z : Fin 1 → ℂ ↦ h (z 0)) := by
    ext z
    have hd : Differentiable ℂ (fun w : Fin 1 → ℂ ↦ h (w 0)) := hh.1.comp (differentiable_apply 0)
    rw [taylorPoly1, taylorPoly]
    refine Finset.sum_bij (fun n _ ↦ fun _ : Fin 1 ↦ n)
      (fun n hn ↦ mem_multiIndexDegreeLE.mpr
        (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
      (fun _ _ _ _ heq ↦ congr_fun heq 0)
      (fun α hα ↦ ⟨α 0, Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr (by simpa using mem_multiIndexDegreeLE.mp hα)),
        by ext i; fin_cases i; rfl⟩)
      (fun n _ ↦ by rw [multiPartialDeriv_fin_one (fun _ ↦ n) _ hd 0]; simp)
  rw [derivTypeNorm1_eq_derivTypeNorm s (hh.1.sub (differentiable_taylorPoly1 m h)),
    derivTypeNorm1_eq_derivTypeNorm r hh.1,
    show (fun z : Fin 1 → ℂ ↦ (h - taylorPoly1 m h) (z 0)) =
      (fun z : Fin 1 → ℂ ↦ h (z 0)) - taylorPoly m (fun z : Fin 1 → ℂ ↦ h (z 0)) by
        ext z; simp [← hcomp]]
  exact derivTypeNorm_sub_taylorPoly_le hr hrs m ((hasFiniteDerivTypeNorm1_iff_comp r h).mp hh)

/-- Convergence of 1D Taylor polynomials in `derivTypeNorm1 s` for `s > r > 0`:
`derivTypeNorm1 s (h - taylorPoly1 m h) → 0` as `m → ∞`. -/
theorem tendsto_derivTypeNorm1_sub_taylorPoly1 {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    {h : ℂ → ℂ} (hh : HasFiniteDerivTypeNorm1 r h) :
    Tendsto (fun m : ℕ ↦ derivTypeNorm1 s (h - taylorPoly1 m h)) atTop (𝓝 0) := by
  have hs : 0 < s := hr.trans hrs
  have htend : Tendsto (fun m : ℕ ↦ derivTypeNorm1 r h * (r / s) ^ (m + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hs.le)
        ((div_lt_one hs).mpr hrs)).comp (tendsto_add_atTop_nat 1)).const_mul (derivTypeNorm1 r h)
  exact squeeze_zero
    (fun _ ↦ Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hs.le n))
    (fun m ↦ derivTypeNorm1_sub_taylorPoly1_le hr hrs m hh) htend

end Bounds

/-! ### Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Positive witness: `z ↦ Complex.exp ((r / e) * ∑ j, z j)` yields a nonzero element of
`ExponentialTypeSpace d r` for every `r > 0`, proving `Nontrivial (ExponentialTypeSpace d r)`. -/
instance ExponentialTypeSpace.instNontrivial (d : ℕ) (r : ℝ) [hr : Fact (0 < r)] :
    Nontrivial (ExponentialTypeSpace d r) := by
  let a : ℝ := r / Real.exp 1
  have ha : 0 < a := div_pos hr.out (Real.exp_pos 1)
  let U : (Fin d → ℂ) → ℂ := fun z ↦ Complex.exp ((a : ℂ) * ∑ j, z j)
  have hdiff : Differentiable ℂ U :=
    ((differentiable_const _).mul (Differentiable.fun_sum fun j _ ↦ differentiable_apply j)).cexp
  have hbound (z : Fin d → ℂ) : ‖U z‖ ≤ 1 * Real.exp (a * ∑ j, ‖z j‖) := by
    rw [one_mul]; dsimp [U]; rw [Complex.norm_exp, Real.exp_le_exp,
      show ((a : ℂ) * ∑ j, z j).re = a * ∑ j, (z j).re by simp [Complex.mul_re]]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Complex.re_le_norm (z j)) ha.le
  have hfin : HasFiniteDerivTypeNorm r U := by
    simpa [a, mul_div_cancel₀ _ (Real.exp_pos 1).ne'] using
      hasFiniteDerivTypeNorm_of_exp_bound hdiff zero_le_one ha hbound
  refine ⟨⟨U, hfin⟩, 0, fun heq ↦ ?_⟩
  have h0 : U 0 = 0 := congr_fun (congr_arg Subtype.val heq) 0; simp [U] at h0

/-- Positive exponential-type witness: `z ↦ Complex.exp (∑ j, z j)` is of exponential type
in every dimension `d`. -/
theorem isExponentialType_exp_sum (d : ℕ) :
    IsExponentialType (fun z : Fin d → ℂ ↦ Complex.exp (∑ j, z j)) := by
  refine ⟨(Differentiable.fun_sum fun j _ ↦ differentiable_apply j).cexp,
    1, zero_lt_one, 1, zero_lt_one, fun z ↦ ?_⟩
  rw [one_mul, one_mul, Complex.norm_exp, Real.exp_le_exp]
  simpa only [Complex.re_sum] using Finset.sum_le_sum fun j _ ↦ Complex.re_le_norm (z j)

/-- Negative witness: `z ↦ Complex.exp (z ^ 2)` is entire of order 2 and is not of exponential
type (`¬ IsExponentialType1 (fun z : ℂ ↦ Complex.exp (z ^ 2))`). -/
theorem not_isExponentialType1_exp_sq :
    ¬ IsExponentialType1 (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
  rintro ⟨_, C, hC, a, ha, hb⟩
  let t : ℝ := max 1 (a + max 0 (Real.log C) + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have h1 := hb (t : ℂ); dsimp only at h1
  rw [show ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal,
    Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h1
  have hsq : t ^ 2 ≤ Real.log C + a * t :=
    Real.exp_le_exp.mp (by rwa [Real.exp_add, Real.exp_log hC])
  have hlin : a + max 0 (Real.log C) + 1 ≤ t := le_max_right _ _
  have hlogC : Real.log C ≤ max 0 (Real.log C) := le_max_right _ _
  have hmax0 : 0 ≤ max 0 (Real.log C) := le_max_left _ _
  nlinarith

end Witnesses

end Complex

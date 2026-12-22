module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Alternating Direction Method of Multipliers: Foundations

Foundational theory of the Alternating Direction Method of Multipliers (ADMM) on real inner product
and Hilbert spaces `H₁`, `H₂`, `H₃` with bounded linear operators `A : H₁ →L[ℝ] H₃`,
`B : H₂ →L[ℝ] H₃`, shift `c : H₃`, and penalty parameter `ρ : ℝ`:

- **Lagrangian, augmented Lagrangian, and saddle points**: `ADMM.admmLagrangian`,
  `ADMM.admmAugLagrangian`, `ADMM.IsAdmmSaddlePoint`, `ADMM.IsAdmmSaddlePoint.primal_feasible`,
  `ADMM.IsAdmmSaddlePoint.primal_optimal`, and `ADMM.IsAdmmSaddlePoint.augLagrangian_saddle`.
- **ADMM subproblems and dual ascent**: `ADMM.IsAdmmXMin`, `ADMM.isAdmmXMin_iff_augLagrangian`,
  `ADMM.isAdmmXMin_iff_isLinearRegMin`, `ADMM.subgrad_of_isAdmmXMin`,
  `ADMM.isAdmmXMin_iff_mem_hilbertSubdiff`, `ADMM.IsAdmmZMin`,
  `ADMM.isAdmmZMin_iff_augLagrangian`, `ADMM.IsInexactZUpdate`, `ADMM.subgrad_of_isAdmmZMin`,
  `ADMM.isAdmmZMin_of_subgrad`, and `ADMM.admmDualUpdate`.
- **Indicator constraints and nearest-point projections**:
  `ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj` and
  `ADMM.existsUnique_isAdmmZMin_charIndicator`.
- **Concrete witnesses and sharpness**: `ADMM.quadIci_isAdmmSaddlePoint`,
  `ADMM.quadIci_isAdmmXMin_iff`, `ADMM.quadIci_isAdmmZMin_iff`,
  `ADMM.exists_nontrivial_admm_saddle_and_updates`,
  `ADMM.exists_not_isAdmmSaddlePoint_infeasible`, and
  `ADMM.exists_isAdmmXMin_not_subgrad_nonconvex`.

## Main declarations

- `ADMM.admmLagrangian`, `ADMM.admmAugLagrangian`, `ADMM.IsAdmmSaddlePoint`,
  `ADMM.IsAdmmSaddlePoint.primal_feasible`.
- `ADMM.IsAdmmXMin`, `ADMM.isAdmmXMin_iff_augLagrangian`, `ADMM.subgrad_of_isAdmmXMin`,
  `ADMM.isAdmmXMin_iff_mem_hilbertSubdiff`.
- `ADMM.IsAdmmZMin`, `ADMM.IsInexactZUpdate`, `ADMM.subgrad_of_isAdmmZMin`,
  `ADMM.admmDualUpdate`.
- `ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj`,
  `ADMM.existsUnique_isAdmmZMin_charIndicator`.

## References

* Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, Karl H. Johansson, *Asynchronous
  Distributed Optimization via ADMM with Efficient Communication*, arXiv:2309.04585 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace ADMM

/-! ### Lagrangian, augmented Lagrangian, and saddle points -/

section Lagrangian

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- The ADMM Lagrangian
`L(x, z, lam) = f x + g z + ⟪lam, A x + B z - c⟫_ℝ` in `EReal`. -/
@[expose] noncomputable def admmLagrangian (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (x : H₁) (z : H₂) (lam : H₃) : EReal :=
  f x + g z + (⟪lam, A x + B z - c⟫_ℝ : EReal)

/-- Definitional unfolding of `ADMM.admmLagrangian`. -/
theorem admmLagrangian_def (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (x : H₁) (z : H₂) (lam : H₃) :
    admmLagrangian f g A B c x z lam = f x + g z + (⟪lam, A x + B z - c⟫_ℝ : EReal) :=
  rfl

/-- Evaluation of `ADMM.admmLagrangian` at zero dual multiplier `lam = 0`. -/
@[simp, grind =]
theorem admmLagrangian_zero_lam (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (x : H₁) (z : H₂) :
    admmLagrangian f g A B c x z 0 = f x + g z := by
  simp [admmLagrangian_def]

/-- On any primally feasible pair `A x + B z = c`, `admmLagrangian` equals `f x + g z`. -/
theorem admmLagrangian_of_feasible (f : H₁ → EReal) (g : H₂ → EReal)
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {x : H₁} {z : H₂}
    (hfeas : A x + B z = c) (lam : H₃) :
    admmLagrangian f g A B c x z lam = f x + g z := by
  simp [admmLagrangian_def, hfeas]

/-- The ADMM augmented Lagrangian
`L_ρ(x, z, lam) = L(x, z, lam) + (ρ / 2) * ‖A x + B z - c‖ ^ 2`. -/
@[expose] noncomputable def admmAugLagrangian (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : H₁) (z : H₂) (lam : H₃) : EReal :=
  admmLagrangian f g A B c x z lam + (((ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `ADMM.admmAugLagrangian`. -/
theorem admmAugLagrangian_def (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : H₁) (z : H₂) (lam : H₃) :
    admmAugLagrangian f g A B c ρ x z lam =
      admmLagrangian f g A B c x z lam + (((ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Expanded formula for `ADMM.admmAugLagrangian` grouping the real inner and penalty terms. -/
theorem admmAugLagrangian_eq (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ)
    (x : H₁) (z : H₂) (lam : H₃) :
    admmAugLagrangian f g A B c ρ x z lam =
      f x + g z + ((⟪lam, A x + B z - c⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) := by
  rw [admmAugLagrangian_def, admmLagrangian_def, add_assoc, ← EReal.coe_add]

/-- At zero penalty `ρ = 0`, `admmAugLagrangian` reduces to `admmLagrangian`. -/
@[simp, grind =]
theorem admmAugLagrangian_zero_penalty (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃) (x : H₁) (z : H₂) (lam : H₃) :
    admmAugLagrangian f g A B c 0 x z lam = admmLagrangian f g A B c x z lam := by
  simp [admmAugLagrangian_def]

/-- On any primally feasible pair `A x + B z = c`, `admmAugLagrangian` equals `f x + g z`. -/
theorem admmAugLagrangian_of_feasible (f : H₁ → EReal) (g : H₂ → EReal)
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} (ρ : ℝ) {x : H₁} {z : H₂}
    (hfeas : A x + B z = c) (lam : H₃) :
    admmAugLagrangian f g A B c ρ x z lam = f x + g z := by
  simp [admmAugLagrangian_def, admmLagrangian_of_feasible f g hfeas, hfeas]

/-- Saddle-point predicate for `ADMM.admmLagrangian`: `(xStar, zStar, lamStar)` maximizes
`lam ↦ L(xStar, zStar, lam)` and minimizes `(x, z) ↦ L(x, z, lamStar)`. -/
@[expose] def IsAdmmSaddlePoint (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (xStar : H₁) (zStar : H₂) (lamStar : H₃) : Prop :=
  (∀ lam, admmLagrangian f g A B c xStar zStar lam ≤
      admmLagrangian f g A B c xStar zStar lamStar) ∧
    (∀ x z, admmLagrangian f g A B c xStar zStar lamStar ≤
      admmLagrangian f g A B c x z lamStar)

/-- Definitional unfolding of `ADMM.IsAdmmSaddlePoint`. -/
theorem isAdmmSaddlePoint_def (f : H₁ → EReal) (g : H₂ → EReal)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (xStar : H₁) (zStar : H₂) (lamStar : H₃) :
    IsAdmmSaddlePoint f g A B c xStar zStar lamStar ↔
      (∀ lam, admmLagrangian f g A B c xStar zStar lam ≤
          admmLagrangian f g A B c xStar zStar lamStar) ∧
        (∀ x z, admmLagrangian f g A B c xStar zStar lamStar ≤
          admmLagrangian f g A B c x z lamStar) :=
  Iff.rfl

/-- Logical characterization of `ADMM.IsAdmmSaddlePoint`. -/
@[simp, grind =]
theorem isAdmmSaddlePoint_iff {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {xStar : H₁} {zStar : H₂} {lamStar : H₃} :
    IsAdmmSaddlePoint f g A B c xStar zStar lamStar ↔
      (∀ lam, admmLagrangian f g A B c xStar zStar lam ≤
          admmLagrangian f g A B c xStar zStar lamStar) ∧
        (∀ x z, admmLagrangian f g A B c xStar zStar lamStar ≤
          admmLagrangian f g A B c x z lamStar) :=
  Iff.rfl

end Lagrangian

section SaddleFeasibility

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Every saddle point `(xStar, zStar, lamStar)` of a proper ADMM Lagrangian has finite
objective values `f xStar`, `g zStar` and satisfies primal feasibility `A xStar + B zStar = c`. -/
theorem IsAdmmSaddlePoint.primal_feasible {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hdom : ∃ x z, f x ≠ ⊤ ∧ g z ≠ ⊤)
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) :
    f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ ∧ g zStar ≠ ⊥ ∧ g zStar ≠ ⊤ ∧ A xStar + B zStar = c := by
  have hfx_bot : f xStar ≠ ⊥ := hf_bot xStar
  have hgz_bot : g zStar ≠ ⊥ := hg_bot zStar
  obtain ⟨x₀, z₀, hx₀_top, hz₀_top⟩ := hdom
  have hle_dom := hsad.2 x₀ z₀
  have hrhs_top : admmLagrangian f g A B c x₀ z₀ lamStar ≠ ⊤ := by
    rw [admmLagrangian_def, ← EReal.coe_toReal hx₀_top (hf_bot x₀),
      ← EReal.coe_toReal hz₀_top (hg_bot z₀), ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hfx_top : f xStar ≠ ⊤ := fun htop ↦ by
    rw [admmLagrangian_def, htop, EReal.top_add_of_ne_bot hgz_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle_dom
    exact hrhs_top (top_le_iff.mp hle_dom)
  have hgz_top : g zStar ≠ ⊤ := fun htop ↦ by
    rw [admmLagrangian_def, htop, EReal.add_top_of_ne_bot hfx_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle_dom
    exact hrhs_top (top_le_iff.mp hle_dom)
  refine ⟨hfx_bot, hfx_top, hgz_bot, hgz_top, ?_⟩
  set r : H₃ := A xStar + B zStar - c
  have hlam := hsad.1 (lamStar + r)
  rw [admmLagrangian_def, admmLagrangian_def,
    ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_toReal hgz_top hgz_bot] at hlam
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_left] at hlam
  have hnorm : ⟪r, r⟫_ℝ ≤ 0 := by linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hnorm)

/-- Every saddle point `(xStar, zStar, lamStar)` of a proper ADMM Lagrangian is primally optimal
over all feasible pairs `A x + B z = c`. -/
theorem IsAdmmSaddlePoint.primal_optimal {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hdom : ∃ x z, f x ≠ ⊤ ∧ g z ≠ ⊤)
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {x : H₁} {z : H₂} (hfeas : A x + B z = c) :
    f xStar + g zStar ≤ f x + g z := by
  have hpf := hsad.primal_feasible hf_bot hg_bot hdom
  have hle := hsad.2 x z
  rwa [admmLagrangian_of_feasible f g hpf.2.2.2.2, admmLagrangian_of_feasible f g hfeas] at hle

/-- Any saddle point of `admmLagrangian` remains a saddle point of `admmAugLagrangian` for every
nonnegative penalty parameter `ρ ≥ 0`. -/
theorem IsAdmmSaddlePoint.augLagrangian_saddle {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hdom : ∃ x z, f x ≠ ⊤ ∧ g z ≠ ⊤)
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ lam, admmAugLagrangian f g A B c ρ xStar zStar lam ≤
        admmAugLagrangian f g A B c ρ xStar zStar lamStar) ∧
      (∀ x z, admmAugLagrangian f g A B c ρ xStar zStar lamStar ≤
        admmAugLagrangian f g A B c ρ x z lamStar) := by
  have hfeas := (hsad.primal_feasible hf_bot hg_bot hdom).2.2.2.2
  refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
  · simpa [admmAugLagrangian_def, hfeas] using hsad.1 lam
  · have hpen : (0 : EReal) ≤ (((ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    calc admmAugLagrangian f g A B c ρ xStar zStar lamStar
        = admmLagrangian f g A B c xStar zStar lamStar := by
          simp [admmAugLagrangian_def, hfeas]
      _ ≤ admmLagrangian f g A B c x z lamStar + 0 := by simpa using hsad.2 x z
      _ ≤ admmAugLagrangian f g A B c ρ x z lamStar := add_le_add le_rfl hpen

end SaddleFeasibility

/-! ### ADMM subproblems, subproblem optimality, and dual ascent -/

section Subproblems

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- ADMM `x`-subproblem minimizer predicate for real-valued `f : H₁ → ℝ` at `(z, lam)`. -/
@[expose] def IsAdmmXMin (f : H₁ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (z : H₂) (lam : H₃) (x : H₁) : Prop :=
  ∀ y, f x + ⟪lam, A x⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 ≤
    f y + ⟪lam, A y⟫_ℝ + (ρ / 2) * ‖A y + B z - c‖ ^ 2

/-- Definitional unfolding of `ADMM.IsAdmmXMin`. -/
theorem isAdmmXMin_def (f : H₁ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (z : H₂) (lam : H₃) (x : H₁) :
    IsAdmmXMin f A B c ρ z lam x ↔
      ∀ y, f x + ⟪lam, A x⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 ≤
        f y + ⟪lam, A y⟫_ℝ + (ρ / 2) * ‖A y + B z - c‖ ^ 2 :=
  Iff.rfl

/-- Logical characterization of `ADMM.IsAdmmXMin`. -/
@[simp, grind =]
theorem isAdmmXMin_iff {f : H₁ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} {z : H₂} {lam : H₃} {x : H₁} :
    IsAdmmXMin f A B c ρ z lam x ↔
      ∀ y, f x + ⟪lam, A x⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 ≤
        f y + ⟪lam, A y⟫_ℝ + (ρ / 2) * ‖A y + B z - c‖ ^ 2 :=
  Iff.rfl

/-- Equivalence between `ADMM.IsAdmmXMin` and minimizing `ADMM.admmAugLagrangian` in `x`
whenever `g z` is finite. -/
theorem isAdmmXMin_iff_augLagrangian {f : H₁ → ℝ} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} {z : H₂} {lam : H₃} {x : H₁}
    (hg_bot : g z ≠ ⊥) (hg_top : g z ≠ ⊤) :
    IsAdmmXMin f A B c ρ z lam x ↔
      ∀ y, admmAugLagrangian (fun u ↦ (f u : EReal)) g A B c ρ x z lam ≤
        admmAugLagrangian (fun u ↦ (f u : EReal)) g A B c ρ y z lam := by
  have hz_eq : g z = ((g z).toReal : EReal) := (EReal.coe_toReal hg_top hg_bot).symm
  refine forall_congr' fun y ↦ ?_
  rw [admmAugLagrangian_eq, admmAugLagrangian_eq, hz_eq]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsplit : ∀ u : H₁, ⟪lam, A u + B z - c⟫_ℝ = ⟪lam, A u⟫_ℝ + ⟪lam, B z - c⟫_ℝ := fun u ↦ by
    rw [show A u + B z - c = A u + (B z - c) by abel, inner_add_right]
  rw [hsplit x, hsplit y]
  constructor <;> intro h <;> linarith

/-- Equivalence between `ADMM.IsAdmmXMin` (with `0 < ρ`) and
`Optimization.IsLinearRegMin` for the rescaled linear map `√ρ • A` and shifted target
`√ρ • (c - B z - ρ⁻¹ • lam)`. -/
theorem isAdmmXMin_iff_isLinearRegMin {f : H₁ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} (hρ : 0 < ρ) (z : H₂) (lam : H₃) (x : H₁) :
    IsAdmmXMin f A B c ρ z lam x ↔
      Optimization.IsLinearRegMin f (√ρ • A.toLinearMap)
        (√ρ • (c - B z - ρ⁻¹ • lam)) x := by
  have hsqrt : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
  have hobj : ∀ u : H₁,
      Optimization.linearRegObj f (√ρ • A.toLinearMap) (√ρ • (c - B z - ρ⁻¹ • lam)) u =
        (f u + ⟪lam, A u⟫_ℝ + (ρ / 2) * ‖A u + B z - c‖ ^ 2) +
          (⟪lam, B z - c⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lam‖ ^ 2) := fun u ↦ by
    rw [Optimization.linearRegObj_def, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ρ), mul_pow,
      Real.sq_sqrt hρ.le]
    have hdiff : A u - (c - B z - ρ⁻¹ • lam) = (A u + B z - c) + ρ⁻¹ • lam := by abel
    rw [hdiff, norm_add_sq_real, real_inner_smul_right]
    have hcomm : ⟪A u + B z - c, lam⟫_ℝ = ⟪lam, A u⟫_ℝ + ⟪lam, B z - c⟫_ℝ := by
      rw [real_inner_comm, show A u + B z - c = A u + (B z - c) by abel, inner_add_right]
    have hinv : ρ * (2 * (ρ⁻¹ * ⟪A u + B z - c, lam⟫_ℝ)) = 2 * ⟪A u + B z - c, lam⟫_ℝ := by
      field_simp [hρ.ne']
    linarith
  rw [Optimization.isLinearRegMin_iff, isAdmmXMin_iff]
  refine forall_congr' fun y ↦ ?_
  rw [hobj x, hobj y]
  constructor <;> intro h <;> linarith

/-- First-order variational inequality for `ADMM.IsAdmmXMin` when `0 < ρ` and `f` is convex on
`Set.univ`: `f x - f y ≤ ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ`. -/
theorem subgrad_of_isAdmmXMin {f : H₁ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} (hρ : 0 < ρ) (hf : ConvexOn ℝ Set.univ f)
    {z : H₂} {lam : H₃} {x : H₁} (hmin : IsAdmmXMin f A B c ρ z lam x) (y : H₁) :
    f x - f y ≤ ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ := by
  set d : ℝ := f y - f x + ⟪lam + ρ • (A x + B z - c), A (y - x)⟫_ℝ
  set q : ℝ := ‖A (y - x)‖ ^ 2
  suffices hd : 0 ≤ d by linarith
  by_contra hlt; push Not at hlt
  have hq_pos : 0 < ρ * q + 1 := by positivity
  set t : ℝ := min 1 (-d / (ρ * q + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hq_pos)
  set u : H₁ := (1 - t) • x + t • y
  have hu_conv : f u ≤ (1 - t) * f x + t * f y := by
    simpa [smul_eq_mul, u] using hf.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
  have hu_diff : u - x = t • (y - x) := by
    simp only [u, sub_smul, one_smul, smul_sub]; abel
  have hAu : A u = A x + t • A (y - x) := by
    rw [← map_smul, ← hu_diff, map_sub, add_sub_cancel]
  have hAu_res : A u + B z - c = (A x + B z - c) + t • A (y - x) := by
    rw [hAu]; abel
  have hmin_u := hmin u
  rw [hAu_res, hAu, inner_add_right, real_inner_smul_right, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hmin_u
  have hd_eq : t * d = t * (f y - f x) + t * ⟪lam, A (y - x)⟫_ℝ +
      ρ * (t * ⟪A x + B z - c, A (y - x)⟫_ℝ) := by
    dsimp only [d]; rw [inner_add_left, real_inner_smul_left]; ring
  have hcomb : 0 ≤ t * d + (ρ / 2) * t ^ 2 * q := by
    dsimp only [q]; linarith
  have htc : t * (ρ * q + 1) ≤ -d := (le_div_iff₀ hq_pos).mp (min_le_right _ _)
  have hneg : d + (ρ / 2) * t * q < 0 := by nlinarith [show 0 ≤ ρ * t * q by positivity]
  have hmul : t * d + (ρ / 2) * t ^ 2 * q = t * (d + (ρ / 2) * t * q) := by ring
  nlinarith

/-- ADMM `z`-subproblem minimizer predicate for extended-real `g : H₂ → EReal` at `(x, lam)`. -/
@[expose] def IsAdmmZMin (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (lam : H₃) (z : H₂) : Prop :=
  ∀ w, g z + ((⟪lam, B z⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) ≤
    g w + ((⟪lam, B w⟫_ℝ + (ρ / 2) * ‖A x + B w - c‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `ADMM.IsAdmmZMin`. -/
theorem isAdmmZMin_def (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (lam : H₃) (z : H₂) :
    IsAdmmZMin g A B c ρ x lam z ↔
      ∀ w, g z + ((⟪lam, B z⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) ≤
        g w + ((⟪lam, B w⟫_ℝ + (ρ / 2) * ‖A x + B w - c‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Logical characterization of `ADMM.IsAdmmZMin`. -/
@[simp, grind =]
theorem isAdmmZMin_iff {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} {x : H₁} {lam : H₃} {z : H₂} :
    IsAdmmZMin g A B c ρ x lam z ↔
      ∀ w, g z + ((⟪lam, B z⟫_ℝ + (ρ / 2) * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) ≤
        g w + ((⟪lam, B w⟫_ℝ + (ρ / 2) * ‖A x + B w - c‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Any ADMM `z`-minimizer has finite upper bound `g z ≠ ⊤` whenever `g w ≠ ⊤` for some `w`. -/
theorem IsAdmmZMin.ne_top_of_ne_top {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} {x : H₁} {lam : H₃} {z w : H₂}
    (hmin : IsAdmmZMin g A B c ρ x lam z) (hw_top : g w ≠ ⊤) : g z ≠ ⊤ := by
  intro hz_top
  have hle := hmin w
  rw [hz_top, EReal.top_add_coe, top_le_iff] at hle
  rcases eq_or_ne (g w) ⊥ with hw_bot | hw_bot
  · rw [hw_bot, EReal.bot_add] at hle
    simp at hle
  · rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_add] at hle
    exact EReal.coe_ne_top _ hle

/-- Equivalence between `ADMM.IsAdmmZMin` and minimizing `ADMM.admmAugLagrangian` in `z`
whenever `f x` is finite. -/
theorem isAdmmZMin_iff_augLagrangian {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} {x : H₁} {lam : H₃} {z : H₂}
    (hf_bot : f x ≠ ⊥) (hf_top : f x ≠ ⊤) :
    IsAdmmZMin g A B c ρ x lam z ↔
      ∀ w, admmAugLagrangian f g A B c ρ x z lam ≤
        admmAugLagrangian f g A B c ρ x w lam := by
  have hx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hf_top hf_bot).symm
  refine forall_congr' fun w ↦ ?_
  rw [admmAugLagrangian_eq, admmAugLagrangian_eq, hx_eq]
  have hsplit : ∀ u : H₂, ⟪lam, A x + B u - c⟫_ℝ = ⟪lam, B u⟫_ℝ + ⟪lam, A x - c⟫_ℝ := fun u ↦ by
    rw [show A x + B u - c = B u + (A x - c) by abel, inner_add_right]
  have hreorg : ∀ (u : H₂) (gu : EReal),
      ((f x).toReal : EReal) + gu +
          ((⟪lam, A x + B u - c⟫_ℝ + (ρ / 2) * ‖A x + B u - c‖ ^ 2 : ℝ) : EReal) =
        (gu + ((⟪lam, B u⟫_ℝ + (ρ / 2) * ‖A x + B u - c‖ ^ 2 : ℝ) : EReal)) +
          (((f x).toReal + ⟪lam, A x - c⟫_ℝ : ℝ) : EReal) := fun u gu ↦ by
    rw [hsplit u]
    induction gu with
    | bot => simp [EReal.bot_add, EReal.add_bot]
    | top => rw [EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe r => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hreorg z (g z), hreorg w (g w)]
  set k : ℝ := (f x).toReal + ⟪lam, A x - c⟫_ℝ
  constructor <;> intro h
  · exact add_le_add h le_rfl
  · have hadd := add_le_add h (le_rfl : ((-k : ℝ) : EReal) ≤ _)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hadd

/-- Inexact ADMM `z`-update predicate: `zTilde` solves `IsAdmmZMin` and `z = zTilde + e`. -/
@[expose] def IsInexactZUpdate (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (lam : H₃) (e zTilde z : H₂) : Prop :=
  IsAdmmZMin g A B c ρ x lam zTilde ∧ z = zTilde + e

/-- Definitional unfolding of `ADMM.IsInexactZUpdate`. -/
theorem isInexactZUpdate_def (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (lam : H₃) (e zTilde z : H₂) :
    IsInexactZUpdate g A B c ρ x lam e zTilde z ↔
      IsAdmmZMin g A B c ρ x lam zTilde ∧ z = zTilde + e :=
  Iff.rfl

/-- Logical characterization of `ADMM.IsInexactZUpdate`. -/
@[simp, grind =]
theorem isInexactZUpdate_iff {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} {x : H₁} {lam : H₃} {e zTilde z : H₂} :
    IsInexactZUpdate g A B c ρ x lam e zTilde z ↔
      IsAdmmZMin g A B c ρ x lam zTilde ∧ z = zTilde + e :=
  Iff.rfl

/-- With zero perturbation `e = 0`, `IsInexactZUpdate` collapses to exact `IsAdmmZMin`. -/
theorem isInexactZUpdate_zero_err {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} {x : H₁} {lam : H₃} {zTilde z : H₂} :
    IsInexactZUpdate g A B c ρ x lam 0 zTilde z ↔
      IsAdmmZMin g A B c ρ x lam zTilde ∧ z = zTilde := by
  simp [isInexactZUpdate_iff]

/-- First-order variational inequality for `ADMM.IsAdmmZMin` with `0 < ρ`, convex real epigraph,
and `∀ w, g w ≠ ⊥`: for every `w` with `g w ≠ ⊤`,
`(g z).toReal - (g w).toReal ≤ ⟪lam + ρ • (A x + B z - c), B (w - z)⟫_ℝ`. -/
theorem subgrad_of_isAdmmZMin {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥) {x : H₁} {lam : H₃} {z w : H₂}
    (hmin : IsAdmmZMin g A B c ρ x lam z) (hw_top : g w ≠ ⊤) :
    (g z).toReal - (g w).toReal ≤ ⟪lam + ρ • (A x + B z - c), B (w - z)⟫_ℝ := by
  have hz_top : g z ≠ ⊤ := hmin.ne_top_of_ne_top hw_top
  have hz_bot : g z ≠ ⊥ := hg_bot z
  have hw_bot : g w ≠ ⊥ := hg_bot w
  set gz : ℝ := (g z).toReal
  set gw : ℝ := (g w).toReal
  set d : ℝ := gw - gz + ⟪lam + ρ • (A x + B z - c), B (w - z)⟫_ℝ
  set q : ℝ := ‖B (w - z)‖ ^ 2
  suffices hd : 0 ≤ d by linarith
  by_contra hlt; push Not at hlt
  have hq_pos : 0 < ρ * q + 1 := by positivity
  set t : ℝ := min 1 (-d / (ρ * q + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hq_pos)
  set u : H₂ := (1 - t) • z + t • w
  have hu_le : g u ≤ (((1 - t) * gz + t * gw : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hg_conv hz_top hw_top
      (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
  have hu_diff : u - z = t • (w - z) := by
    simp only [u, sub_smul, one_smul, smul_sub]; abel
  have hBu : B u = B z + t • B (w - z) := by
    rw [← map_smul, ← hu_diff, map_sub, add_sub_cancel]
  have hBu_res : A x + B u - c = (A x + B z - c) + t • B (w - z) := by
    rw [hBu]; abel
  have hmin_u := hmin u
  have hgz_eq : g z = (gz : EReal) := (EReal.coe_toReal hz_top hz_bot).symm
  rw [hgz_eq, ← EReal.coe_add] at hmin_u
  have hupper : g u + ((⟪lam, B u⟫_ℝ + (ρ / 2) * ‖A x + B u - c‖ ^ 2 : ℝ) : EReal) ≤
      (((1 - t) * gz + t * gw + ⟪lam, B u⟫_ℝ +
        (ρ / 2) * ‖A x + B u - c‖ ^ 2 : ℝ) : EReal) := by
    have h1 := add_le_add hu_le
      (le_rfl : ((⟪lam, B u⟫_ℝ + (ρ / 2) * ‖A x + B u - c‖ ^ 2 : ℝ) : EReal) ≤ _)
    simpa only [← EReal.coe_add, add_assoc] using h1
  have hreal := EReal.coe_le_coe_iff.mp (hmin_u.trans hupper)
  rw [hBu_res, hBu, inner_add_right, real_inner_smul_right, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hreal
  have hd_eq : t * d = t * (gw - gz) + t * ⟪lam, B (w - z)⟫_ℝ +
      ρ * (t * ⟪A x + B z - c, B (w - z)⟫_ℝ) := by
    dsimp only [d]; rw [inner_add_left, real_inner_smul_left]; ring
  have hcomb : 0 ≤ t * d + (ρ / 2) * t ^ 2 * q := by
    dsimp only [q]
    linarith
  have htc : t * (ρ * q + 1) ≤ -d := (le_div_iff₀ hq_pos).mp (min_le_right _ _)
  have hneg : d + (ρ / 2) * t * q < 0 := by nlinarith [show 0 ≤ ρ * t * q by positivity]
  have hmul : t * d + (ρ / 2) * t ^ 2 * q = t * (d + (ρ / 2) * t * q) := by ring
  nlinarith

/-- Sufficiency of the first-order variational inequality for `ADMM.IsAdmmZMin` when `0 ≤ ρ`
and `g z` is finite. -/
theorem isAdmmZMin_of_subgrad {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {c : H₃} {ρ : ℝ} (hρ : 0 ≤ ρ) (hg_bot : ∀ w, g w ≠ ⊥)
    {x : H₁} {lam : H₃} {z : H₂} (hz_top : g z ≠ ⊤)
    (hsub : ∀ w, g w ≠ ⊤ →
      (g z).toReal - (g w).toReal ≤ ⟪lam + ρ • (A x + B z - c), B (w - z)⟫_ℝ) :
    IsAdmmZMin g A B c ρ x lam z := by
  intro w
  rcases eq_or_ne (g w) ⊤ with hw_top | hw_top
  · rw [hw_top, EReal.top_add_coe]; exact le_top
  · have hsub_w := hsub w hw_top
    rw [← EReal.coe_toReal hz_top (hg_bot z), ← EReal.coe_toReal hw_top (hg_bot w),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hBdiff : B w = B z + B (w - z) := by rw [map_sub]; abel
    have hBres : A x + B w - c = (A x + B z - c) + B (w - z) := by rw [hBdiff]; abel
    rw [hBres, hBdiff, inner_add_right, norm_add_sq_real]
    rw [inner_add_left, real_inner_smul_left] at hsub_w
    have hq : 0 ≤ (ρ / 2) * ‖B (w - z)‖ ^ 2 := by positivity
    linarith

/-- ADMM dual multiplier update: `lam + ρ • (A x + B z - c)`. -/
@[expose] noncomputable def admmDualUpdate (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (z : H₂) (lam : H₃) : H₃ :=
  lam + ρ • (A x + B z - c)

/-- Definitional unfolding of `ADMM.admmDualUpdate`. -/
theorem admmDualUpdate_def (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (z : H₂) (lam : H₃) :
    admmDualUpdate A B c ρ x z lam = lam + ρ • (A x + B z - c) :=
  rfl

/-- At zero penalty `ρ = 0`, `ADMM.admmDualUpdate` leaves `lam` unchanged. -/
@[simp, grind =]
theorem admmDualUpdate_zero_penalty (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (x : H₁) (z : H₂) (lam : H₃) :
    admmDualUpdate A B c 0 x z lam = lam := by
  simp [admmDualUpdate_def]

/-- Dual multiplier increment formula: `admmDualUpdate A B c ρ x z lam - lam = ρ • (A x + B z - c)`.
-/
@[simp, grind =]
theorem admmDualUpdate_sub_self (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (ρ : ℝ) (x : H₁) (z : H₂) (lam : H₃) :
    admmDualUpdate A B c ρ x z lam - lam = ρ • (A x + B z - c) := by
  simp [admmDualUpdate_def]

/-- With zero linear maps and zero right-hand side, `ADMM.admmDualUpdate` fixes `lam`. -/
@[simp, grind =]
theorem admmDualUpdate_zero_maps (ρ : ℝ) (x : H₁) (z : H₂) (lam : H₃) :
    admmDualUpdate (0 : H₁ →L[ℝ] H₃) (0 : H₂ →L[ℝ] H₃) 0 ρ x z lam = lam := by
  simp [admmDualUpdate_def]

/-- On any primally feasible pair `A x + B z = c`, `ADMM.admmDualUpdate` leaves `lam` unchanged. -/
theorem admmDualUpdate_of_feasible {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    (ρ : ℝ) {x : H₁} {z : H₂} (hfeas : A x + B z = c) (lam : H₃) :
    admmDualUpdate A B c ρ x z lam = lam := by
  simp [admmDualUpdate_def, hfeas]

end Subproblems

section SubproblemsComplete

variable {H₁ H₂ H₃ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

/-- Hilbert-space subdifferential characterization of `ADMM.IsAdmmXMin` via
`Optimization.isLinearRegMin_iff_mem_hilbertSubdiff`:
`IsAdmmXMin f A B c ρ z lam x ↔ A.adjoint (-lam - ρ • (A x + B z - c)) ∈
Optimization.hilbertSubdiff f x`. -/
theorem isAdmmXMin_iff_mem_hilbertSubdiff
    {f : H₁ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃}
    {ρ : ℝ} (hρ : 0 < ρ) (hf : ConvexOn ℝ Set.univ f) (z : H₂) (lam : H₃) (x : H₁) :
    IsAdmmXMin f A B c ρ z lam x ↔
      A.adjoint (-lam - ρ • (A x + B z - c)) ∈ Optimization.hilbertSubdiff f x := by
  have hpair : Optimization.IsAdjointPair (√ρ • A.toLinearMap) (√ρ • A.adjoint.toLinearMap) :=
    (ContinuousLinearMap.isAdjointPair_adjoint A).smul √ρ
  rw [isAdmmXMin_iff_isLinearRegMin hρ, Optimization.isLinearRegMin_iff_mem_hilbertSubdiff hf hpair]
  have heq : (√ρ • A.adjoint.toLinearMap)
      (√ρ • (c - B z - ρ⁻¹ • lam) - (√ρ • A.toLinearMap) x) =
      A.adjoint (-lam - ρ • (A x + B z - c)) := by
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, ← map_smul]
    congr 1
    simp only [smul_sub, map_smul, smul_smul, ← mul_assoc, Real.mul_self_sqrt hρ.le,
      mul_inv_cancel₀ hρ.ne', one_smul]
    module
  rw [heq]

end SubproblemsComplete

/-! ### Indicator constraints and nearest-point projection -/

section IndicatorProjection

variable {H₁ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

/-- **Indicator `z`-subproblem as nearest-point projection**: for nonempty closed convex
`C : Set H₃`, `g = VariationalAnalysis.charIndicator C`, `B = -ContinuousLinearMap.id ℝ H₃`,
`c = 0`, and `0 < ρ`, `z` satisfies `IsAdmmZMin` if and only if
`z = Metric.nearestPointProj C (A x + ρ⁻¹ • lam)`. -/
theorem isAdmmZMin_charIndicator_iff_nearestPointProj {C : Set H₃} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {ρ : ℝ} (hρ : 0 < ρ)
    (A : H₁ →L[ℝ] H₃) (x : H₁) (lam z : H₃) :
    IsAdmmZMin (VariationalAnalysis.charIndicator C) A (-ContinuousLinearMap.id ℝ H₃) 0 ρ
        x lam z ↔
      z = Metric.nearestPointProj C (A x + ρ⁻¹ • lam) := by
  set v : H₃ := A x + ρ⁻¹ • lam
  have hv_unp : v ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    exact Set.mem_univ v
  have hsq : ∀ u : H₃,
      ⟪lam, (-ContinuousLinearMap.id ℝ H₃) u⟫_ℝ +
          (ρ / 2) * ‖A x + (-ContinuousLinearMap.id ℝ H₃) u - 0‖ ^ 2 =
        (ρ / 2) * ‖u - v‖ ^ 2 - (⟪lam, A x⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lam‖ ^ 2) := fun u ↦ by
    simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero, inner_neg_right]
    have hdiff : u - v = (u - A x) - ρ⁻¹ • lam := by simp only [v]; abel
    have hnorm : ‖A x + -u‖ ^ 2 = ‖u - A x‖ ^ 2 := by
      rw [show A x + -u = -(u - A x) by abel, norm_neg]
    rw [hdiff, norm_sub_sq_real, hnorm, real_inner_smul_right, inner_sub_left]
    have hinv1 : ρ * (ρ⁻¹ * ⟪u, lam⟫_ℝ) = ⟪lam, u⟫_ℝ := by
      rw [real_inner_comm]; field_simp [hρ.ne']
    have hinv2 : ρ * (ρ⁻¹ * ⟪A x, lam⟫_ℝ) = ⟪lam, A x⟫_ℝ := by
      rw [real_inner_comm]; field_simp [hρ.ne']
    linarith
  rw [isAdmmZMin_iff]
  constructor
  · intro hmin
    have hz_mem : z ∈ C := by
      by_contra hzC
      obtain ⟨w₀, hw₀⟩ := hC_ne
      have hle := hmin w₀
      rw [VariationalAnalysis.charIndicator_of_notMem hzC,
        VariationalAnalysis.charIndicator_of_mem hw₀, EReal.top_add_coe, zero_add,
        top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hmem : z ∈ Metric.metricProjSet C v := by
      rw [Metric.mem_metricProjSet_iff_norm]
      refine ⟨hz_mem, fun w hw ↦ ?_⟩
      have hle := hmin w
      rw [VariationalAnalysis.charIndicator_of_mem hz_mem,
        VariationalAnalysis.charIndicator_of_mem hw, zero_add, zero_add, EReal.coe_le_coe_iff,
        hsq z, hsq w] at hle
      have hnorm_sq : ‖z - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by nlinarith
      rw [norm_sub_rev v z, norm_sub_rev v w]
      nlinarith [norm_nonneg (z - v), norm_nonneg (w - v)]
    exact Metric.eq_nearestPointProj_of_mem_unpSet hv_unp hmem
  · rintro rfl w
    have hz_mem : Metric.nearestPointProj C v ∈ C :=
      Metric.nearestPointProj_mem_of_mem_unpSet hv_unp
    by_cases hw : w ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hz_mem,
        VariationalAnalysis.charIndicator_of_mem hw, zero_add, zero_add, EReal.coe_le_coe_iff,
        hsq _, hsq w]
      have hproj := (Metric.mem_metricProjSet_iff_norm.mp
        (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hv_unp)).2 w hw
      rw [norm_sub_rev (Metric.nearestPointProj C v) v, norm_sub_rev w v]
      have hsq_le : ‖v - Metric.nearestPointProj C v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
        nlinarith [norm_nonneg (v - Metric.nearestPointProj C v), norm_nonneg (v - w)]
      nlinarith
    · rw [VariationalAnalysis.charIndicator_of_notMem hw, EReal.top_add_coe]; exact le_top

/-- Existence and uniqueness of the indicator-constrained ADMM `z`-minimizer via
`Metric.nearestPointProj`. -/
theorem existsUnique_isAdmmZMin_charIndicator {C : Set H₃} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {ρ : ℝ} (hρ : 0 < ρ)
    (A : H₁ →L[ℝ] H₃) (x : H₁) (lam : H₃) :
    ∃! z : H₃,
      IsAdmmZMin (VariationalAnalysis.charIndicator C) A (-ContinuousLinearMap.id ℝ H₃) 0 ρ
        x lam z := by
  refine ⟨Metric.nearestPointProj C (A x + ρ⁻¹ • lam), ?_, fun z hz ↦ ?_⟩
  · exact (isAdmmZMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ A x lam _).2
      rfl
  · exact (isAdmmZMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ A x lam z).1 hz

end IndicatorProjection

/-! ### Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete saddle-point witness on `ℝ` for `f x = x ^ 2`,
`g = VariationalAnalysis.charIndicator (Set.Ici 1)`, `A = id`, `B = -id`, `c = 0`:
`(1, 1, -2)` is an `IsAdmmSaddlePoint`. -/
theorem quadIci_isAdmmSaddlePoint :
    IsAdmmSaddlePoint (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal))
      (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) 1 1 (-2) := by
  refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
  · simp [admmLagrangian_def]
  · by_cases hz : z ∈ Set.Ici (1 : ℝ)
    · have hz1 : (1 : ℝ) ≤ z := hz
      rw [admmLagrangian_def, admmLagrangian_def,
        VariationalAnalysis.charIndicator_of_mem (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ)),
        VariationalAnalysis.charIndicator_of_mem hz]
      simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero,
        add_zero, RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (x - 1)]
    · simp only [admmLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.coe_add_top, EReal.top_add_coe, le_top]

/-- Closed-form `x`-minimizer characterization on `ℝ` for `f x = x ^ 2`, `A = id`, `B = -id`,
`c = 0`, and `0 < ρ`: `IsAdmmXMin ↔ x = (ρ * z - lam) / (2 + ρ)`. -/
theorem quadIci_isAdmmXMin_iff {ρ : ℝ} (hρ : 0 < ρ) (z lam x : ℝ) :
    IsAdmmXMin (fun t : ℝ ↦ t ^ 2) (ContinuousLinearMap.id ℝ ℝ)
      (-ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) ρ z lam x ↔ x = (ρ * z - lam) / (2 + ρ) := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]⟩
  rw [isAdmmXMin_iff_mem_hilbertSubdiff hρ hconv, Optimization.mem_hilbertSubdiff_iff]
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    neg_apply, sub_zero, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  constructor
  · intro h
    set r : ℝ := -lam - ρ * (x + -z)
    have htest := h (x + (r - 2 * x) / 2)
    have hsq : (x + (r - 2 * x) / 2) ^ 2 - (x ^ 2 + (x + (r - 2 * x) / 2 - x) * r) =
        -((r - 2 * x) ^ 2) / 4 := by ring
    have hlin : 2 * x = r := by nlinarith
    dsimp only [r] at hlin
    have hden : 2 + ρ ≠ 0 := by positivity
    field_simp
    linarith
  · rintro rfl y
    have hden : 2 + ρ ≠ 0 := by positivity
    have hid : (-lam - ρ * ((ρ * z - lam) / (2 + ρ) + -z)) =
        2 * ((ρ * z - lam) / (2 + ρ)) := by
      field_simp; ring
    rw [hid]
    nlinarith [sq_nonneg (y - (ρ * z - lam) / (2 + ρ))]

/-- Closed-form `z`-minimizer characterization on `ℝ` for `g = charIndicator (Set.Ici 1)`,
`A = id`, `B = -id`, `c = 0`, and `0 < ρ`: `IsAdmmZMin ↔ z = max 1 (x + ρ⁻¹ * lam)`,
matching `Metric.nearestPointProj (Set.Ici 1) (x + ρ⁻¹ * lam)`. -/
theorem quadIci_isAdmmZMin_iff {ρ : ℝ} (hρ : 0 < ρ) (x lam z : ℝ) :
    IsAdmmZMin (VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) ρ x lam z ↔
      z = max 1 (x + ρ⁻¹ * lam) := by
  rw [isAdmmZMin_charIndicator_iff_nearestPointProj ⟨1, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici
    (convex_Ici 1) hρ]
  simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
  suffices hproj : Metric.nearestPointProj (Set.Ici (1 : ℝ)) (x + ρ⁻¹ * lam) =
      max 1 (x + ρ⁻¹ * lam) by
    rw [hproj]
  have hunp : x + ρ⁻¹ * lam ∈ Metric.unpSet (Set.Ici (1 : ℝ)) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨1, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici
      (convex_Ici 1)]
    exact Set.mem_univ _
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_Ici 1)]
  refine ⟨le_max_left _ _, fun q hq ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_or_gt 1 (x + ρ⁻¹ * lam) with hle | hlt
  · rw [max_eq_right hle, sub_self, mul_zero]
  · rw [max_eq_left hlt.le]
    have hq1 : (1 : ℝ) ≤ q := hq
    nlinarith

/-- Concrete 2-step ADMM trajectory witness on `ℝ` for `f x = x ^ 2`,
`g = VariationalAnalysis.charIndicator (Set.Ici 1)`, `ρ = 1`, starting from `(z₀, lam₀) = (0, 0)`.
-/
private theorem quadIci_nontrivial_step_witness :
    let A := ContinuousLinearMap.id ℝ ℝ
    let B := -ContinuousLinearMap.id ℝ ℝ
    let g := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
    IsAdmmXMin (fun t : ℝ ↦ t ^ 2) A B 0 1 0 0 0 ∧
      IsAdmmZMin g A B 0 1 0 0 1 ∧
      admmDualUpdate A B 0 1 0 1 0 = -1 ∧
      IsAdmmXMin (fun t : ℝ ↦ t ^ 2) A B 0 1 1 (-1) (2 / 3) ∧
      IsAdmmZMin g A B 0 1 (2 / 3) (-1) 1 ∧
      admmDualUpdate A B 0 1 (2 / 3) 1 (-1) = -(4 / 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [quadIci_isAdmmXMin_iff one_pos]; norm_num
  · rw [quadIci_isAdmmZMin_iff one_pos]; norm_num
  · simp [admmDualUpdate_def]
  · rw [quadIci_isAdmmXMin_iff one_pos]; norm_num
  · rw [quadIci_isAdmmZMin_iff one_pos]; norm_num [max_eq_left]
  · simp [admmDualUpdate_def]; norm_num

/-- `[Nontrivial H]` witness on any real Hilbert space `H`: `(0, 0, 0)` is a saddle point for
`f x = ‖x‖ ^ 2` and `g = charIndicator {0}`, and starting from `z₀ ≠ 0`, `lam₀ = 0`, `ρ = 1`
produces a strictly nonzero `x`-minimizer `(1 / 3) • z₀` and projected `z`-minimizer `0`. -/
theorem exists_nontrivial_admm_saddle_and_updates (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (x₁ z₀ : H),
      z₀ ≠ 0 ∧ x₁ ≠ 0 ∧
      IsAdmmSaddlePoint (fun u : H ↦ ((‖u‖ ^ 2 : ℝ) : EReal))
        (VariationalAnalysis.charIndicator ({0} : Set H))
        (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 0 0 0 ∧
      IsAdmmXMin (fun u : H ↦ ‖u‖ ^ 2) (ContinuousLinearMap.id ℝ H)
        (-ContinuousLinearMap.id ℝ H) 0 1 z₀ 0 x₁ ∧
      IsAdmmZMin (VariationalAnalysis.charIndicator ({0} : Set H)) (ContinuousLinearMap.id ℝ H)
        (-ContinuousLinearMap.id ℝ H) 0 1 x₁ 0 0 := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H)
  refine ⟨(1 / 3 : ℝ) • z₀, z₀, hz₀, smul_ne_zero (by norm_num) hz₀, ?_, ?_, ?_⟩
  · refine ⟨fun lam ↦ by simp [admmLagrangian_def], fun x z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz
      simp only [admmLagrangian_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, EReal.coe_zero, VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton _),
        add_zero, ContinuousLinearMap.id_apply, neg_apply, neg_zero, sub_zero,
        inner_zero_left]
      exact EReal.coe_nonneg.mpr (sq_nonneg _)
    · simp only [admmLagrangian_def,
        VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hz),
        EReal.coe_add_top, EReal.top_add_coe, le_top]
  · have hconv : ConvexOn ℝ Set.univ (fun u : H ↦ ‖u‖ ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hle : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb])
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (a • u + b • v), mul_nonneg ha hb]
    rw [isAdmmXMin_iff_mem_hilbertSubdiff one_pos hconv, Optimization.mem_hilbertSubdiff_iff]
    intro y
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      neg_apply, neg_zero, sub_zero, one_smul, zero_sub]
    have hcoeff : -((1 / 3 : ℝ) • z₀ + -z₀) = (2 / 3 : ℝ) • z₀ := by
      rw [← sub_eq_add_neg]; module
    rw [hcoeff, real_inner_smul_left, inner_sub_right]
    have hsq : ‖y‖ ^ 2 - ‖(1 / 3 : ℝ) • z₀‖ ^ 2 -
        (2 / 3 : ℝ) * (⟪z₀, y⟫_ℝ - ⟪z₀, (1 / 3 : ℝ) • z₀⟫_ℝ) =
        ‖y - (1 / 3 : ℝ) • z₀‖ ^ 2 := by
      simp only [norm_sub_sq_real, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm y z₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      ring
    linarith [sq_nonneg ‖y - (1 / 3 : ℝ) • z₀‖]
  · rw [isAdmmZMin_charIndicator_iff_nearestPointProj ⟨0, Set.mem_singleton 0⟩
      isClosed_singleton (convex_singleton 0) one_pos]
    simp only [inv_one, smul_zero, add_zero]
    have hunp : (ContinuousLinearMap.id ℝ H) ((1 / 3 : ℝ) • z₀) ∈
        Metric.unpSet ({0} : Set H) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, Set.mem_singleton 0⟩
        isClosed_singleton (convex_singleton 0)]
      exact Set.mem_univ _
    exact Metric.eq_nearestPointProj_of_mem_unpSet hunp
      (Metric.mem_metricProjSet_iff.mpr
        ⟨Set.mem_singleton 0, fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]⟩)

/-- Negative `[Nontrivial H]` witness: any primally infeasible point `A x + B z ≠ c` cannot be an
`ADMM.IsAdmmSaddlePoint`. -/
theorem exists_not_isAdmmSaddlePoint_infeasible (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (x z : H), ¬ IsAdmmSaddlePoint (fun _ : H ↦ (0 : EReal)) (fun _ : H ↦ (0 : EReal))
      (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 x z 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨x, 0, fun hsad ↦ hx ?_⟩
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot 0)
    (fun _ ↦ EReal.coe_ne_bot 0) ⟨0, 0, EReal.coe_ne_top 0, EReal.coe_ne_top 0⟩
  simpa using hpf.2.2.2.2

/-- Sharpness counterexample for convexity in `ADMM.subgrad_of_isAdmmXMin`: on `ℝ`, the
non-convex quadratic `f x = -(1 / 4) * x ^ 2` satisfies `IsAdmmXMin` at `x = 0` (`z = 0, lam = 0,
ρ = 1`), yet violates the convex variational inequality at `y = 2`. -/
theorem exists_isAdmmXMin_not_subgrad_nonconvex :
    ∃ (f : ℝ → ℝ),
      IsAdmmXMin f (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) 0 1 0 0 0 ∧
      ¬ (f 0 - f 2 ≤ ⟪(0 : ℝ) + (1 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ) 0 +
          (-ContinuousLinearMap.id ℝ ℝ) 0 - 0),
        (ContinuousLinearMap.id ℝ ℝ) (2 - 0)⟫_ℝ) := by
  refine ⟨fun x ↦ -(1 / 4) * x ^ 2, fun y ↦ ?_, by norm_num⟩
  simp only [ContinuousLinearMap.id_apply, neg_apply, neg_zero, add_zero,
    sub_zero, RCLike.inner_apply, conj_trivial, mul_zero, zero_pow two_ne_zero,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg y]

end Witnesses

end ADMM

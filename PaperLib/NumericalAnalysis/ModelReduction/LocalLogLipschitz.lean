module

public import PaperLib.NumericalAnalysis.ModelReduction.LogLipschitz
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Local Weighted Logarithmic Lipschitz Constants and Time-Dependent Perturbation Bounds

Local domain-restricted and point-anchored weighted $Q$-logarithmic (one-sided) Lipschitz constants,
weighted matrix logarithmic norms and their exact symmetric congruence eigenvalue identity,
quantitative Fréchet linearization error bounds on $Q$-ellipsoidal balls, a signed-$L^1$
Carathéodory $Q$-norm differential Grönwall inequality via $\delta$-regularization, perturbed
Carathéodory trajectory error bounds, and `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- **Local weighted $Q$-logarithmic Lipschitz constants**: `Matrix.IsLocalOneSidedQLipschitzOn`,
  `Matrix.IsLocalOneSidedQLipschitz`, `Matrix.localQLogLipschitzOn`, `Matrix.localQLogLipschitz`,
  `Matrix.IsLocalOneSidedQLipschitzOn.bddAbove_quotientSet`,
  `Matrix.IsLocalOneSidedQLipschitzOn.qInner_sub_le_localQLogLipschitzOn`,
  `Matrix.IsLocalOneSidedQLipschitzOn.localQLogLipschitzOn_le_iff`,
  `Matrix.IsLocalOneSidedQLipschitz.localQLogLipschitz_le_iff`,
  `Matrix.IsQLipschitz.isLocalOneSidedQLipschitz`,
  `Matrix.localQLogLipschitz_le_qLogLipschitzConst`,
  `Matrix.qLogLipschitzConst_eq_sSup_range_localQLogLipschitz`, `Matrix.localQLogLipschitzOn_mono`,
  `Matrix.localQLogLipschitzOn_add_le`, `Matrix.localQLogLipschitz_add_le`,
  `Matrix.localQLogLipschitzOn_smul_of_nonneg`, `Matrix.localQLogLipschitz_smul_of_nonneg`,
  `Matrix.localQLogLipschitzOn_add_smul_id_add_const`,
  `Matrix.localQLogLipschitz_add_smul_id_add_const`.
- **Matrix $Q$-logarithmic norm, congruence spectrum, and Fréchet Taylor approximation**:
  `Matrix.matrixQLogNorm`, `Matrix.matrixQLogNorm_eq_localQLogLipschitz`,
  `Matrix.matrixQLogNorm_eq_qLogLipschitzConst`, `Matrix.qInner_mulVec_le_matrixQLogNorm`,
  `Matrix.posDef_of_isUnit_det_of_eq_mul_transpose`, `Matrix.symmCongrPart`,
  `Matrix.isSymm_symmCongrPart`, `Matrix.isHermitian_symmCongrPart`,
  `Matrix.qNormSq_eq_dotProduct_transpose_mulVec`,
  `Matrix.qInner_mulVec_eq_dotProduct_symmCongrPart`,
  `Matrix.matrixQLogNorm_eq_sup'_eigenvalues_symmCongrPart`,
  `Matrix.abs_qInner_sub_div_qNormSq_sub_le`,
  `Matrix.qInner_sub_le_matrixQLogNorm_add_mul_of_qNorm_le`,
  `Matrix.isLocalOneSidedQLipschitzOn_of_qNorm_sub_mulVec_le`,
  `Matrix.localQLogLipschitzOn_le_matrixQLogNorm_add_mul`.
- **Signed-$L^1$ Carathéodory $Q$-norm differential Grönwall and perturbation bounds**:
  `Matrix.qNorm_le_add_integral_exp_of_ae_qInner_deriv_le`,
  `Matrix.qNorm_le_integral_exp_of_ae_qInner_deriv_le`,
  `Matrix.qNorm_sub_le_add_integral_exp_of_localQLogLipschitzOn`,
  `Matrix.qNorm_sub_le_integral_exp_of_localQLogLipschitzOn`.
- **Witnesses on `Fin 2`**: `Matrix.cubic_localQLogLipschitz_neg_witness_fin_two`,
  `Matrix.not_isLocalOneSidedQLipschitz_cubic_witness_fin_two`,
  `Matrix.matrixQLogNorm_symmCongrPart_witness_fin_two`.

## References

* Jonathan R. Cangelosi, Matthias Heinkenschloss, *Sensitivity of ODE Solutions and Quantities
  of Interest with Respect to Component Functions in the Dynamics*, arXiv:2411.09655 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory (IntegrableOn ae_restrict_iff' ae_restrict_mem volume)
open Set intervalIntegral
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### 1. Local Weighted $Q$-Logarithmic Lipschitz Constants -/

private lemma exists_ne_self {n : Type*} [Nonempty n] (y : n → ℝ) : ∃ x : n → ℝ, x ≠ y :=
  let ⟨i⟩ := ‹Nonempty n›; ⟨fun j ↦ y j + 1, fun h ↦ by simpa using congr_fun h i⟩

section LocalQLogLipschitz

variable {n : Type*} [Fintype n]

/-- A map `F : (n → ℝ) → (n → ℝ)` is locally one-sided $Q$-Lipschitz on `Ω` at anchor `y` if
there exists `M : ℝ` such that $\langle x - y, F(x) - F(y) \rangle_Q \le M \|x - y\|_Q^2$ for all
$x \in \Omega$. -/
def IsLocalOneSidedQLipschitzOn (Q : Matrix n n ℝ) (Ω : Set (n → ℝ)) (F : (n → ℝ) → (n → ℝ))
    (y : n → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ Ω, qInner Q (x - y) (F x - F y) ≤ M * qNormSq Q (x - y)

/-- Unfolded definition of `Matrix.IsLocalOneSidedQLipschitzOn`. -/
theorem isLocalOneSidedQLipschitzOn_def (Q : Matrix n n ℝ) (Ω : Set (n → ℝ))
    (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    IsLocalOneSidedQLipschitzOn Q Ω F y =
      (∃ M : ℝ, ∀ x ∈ Ω, qInner Q (x - y) (F x - F y) ≤ M * qNormSq Q (x - y)) := by rfl

@[simp, grind =] theorem isLocalOneSidedQLipschitzOn_iff {Q : Matrix n n ℝ} {Ω : Set (n → ℝ)}
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} :
    IsLocalOneSidedQLipschitzOn Q Ω F y ↔
      ∃ M : ℝ, ∀ x ∈ Ω, qInner Q (x - y) (F x - F y) ≤ M * qNormSq Q (x - y) := Iff.rfl

/-- Whole-space point-anchored one-sided $Q$-Lipschitz predicate
`IsLocalOneSidedQLipschitzOn Q Set.univ F y`. -/
def IsLocalOneSidedQLipschitz (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) : Prop :=
  IsLocalOneSidedQLipschitzOn Q Set.univ F y

/-- Unfolded definition of `Matrix.IsLocalOneSidedQLipschitz`. -/
theorem isLocalOneSidedQLipschitz_def (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    IsLocalOneSidedQLipschitz Q F y = IsLocalOneSidedQLipschitzOn Q Set.univ F y := by rfl

@[simp, grind =] theorem isLocalOneSidedQLipschitz_iff {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} :
    IsLocalOneSidedQLipschitz Q F y ↔
      ∃ M : ℝ, ∀ x : n → ℝ, qInner Q (x - y) (F x - F y) ≤ M * qNormSq Q (x - y) := by
  simp [isLocalOneSidedQLipschitz_def]

/-- Local weighted $Q$-logarithmic Lipschitz constant of `F` on `Ω` anchored at `y`:
$m_Q^\Omega[F](y) = \sup_{x \in \Omega,\, x \ne y} \langle x - y, F(x) - F(y) \rangle_Q /
\|x - y\|_Q^2$. -/
noncomputable def localQLogLipschitzOn (Q : Matrix n n ℝ) (Ω : Set (n → ℝ))
    (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ x ∈ Ω, x ≠ y ∧ c = qInner Q (x - y) (F x - F y) / qNormSq Q (x - y)}

/-- Unfolded definition of `Matrix.localQLogLipschitzOn`. -/
theorem localQLogLipschitzOn_def (Q : Matrix n n ℝ) (Ω : Set (n → ℝ)) (F : (n → ℝ) → (n → ℝ))
    (y : n → ℝ) :
    localQLogLipschitzOn Q Ω F y =
      sSup {c : ℝ | ∃ x ∈ Ω, x ≠ y ∧ c = qInner Q (x - y) (F x - F y) / qNormSq Q (x - y)} := by
  rfl

/-- Whole-space point-anchored weighted $Q$-logarithmic Lipschitz constant
`localQLogLipschitzOn Q Set.univ F y`. -/
noncomputable def localQLogLipschitz (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) : ℝ :=
  localQLogLipschitzOn Q Set.univ F y

/-- Unfolded definition of `Matrix.localQLogLipschitz`. -/
theorem localQLogLipschitz_def (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    localQLogLipschitz Q F y = localQLogLipschitzOn Q Set.univ F y := by rfl

/-- Explicit `sSup` characterization of `Matrix.localQLogLipschitz`. -/
theorem localQLogLipschitz_eq_sSup (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    localQLogLipschitz Q F y =
      sSup {c : ℝ | ∃ x : n → ℝ, x ≠ y ∧ c = qInner Q (x - y) (F x - F y) / qNormSq Q (x - y)} := by
  rw [localQLogLipschitz_def, localQLogLipschitzOn_def]; simp only [mem_univ, true_and]

@[simp, grind =] theorem localQLogLipschitzOn_univ (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ))
    (y : n → ℝ) : localQLogLipschitzOn Q Set.univ F y = localQLogLipschitz Q F y := by rfl

@[simp, grind =] theorem localQLogLipschitzOn_empty (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ))
    (y : n → ℝ) : localQLogLipschitzOn Q ∅ F y = 0 := by simp [localQLogLipschitzOn_def]

/-- Restriction monotonicity of `Matrix.IsLocalOneSidedQLipschitzOn` in the domain `Ω`. -/
theorem IsLocalOneSidedQLipschitzOn.mono {Q : Matrix n n ℝ} {Ω₁ Ω₂ : Set (n → ℝ)}
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hΩ : Ω₁ ⊆ Ω₂)
    (hF : IsLocalOneSidedQLipschitzOn Q Ω₂ F y) : IsLocalOneSidedQLipschitzOn Q Ω₁ F y :=
  let ⟨M, hM⟩ := hF; ⟨M, fun x hx ↦ hM x (hΩ hx)⟩

/-- Any whole-space witness `IsLocalOneSidedQLipschitz Q F y` restricts to every `Ω`. -/
theorem IsLocalOneSidedQLipschitz.isLocalOneSidedQLipschitzOn {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y)
    (Ω : Set (n → ℝ)) : IsLocalOneSidedQLipschitzOn Q Ω F y :=
  IsLocalOneSidedQLipschitzOn.mono (subset_univ Ω) hF

/-- Boundedness above of the difference-quotient set defining `localQLogLipschitzOn` when
`Q.PosDef` and `IsLocalOneSidedQLipschitzOn Q Ω F y`. -/
theorem IsLocalOneSidedQLipschitzOn.bddAbove_quotientSet {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) :
    BddAbove {c : ℝ | ∃ x ∈ Ω, x ≠ y ∧ c = qInner Q (x - y) (F x - F y) / qNormSq Q (x - y)} :=
  let ⟨M, hM⟩ := hF
  ⟨M, fun _ ⟨x, hx, hxy, hc⟩ ↦ hc ▸
    (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr hxy))).mpr (hM x hx)⟩

/-- Boundedness above of the difference-quotient set defining `localQLogLipschitz`. -/
theorem IsLocalOneSidedQLipschitz.bddAbove_quotientSet {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y) :
    BddAbove {c : ℝ | ∃ x : n → ℝ, x ≠ y ∧
      c = qInner Q (x - y) (F x - F y) / qNormSq Q (x - y)} := by
  simpa only [mem_univ, true_and] using
    IsLocalOneSidedQLipschitzOn.bddAbove_quotientSet hQ (Ω := Set.univ) hF

/-- **Pointwise local one-sided Lipschitz inequality on `Ω`**: when `Q.PosDef` and
`IsLocalOneSidedQLipschitzOn Q Ω F y`, every `x ∈ Ω` satisfies
$\langle x - y, F(x) - F(y) \rangle_Q \le m_Q^\Omega[F](y)\, \|x - y\|_Q^2$. -/
theorem IsLocalOneSidedQLipschitzOn.qInner_sub_le_localQLogLipschitzOn {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) :
    ∀ x ∈ Ω, qInner Q (x - y) (F x - F y) ≤ localQLogLipschitzOn Q Ω F y * qNormSq Q (x - y) := by
  intro x hx
  by_cases hxy : x = y
  · simp [hxy]
  · exact (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr hxy))).mp
      (le_csSup (hF.bddAbove_quotientSet hQ) ⟨x, hx, hxy, rfl⟩)

/-- **Pointwise local one-sided Lipschitz inequality on `n → ℝ`**. -/
theorem IsLocalOneSidedQLipschitz.qInner_sub_le_localQLogLipschitz {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y)
    (x : n → ℝ) :
    qInner Q (x - y) (F x - F y) ≤ localQLogLipschitz Q F y * qNormSq Q (x - y) :=
  IsLocalOneSidedQLipschitzOn.qInner_sub_le_localQLogLipschitzOn hQ hF x (mem_univ x)

/-- **Least-upper-bound characterization of `localQLogLipschitzOn`** when `Ω` contains a point
distinct from `y`. -/
theorem IsLocalOneSidedQLipschitzOn.localQLogLipschitzOn_le_iff {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) (hex : ∃ x ∈ Ω, x ≠ y) {M : ℝ} :
    localQLogLipschitzOn Q Ω F y ≤ M ↔
      ∀ x ∈ Ω, qInner Q (x - y) (F x - F y) ≤ M * qNormSq Q (x - y) := by
  refine ⟨fun h x hx ↦ (hF.qInner_sub_le_localQLogLipschitzOn hQ x hx).trans
      (mul_le_mul_of_nonneg_right h (qNormSq_nonneg hQ.posSemidef _)), fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀, hne₀⟩ := hex
  exact csSup_le ⟨_, x₀, hx₀, hne₀, rfl⟩ fun _ ⟨x, hx, hxy, hc⟩ ↦
    hc ▸ (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr hxy))).mpr (h x hx)

/-- **Least-upper-bound characterization of `localQLogLipschitz`** on a nonempty index type. -/
theorem IsLocalOneSidedQLipschitz.localQLogLipschitz_le_iff [Nonempty n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y)
    {M : ℝ} :
    localQLogLipschitz Q F y ≤ M ↔
      ∀ x : n → ℝ, qInner Q (x - y) (F x - F y) ≤ M * qNormSq Q (x - y) := by
  obtain ⟨x₀, hne₀⟩ := exists_ne_self y
  simpa only [localQLogLipschitzOn_univ, mem_univ, forall_const] using
    IsLocalOneSidedQLipschitzOn.localQLogLipschitzOn_le_iff hQ hF ⟨x₀, mem_univ x₀, hne₀⟩ (M := M)

/-- Every globally $Q$-Lipschitz map is locally one-sided $Q$-Lipschitz at every anchor `y`. -/
theorem IsQLipschitz.isLocalOneSidedQLipschitz {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitz Q F) (y : n → ℝ) :
    IsLocalOneSidedQLipschitz Q F y :=
  isLocalOneSidedQLipschitz_iff.mpr ⟨qLogLipschitzConst Q F, fun x ↦
    hF.qInner_sub_le_qLogLipschitzConst hQ x y⟩

/-- Every globally $Q$-Lipschitz map is locally one-sided $Q$-Lipschitz on any `Ω` at `y`. -/
theorem IsQLipschitz.isLocalOneSidedQLipschitzOn {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitz Q F) (Ω : Set (n → ℝ)) (y : n → ℝ) :
    IsLocalOneSidedQLipschitzOn Q Ω F y :=
  (hF.isLocalOneSidedQLipschitz hQ y).isLocalOneSidedQLipschitzOn Ω

/-- At every anchor `y`, the local $Q$-logarithmic Lipschitz constant of a globally $Q$-Lipschitz
map is bounded above by `qLogLipschitzConst Q F`. -/
theorem localQLogLipschitz_le_qLogLipschitzConst [Nonempty n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitz Q F) (y : n → ℝ) :
    localQLogLipschitz Q F y ≤ qLogLipschitzConst Q F :=
  ((hF.isLocalOneSidedQLipschitz hQ y).localQLogLipschitz_le_iff hQ).mpr fun x ↦
    hF.qInner_sub_le_qLogLipschitzConst hQ x y

/-- The global $Q$-logarithmic Lipschitz constant equals the supremum of `localQLogLipschitz` over
all anchors `y`. -/
theorem qLogLipschitzConst_eq_sSup_range_localQLogLipschitz [Nonempty n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {F : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitz Q F) :
    qLogLipschitzConst Q F = sSup (Set.range (localQLogLipschitz Q F)) := by
  have hbdd : BddAbove (Set.range (localQLogLipschitz Q F)) :=
    ⟨qLogLipschitzConst Q F, by
      rintro _ ⟨y, rfl⟩; exact localQLogLipschitz_le_qLogLipschitzConst hQ hF y⟩
  refine le_antisymm ((hF.qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ ?_)
    (csSup_le (range_nonempty _) <| by
      rintro _ ⟨y, rfl⟩; exact localQLogLipschitz_le_qLogLipschitzConst hQ hF y)
  exact ((hF.isLocalOneSidedQLipschitz hQ v).qInner_sub_le_localQLogLipschitz hQ u).trans
    (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨v, rfl⟩) (qNormSq_nonneg hQ.posSemidef _))

/-- Monotonicity of `localQLogLipschitzOn` in `Ω` when `∃ x ∈ Ω₁, x ≠ y`. -/
theorem localQLogLipschitzOn_mono {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω₁ Ω₂ : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hΩ : Ω₁ ⊆ Ω₂) (hex : ∃ x ∈ Ω₁, x ≠ y) (hF : IsLocalOneSidedQLipschitzOn Q Ω₂ F y) :
    localQLogLipschitzOn Q Ω₁ F y ≤ localQLogLipschitzOn Q Ω₂ F y :=
  ((hF.mono hΩ).localQLogLipschitzOn_le_iff hQ hex).mpr fun x hx ↦
    hF.qInner_sub_le_localQLogLipschitzOn hQ x (hΩ hx)

/-- Domain restriction bound `localQLogLipschitzOn Q Ω F y ≤ localQLogLipschitz Q F y` when
`∃ x ∈ Ω, x ≠ y`. -/
theorem localQLogLipschitzOn_le_localQLogLipschitz {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hex : ∃ x ∈ Ω, x ≠ y)
    (hF : IsLocalOneSidedQLipschitz Q F y) :
    localQLogLipschitzOn Q Ω F y ≤ localQLogLipschitz Q F y :=
  localQLogLipschitzOn_mono hQ (subset_univ Ω) hex hF

/-- Sum closure of `Matrix.IsLocalOneSidedQLipschitzOn`. -/
theorem IsLocalOneSidedQLipschitzOn.add {Q : Matrix n n ℝ} {Ω : Set (n → ℝ)}
    {F G : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitzOn Q Ω F y)
    (hG : IsLocalOneSidedQLipschitzOn Q Ω G y) : IsLocalOneSidedQLipschitzOn Q Ω (F + G) y := by
  obtain ⟨MF, hMF⟩ := hF; obtain ⟨MG, hMG⟩ := hG
  refine ⟨MF + MG, fun x hx ↦ ?_⟩
  rw [show (F + G) x - (F + G) y = (F x - F y) + (G x - G y) by simp only [Pi.add_apply]; abel,
    qInner_add_right, add_mul]
  exact add_le_add (hMF x hx) (hMG x hx)

/-- Sum closure of `Matrix.IsLocalOneSidedQLipschitz`. -/
theorem IsLocalOneSidedQLipschitz.add {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hF : IsLocalOneSidedQLipschitz Q F y) (hG : IsLocalOneSidedQLipschitz Q G y) :
    IsLocalOneSidedQLipschitz Q (F + G) y :=
  IsLocalOneSidedQLipschitzOn.add hF hG

/-- Subadditivity of `localQLogLipschitzOn` on `Ω` when `∃ x ∈ Ω, x ≠ y`. -/
theorem localQLogLipschitzOn_add_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) {Ω : Set (n → ℝ)}
    {F G : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hex : ∃ x ∈ Ω, x ≠ y)
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) (hG : IsLocalOneSidedQLipschitzOn Q Ω G y) :
    localQLogLipschitzOn Q Ω (F + G) y ≤
      localQLogLipschitzOn Q Ω F y + localQLogLipschitzOn Q Ω G y :=
  ((hF.add hG).localQLogLipschitzOn_le_iff hQ hex).mpr fun x hx ↦ by
    rw [show (F + G) x - (F + G) y = (F x - F y) + (G x - G y) by simp only [Pi.add_apply]; abel,
      qInner_add_right, add_mul]
    exact add_le_add (hF.qInner_sub_le_localQLogLipschitzOn hQ x hx)
      (hG.qInner_sub_le_localQLogLipschitzOn hQ x hx)

/-- Subadditivity of `localQLogLipschitz` on a nonempty index type. -/
theorem localQLogLipschitz_add_le [Nonempty n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F G : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y)
    (hG : IsLocalOneSidedQLipschitz Q G y) :
    localQLogLipschitz Q (F + G) y ≤ localQLogLipschitz Q F y + localQLogLipschitz Q G y :=
  let ⟨x₀, hne₀⟩ := exists_ne_self y
  localQLogLipschitzOn_add_le hQ ⟨x₀, mem_univ x₀, hne₀⟩ hF hG

/-- Nonnegative scalar closure of `Matrix.IsLocalOneSidedQLipschitzOn`. -/
theorem IsLocalOneSidedQLipschitzOn.smul_of_nonneg {Q : Matrix n n ℝ} {Ω : Set (n → ℝ)}
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) :
    IsLocalOneSidedQLipschitzOn Q Ω (fun x ↦ c • F x) y := by
  obtain ⟨M, hM⟩ := hF
  exact ⟨c * M, fun x hx ↦ by
    rw [← smul_sub, qInner_smul_right, mul_assoc]; exact mul_le_mul_of_nonneg_left (hM x hx) hc⟩

/-- Nonnegative scalar closure of `Matrix.IsLocalOneSidedQLipschitz`. -/
theorem IsLocalOneSidedQLipschitz.smul_of_nonneg {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    {y : n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : IsLocalOneSidedQLipschitz Q F y) :
    IsLocalOneSidedQLipschitz Q (fun x ↦ c • F x) y :=
  IsLocalOneSidedQLipschitzOn.smul_of_nonneg hc hF

/-- Positive scalar homogeneity of `localQLogLipschitzOn`: for `0 ≤ c` and `Q.PosDef`,
$m_Q^\Omega[c F](y) = c\, m_Q^\Omega[F](y)$. -/
theorem localQLogLipschitzOn_smul_of_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) {c : ℝ} (hc : 0 ≤ c) :
    localQLogLipschitzOn Q Ω (fun x ↦ c • F x) y = c * localQLogLipschitzOn Q Ω F y := by
  by_cases hex : ∃ x ∈ Ω, x ≠ y
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨x₀, hx₀, hne₀⟩ := hex; rw [zero_mul]
      exact le_antisymm
        (((hF.smul_of_nonneg le_rfl).localQLogLipschitzOn_le_iff hQ ⟨x₀, hx₀, hne₀⟩).mpr
          fun _ _ ↦ by simp)
        (le_csSup ((hF.smul_of_nonneg le_rfl).bddAbove_quotientSet hQ) ⟨x₀, hx₀, hne₀, by simp⟩)
    · refine le_antisymm
        (((hF.smul_of_nonneg hc).localQLogLipschitzOn_le_iff hQ hex).mpr fun x hx ↦ by
          rw [← smul_sub, qInner_smul_right, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hF.qInner_sub_le_localQLogLipschitzOn hQ x hx) hc)
        ((le_div_iff₀' hc_pos).mp <| (hF.localQLogLipschitzOn_le_iff hQ hex).mpr fun x hx ↦ ?_)
      have h := (hF.smul_of_nonneg hc).qInner_sub_le_localQLogLipschitzOn hQ x hx
      rw [← smul_sub, qInner_smul_right] at h
      have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc)
      rwa [inv_mul_cancel_left₀ hc_pos.ne', ← mul_assoc, inv_mul_eq_div] at h'
  · have hemp (G : (n → ℝ) → (n → ℝ)) : {d : ℝ | ∃ x ∈ Ω, x ≠ y ∧
        d = qInner Q (x - y) (G x - G y) / qNormSq Q (x - y)} = ∅ := by
      ext d; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, hxy, _⟩; exact hex ⟨x, hx, hxy⟩
    rw [localQLogLipschitzOn_def, localQLogLipschitzOn_def, hemp _, hemp _, Real.sSup_empty,
      mul_zero]

/-- Positive scalar homogeneity of `localQLogLipschitz`: for `0 ≤ c` and `Q.PosDef`,
$m_Q[c F](y) = c\, m_Q[F](y)$. -/
theorem localQLogLipschitz_smul_of_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y)
    {c : ℝ} (hc : 0 ≤ c) :
    localQLogLipschitz Q (fun x ↦ c • F x) y = c * localQLogLipschitz Q F y :=
  localQLogLipschitzOn_smul_of_nonneg hQ hF hc

/-- Affine-shift identity for `localQLogLipschitzOn`: when `∃ x ∈ Ω, x ≠ y`,
$m_Q^\Omega[F + c\,\mathrm{id} + b](y) = m_Q^\Omega[F](y) + c$. -/
theorem localQLogLipschitzOn_add_smul_id_add_const {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hex : ∃ x ∈ Ω, x ≠ y)
    (hF : IsLocalOneSidedQLipschitzOn Q Ω F y) (c : ℝ) (b : n → ℝ) :
    localQLogLipschitzOn Q Ω (fun x ↦ F x + c • x + b) y = localQLogLipschitzOn Q Ω F y + c := by
  have hsplit : ∀ x : n → ℝ, (F x + c • x + b) - (F y + c • y + b) =
      (F x - F y) + c • (x - y) := fun x ↦ by rw [smul_sub]; abel
  have hshift : IsLocalOneSidedQLipschitzOn Q Ω (fun x ↦ F x + c • x + b) y :=
    let ⟨M, hM⟩ := hF
    ⟨M + c, fun x hx ↦ by
      rw [hsplit x, qInner_add_right, qInner_smul_right, ← qNormSq_def, add_mul]
      linarith [hM x hx]⟩
  exact le_antisymm
    ((hshift.localQLogLipschitzOn_le_iff hQ hex).mpr fun x hx ↦ by
      rw [hsplit x, qInner_add_right, qInner_smul_right, ← qNormSq_def, add_mul]
      linarith [hF.qInner_sub_le_localQLogLipschitzOn hQ x hx])
    (le_sub_iff_add_le.mp <| (hF.localQLogLipschitzOn_le_iff hQ hex).mpr fun x hx ↦ by
      have h := hshift.qInner_sub_le_localQLogLipschitzOn hQ x hx
      rw [hsplit x, qInner_add_right, qInner_smul_right, ← qNormSq_def] at h
      rw [sub_mul]; linarith)

/-- Affine-shift identity for `localQLogLipschitz` on a nonempty index type. -/
theorem localQLogLipschitz_add_smul_id_add_const [Nonempty n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (hF : IsLocalOneSidedQLipschitz Q F y)
    (c : ℝ) (b : n → ℝ) :
    localQLogLipschitz Q (fun x ↦ F x + c • x + b) y = localQLogLipschitz Q F y + c :=
  let ⟨x₀, hne₀⟩ := exists_ne_self y
  localQLogLipschitzOn_add_smul_id_add_const hQ ⟨x₀, mem_univ x₀, hne₀⟩ hF c b

end LocalQLogLipschitz

/-! ### 2. Matrix $Q$-Logarithmic Norm, Congruence Eigenvalues, and Fréchet Linearization -/

section MatrixQLogNorm

variable {n : Type*} [Fintype n]

/-- The weighted matrix $Q$-logarithmic norm (matrix measure) of `A : Matrix n n ℝ`:
$\mu_Q(A) = \sup_{v \ne 0} \langle v, A v \rangle_Q / \|v\|_Q^2$. -/
noncomputable def matrixQLogNorm (Q A : Matrix n n ℝ) : ℝ :=
  sSup {c : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ c = qInner Q v (A.mulVec v) / qNormSq Q v}

/-- Unfolded definition of `Matrix.matrixQLogNorm`. -/
theorem matrixQLogNorm_def (Q A : Matrix n n ℝ) :
    matrixQLogNorm Q A =
      sSup {c : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ c = qInner Q v (A.mulVec v) / qNormSq Q v} := by rfl

/-- Translation invariance: for every anchor `y : n → ℝ`, `localQLogLipschitz Q A.mulVec y`
coincides with `matrixQLogNorm Q A`. -/
theorem matrixQLogNorm_eq_localQLogLipschitz (Q A : Matrix n n ℝ) (y : n → ℝ) :
    matrixQLogNorm Q A = localQLogLipschitz Q A.mulVec y := by
  rw [matrixQLogNorm_def, localQLogLipschitz_eq_sSup]; congr 1; ext c
  refine ⟨fun ⟨v, hv, hc⟩ ↦ ⟨v + y, fun h ↦ hv (by simpa using congrArg (· - y) h), ?_⟩,
    fun ⟨x, hxy, hc⟩ ↦ ⟨x - y, sub_ne_zero.mpr hxy, by simpa only [← mulVec_sub] using hc⟩⟩
  simpa only [add_sub_cancel_right, ← mulVec_sub] using hc

/-- Agreement of `matrixQLogNorm Q A` with `qLogLipschitzConst Q A.mulVec`. -/
theorem matrixQLogNorm_eq_qLogLipschitzConst (Q A : Matrix n n ℝ) :
    matrixQLogNorm Q A = qLogLipschitzConst Q A.mulVec := by
  rw [matrixQLogNorm_def, qLogLipschitzConst_def]; congr 1; ext c
  exact ⟨fun ⟨v, hv, hc⟩ ↦ ⟨v, 0, hv, by simpa only [sub_zero, mulVec_zero] using hc⟩,
    fun ⟨u, v, huv, hc⟩ ↦ ⟨u - v, sub_ne_zero.mpr huv, by simpa only [← mulVec_sub] using hc⟩⟩

/-- Every linear vector field `A.mulVec` is locally one-sided $Q$-Lipschitz at `y` when
`Q.PosDef`. -/
theorem isLocalOneSidedQLipschitz_mulVec {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ)
    (y : n → ℝ) : IsLocalOneSidedQLipschitz Q A.mulVec y :=
  (isQLipschitz_mulVec hQ A).isLocalOneSidedQLipschitz hQ y

/-- Pointwise quadratic bound $\langle v, A v \rangle_Q \le \mu_Q(A)\, \|v\|_Q^2$ for `Q.PosDef`. -/
theorem qInner_mulVec_le_matrixQLogNorm {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ)
    (v : n → ℝ) : qInner Q v (A.mulVec v) ≤ matrixQLogNorm Q A * qNormSq Q v := by
  rw [matrixQLogNorm_eq_localQLogLipschitz Q A 0]
  simpa only [sub_zero, mulVec_zero] using
    (isLocalOneSidedQLipschitz_mulVec hQ A 0).qInner_sub_le_localQLogLipschitz hQ v

/-- Least-upper-bound characterization of `matrixQLogNorm Q A` on a nonempty index type. -/
theorem matrixQLogNorm_le_iff [Nonempty n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {A : Matrix n n ℝ} {M : ℝ} :
    matrixQLogNorm Q A ≤ M ↔ ∀ v : n → ℝ, qInner Q v (A.mulVec v) ≤ M * qNormSq Q v := by
  rw [matrixQLogNorm_eq_localQLogLipschitz Q A 0,
    (isLocalOneSidedQLipschitz_mulVec hQ A 0).localQLogLipschitz_le_iff hQ]
  simp only [sub_zero, mulVec_zero]

/-- Under a factorization `Q = C * Cᵀ`, `qNormSq Q v = (Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v)`. -/
theorem qNormSq_eq_dotProduct_transpose_mulVec {Q C : Matrix n n ℝ} (hQ : Q = C * Cᵀ)
    (v : n → ℝ) : qNormSq Q v = dotProduct (Cᵀ.mulVec v) (Cᵀ.mulVec v) := by
  rw [qNormSq_def, qInner_def, hQ, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

end MatrixQLogNorm

section SymmCongrSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `C` has invertible determinant and `Q = C * Cᵀ`, then `Q` is symmetric positive definite. -/
theorem posDef_of_isUnit_det_of_eq_mul_transpose {Q C : Matrix n n ℝ} (hC : IsUnit C.det)
    (hQ : Q = C * Cᵀ) : Q.PosDef := by
  have hCt : IsUnit Cᵀ := (Matrix.isUnit_iff_isUnit_det Cᵀ).mpr (by rwa [det_transpose])
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, ← hQ] using
    PosDef.conjTranspose_mul_self Cᵀ (Matrix.mulVec_injective_iff_isUnit.mpr hCt)

/-- The symmetrized similarity matrix
$S_C(A) = \frac{1}{2}(C^{\mathsf{T}} A C^{-\mathsf{T}} + C^{-1} A^{\mathsf{T}} C)$
associated with a weight factorization $Q = C C^{\mathsf{T}}$. -/
noncomputable def symmCongrPart (C A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (Cᵀ * A * Cᵀ⁻¹ + C⁻¹ * Aᵀ * C)

/-- Unfolded definition of `Matrix.symmCongrPart`. -/
theorem symmCongrPart_def (C A : Matrix n n ℝ) :
    symmCongrPart C A = (1 / 2 : ℝ) • (Cᵀ * A * Cᵀ⁻¹ + C⁻¹ * Aᵀ * C) := by rfl

private lemma transpose_transpose_mul_inv (C A : Matrix n n ℝ) :
    (Cᵀ * A * Cᵀ⁻¹)ᵀ = C⁻¹ * Aᵀ * C := by
  rw [transpose_mul, transpose_mul, ← transpose_nonsing_inv, transpose_transpose,
    transpose_transpose, Matrix.mul_assoc]

/-- `symmCongrPart C A` is always a symmetric real matrix. -/
theorem isSymm_symmCongrPart (C A : Matrix n n ℝ) : (symmCongrPart C A).IsSymm := by
  rw [IsSymm, symmCongrPart_def, transpose_smul, transpose_add, transpose_transpose_mul_inv]
  rw [show (C⁻¹ * Aᵀ * C)ᵀ = Cᵀ * A * Cᵀ⁻¹ by
    rw [← transpose_transpose_mul_inv C A, transpose_transpose], add_comm]

/-- `symmCongrPart C A` is Hermitian over `ℝ`. -/
theorem isHermitian_symmCongrPart (C A : Matrix n n ℝ) : (symmCongrPart C A).IsHermitian := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    (isSymm_symmCongrPart C A).eq

/-- **Quadratic congruence identity**: when `IsUnit C.det` and `Q = C * Cᵀ`, setting
`w = Cᵀ *ᵥ v` transforms `qInner Q v (A *ᵥ v)` into `w ⬝ᵥ (symmCongrPart C A) *ᵥ w`. -/
theorem qInner_mulVec_eq_dotProduct_symmCongrPart {Q A C : Matrix n n ℝ} (hC : IsUnit C.det)
    (hQ : Q = C * Cᵀ) (v : n → ℝ) :
    qInner Q v (A.mulVec v) =
      dotProduct (Cᵀ.mulVec v) ((symmCongrPart C A).mulVec (Cᵀ.mulVec v)) := by
  set w : n → ℝ := Cᵀ.mulVec v
  set B : Matrix n n ℝ := Cᵀ * A * Cᵀ⁻¹
  have hCt_det : IsUnit Cᵀ.det := by rwa [det_transpose]
  have hBw : B *ᵥ w = Cᵀ *ᵥ (A *ᵥ v) := by
    dsimp only [B, w]
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul Cᵀ hCt_det, Matrix.mul_one,
      ← mulVec_mulVec]
  have hquad_tr : w ⬝ᵥ Bᵀ *ᵥ w = w ⬝ᵥ B *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rw [qInner_def, hQ, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  change w ⬝ᵥ (Cᵀ *ᵥ (A *ᵥ v)) = w ⬝ᵥ (symmCongrPart C A *ᵥ w)
  rw [← hBw, symmCongrPart_def, ← transpose_transpose_mul_inv C A, smul_mulVec, add_mulVec,
    dotProduct_smul, dotProduct_add, hquad_tr, smul_eq_mul]; ring

/-- **Spectral identity for the weighted matrix logarithmic norm**: for `[Nonempty n]`, invertible
factor `C`, and `Q = C * Cᵀ`, `matrixQLogNorm Q A` equals the maximum eigenvalue of
`symmCongrPart C A`. -/
theorem matrixQLogNorm_eq_sup'_eigenvalues_symmCongrPart [Nonempty n] {Q A C : Matrix n n ℝ}
    (hC : IsUnit C.det) (hQ : Q = C * Cᵀ) :
    matrixQLogNorm Q A =
      Finset.univ.sup' Finset.univ_nonempty
        (IsHermitian.eigenvalues (isHermitian_symmCongrPart C A)) := by
  have hQpos : Q.PosDef := posDef_of_isUnit_det_of_eq_mul_transpose hC hQ
  have hCt_det : IsUnit Cᵀ.det := by rwa [det_transpose]
  set S : Matrix n n ℝ := symmCongrPart C A
  set hS : S.IsHermitian := isHermitian_symmCongrPart C A
  refine le_antisymm ((matrixQLogNorm_le_iff hQpos).mpr fun v ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty hS.eigenvalues fun i _ ↦ ?_)
  · set w : n → ℝ := Cᵀ.mulVec v
    rw [qInner_mulVec_eq_dotProduct_symmCongrPart hC hQ v,
      qNormSq_eq_dotProduct_transpose_mulVec hQ v]
    let wLp : EuclideanSpace ℝ n := WithLp.toLp 2 w
    have hinner : w ⬝ᵥ S *ᵥ w = ⟪wLp, S.toEuclideanLin wLp⟫_ℝ := by
      simpa only [toEuclideanCLM_apply] using (inner_toEuclideanCLM S wLp wLp).symm
    have hnorm : w ⬝ᵥ w = ‖wLp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    have heig_le : hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
        Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
      have h0 : hS.eigenvalues
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩) =
          hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      rw [← h0]
      exact Finset.le_sup' hS.eigenvalues (Finset.mem_univ _)
    change w ⬝ᵥ S *ᵥ w ≤ Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues * (w ⬝ᵥ w)
    rw [hinner, hnorm]
    exact (hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq wLp).trans
      (mul_le_mul_of_nonneg_right heig_le (sq_nonneg _))
  · let uLp : EuclideanSpace ℝ n := hS.eigenvectorBasis i
    let u : n → ℝ := uLp.ofLp
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h2 : ⟪uLp, uLp⟫_ℝ = ‖uLp‖ ^ 2 := real_inner_self_eq_norm_sq uLp
      rw [hS.eigenvectorBasis.orthonormal.1 i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at h2
      exact h2
    let v : n → ℝ := Cᵀ⁻¹ *ᵥ u
    have hCtv : Cᵀ.mulVec v = u := by
      dsimp only [v]; rw [mulVec_mulVec, mul_nonsing_inv Cᵀ hCt_det, one_mulVec]
    have hq_v : qNormSq Q v = 1 := by
      rw [qNormSq_eq_dotProduct_transpose_mulVec hQ v, hCtv, hu_norm]
    have hin_v : qInner Q v (A.mulVec v) = hS.eigenvalues i := by
      rw [qInner_mulVec_eq_dotProduct_symmCongrPart hC hQ v, hCtv,
        hS.mulVec_eigenvectorBasis i, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    have hle := qInner_mulVec_le_matrixQLogNorm hQpos A v
    rwa [hin_v, hq_v, mul_one] at hle

end SymmCongrSpectrum

section FrechetLinearization

variable {n : Type*} [Fintype n]

/-- **Quantitative Fréchet difference-quotient approximation**: if `Q.PosDef` and
$\|F(x) - F(y) - A(x - y)\|_Q \le K \|x - y\|_Q^2$, then for `x ≠ y` the nonlinear and linearized
one-sided Rayleigh quotients differ by at most $K \|x - y\|_Q$. -/
theorem abs_qInner_sub_div_qNormSq_sub_le {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} {A : Matrix n n ℝ} {x y : n → ℝ} {K : ℝ} (hxy : x ≠ y)
    (htaylor : qNorm Q (F x - F y - A.mulVec (x - y)) ≤ K * qNorm Q (x - y) ^ 2) :
    |qInner Q (x - y) (F x - F y) / qNormSq Q (x - y) -
        qInner Q (x - y) (A.mulVec (x - y)) / qNormSq Q (x - y)| ≤
      K * qNorm Q (x - y) := by
  set v : n → ℝ := x - y
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy
  have hv2_pos : 0 < qNormSq Q v := qNormSq_pos hQ hv_ne
  rw [← sub_div, ← qInner_sub_right, abs_div, abs_of_pos hv2_pos, div_le_iff₀ hv2_pos]
  calc |qInner Q v (F x - F y - A.mulVec v)|
      ≤ qNorm Q v * qNorm Q (F x - F y - A.mulVec v) :=
        abs_qInner_le_qNorm_mul_qNorm hQ.posSemidef _ _
    _ ≤ qNorm Q v * (K * qNorm Q v ^ 2) :=
        mul_le_mul_of_nonneg_left htaylor (qNorm_nonneg Q v)
    _ = K * qNorm Q v * qNormSq Q v := by rw [qNorm_sq hQ.posSemidef]; ring

/-- **Quantitative Fréchet Taylor one-sided bound on a $Q$-ball**: if `Q.PosDef`,
$\|F(x) - F(y) - A(x - y)\|_Q \le K \|x - y\|_Q^2$, and $\|x - y\|_Q \le R$, then
$\langle x - y, F(x) - F(y) \rangle_Q \le (\mu_Q(A) + K R)\, \|x - y\|_Q^2$. -/
theorem qInner_sub_le_matrixQLogNorm_add_mul_of_qNorm_le {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {F : (n → ℝ) → (n → ℝ)} {A : Matrix n n ℝ} {x y : n → ℝ} {K R : ℝ}
    (htaylor : qNorm Q (F x - F y - A.mulVec (x - y)) ≤ K * qNorm Q (x - y) ^ 2)
    (hR : qNorm Q (x - y) ≤ R) :
    qInner Q (x - y) (F x - F y) ≤ (matrixQLogNorm Q A + K * R) * qNormSq Q (x - y) := by
  by_cases hxy : x = y
  · simp [hxy]
  · set v : n → ℝ := x - y
    have hv_pos : 0 < qNorm Q v := qNorm_pos hQ (sub_ne_zero.mpr hxy)
    have hK_nn : 0 ≤ K :=
      nonneg_of_mul_nonneg_left ((qNorm_nonneg Q _).trans htaylor) (sq_pos_of_pos hv_pos)
    have hrem : qInner Q v (F x - F y - A.mulVec v) ≤ K * R * qNormSq Q v := by
      calc qInner Q v (F x - F y - A.mulVec v)
          ≤ |qInner Q v (F x - F y - A.mulVec v)| := le_abs_self _
        _ ≤ qNorm Q v * qNorm Q (F x - F y - A.mulVec v) :=
            abs_qInner_le_qNorm_mul_qNorm hQ.posSemidef _ _
        _ ≤ qNorm Q v * (K * qNorm Q v ^ 2) := mul_le_mul_of_nonneg_left htaylor hv_pos.le
        _ = (K * qNorm Q v) * qNormSq Q v := by rw [qNorm_sq hQ.posSemidef]; ring
        _ ≤ (K * R) * qNormSq Q v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hK_nn)
              (qNormSq_nonneg hQ.posSemidef v)
    rw [show F x - F y = A.mulVec v + (F x - F y - A.mulVec v) by abel, qInner_add_right, add_mul]
    exact add_le_add (qInner_mulVec_le_matrixQLogNorm hQ A v) hrem

/-- Quadratic Fréchet Taylor control on a bounded domain `Ω` implies
`IsLocalOneSidedQLipschitzOn Q Ω F y`. -/
theorem isLocalOneSidedQLipschitzOn_of_qNorm_sub_mulVec_le {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {A : Matrix n n ℝ} {y : n → ℝ} {K R : ℝ}
    (htaylor : ∀ x ∈ Ω, qNorm Q (F x - F y - A.mulVec (x - y)) ≤ K * qNorm Q (x - y) ^ 2)
    (hR : ∀ x ∈ Ω, qNorm Q (x - y) ≤ R) : IsLocalOneSidedQLipschitzOn Q Ω F y :=
  ⟨matrixQLogNorm Q A + K * R, fun x hx ↦
    qInner_sub_le_matrixQLogNorm_add_mul_of_qNorm_le hQ (htaylor x hx) (hR x hx)⟩

/-- **Local $Q$-logarithmic Lipschitz bound from Fréchet linearization**: on any `Ω` in the
$Q$-ball of radius `R` around `y` with `∃ x ∈ Ω, x ≠ y`, quadratic Taylor remainder `K` yields
$m_Q^\Omega[F](y) \le \mu_Q(A) + K R$. -/
theorem localQLogLipschitzOn_le_matrixQLogNorm_add_mul {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {Ω : Set (n → ℝ)} {F : (n → ℝ) → (n → ℝ)} {A : Matrix n n ℝ} {y : n → ℝ} {K R : ℝ}
    (hex : ∃ x ∈ Ω, x ≠ y)
    (htaylor : ∀ x ∈ Ω, qNorm Q (F x - F y - A.mulVec (x - y)) ≤ K * qNorm Q (x - y) ^ 2)
    (hR : ∀ x ∈ Ω, qNorm Q (x - y) ≤ R) :
    localQLogLipschitzOn Q Ω F y ≤ matrixQLogNorm Q A + K * R :=
  ((isLocalOneSidedQLipschitzOn_of_qNorm_sub_mulVec_le hQ htaylor hR).localQLogLipschitzOn_le_iff
    hQ hex).mpr fun x hx ↦
      qInner_sub_le_matrixQLogNorm_add_mul_of_qNorm_le hQ (htaylor x hx) (hR x hx)

end FrechetLinearization

/-! ### 3. Time-Dependent Signed-$L^1$ $Q$-Norm Differential Grönwall Inequality -/

section CaratheodoryGronwall

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert j s hjs ih =>
      exact ((hf j (Finset.mem_insert_self j s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
          fun _ _ ↦ by simp only [Finset.sum_insert hjs]

private lemma ac_pi_apply {n : Type*} [Fintype n] {x : ℝ → n → ℝ} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b) (i : n) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b := by
  have hlip : LipschitzWith 1 (fun u : n → ℝ ↦ u i) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul]; exact dist_le_pi_dist u v i
  exact hlip.comp_absolutelyContinuousOnInterval hx

private lemma ac_qNormSq {n : Type*} [Fintype n] (Q : Matrix n n ℝ) {d : ℝ → n → ℝ} {a b : ℝ}
    (hd : ∀ i : n, AbsolutelyContinuousOnInterval (fun t ↦ d t i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ qNormSq Q (d t)) a b := by
  have hsum : (fun t ↦ qNormSq Q (d t)) =
      fun t ↦ ∑ i : n, ∑ j : n, Q i j * (d t i * d t j) := by
    ext t; simp only [qNormSq_def, qInner_def, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  exact ac_finset_sum Finset.univ fun i _ ↦
    ac_finset_sum Finset.univ fun j _ ↦ ((hd i).fun_mul (hd j)).const_mul (Q i j)

private lemma hasDerivAt_sqrt_qNormSq_add_sq_of_posSemidef {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {d : ℝ → n → ℝ} {v : n → ℝ} {r : ℝ}
    (hd : HasDerivAt d v r) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun s ↦ Real.sqrt (qNormSq Q (d s) + δ ^ 2))
      (qInner Q (d r) v / Real.sqrt (qNormSq Q (d r) + δ ^ 2)) r := by
  have hQsymm : Qᵀ = Q := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.1
  have hsq : HasDerivAt (fun s ↦ qNormSq Q (d s) + δ ^ 2) (2 * qInner Q (d r) v) r := by
    have hmul := ((Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hd
      (Dynamics.hasFDerivAt_quadraticForm hQsymm (d r))).const_mul (2 : ℝ)).add_const (δ ^ 2)
    have hfun : (fun s ↦ 2 * ((1 / 2 : ℝ) * (d s ⬝ᵥ Q *ᵥ d s)) + δ ^ 2) =
        fun s ↦ qNormSq Q (d s) + δ ^ 2 := by ext s; rw [qNormSq_def, qInner_def]; ring
    have hder : 2 * ((Q *ᵥ d r) ⬝ᵥ v) = 2 * qInner Q (d r) v := by
      rw [qInner_def, dotProduct_mulVec, ← mulVec_transpose, hQsymm]
    rwa [hfun, hder] at hmul
  have hpos : 0 < qNormSq Q (d r) + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (qNormSq_nonneg hQ (d r)) (sq_pos_of_pos hδ)
  have hsqrt := hsq.sqrt hpos.ne'
  rwa [mul_div_mul_left _ _ two_ne_zero] at hsqrt

private lemma integrableOn_mul_continuousOn_Icc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Signed-$L^1$ Carathéodory $Q$-norm differential Grönwall inequality**:
for `Q.PosDef`, `a ≤ b`, coordinatewise absolutely continuous `d : ℝ → n → ℝ` on `[a, b]`,
`α ∈ L¹([a, b])` nonnegative a.e., and arbitrary-sign `β ∈ L¹([a, b])` satisfying
$\langle d(t), d'(t) \rangle_Q \le \beta(t) \|d(t)\|_Q^2 + \alpha(t) \|d(t)\|_Q$ for a.e.
$t \in [a, b]$, every $t \in [a, b]$ satisfies
$$\|d(t)\|_Q \le \|d(a)\|_Q \exp\!\left(\int_a^t \beta(\tau)\,d\tau\right) +
\int_a^t \alpha(s) \exp\!\left(\int_s^t \beta(\tau)\,d\tau\right)\,ds.$$ -/
theorem qNorm_le_add_integral_exp_of_ae_qInner_deriv_le {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : ℝ} (hab : a ≤ b) {d : ℝ → n → ℝ} {α β : ℝ → ℝ}
    (hd_ac : ∀ i : n, AbsolutelyContinuousOnInterval (fun t ↦ d t i) a b)
    (hα_int : IntegrableOn α (Icc a b))
    (hα_nonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ α t)
    (hβ_int : IntegrableOn β (Icc a b))
    (hineq : ∀ᵐ t ∂volume.restrict (Icc a b),
      qInner Q (d t) (fun i ↦ deriv (fun s ↦ d s i) t) ≤
        β t * qNormSq Q (d t) + α t * qNorm Q (d t)) :
    ∀ t ∈ Icc a b,
      qNorm Q (d t) ≤
        qNorm Q (d a) * Real.exp (∫ τ in a..t, β τ) +
          ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := by
  intro t ht
  have hβ_i : IntervalIntegrable β volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hβ_int
  let B : ℝ → ℝ := fun r ↦ ∫ τ in a..r, β τ
  have hB_ac : AbsolutelyContinuousOnInterval B a b :=
    hβ_i.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hexp_negB_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-B r)) a b :=
    hB_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hexp_negB_cont : ContinuousOn (fun r ↦ Real.exp (-B r)) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hexp_negB_ac.continuousOn
  have hsub_at : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have huIcc_sub : uIcc a t ⊆ uIcc a b := by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub_at
  have hα_exp_i : IntervalIntegrable (fun s ↦ α s * Real.exp (-B s)) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_continuousOn_Icc hα_int hexp_negB_cont).mono_set hsub_at)
  have hβabs_exp_i : IntervalIntegrable (fun s ↦ |β s| * Real.exp (-B s)) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_continuousOn_Icc hβ_int.norm hexp_negB_cont).mono_set hsub_at)
  have hB_diff : ∀ s ∈ uIcc a t, (∫ τ in s..t, β τ) = B t - B s := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have h1 := hβ_i.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right (hs.2.trans ht.2))
    have h2 := hβ_i.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp only [B]; linarith
  have hint_α_eq : (∫ s in a..t, α s * Real.exp (-B s)) * Real.exp (B t) =
      ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hB_diff s hs, mul_assoc, ← Real.exp_add, show -B s + B t = B t - B s by ring]
  have hd_ae : ∀ᵐ r : ℝ, r ∈ uIcc a b →
      HasDerivAt d (fun i ↦ deriv (fun s ↦ d s i) r) r := by
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (hd_ac i).ae_differentiableAt] with r hr hm
    exact hasDerivAt_pi.mpr fun i ↦ (hr i hm).hasDerivAt
  have hq_ac : AbsolutelyContinuousOnInterval (fun r ↦ qNormSq Q (d r)) a b := ac_qNormSq Q hd_ac
  set J : ℝ := ∫ s in a..t, |β s| * Real.exp (-B s)
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  set C : ℝ := (1 + J) * Real.exp (B t)
  have hC_pos : 0 < C := mul_pos (by linarith) (Real.exp_pos _)
  have hreg : ∀ δ : ℝ, 0 < δ → qNorm Q (d t) ≤ qNorm Q (d a) * Real.exp (B t) +
      (∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ)) + δ * C := fun δ hδ ↦ by
    let q : ℝ → ℝ := fun r ↦ qNormSq Q (d r) + δ ^ 2
    let ψ : ℝ → ℝ := fun r ↦ Real.sqrt (q r)
    let Φ : ℝ → ℝ := fun r ↦ ψ r * Real.exp (-B r)
    have hq_pos : ∀ r : ℝ, 0 < q r := fun r ↦
      add_pos_of_nonneg_of_pos (qNormSq_nonneg hQ.posSemidef (d r)) (sq_pos_of_pos hδ)
    have hq_d_ac : AbsolutelyContinuousOnInterval q a b :=
      hq_ac.fun_add (LipschitzWith.const (δ ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
      hq_d_ac.comp_of_contDiffAt fun _ ⟨r, _, hqr⟩ ↦ hqr ▸ Real.contDiffAt_sqrt (hq_pos r).ne'
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
      (hψ_ac.fun_mul hexp_negB_ac).mono huIcc_sub
    have hdΦ_le : ∀ᵐ r ∂volume.restrict (Icc a t),
        deriv Φ r ≤ α r * Real.exp (-B r) + δ * (|β r| * Real.exp (-B r)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hd_ae, hβ_i.ae_hasDerivAt_integral,
        (ae_restrict_iff' measurableSet_Icc).mp hα_nonneg,
        (ae_restrict_iff' measurableSet_Icc).mp hineq] with r hdr hBr hαr hineqr hrt
      have hrb : r ∈ Icc a b := hsub_at hrt
      have hru : r ∈ uIcc a b := uIcc_of_le hab ▸ hrb
      have hdψ : HasDerivAt ψ (qInner Q (d r) (fun i ↦ deriv (fun s ↦ d s i) r) / ψ r) r :=
        hasDerivAt_sqrt_qNormSq_add_sq_of_posSemidef hQ.posSemidef (hdr hru) hδ
      have hdexp : HasDerivAt (fun s ↦ Real.exp (-B s)) (-β r * Real.exp (-B r)) r :=
        ((hBr hru a left_mem_uIcc).neg.exp).congr_deriv (by simp only [B, Pi.neg_apply]; ring)
      have hdΦ : HasDerivAt Φ
          ((qInner Q (d r) (fun i ↦ deriv (fun s ↦ d s i) r) / ψ r - β r * ψ r) *
            Real.exp (-B r)) r :=
        (hdψ.mul hdexp).congr_deriv (by ring)
      rw [hdΦ.deriv]
      have hδ_le_ψ : δ ≤ ψ r := by
        rw [← Real.sqrt_sq hδ.le]
        exact Real.sqrt_le_sqrt (by linarith [qNormSq_nonneg hQ.posSemidef (d r)])
      have hψ_pos : 0 < ψ r := lt_of_lt_of_le hδ hδ_le_ψ
      have hqnorm_le_ψ : qNorm Q (d r) ≤ ψ r := by
        rw [qNorm_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hψ_sq : ψ r ^ 2 = qNormSq Q (d r) + δ ^ 2 := Real.sq_sqrt (hq_pos r).le
      have hnum : qInner Q (d r) (fun i ↦ deriv (fun s ↦ d s i) r) - β r * ψ r ^ 2 ≤
          (α r + δ * |β r|) * ψ r := by
        have h1 : α r * qNorm Q (d r) ≤ α r * ψ r := mul_le_mul_of_nonneg_left hqnorm_le_ψ (hαr hrb)
        have h2 : -β r * δ ^ 2 ≤ δ * |β r| * ψ r :=
          ((mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg δ)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left hδ_le_ψ (mul_nonneg hδ.le (abs_nonneg _)))
        have hβ_sq : β r * ψ r ^ 2 = β r * qNormSq Q (d r) + β r * δ ^ 2 := by rw [hψ_sq]; ring
        linarith [hineqr hrb, hβ_sq]
      have hquot : qInner Q (d r) (fun i ↦ deriv (fun s ↦ d s i) r) / ψ r - β r * ψ r ≤
          α r + δ * |β r| := by
        have hcalc : (qInner Q (d r) (fun i ↦ deriv (fun s ↦ d s i) r) / ψ r - β r * ψ r) * ψ r =
            qInner Q (d r) (fun i ↦ deriv (fun s ↦ d s i) r) - β r * ψ r ^ 2 := by
          field_simp [hψ_pos.ne']
        exact le_of_mul_le_mul_right (by linarith) hψ_pos
      linarith [mul_le_mul_of_nonneg_right hquot (Real.exp_nonneg (-B r))]
    have hint_le : Φ t - Φ a ≤ (∫ r in a..t, α r * Real.exp (-B r)) + δ * J := by
      rw [← hΦ_ac.integral_deriv_eq_sub]
      have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
        hΦ_ac.intervalIntegrable_deriv (hα_exp_i.add (hβabs_exp_i.const_mul δ)) hdΦ_le
      rwa [intervalIntegral.integral_add hα_exp_i (hβabs_exp_i.const_mul δ),
        intervalIntegral.integral_const_mul] at hmono
    have hΦa : Φ a = ψ a := by simp [Φ, B]
    have hψa_le : ψ a ≤ qNorm Q (d a) + δ :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg (qNorm_nonneg Q _) hδ.le, by
        rw [add_sq, qNorm_sq hQ.posSemidef]; dsimp only [q]; nlinarith [qNorm_nonneg Q (d a)]⟩
    have hψt_ge : qNorm Q (d t) ≤ ψ t := by
      rw [qNorm_def]; exact Real.sqrt_le_sqrt (by dsimp only [q]; linarith [sq_nonneg δ])
    have hΦt_cancel : Φ t * Real.exp (B t) = ψ t := by
      dsimp only [Φ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hmul_Bt := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp hint_le)
      (Real.exp_nonneg (B t))
    rw [hΦt_cancel, hΦa, add_mul, add_mul, hint_α_eq] at hmul_Bt
    dsimp only [C]
    linarith [mul_le_mul_of_nonneg_right hψa_le (Real.exp_nonneg (B t))]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := hreg (ε / C) (div_pos hε hC_pos)
  rwa [div_mul_cancel₀ ε hC_pos.ne'] at h

/-- Homogeneous-initial-data specialization (`d a = 0`) of
`Matrix.qNorm_le_add_integral_exp_of_ae_qInner_deriv_le`. -/
theorem qNorm_le_integral_exp_of_ae_qInner_deriv_le {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : ℝ} (hab : a ≤ b) {d : ℝ → n → ℝ} {α β : ℝ → ℝ}
    (hda : d a = 0)
    (hd_ac : ∀ i : n, AbsolutelyContinuousOnInterval (fun t ↦ d t i) a b)
    (hα_int : IntegrableOn α (Icc a b))
    (hα_nonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ α t)
    (hβ_int : IntegrableOn β (Icc a b))
    (hineq : ∀ᵐ t ∂volume.restrict (Icc a b),
      qInner Q (d t) (fun i ↦ deriv (fun s ↦ d s i) t) ≤
        β t * qNormSq Q (d t) + α t * qNorm Q (d t)) :
    ∀ t ∈ Icc a b,
      qNorm Q (d t) ≤ ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := fun t ht ↦ by
  simpa only [hda, qNorm_zero, zero_mul, zero_add] using
    qNorm_le_add_integral_exp_of_ae_qInner_deriv_le hQ hab hd_ac hα_int hα_nonneg hβ_int hineq t ht

/-- **Perturbed Carathéodory trajectory error bound (general initial error)**:
for two absolutely continuous trajectories `x_hat, x_star : ℝ → n → ℝ` on `[a, b]` solving
`x_star' = F_star t x_star` a.e. and `x_hat' = F_hat t x_hat` a.e., if `x_star t ∈ Ω` on `[a, b]`,
`IsLocalOneSidedQLipschitzOn Q Ω (F_star t) (x_hat t)` holds a.e., the local logarithmic Lipschitz
rate `β t = localQLogLipschitzOn Q Ω (F_star t) (x_hat t)` is integrable on `[a, b]`, and
`qNorm Q (F_star t (x_hat t) - F_hat t (x_hat t)) ≤ α t` a.e. with `α ∈ L¹([a, b])`, then
$$\|\hat{x}(t) - x_\star(t)\|_Q \le \|\hat{x}(a) - x_\star(a)\|_Q
\exp\!\left(\int_a^t \beta(\tau)\,d\tau\right) +
\int_a^t \alpha(s) \exp\!\left(\int_s^t \beta(\tau)\,d\tau\right)\,ds.$$ -/
theorem qNorm_sub_le_add_integral_exp_of_localQLogLipschitzOn {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : ℝ} (hab : a ≤ b) {Ω : Set (n → ℝ)}
    {F_star F_hat : ℝ → (n → ℝ) → (n → ℝ)} {x_hat x_star : ℝ → n → ℝ} {α : ℝ → ℝ}
    (hx_hat_ac : AbsolutelyContinuousOnInterval x_hat a b)
    (hx_star_ac : AbsolutelyContinuousOnInterval x_star a b)
    (hx_star_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x_star (F_star t (x_star t)) t)
    (hx_hat_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x_hat (F_hat t (x_hat t)) t)
    (hx_star_mem : ∀ t ∈ Icc a b, x_star t ∈ Ω)
    (hF_loc : ∀ᵐ t ∂volume.restrict (Icc a b),
      IsLocalOneSidedQLipschitzOn Q Ω (F_star t) (x_hat t))
    (hβ_int : IntegrableOn (fun t ↦ localQLogLipschitzOn Q Ω (F_star t) (x_hat t)) (Icc a b))
    (hα_int : IntegrableOn α (Icc a b))
    (hres : ∀ᵐ t ∂volume.restrict (Icc a b),
      qNorm Q (F_star t (x_hat t) - F_hat t (x_hat t)) ≤ α t) :
    ∀ t ∈ Icc a b,
      qNorm Q (x_hat t - x_star t) ≤
        qNorm Q (x_hat a - x_star a) *
            Real.exp (∫ τ in a..t, localQLogLipschitzOn Q Ω (F_star τ) (x_hat τ)) +
          ∫ s in a..t, α s *
            Real.exp (∫ τ in s..t, localQLogLipschitzOn Q Ω (F_star τ) (x_hat τ)) := by
  let d : ℝ → n → ℝ := fun t ↦ x_hat t - x_star t
  have hd_ac : ∀ i : n, AbsolutelyContinuousOnInterval (fun t ↦ d t i) a b := fun i ↦
    (ac_pi_apply hx_hat_ac i).fun_sub (ac_pi_apply hx_star_ac i)
  have hα_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ α t := by
    filter_upwards [hres] with t ht; exact (qNorm_nonneg Q _).trans ht
  refine qNorm_le_add_integral_exp_of_ae_qInner_deriv_le hQ hab hd_ac hα_int hα_nn hβ_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_star_deriv, hx_hat_deriv, hF_loc,
    hres] with t ht hstar hhat hloc hrest
  have hder_eq : (fun i : n ↦ deriv (fun s ↦ d s i) t) =
      F_hat t (x_hat t) - F_star t (x_star t) :=
    funext fun i ↦ (hasDerivAt_pi.mp (hhat.sub hstar) i).deriv
  rw [hder_eq, show F_hat t (x_hat t) - F_star t (x_star t) =
      -(F_star t (x_star t) - F_star t (x_hat t)) -
        (F_star t (x_hat t) - F_hat t (x_hat t)) by abel, qInner_sub_right]
  have hterm1 : qInner Q (d t) (-(F_star t (x_star t) - F_star t (x_hat t))) ≤
      localQLogLipschitzOn Q Ω (F_star t) (x_hat t) * qNormSq Q (d t) := by
    rw [show d t = -(x_star t - x_hat t) by dsimp only [d]; abel,
      qInner_neg_left, qInner_neg_right, neg_neg, qNormSq_neg]
    exact hloc.qInner_sub_le_localQLogLipschitzOn hQ (x_star t) (hx_star_mem t ht)
  have hterm2 : -qInner Q (d t) (F_star t (x_hat t) - F_hat t (x_hat t)) ≤
      α t * qNorm Q (d t) := by
    calc -qInner Q (d t) (F_star t (x_hat t) - F_hat t (x_hat t))
        ≤ |qInner Q (d t) (F_star t (x_hat t) - F_hat t (x_hat t))| := neg_le_abs _
      _ ≤ qNorm Q (d t) * qNorm Q (F_star t (x_hat t) - F_hat t (x_hat t)) :=
          abs_qInner_le_qNorm_mul_qNorm hQ.posSemidef _ _
      _ ≤ qNorm Q (d t) * α t := mul_le_mul_of_nonneg_left hrest (qNorm_nonneg Q _)
      _ = α t * qNorm Q (d t) := mul_comm _ _
  linarith

/-- **Perturbed Carathéodory trajectory error bound (matching initial values)**:
when `x_hat a = x_star a`, the trajectory error is bounded on `[a, b]` by
$\int_a^t \alpha(s) \exp(\int_s^t \beta(\tau)\,d\tau)\,ds$. -/
theorem qNorm_sub_le_integral_exp_of_localQLogLipschitzOn {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : ℝ} (hab : a ≤ b) {Ω : Set (n → ℝ)}
    {F_star F_hat : ℝ → (n → ℝ) → (n → ℝ)} {x_hat x_star : ℝ → n → ℝ} {α : ℝ → ℝ}
    (hinit : x_hat a = x_star a)
    (hx_hat_ac : AbsolutelyContinuousOnInterval x_hat a b)
    (hx_star_ac : AbsolutelyContinuousOnInterval x_star a b)
    (hx_star_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x_star (F_star t (x_star t)) t)
    (hx_hat_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x_hat (F_hat t (x_hat t)) t)
    (hx_star_mem : ∀ t ∈ Icc a b, x_star t ∈ Ω)
    (hF_loc : ∀ᵐ t ∂volume.restrict (Icc a b),
      IsLocalOneSidedQLipschitzOn Q Ω (F_star t) (x_hat t))
    (hβ_int : IntegrableOn (fun t ↦ localQLogLipschitzOn Q Ω (F_star t) (x_hat t)) (Icc a b))
    (hα_int : IntegrableOn α (Icc a b))
    (hres : ∀ᵐ t ∂volume.restrict (Icc a b),
      qNorm Q (F_star t (x_hat t) - F_hat t (x_hat t)) ≤ α t) :
    ∀ t ∈ Icc a b,
      qNorm Q (x_hat t - x_star t) ≤
        ∫ s in a..t, α s *
          Real.exp (∫ τ in s..t, localQLogLipschitzOn Q Ω (F_star τ) (x_hat τ)) := fun t ht ↦ by
  simpa only [hinit, sub_self, qNorm_zero, zero_mul, zero_add] using
    qNorm_sub_le_add_integral_exp_of_localQLogLipschitzOn hQ hab hx_hat_ac hx_star_ac
      hx_star_deriv hx_hat_deriv hx_star_mem hF_loc hβ_int hα_int hres t ht

end CaratheodoryGronwall

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- **Cubic dissipative witness separating local one-sided Lipschitzness from global Lipschitzness
on `Fin 2`**: the vector field $F(x) = (-x_0 - x_0^3, -2 x_1)$ is NOT globally `IsQLipschitz` for
$Q = I_2$, yet at $y = 0$ satisfies `IsLocalOneSidedQLipschitz` with strictly negative constant
`localQLogLipschitz 1 F 0 = -1 < 0`. -/
theorem cubic_localQLogLipschitz_neg_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-x 0 - x 0 ^ 3, -2 * x 1]
    ¬ IsQLipschitz Q F ∧ IsLocalOneSidedQLipschitz Q F 0 ∧
      localQLogLipschitz Q F 0 = -1 ∧ localQLogLipschitz Q F 0 < 0 := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-x 0 - x 0 ^ 3, -2 * x 1]
  have hQ : Q.PosDef := PosDef.one
  have hF0 : F 0 = 0 := by ext i; fin_cases i <;> simp [F]
  have hnot_lip : ¬ IsQLipschitz Q F := fun hlip ↦ by
    rw [isQLipschitz_iff] at hlip; obtain ⟨L, hFL⟩ := hlip
    rw [isQLipschitzWith_iff] at hFL; obtain ⟨hL0, hL⟩ := hFL
    have hbound := hL ![L + 1, 0] 0
    have hnorm1 : ∀ c : ℝ, 0 ≤ c → qNorm Q ![c, 0] = c := fun c hc ↦ by
      rw [qNorm_def, qNormSq_one, show dotProduct ![c, 0] ![c, 0] = c ^ 2 by
        simp [dotProduct, Fin.sum_univ_two]; ring, Real.sqrt_sq hc]
    have hnorm1_neg : ∀ c : ℝ, 0 ≤ c → qNorm Q ![-c, 0] = c := fun c hc ↦ by
      rw [qNorm_def, qNormSq_one, show dotProduct ![-c, 0] ![-c, 0] = c ^ 2 by
        simp [dotProduct, Fin.sum_univ_two]; ring, Real.sqrt_sq hc]
    rw [hF0, sub_zero, sub_zero, hnorm1 (L + 1) (by linarith),
      show F ![L + 1, 0] = ![-((L + 1) + (L + 1) ^ 3), 0] by ext i; fin_cases i <;> simp [F]; ring,
      hnorm1_neg ((L + 1) + (L + 1) ^ 3) (by positivity)] at hbound
    nlinarith [pow_nonneg (by linarith : 0 ≤ L) 3]
  have hpt : ∀ x : Fin 2 → ℝ, qInner Q (x - 0) (F x - F 0) ≤ (-1 : ℝ) * qNormSq Q (x - 0) := by
    intro x; rw [hF0, sub_zero, sub_zero, qInner_one, qNormSq_one]
    simp only [F, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 ^ 2), sq_nonneg (x 1)]
  have hloc : IsLocalOneSidedQLipschitz Q F 0 := isLocalOneSidedQLipschitz_iff.mpr ⟨-1, hpt⟩
  have hval : localQLogLipschitz Q F 0 = -1 := by
    refine le_antisymm ((hloc.localQLogLipschitz_le_iff hQ).mpr hpt)
      (le_of_forall_pos_le_add fun η hη ↦ ?_)
    let δ : ℝ := Real.sqrt η
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hη
    have hδ2 : δ ^ 2 = η := Real.sq_sqrt hη.le
    have hle := hloc.qInner_sub_le_localQLogLipschitz hQ ![δ, 0]
    rw [hF0, sub_zero, sub_zero, qInner_one, qNormSq_one] at hle
    simp only [F, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero] at hle
    have hmul : (-1 - δ ^ 2) * δ ^ 2 ≤ localQLogLipschitz Q F 0 * δ ^ 2 := by nlinarith
    linarith [le_of_mul_le_mul_right hmul (sq_pos_of_pos hδ_pos)]
  exact ⟨hnot_lip, hloc, hval, by linarith⟩

/-- **Negative non-tautology witness for `Matrix.IsLocalOneSidedQLipschitz` on `Fin 2`**:
the unstable cubic map $G(x) = (x_0^3, 0)$ is not locally one-sided Lipschitz on `Fin 2 → ℝ` at
anchor $y = 0$. -/
theorem not_isLocalOneSidedQLipschitz_cubic_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 ^ 3, 0]
    ¬ IsLocalOneSidedQLipschitz Q G 0 := by
  dsimp only; rintro ⟨M, hM⟩
  let c : ℝ := Real.sqrt (|M| + 1)
  have hc2_pos : 0 < |M| + 1 := by positivity
  have hc2 : c ^ 2 = |M| + 1 := Real.sq_sqrt hc2_pos.le
  have hle := hM ![c, 0] (mem_univ _)
  rw [sub_zero, qInner_one, qNormSq_one] at hle
  simp only [Pi.sub_apply, Pi.zero_apply, zero_pow (by positivity : 3 ≠ 0), sub_zero,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero] at hle
  have h4 : c * c ^ 3 = (|M| + 1) * (c * c) := by rw [show c * c ^ 3 = c ^ 2 * (c * c) by ring, hc2]
  have hcc_pos : 0 < c * c := by rw [← sq, hc2]; exact hc2_pos
  nlinarith [le_abs_self M]

/-- **Spectral congruence witness on `Fin 2`**: for the non-identity factor
$C = \mathrm{diag}(1, 2)$ with weight $Q = C C^{\mathsf{T}} = \mathrm{diag}(1, 4) \ne I_2$ and the
non-symmetric matrix $A = \begin{pmatrix} -1 & 8 \\ -2 & -2 \end{pmatrix}$,
`symmCongrPart C A = diag(-1, -2)`, both `matrixQLogNorm Q A` and the maximum eigenvalue of
`symmCongrPart C A` equal `-1 < 0`, while `0 < matrixQLogNorm 1 A`. -/
theorem matrixQLogNorm_symmCongrPart_witness_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 8
        else if i = 1 ∧ j = 0 then -2 else -2
    Q ≠ 1 ∧ IsUnit C.det ∧ Q = C * Cᵀ ∧ Q.PosDef ∧ ¬ A.IsSymm ∧
      symmCongrPart C A = Matrix.diagonal ![-1, -2] ∧
      matrixQLogNorm Q A =
        Finset.univ.sup' Finset.univ_nonempty
          (IsHermitian.eigenvalues (isHermitian_symmCongrPart C A)) ∧
      matrixQLogNorm Q A = -1 ∧ 0 < matrixQLogNorm 1 A := by
  dsimp only
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 8
      else if i = 1 ∧ j = 0 then -2 else -2
  have hQ_ne : Q ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h; simp [Q] at h11
  have hC_det : IsUnit C.det := by
    rw [isUnit_iff_ne_zero, det_diagonal, Fin.prod_univ_two]; norm_num [C]
  have hQ_eq : Q = C * Cᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, C, Matrix.mul_apply, Fin.sum_univ_two];
      norm_num
  have hQ_pd : Q.PosDef := posDef_of_isUnit_det_of_eq_mul_transpose hC_det hQ_eq
  have hA_nsymm : ¬ A.IsSymm := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.eq
    simp [A] at h01; norm_num at h01
  have hCinv : C⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] :=
    inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two])
  have hsymm_eq : symmCongrPart C A = Matrix.diagonal ![-1, -2] := by
    rw [symmCongrPart_def, diagonal_transpose ![1, 2], hCinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hspec := matrixQLogNorm_eq_sup'_eigenvalues_symmCongrPart (A := A) hC_det hQ_eq
  have hmu_eq : matrixQLogNorm Q A = -1 := by
    refine le_antisymm ((matrixQLogNorm_le_iff hQ_pd).mpr fun v ↦ ?_) ?_
    · rw [qInner_def, qNormSq_def, qInner_def]
      simp only [Q, A, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; nlinarith [sq_nonneg (v 1)]
    · have hle := qInner_mulVec_le_matrixQLogNorm hQ_pd A ![1, 0]
      have h1 : qInner Q ![1, 0] (A *ᵥ ![1, 0]) = -1 := by
        rw [qInner_def]; simp [Q, A, mulVec, dotProduct, Fin.sum_univ_two]
      have h2 : qNormSq Q ![1, 0] = 1 := by
        rw [qNormSq_def, qInner_def]; simp [Q, mulVec, dotProduct, Fin.sum_univ_two]
      rwa [h1, h2, mul_one] at hle
  have hmu1_pos : 0 < matrixQLogNorm 1 A := by
    have hle := qInner_mulVec_le_matrixQLogNorm PosDef.one A ![1, 1]
    have h1 : qInner 1 ![1, 1] (A *ᵥ ![1, 1]) = 3 := by
      rw [qInner_one]; simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have h2 : qNormSq 1 ![1, 1] = 2 := by
      rw [qNormSq_one]; simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [h1, h2] at hle; linarith
  exact ⟨hQ_ne, hC_det, hQ_eq, hQ_pd, hA_nsymm, hsymm_eq, hspec, hmu_eq, hmu1_pos⟩

end Witnesses

end Matrix

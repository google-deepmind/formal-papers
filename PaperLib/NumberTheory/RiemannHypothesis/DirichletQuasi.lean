module

public import PaperLib.NumberTheory.RiemannHypothesis.Quasi

import PaperLib.NumberTheory.LSeries.Uncompleted
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.LSeries.Quadratic.Character

/-!
# The Quasi-Riemann Hypothesis for Dirichlet $L$-Functions

This module formalizes the canonical open-conjecture predicates for the quasi-Riemann hypothesis
for individual complex Dirichlet characters (`DirichletCharacter.QuasiRiemannHypothesis`), for all
nonprincipal Dirichlet characters of a fixed modulus
(`DirichletCharacter.ModQuasiRiemannHypothesis`, denoted $\mathrm{QRH}[q, \sigma_0]$ in the
analytic number theory literature), and globally across all moduli and Dirichlet characters
(`GeneralizedQuasiRiemannHypothesis`, denoted $\mathrm{GQRH}(\sigma_0)$), together with their
monotonicity, eliminators, critical-strip symmetry bounds via the functional equation, equivalence
with the Riemann and Generalized Riemann Hypotheses at $\sigma_0 = 1/2$, holomorphy of the
logarithmic derivative $\frac{L'}{L}(s, \chi)$, level-change and inversion invariance,
unconditional positive base cases, and unconditional boundary-sharpness witnesses.

All open conjectures are stated purely as `Prop` predicates following Mathlib's `RiemannHypothesis`
pattern; every theorem in this file is proved unconditionally under standard Lean axioms.

## Main declarations

- `DirichletCharacter.QuasiRiemannHypothesis`,
  `DirichletCharacter.quasiRiemannHypothesis_def`,
  `DirichletCharacter.quasiRiemannHypothesis_iff`,
  `DirichletCharacter.quasiRiemannHypothesis_iff_of_ne_one`,
  `DirichletCharacter.ModQuasiRiemannHypothesis`,
  `DirichletCharacter.modQuasiRiemannHypothesis_def`,
  `DirichletCharacter.modQuasiRiemannHypothesis_iff`,
  `DirichletCharacter.modQuasiRiemannHypothesis_iff_forall_quasi`,
  `GeneralizedQuasiRiemannHypothesis`,
  `generalizedQuasiRiemannHypothesis_def`,
  `generalizedQuasiRiemannHypothesis_iff`:
  canonical open-conjecture predicates for a single character, for all nonprincipal characters
  modulo $q$, and globally across all moduli and characters.
- `DirichletCharacter.QuasiRiemannHypothesis.mono`,
  `DirichletCharacter.ModQuasiRiemannHypothesis.mono`,
  `DirichletCharacter.QuasiRiemannHypothesis.LFunction_ne_zero`,
  `DirichletCharacter.QuasiRiemannHypothesis.LFunction_ne_zero_of_ne_one`,
  `DirichletCharacter.ModQuasiRiemannHypothesis.LFunction_ne_zero`,
  `DirichletCharacter.ModQuasiRiemannHypothesis.LFunction_primitiveCharacter_ne_zero`,
  `GeneralizedQuasiRiemannHypothesis.mono`,
  `GeneralizedQuasiRiemannHypothesis.dirichlet`,
  `GeneralizedQuasiRiemannHypothesis.modQuasiRiemannHypothesis`,
  `GeneralizedQuasiRiemannHypothesis.quasiRiemannHypothesis`,
  `GeneralizedQuasiRiemannHypothesis.LFunction_ne_zero`,
  `GeneralizedQuasiRiemannHypothesis.riemannZeta_ne_zero_of_gt_re`:
  monotonicity in the abscissa $\sigma_0$, specialization, and direct nonvanishing eliminators.
- `DirichletCharacter.QuasiRiemannHypothesis.re_le_of_LFunction_eq_zero`,
  `DirichletCharacter.QuasiRiemannHypothesis.one_sub_le_re_of_LFunction_eq_zero`,
  `DirichletCharacter.QuasiRiemannHypothesis.re_mem_Icc_of_LFunction_eq_zero`,
  `DirichletCharacter.ModQuasiRiemannHypothesis.re_mem_Icc_of_LFunction_eq_zero`,
  `DirichletCharacter.ModQuasiRiemannHypothesis.re_mem_Icc_of_primitiveCharacter_LFunction_eq_zero`:
  two-sided critical-strip confinement $1 - \sigma_0 \le \mathrm{Re}(s) \le \sigma_0$ via the
  functional equation and reflection $s \mapsto 1 - \bar{s}$.
- `DirichletCharacter.quasiRiemannHypothesis_half_iff_riemannHypothesis`,
  `DirichletCharacter.modQuasiRiemannHypothesis_half_iff`,
  `generalizedQuasiRiemannHypothesis_half_iff`,
  `GeneralizedRiemannHypothesis.dirichletQuasiRiemannHypothesis`,
  `GeneralizedRiemannHypothesis.modQuasiRiemannHypothesis`,
  `GeneralizedRiemannHypothesis.generalizedQuasiRiemannHypothesis`,
  `DirichletCharacter.quasiRiemannHypothesis_changeLevel_iff`,
  `DirichletCharacter.quasiRiemannHypothesis_primitiveCharacter_iff`,
  `DirichletCharacter.quasiRiemannHypothesis_inv_iff`,
  `DirichletCharacter.quasiRiemannHypothesis_modOne_half_iff`,
  `DirichletCharacter.quasiRiemannHypothesis_one_half_iff`:
  identification with `DirichletCharacter.RiemannHypothesis`, `_root_.RiemannHypothesis`, and
  `GeneralizedRiemannHypothesis` at $\sigma_0 = 1/2$, implications from
  `GeneralizedRiemannHypothesis`, and invariance under level change, reduction to the primitive
  character, and character inversion.
- `DirichletCharacter.QuasiRiemannHypothesis.LFunction_pos_of_isQuadratic`,
  `DirichletCharacter.ModQuasiRiemannHypothesis.LFunction_pos_of_isQuadratic`:
  real-axis positivity $L(\beta, \chi) > 0$ for $\beta > \sigma_0$ on nonprincipal quadratic
  characters.
- `DirichletCharacter.QuasiRiemannHypothesis.differentiableAt_logDeriv_LFunction`,
  `DirichletCharacter.QuasiRiemannHypothesis.differentiableOn_logDeriv_LFunction`,
  `DirichletCharacter.QuasiRiemannHypothesis.differentiableOn_logDeriv_LFunction_of_ne_one`,
  `GeneralizedQuasiRiemannHypothesis.differentiableAt_logDeriv_LFunction`,
  `GeneralizedQuasiRiemannHypothesis.differentiableOn_logDeriv_LFunction_of_ne_one`:
  holomorphy of the logarithmic derivative $\frac{L'}{L}(s, \chi)$ on the zero-free half-plane
  $\mathrm{Re}(s) > \sigma_0$ (away from $s = 1$ when $\chi = 1$).
- `DirichletCharacter.quasiRiemannHypothesis_one`,
  `DirichletCharacter.quasiRiemannHypothesis_of_one_le`,
  `DirichletCharacter.modQuasiRiemannHypothesis_one`,
  `DirichletCharacter.modQuasiRiemannHypothesis_of_one_le`,
  `DirichletCharacter.modQuasiRiemannHypothesis_mod_one`,
  `DirichletCharacter.modQuasiRiemannHypothesis_mod_two`,
  `generalizedQuasiRiemannHypothesis_one`,
  `generalizedQuasiRiemannHypothesis_of_one_le`,
  `DirichletCharacter.not_modQuasiRiemannHypothesis_five_of_neg`,
  `DirichletCharacter.not_quasiRiemannHypothesis_trivChar_two_of_neg`,
  `not_generalizedQuasiRiemannHypothesis_of_lt_half`:
  unconditional positive base-case witnesses ($\sigma_0 \ge 1$ and moduli $q = 1, 2$) and
  unconditional negative sharpness witnesses (for $\sigma_0 < 0$ via the trivial zero at $s = 0$ of
  the even primitive character modulo $5$ and the deleted Euler factor zero at $s = 0$ of the
  imprimitive principal character modulo $2$, and for $\sigma_0 < 1/2$ via Hardy's critical-line
  zero for $\mathrm{GQRH}(\sigma_0)$).
-/

public section

open Complex Set
open scoped ComplexConjugate ComplexOrder

/-! ### 1. Canonical open-conjecture definitions -/

namespace DirichletCharacter

/-- The **quasi-Riemann hypothesis at abscissa $\sigma_0$** for a complex Dirichlet character
$\chi$ modulo $N \ge 1$: the analytically continued $L$-function $L(s, \chi)$ does not vanish in
the open right half-plane $\mathrm{Re}(s) > \sigma_0$ (away from the simple pole $s = 1$ when
$\chi$ is principal). -/
@[expose]
def QuasiRiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ₀ : ℝ) : Prop :=
  ∀ s : ℂ, σ₀ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- Definitional equality for `DirichletCharacter.QuasiRiemannHypothesis`. -/
lemma quasiRiemannHypothesis_def {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ₀ : ℝ) :
    χ.QuasiRiemannHypothesis σ₀ =
      ∀ s : ℂ, σ₀ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 :=
  rfl

/-- Unfolding characterization of `DirichletCharacter.QuasiRiemannHypothesis`. -/
theorem quasiRiemannHypothesis_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ₀ : ℝ) :
    χ.QuasiRiemannHypothesis σ₀ ↔
      ∀ s : ℂ, σ₀ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 :=
  Iff.rfl

/-- For a nonprincipal Dirichlet character $\chi \neq 1$, `QuasiRiemannHypothesis χ σ₀` holds if
and only if $L(s, \chi) \neq 0$ throughout the open half-plane $\mathrm{Re}(s) > \sigma_0$. -/
theorem quasiRiemannHypothesis_iff_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (σ₀ : ℝ) :
    χ.QuasiRiemannHypothesis σ₀ ↔ ∀ s : ℂ, σ₀ < s.re → χ.LFunction s ≠ 0 :=
  ⟨fun h s hs ↦ h s hs (.inl hχ), fun h s hs _ ↦ h s hs⟩

/-- The **modulo-$q$ quasi-Riemann hypothesis $\mathrm{QRH}[q, \sigma_0]$**: for every nonprincipal
complex Dirichlet character $\chi$ modulo $q$, the $L$-function $L(s, \chi)$ does not vanish in the
open right half-plane $\mathrm{Re}(s) > \sigma_0$. -/
@[expose]
def ModQuasiRiemannHypothesis (q : ℕ) [NeZero q] (σ₀ : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, σ₀ < s.re → χ.LFunction s ≠ 0

/-- Definitional equality for `DirichletCharacter.ModQuasiRiemannHypothesis`. -/
lemma modQuasiRiemannHypothesis_def (q : ℕ) [NeZero q] (σ₀ : ℝ) :
    ModQuasiRiemannHypothesis q σ₀ =
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, σ₀ < s.re → χ.LFunction s ≠ 0 :=
  rfl

/-- Unfolding characterization of `DirichletCharacter.ModQuasiRiemannHypothesis`. -/
theorem modQuasiRiemannHypothesis_iff (q : ℕ) [NeZero q] (σ₀ : ℝ) :
    ModQuasiRiemannHypothesis q σ₀ ↔
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ, σ₀ < s.re → χ.LFunction s ≠ 0 :=
  Iff.rfl

/-- `ModQuasiRiemannHypothesis q σ₀` holds if and only if every nonprincipal character modulo $q$
satisfies `QuasiRiemannHypothesis χ σ₀`. -/
theorem modQuasiRiemannHypothesis_iff_forall_quasi (q : ℕ) [NeZero q] (σ₀ : ℝ) :
    ModQuasiRiemannHypothesis q σ₀ ↔
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.QuasiRiemannHypothesis σ₀ := by
  refine ⟨fun h χ hχ ↦ (quasiRiemannHypothesis_iff_of_ne_one hχ σ₀).mpr (h χ hχ), ?_⟩
  intro h χ hχ
  exact (quasiRiemannHypothesis_iff_of_ne_one hχ σ₀).mp (h χ hχ)

end DirichletCharacter

/-- The **Generalized Quasi-Riemann Hypothesis** $\mathrm{GQRH}(\sigma_0)$ at abscissa
$\sigma_0 \in \mathbb{R}$: for every modulus $N \ge 1$ and every complex Dirichlet character $\chi$
modulo $N$, `DirichletCharacter.QuasiRiemannHypothesis χ σ₀` holds, i.e., $L(s, \chi) \neq 0$ for
all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \sigma_0$ (away from $s = 1$ when $\chi = 1$). -/
@[expose]
def GeneralizedQuasiRiemannHypothesis (σ₀ : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.QuasiRiemannHypothesis σ₀

/-- Definitional equality for `GeneralizedQuasiRiemannHypothesis`. -/
lemma generalizedQuasiRiemannHypothesis_def (σ₀ : ℝ) :
    GeneralizedQuasiRiemannHypothesis σ₀ =
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.QuasiRiemannHypothesis σ₀ :=
  rfl

/-- Unfolding characterization of `GeneralizedQuasiRiemannHypothesis`. -/
theorem generalizedQuasiRiemannHypothesis_iff (σ₀ : ℝ) :
    GeneralizedQuasiRiemannHypothesis σ₀ ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.QuasiRiemannHypothesis σ₀ :=
  Iff.rfl

/-! ### 2. Monotonicity and eliminators -/

namespace DirichletCharacter

/-- `QuasiRiemannHypothesis` is monotone in the abscissa $\sigma_0$: a wider zero-free half-plane
$\mathrm{Re}(s) > \sigma_1$ implies nonvanishing on $\mathrm{Re}(s) > \sigma_2$ whenever
$\sigma_1 \le \sigma_2$. -/
theorem QuasiRiemannHypothesis.mono {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (h : χ.QuasiRiemannHypothesis σ₁) :
    χ.QuasiRiemannHypothesis σ₂ :=
  fun s hs hχs ↦ h s (hσ.trans_lt hs) hχs

/-- `ModQuasiRiemannHypothesis` is monotone in the abscissa $\sigma_0$: if $\sigma_1 \le \sigma_2$
and $\mathrm{QRH}[q, \sigma_1]$ holds, then $\mathrm{QRH}[q, \sigma_2]$ holds. -/
theorem ModQuasiRiemannHypothesis.mono {q : ℕ} [NeZero q] {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (h : ModQuasiRiemannHypothesis q σ₁) :
    ModQuasiRiemannHypothesis q σ₂ :=
  fun χ hχ s hs ↦ h χ hχ s (hσ.trans_lt hs)

/-- Eliminator for `QuasiRiemannHypothesis`: nonvanishing of $L(s, \chi)$ for
$\mathrm{Re}(s) > \sigma_0$ away from the principal pole at $s = 1$. -/
theorem QuasiRiemannHypothesis.LFunction_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    {s : ℂ} (hs : σ₀ < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 :=
  h s hs hχs

/-- Eliminator for `QuasiRiemannHypothesis` on a nonprincipal character $\chi \neq 1$: nonvanishing
of $L(s, \chi)$ throughout $\mathrm{Re}(s) > \sigma_0$. -/
theorem QuasiRiemannHypothesis.LFunction_ne_zero_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    (hχ : χ ≠ 1) {s : ℂ} (hs : σ₀ < s.re) : χ.LFunction s ≠ 0 :=
  h s hs (.inl hχ)

/-- Eliminator for `ModQuasiRiemannHypothesis`: nonvanishing of $L(s, \chi)$ for every
nonprincipal character $\chi$ modulo $q$ and every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > \sigma_0$. -/
theorem ModQuasiRiemannHypothesis.LFunction_ne_zero {q : ℕ} [NeZero q] {σ₀ : ℝ}
    (h : ModQuasiRiemannHypothesis q σ₀) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : σ₀ < s.re) : χ.LFunction s ≠ 0 :=
  h χ hχ s hs

/-- Under $\mathrm{QRH}[q, \sigma_0]$ with $\sigma_0 \ge 0$, for every nonprincipal character
$\chi$ modulo $q$ its associated primitive character $\chi_0$ satisfies $L(s, \chi_0) \neq 0$
whenever $\mathrm{Re}(s) > \sigma_0$. -/
theorem ModQuasiRiemannHypothesis.LFunction_primitiveCharacter_ne_zero {q : ℕ} [NeZero q]
    {σ₀ : ℝ} (h : ModQuasiRiemannHypothesis q σ₀) (hσ₀ : 0 ≤ σ₀)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : σ₀ < s.re) :
    @LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s ≠ 0 := by
  have hs_pos : 0 < s.re := hσ₀.trans_lt hs
  rw [ne_eq, LFunction_primitiveCharacter_eq_zero_iff χ hs_pos
    (.inl ((primitiveCharacter_eq_one_iff χ).not.mpr hχ))]
  exact h.LFunction_ne_zero hχ hs

end DirichletCharacter

/-- `GeneralizedQuasiRiemannHypothesis` is monotone in the abscissa $\sigma_0$: if
$\sigma_1 \le \sigma_2$ and $\mathrm{GQRH}(\sigma_1)$ holds, then $\mathrm{GQRH}(\sigma_2)$
holds. -/
theorem GeneralizedQuasiRiemannHypothesis.mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (h : GeneralizedQuasiRiemannHypothesis σ₁) : GeneralizedQuasiRiemannHypothesis σ₂ :=
  fun N _ χ ↦ (h N χ).mono hσ

/-- Specialization of `GeneralizedQuasiRiemannHypothesis` to an individual Dirichlet character. -/
theorem GeneralizedQuasiRiemannHypothesis.dirichlet {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.QuasiRiemannHypothesis σ₀ :=
  h N χ

/-- Specialization of `GeneralizedQuasiRiemannHypothesis` to `ModQuasiRiemannHypothesis` at a
fixed modulus $q \ge 1$. -/
theorem GeneralizedQuasiRiemannHypothesis.modQuasiRiemannHypothesis {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) (q : ℕ) [NeZero q] :
    DirichletCharacter.ModQuasiRiemannHypothesis q σ₀ :=
  (DirichletCharacter.modQuasiRiemannHypothesis_iff_forall_quasi q σ₀).mpr fun χ _ ↦ h q χ

/-- `GeneralizedQuasiRiemannHypothesis σ₀` implies `QuasiRiemannHypothesis σ₀` for the Riemann zeta
function. -/
theorem GeneralizedQuasiRiemannHypothesis.quasiRiemannHypothesis {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) : QuasiRiemannHypothesis σ₀ := by
  intro s _ hs₁ hζ
  refine le_of_not_gt fun hgt ↦ h 1 1 s hgt (.inr fun hs ↦ by simp [hs] at hs₁) ?_
  simpa [DirichletCharacter.LFunction_modOne_eq] using hζ

/-- Under `GeneralizedQuasiRiemannHypothesis σ₀`, $L(s, \chi) \neq 0$ for every complex Dirichlet
character $\chi$ and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \sigma_0$ (away from $s = 1$
when $\chi = 1$). -/
theorem GeneralizedQuasiRiemannHypothesis.LFunction_ne_zero {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : σ₀ < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 :=
  (h.dirichlet χ).LFunction_ne_zero hs hχs

/-- Under `GeneralizedQuasiRiemannHypothesis σ₀`, $\zeta(s) \neq 0$ for every
$s \in \mathbb{C} \setminus \{1\}$ with $\mathrm{Re}(s) > \sigma_0$. -/
theorem GeneralizedQuasiRiemannHypothesis.riemannZeta_ne_zero_of_gt_re {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) {s : ℂ} (hs : σ₀ < s.re) (hs₁ : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1)]
  exact h.LFunction_ne_zero (1 : DirichletCharacter ℂ 1) hs (.inr hs₁)

/-! ### 3. Critical-strip zero confinement via the functional equation -/

namespace DirichletCharacter

/-- Under `QuasiRiemannHypothesis χ σ₀`, every zero $s$ of $L(s, \chi)$ (away from $s = 1$ when
$\chi$ is principal) satisfies $\mathrm{Re}(s) \le \sigma_0$. -/
theorem QuasiRiemannHypothesis.re_le_of_LFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hL : χ.LFunction s = 0) : s.re ≤ σ₀ :=
  le_of_not_gt fun hgt ↦ h.LFunction_ne_zero hgt hχs hL

/-- Under `QuasiRiemannHypothesis χ σ₀`, every zero $s$ of $L(s, \chi)$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ satisfies $1 - \sigma_0 \le \mathrm{Re}(s)$, by reflection
$s \mapsto 1 - \bar{s}$ via the functional equation. -/
theorem QuasiRiemannHypothesis.one_sub_le_re_of_LFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hL : χ.LFunction s = 0) :
    1 - σ₀ ≤ s.re := by
  have h1s_ne : 1 - conj s ≠ 1 := fun he ↦ by
    have hre := congrArg Complex.re he
    simp only [sub_re, one_re, conj_re] at hre
    linarith
  have h1s_zero : χ.LFunction (1 - conj s) = 0 :=
    (LFunction_one_sub_conj_eq_zero_iff χ hs₀ hs₁).mpr hL
  have hle : (1 - conj s).re ≤ σ₀ := h.re_le_of_LFunction_eq_zero (.inr h1s_ne) h1s_zero
  simp only [sub_re, one_re, conj_re] at hle
  linarith

/-- Under `QuasiRiemannHypothesis χ σ₀`, every zero $s$ of $L(s, \chi)$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ satisfies $\mathrm{Re}(s) \in [1 - \sigma_0, \sigma_0]$. -/
theorem QuasiRiemannHypothesis.re_mem_Icc_of_LFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hL : χ.LFunction s = 0) :
    s.re ∈ Icc (1 - σ₀) σ₀ := by
  have hs_ne : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
  exact ⟨h.one_sub_le_re_of_LFunction_eq_zero hs₀ hs₁ hL,
    h.re_le_of_LFunction_eq_zero (.inr hs_ne) hL⟩

/-- Under $\mathrm{QRH}[q, \sigma_0]$, every zero $s$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ of $L(s, \chi)$ for a nonprincipal character $\chi$ modulo $q$ satisfies
$\mathrm{Re}(s) \in [1 - \sigma_0, \sigma_0]$. -/
theorem ModQuasiRiemannHypothesis.re_mem_Icc_of_LFunction_eq_zero {q : ℕ} [NeZero q]
    {σ₀ : ℝ} (h : ModQuasiRiemannHypothesis q σ₀) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hL : χ.LFunction s = 0) :
    s.re ∈ Icc (1 - σ₀) σ₀ :=
  ((modQuasiRiemannHypothesis_iff_forall_quasi q σ₀).mp h χ hχ).re_mem_Icc_of_LFunction_eq_zero
    hs₀ hs₁ hL

/-- Under $\mathrm{QRH}[q, \sigma_0]$, every zero $s$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ of the primitive $L$-function $L(s, \chi_0)$ attached to a nonprincipal
character $\chi$ modulo $q$ satisfies $\mathrm{Re}(s) \in [1 - \sigma_0, \sigma_0]$. -/
theorem ModQuasiRiemannHypothesis.re_mem_Icc_of_primitiveCharacter_LFunction_eq_zero
    {q : ℕ} [NeZero q] {σ₀ : ℝ} (h : ModQuasiRiemannHypothesis q σ₀)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hL : @LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s = 0) :
    s.re ∈ Icc (1 - σ₀) σ₀ := by
  have hL' : χ.LFunction s = 0 :=
    (LFunction_primitiveCharacter_eq_zero_iff χ hs₀
      (.inl ((primitiveCharacter_eq_one_iff χ).not.mpr hχ))).mp hL
  exact h.re_mem_Icc_of_LFunction_eq_zero hχ hs₀ hs₁ hL'

/-! ### 4. Equivalence at $\sigma_0 = 1/2$, GRH implications, and functorial invariance -/

/-- At $\sigma_0 = 1/2$, `QuasiRiemannHypothesis χ (1 / 2)` is equivalent to
`DirichletCharacter.RiemannHypothesis χ`. -/
theorem quasiRiemannHypothesis_half_iff_riemannHypothesis {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    χ.QuasiRiemannHypothesis (1 / 2) ↔ χ.RiemannHypothesis := by
  rw [quasiRiemannHypothesis_iff, riemannHypothesis_iff_ne_zero_of_half_lt_re]
  refine ⟨fun h s hs hs₁ ↦ h s hs (.inr hs₁), fun h s hs hχs ↦ ?_⟩
  rcases hχs with hχ | hs₁
  · rcases eq_or_ne s 1 with rfl | hs₁
    · exact LFunction_apply_one_ne_zero hχ
    · exact h s hs hs₁
  · exact h s hs hs₁

/-- At $\sigma_0 = 1/2$, `ModQuasiRiemannHypothesis q (1 / 2)` is equivalent to the Riemann
hypothesis holding for every nonprincipal Dirichlet character modulo $q$. -/
theorem modQuasiRiemannHypothesis_half_iff (q : ℕ) [NeZero q] :
    ModQuasiRiemannHypothesis q (1 / 2) ↔
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.RiemannHypothesis := by
  rw [modQuasiRiemannHypothesis_iff_forall_quasi]
  refine forall_congr' fun χ ↦ imp_congr_right fun _ ↦ ?_
  exact quasiRiemannHypothesis_half_iff_riemannHypothesis χ

/-- For the unique character modulo $1$, `QuasiRiemannHypothesis χ (1 / 2)` is equivalent to
Mathlib's `RiemannHypothesis`. -/
theorem quasiRiemannHypothesis_modOne_half_iff (χ : DirichletCharacter ℂ 1) :
    χ.QuasiRiemannHypothesis (1 / 2) ↔ _root_.RiemannHypothesis := by
  rw [quasiRiemannHypothesis_half_iff_riemannHypothesis, riemannHypothesis_modOne_iff]

/-- For every modulus $N \ge 1$, `QuasiRiemannHypothesis (1 : DirichletCharacter ℂ N) (1 / 2)` is
equivalent to Mathlib's `RiemannHypothesis`. -/
theorem quasiRiemannHypothesis_one_half_iff (N : ℕ) [NeZero N] :
    (1 : DirichletCharacter ℂ N).QuasiRiemannHypothesis (1 / 2) ↔ _root_.RiemannHypothesis := by
  rw [quasiRiemannHypothesis_half_iff_riemannHypothesis, riemannHypothesis_one_iff]

/-- Raising the level of a Dirichlet character preserves `QuasiRiemannHypothesis` whenever
$\sigma_0 \ge 0$, since deleted Euler factors have no zeros on $\mathrm{Re}(s) > 0$. -/
theorem quasiRiemannHypothesis_changeLevel_iff {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    (changeLevel hMN χ).QuasiRiemannHypothesis σ₀ ↔ χ.QuasiRiemannHypothesis σ₀ := by
  refine ⟨fun h s hs hχs hL ↦ ?_, fun h s hs hχs hL ↦ ?_⟩
  · have hs_pos : 0 < s.re := hσ₀.trans_lt hs
    have hχs' : changeLevel hMN χ ≠ 1 ∨ s ≠ 1 :=
      hχs.imp_left fun hχ h1 ↦ hχ ((changeLevel_eq_one_iff hMN).mp h1)
    exact h s hs hχs' ((LFunction_changeLevel_eq_zero_iff χ hMN hs_pos.ne' hχs).mpr hL)
  · have hs_pos : 0 < s.re := hσ₀.trans_lt hs
    have hχs' : χ ≠ 1 ∨ s ≠ 1 :=
      hχs.imp_left fun hχ h1 ↦ hχ ((changeLevel_eq_one_iff hMN).mpr h1)
    exact h s hs hχs' ((LFunction_changeLevel_eq_zero_iff χ hMN hs_pos.ne' hχs').mp hL)

/-- For $\sigma_0 \ge 0$, a Dirichlet character satisfies `QuasiRiemannHypothesis` at $\sigma_0$ if
and only if its associated primitive character does. -/
theorem quasiRiemannHypothesis_primitiveCharacter_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    @QuasiRiemannHypothesis _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter σ₀ ↔
      χ.QuasiRiemannHypothesis σ₀ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
  exact (quasiRiemannHypothesis_changeLevel_iff χ.conductor_dvd_level
    χ.primitiveCharacter hσ₀).symm

/-- For every abscissa $\sigma_0 \in \mathbb{R}$, a Dirichlet character satisfies
`QuasiRiemannHypothesis` at $\sigma_0$ if and only if its inverse $\chi^{-1}$ does. -/
@[simp]
theorem quasiRiemannHypothesis_inv_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ₀ : ℝ) :
    χ⁻¹.QuasiRiemannHypothesis σ₀ ↔ χ.QuasiRiemannHypothesis σ₀ := by
  have aux : ∀ ψ : DirichletCharacter ℂ N,
      ψ.QuasiRiemannHypothesis σ₀ → ψ⁻¹.QuasiRiemannHypothesis σ₀ := by
    intro ψ hψ s hs hψs hL
    have hψs' : ψ ≠ 1 ∨ conj s ≠ 1 := by
      rcases hψs with hψ1 | hs1
      · exact .inl fun h ↦ hψ1 (by simp [h])
      · exact .inr fun h ↦ hs1 (by simpa using congrArg conj h)
    have hL' : ψ.LFunction (conj s) = 0 := by
      simpa using (LFunction_inv_conj_eq_zero_iff ψ (conj s)).mp (by simpa using hL)
    exact hψ (conj s) (by simpa using hs) hψs' hL'
  exact ⟨fun h ↦ inv_inv χ ▸ aux χ⁻¹ h, aux χ⟩

/-- Under `QuasiRiemannHypothesis χ σ₀` for a nontrivial quadratic Dirichlet character $\chi$,
$L(\beta, \chi) > 0$ (in `ComplexOrder`) for every real $\beta > \sigma_0$. -/
theorem QuasiRiemannHypothesis.LFunction_pos_of_isQuadratic {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) {β : ℝ} (hβ : σ₀ < β) :
    0 < χ.LFunction β :=
  LFunction_pos_of_forall_ne_zero hχ hχ₁ fun σ hσ ↦
    h.LFunction_ne_zero_of_ne_one hχ₁ (by simpa using hβ.trans_le hσ.1)

/-- Under $\mathrm{QRH}[q, \sigma_0]$, every nontrivial quadratic Dirichlet character $\chi$ modulo
$q$ satisfies $L(\beta, \chi) > 0$ (in `ComplexOrder`) for every real $\beta > \sigma_0$. -/
theorem ModQuasiRiemannHypothesis.LFunction_pos_of_isQuadratic {q : ℕ} [NeZero q]
    {σ₀ : ℝ} (h : ModQuasiRiemannHypothesis q σ₀) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) {β : ℝ} (hβ : σ₀ < β) :
    0 < χ.LFunction β :=
  ((modQuasiRiemannHypothesis_iff_forall_quasi q σ₀).mp h χ hχ₁).LFunction_pos_of_isQuadratic
    hχ hχ₁ hβ

end DirichletCharacter

/-- At $\sigma_0 = 1/2$, `GeneralizedQuasiRiemannHypothesis (1 / 2)` is equivalent to
`GeneralizedRiemannHypothesis`. -/
theorem generalizedQuasiRiemannHypothesis_half_iff :
    GeneralizedQuasiRiemannHypothesis (1 / 2) ↔ GeneralizedRiemannHypothesis := by
  simp only [generalizedQuasiRiemannHypothesis_iff, generalizedRiemannHypothesis_iff,
    DirichletCharacter.quasiRiemannHypothesis_half_iff_riemannHypothesis]

/-- Under `GeneralizedRiemannHypothesis`, every Dirichlet character satisfies
`DirichletCharacter.QuasiRiemannHypothesis` at every abscissa $\sigma_0 \ge 1/2$. -/
theorem GeneralizedRiemannHypothesis.dirichletQuasiRiemannHypothesis
    (h : GeneralizedRiemannHypothesis) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) : χ.QuasiRiemannHypothesis σ₀ :=
  ((DirichletCharacter.quasiRiemannHypothesis_half_iff_riemannHypothesis χ).mpr
    (h.dirichlet χ)).mono hσ₀

/-- Under `GeneralizedRiemannHypothesis`, $\mathrm{QRH}[q, \sigma_0]$ holds for every modulus
$q \ge 1$ and every abscissa $\sigma_0 \ge 1/2$. -/
theorem GeneralizedRiemannHypothesis.modQuasiRiemannHypothesis (h : GeneralizedRiemannHypothesis)
    (q : ℕ) [NeZero q] {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) :
    DirichletCharacter.ModQuasiRiemannHypothesis q σ₀ :=
  ((DirichletCharacter.modQuasiRiemannHypothesis_half_iff q).mpr
    fun χ _ ↦ h.dirichlet χ).mono hσ₀

/-- Under `GeneralizedRiemannHypothesis`, `GeneralizedQuasiRiemannHypothesis σ₀` holds for every
abscissa $\sigma_0 \ge 1/2$. -/
theorem GeneralizedRiemannHypothesis.generalizedQuasiRiemannHypothesis
    (h : GeneralizedRiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) :
    GeneralizedQuasiRiemannHypothesis σ₀ :=
  (generalizedQuasiRiemannHypothesis_half_iff.mpr h).mono hσ₀

/-! ### 5. Logarithmic derivative differentiability -/

namespace DirichletCharacter

/-- Under `QuasiRiemannHypothesis χ σ₀`, the logarithmic derivative $\frac{L'}{L}(s, \chi)$ is
complex-differentiable at every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \sigma_0$ (away from
$s = 1$ when $\chi$ is principal). -/
theorem QuasiRiemannHypothesis.differentiableAt_logDeriv_LFunction {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀)
    {s : ℂ} (hs : σ₀ < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DifferentiableAt ℂ (logDeriv χ.LFunction) s := by
  have hopen : IsOpen {z : ℂ | σ₀ < z.re ∧ (χ ≠ 1 ∨ z ≠ 1)} := by
    rw [Set.ofPred_and]
    refine (isOpen_Ioi.preimage Complex.continuous_re).inter ?_
    rcases eq_or_ne χ 1 with rfl | hχ
    · simpa using isOpen_ne (x := (1 : ℂ))
    · simp [hχ]
  have hdiff : DifferentiableOn ℂ χ.LFunction {z : ℂ | σ₀ < z.re ∧ (χ ≠ 1 ∨ z ≠ 1)} :=
    fun z hz ↦ (differentiableAt_LFunction χ z hz.2.symm).differentiableWithinAt
  have hmem : s ∈ {z : ℂ | σ₀ < z.re ∧ (χ ≠ 1 ∨ z ≠ 1)} := ⟨hs, hχs⟩
  have hderiv : DifferentiableAt ℂ (deriv χ.LFunction) s :=
    (hdiff.deriv hopen s hmem).differentiableAt (hopen.mem_nhds hmem)
  exact hderiv.div (differentiableAt_LFunction χ s hχs.symm) (h.LFunction_ne_zero hs hχs)

/-- Under `QuasiRiemannHypothesis χ σ₀`, the logarithmic derivative $\frac{L'}{L}(s, \chi)$ is
holomorphic on the open region $\{s \in \mathbb{C} : \mathrm{Re}(s) > \sigma_0,\;
\chi \neq 1 \lor s \neq 1\}$. -/
theorem QuasiRiemannHypothesis.differentiableOn_logDeriv_LFunction {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀) :
    DifferentiableOn ℂ (logDeriv χ.LFunction) {s : ℂ | σ₀ < s.re ∧ (χ ≠ 1 ∨ s ≠ 1)} :=
  fun _ hs ↦ (h.differentiableAt_logDeriv_LFunction hs.1 hs.2).differentiableWithinAt

/-- Under `QuasiRiemannHypothesis χ σ₀` for a nonprincipal character $\chi \neq 1$, the logarithmic
derivative $\frac{L'}{L}(s, \chi)$ is holomorphic throughout the open half-plane
$\mathrm{Re}(s) > \sigma_0$. -/
theorem QuasiRiemannHypothesis.differentiableOn_logDeriv_LFunction_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {σ₀ : ℝ} (h : χ.QuasiRiemannHypothesis σ₀) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (logDeriv χ.LFunction) {s : ℂ | σ₀ < s.re} :=
  fun _ hs ↦ (h.differentiableAt_logDeriv_LFunction hs (.inl hχ)).differentiableWithinAt

end DirichletCharacter

/-- Under `GeneralizedQuasiRiemannHypothesis σ₀`, the logarithmic derivative
$\frac{L'}{L}(s, \chi)$ is complex-differentiable at every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > \sigma_0$ (away from $s = 1$ when $\chi$ is principal). -/
theorem GeneralizedQuasiRiemannHypothesis.differentiableAt_logDeriv_LFunction {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : σ₀ < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DifferentiableAt ℂ (logDeriv χ.LFunction) s :=
  (h.dirichlet χ).differentiableAt_logDeriv_LFunction hs hχs

/-- Under `GeneralizedQuasiRiemannHypothesis σ₀`, for every nonprincipal character $\chi \neq 1$,
the logarithmic derivative $\frac{L'}{L}(s, \chi)$ is holomorphic throughout the open half-plane
$\mathrm{Re}(s) > \sigma_0$. -/
theorem GeneralizedQuasiRiemannHypothesis.differentiableOn_logDeriv_LFunction_of_ne_one {σ₀ : ℝ}
    (h : GeneralizedQuasiRiemannHypothesis σ₀) {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (logDeriv χ.LFunction) {s : ℂ | σ₀ < s.re} :=
  (h.dirichlet χ).differentiableOn_logDeriv_LFunction_of_ne_one hχ

/-! ### 6. Unconditional positive base cases and boundary-sharpness witnesses -/

namespace DirichletCharacter

/-- Unconditional Hadamard–de la Vallée Poussin base case: `QuasiRiemannHypothesis χ 1` holds for
every complex Dirichlet character $\chi$. -/
@[simp]
theorem quasiRiemannHypothesis_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.QuasiRiemannHypothesis 1 :=
  fun _ hs hχs ↦ LFunction_ne_zero_of_one_le_re χ hχs hs.le

/-- Unconditional nonvanishing base case: `QuasiRiemannHypothesis χ σ₀` holds for every complex
Dirichlet character $\chi$ and every abscissa $\sigma_0 \ge 1$. -/
theorem quasiRiemannHypothesis_of_one_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ₀ : ℝ} (hσ₀ : 1 ≤ σ₀) : χ.QuasiRiemannHypothesis σ₀ :=
  (quasiRiemannHypothesis_one χ).mono hσ₀

/-- Unconditional Hadamard–de la Vallée Poussin base case: $\mathrm{QRH}[q, 1]$ holds for every
modulus $q \ge 1$. -/
@[simp]
theorem modQuasiRiemannHypothesis_one (q : ℕ) [NeZero q] :
    ModQuasiRiemannHypothesis q 1 :=
  fun χ hχ _ hs ↦ LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs.le

/-- Unconditional nonvanishing base case: $\mathrm{QRH}[q, \sigma_0]$ holds for every modulus
$q \ge 1$ and every abscissa $\sigma_0 \ge 1$. -/
theorem modQuasiRiemannHypothesis_of_one_le (q : ℕ) [NeZero q] {σ₀ : ℝ} (hσ₀ : 1 ≤ σ₀) :
    ModQuasiRiemannHypothesis q σ₀ :=
  (modQuasiRiemannHypothesis_one q).mono hσ₀

/-- Modulo $1$, there are no nonprincipal characters, so $\mathrm{QRH}[1, \sigma_0]$ holds
vacuously for every $\sigma_0 \in \mathbb{R}$. -/
@[simp]
theorem modQuasiRiemannHypothesis_mod_one (σ₀ : ℝ) :
    ModQuasiRiemannHypothesis 1 σ₀ :=
  fun χ hχ ↦ (hχ (Subsingleton.elim χ 1)).elim

/-- Modulo $2$, $(\mathbb{Z}/2\mathbb{Z})^\times$ is trivial so there are no nonprincipal
characters, and $\mathrm{QRH}[2, \sigma_0]$ holds vacuously for every $\sigma_0 \in \mathbb{R}$. -/
@[simp]
theorem modQuasiRiemannHypothesis_mod_two (σ₀ : ℝ) :
    ModQuasiRiemannHypothesis 2 σ₀ :=
  fun χ hχ ↦ (hχ (by ext u; simp [Subsingleton.elim u 1])).elim

/-- Unconditional sharpness witness for `ModQuasiRiemannHypothesis`: for every $\sigma_0 < 0$,
$\mathrm{QRH}[5, \sigma_0]$ is false, witnessed by the trivial zero at $s = 0$ of the even
primitive quadratic character modulo $5$. -/
theorem not_modQuasiRiemannHypothesis_five_of_neg {σ₀ : ℝ} (hσ₀ : σ₀ < 0) :
    ¬ModQuasiRiemannHypothesis 5 σ₀ := by
  intro h
  obtain ⟨χ, -, hne, -, hzero, -⟩ :=
    PaperLib.DirichletCharacter.exists_primitive_mod_five_LFunction_zero_eq_zero
  exact h.LFunction_ne_zero hne (by simpa using hσ₀) hzero

/-- Unconditional sharpness witness for `QuasiRiemannHypothesis` on a principal imprimitive
character: for every $\sigma_0 < 0$, `QuasiRiemannHypothesis (1 : DirichletCharacter ℂ 2) σ₀` is
false, witnessed by the deleted Euler factor zero $L(0, \chi_0) = 0$ modulo $2$. -/
theorem not_quasiRiemannHypothesis_trivChar_two_of_neg {σ₀ : ℝ} (hσ₀ : σ₀ < 0) :
    ¬(1 : DirichletCharacter ℂ 2).QuasiRiemannHypothesis σ₀ := by
  intro h
  exact h.LFunction_ne_zero (s := 0) (by simpa using hσ₀) (.inr zero_ne_one)
    LFunction_trivChar_two_zero

end DirichletCharacter

/-- Unconditional Hadamard–de la Vallée Poussin base case: `GeneralizedQuasiRiemannHypothesis 1`
holds. -/
@[simp]
theorem generalizedQuasiRiemannHypothesis_one : GeneralizedQuasiRiemannHypothesis 1 :=
  fun _ _ χ ↦ DirichletCharacter.quasiRiemannHypothesis_one χ

/-- Unconditional nonvanishing base case: `GeneralizedQuasiRiemannHypothesis σ₀` holds for every
abscissa $\sigma_0 \ge 1$. -/
theorem generalizedQuasiRiemannHypothesis_of_one_le {σ₀ : ℝ} (hσ₀ : 1 ≤ σ₀) :
    GeneralizedQuasiRiemannHypothesis σ₀ :=
  generalizedQuasiRiemannHypothesis_one.mono hσ₀

/-- Unconditional sharpness via Hardy's theorem: `GeneralizedQuasiRiemannHypothesis σ₀` is false
for every abscissa $\sigma_0 < 1/2$, since it implies `QuasiRiemannHypothesis σ₀`. -/
theorem not_generalizedQuasiRiemannHypothesis_of_lt_half {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / 2) :
    ¬GeneralizedQuasiRiemannHypothesis σ₀ :=
  fun h ↦ not_quasiRiemannHypothesis_of_lt_half hσ₀ h.quasiRiemannHypothesis

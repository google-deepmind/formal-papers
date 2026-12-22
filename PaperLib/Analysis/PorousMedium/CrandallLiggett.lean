module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov

/-!
# Crandall–Liggett Exponential Formula, Crandall–Tartar Lemma, and Kolmogorov–Riesz `L¹` Compactness

Reusable nonlinear evolution and `L¹` compactness foundations for degenerate parabolic PDEs:

1. **Accretive Resolvents & Crandall–Liggett Exponential Formula**: `IsAccretiveResolvent`,
   `HasBoundedGeneratorAt`, `accretiveDomain`, Kobayashi–Crandall–Liggett discrete grid comparison,
   the nonlinear contraction semigroup `crandallLiggettSemigroup` on real Banach spaces, and
   Trotter–Kato / Bénilan–Crandall uniform resolvent-to-semigroup convergence on `[0, T]`.
2. **Crandall–Tartar Lemma**: positive-part and `L¹` contraction inequalities together with the
   full three-way equivalence `crandallTartar_tfae`.
3. **Kolmogorov–Riesz `L¹(ℝ)` Precompactness**: sequential `L¹(ℝ)` precompactness via
   `TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight`.
4. **Witnesses**: `expDecayResolvent` generating `exp (-t) • x`, negative witnesses for
   `IsAccretiveResolvent` and `HasBoundedGeneratorAt`, a Crandall–Tartar translation witness, and
   sharpness counterexamples (`translatingBump`, `oscillatingBump`) for Kolmogorov–Riesz.

## Main declarations

- Resolvents & grid bounds: `IsAccretiveResolvent`, `HasBoundedGeneratorAt`, `accretiveDomain`,
  `IsAccretiveResolvent.hasBoundedGeneratorAt_resolvent`,
  `IsAccretiveResolvent.norm_iter_sub_iter_self_le`, `IsAccretiveResolvent.norm_iter_sub_iter_le`
- Semigroup & stability: `crandallLiggettApprox`, `crandallLiggettSemigroup`,
  `IsAccretiveResolvent.tendsto_crandallLiggettApprox`,
  `IsAccretiveResolvent.tendsto_iter_resolvent_div`,
  `IsAccretiveResolvent.norm_crandallLiggettSemigroup_sub_iter_le`,
  `IsAccretiveResolvent.norm_crandallLiggettSemigroup_sub_le`,
  `IsAccretiveResolvent.norm_crandallLiggettSemigroup_sub_self_le`,
  `IsAccretiveResolvent.continuousOn_crandallLiggettSemigroup`,
  `IsAccretiveResolvent.crandallLiggettSemigroup_add`,
  `tendstoUniformlyOn_crandallLiggettSemigroup_of_tendsto_resolvent`
- Crandall–Tartar: `crandallTartar_posPart_le`, `crandallTartar_abs_le`, `crandallTartar_tfae`
- Kolmogorov–Riesz: `exists_subseq_tendsto_L1_of_kolmogorovRiesz`
- Witnesses: `expDecayResolvent`, `isAccretiveResolvent_expDecayResolvent`,
  `crandallLiggettSemigroup_expDecayResolvent`, `not_isAccretiveResolvent_two_smul`,
  `not_hasBoundedGeneratorAt_zeroResolvent`, `crandallTartar_translation_witness`,
  `translatingBump`, `translatingBump_no_L1_subseq`, `oscillatingBump`,
  `oscillatingBump_no_L1_subseq`

## References

* Louigi Addario-Berry, Erin Beckman, Jessica Lin, *Symmetric cooperative motion in one
  dimension*, arXiv:2204.03689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Accretive Resolvents and Kobayashi–Crandall–Liggett Grid Comparison -/

section BoundedGenerator

variable {X : Type*} [NormedAddCommGroup X]

/-- An element `x` has bounded generator norm at most `L` for `J` if `‖J lam x - x‖ ≤ lam * L` for
all `lam > 0`. -/
def HasBoundedGeneratorAt (J : ℝ → X → X) (x : X) (L : ℝ) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ‖J lam x - x‖ ≤ lam * L

@[simp, grind =]
theorem hasBoundedGeneratorAt_iff {J : ℝ → X → X} {x : X} {L : ℝ} :
    HasBoundedGeneratorAt J x L ↔ ∀ ⦃lam : ℝ⦄, 0 < lam → ‖J lam x - x‖ ≤ lam * L := Iff.rfl

/-- Generalized domain `D̂(A)` of a resolvent family `J`: points with bounded difference quotients
`lam ↦ (J lam x - x) / lam` for `lam > 0`. -/
def accretiveDomain (J : ℝ → X → X) : Set X :=
  {x : X | ∃ L : ℝ, HasBoundedGeneratorAt J x L}

@[simp, grind =]
theorem mem_accretiveDomain_iff {J : ℝ → X → X} {x : X} :
    x ∈ accretiveDomain J ↔ ∃ L : ℝ, HasBoundedGeneratorAt J x L := Iff.rfl

theorem HasBoundedGeneratorAt.nonneg {J : ℝ → X → X} {x : X} {L : ℝ}
    (h : HasBoundedGeneratorAt J x L) : 0 ≤ L := by
  linarith [h zero_lt_one, norm_nonneg (J 1 x - x)]

theorem HasBoundedGeneratorAt.mono {J : ℝ → X → X} {x : X} {L L' : ℝ}
    (h : HasBoundedGeneratorAt J x L) (hL : L ≤ L') : HasBoundedGeneratorAt J x L' :=
  fun _ hlam ↦ (h hlam).trans (mul_le_mul_of_nonneg_left hL hlam.le)

private lemma eventually_norm_sub_lt {u : ℕ → X} {a : X} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hr : 0 < r) : ∀ᶠ k in atTop, ‖u k - a‖ < r :=
  eventually_atTop.2 ((Metric.tendsto_atTop.1 hu r hr).imp fun _ hK k hk ↦ by
    simpa [dist_eq_norm] using hK k hk)

end BoundedGenerator

section AccretiveResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A family `J : ℝ → X → X` on a real normed space is an accretive resolvent family if each
`J lam` (`lam > 0`) is `1`-Lipschitz and `J` satisfies the resolvent identity
`J mu x = J lam ((lam / mu) • x + (1 - lam / mu) • J mu x)` for all `lam, mu > 0`. -/
def IsAccretiveResolvent (J : ℝ → X → X) : Prop :=
  (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x y : X, ‖J lam x - J lam y‖ ≤ ‖x - y‖) ∧
  (∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x : X,
    J mu x = J lam ((lam / mu) • x + (1 - lam / mu) • J mu x))

@[simp, grind =]
theorem isAccretiveResolvent_iff {J : ℝ → X → X} :
    IsAccretiveResolvent J ↔
      (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ x y : X, ‖J lam x - J lam y‖ ≤ ‖x - y‖) ∧
      (∀ ⦃lam mu : ℝ⦄, 0 < lam → 0 < mu → ∀ x : X,
        J mu x = J lam ((lam / mu) • x + (1 - lam / mu) • J mu x)) := Iff.rfl

theorem IsAccretiveResolvent.norm_sub_le {J : ℝ → X → X} (hJ : IsAccretiveResolvent J)
    {lam : ℝ} (hlam : 0 < lam) (x y : X) : ‖J lam x - J lam y‖ ≤ ‖x - y‖ :=
  hJ.1 hlam x y

theorem IsAccretiveResolvent.resolvent_eq {J : ℝ → X → X} (hJ : IsAccretiveResolvent J)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : X) :
    J mu x = J lam ((lam / mu) • x + (1 - lam / mu) • J mu x) :=
  hJ.2 hlam hmu x

/-- Each `J lam` (`lam > 0`) of an accretive resolvent family is `1`-Lipschitz. -/
theorem IsAccretiveResolvent.lipschitzWith {J : ℝ → X → X} (hJ : IsAccretiveResolvent J)
    {lam : ℝ} (hlam : 0 < lam) : LipschitzWith 1 (J lam) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist_eq_norm] using hJ.norm_sub_le hlam x y

/-- Every iterate `(J lam)^[n]` (`lam > 0`) of an accretive resolvent is nonexpansive. -/
theorem IsAccretiveResolvent.norm_iter_sub_le {J : ℝ → X → X} (hJ : IsAccretiveResolvent J)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x y : X) :
    ‖(J lam)^[n] x - (J lam)^[n] y‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply']; exact (hJ.norm_sub_le hlam _ _).trans ih

/-- Every point `J mu x` (`mu > 0`) in the resolvent range automatically satisfies
`HasBoundedGeneratorAt J (J mu x) (‖J mu x - x‖ / mu)`. -/
theorem IsAccretiveResolvent.hasBoundedGeneratorAt_resolvent {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {mu : ℝ} (hmu : 0 < mu) (x : X) :
    HasBoundedGeneratorAt J (J mu x) (‖J mu x - x‖ / mu) := by
  intro lam hlam
  have hres := hJ.resolvent_eq hlam hmu x
  calc
    ‖J lam (J mu x) - J mu x‖
        = ‖J lam (J mu x) - J lam ((lam / mu) • x + (1 - lam / mu) • J mu x)‖ := by rw [← hres]
    _ ≤ ‖J mu x - ((lam / mu) • x + (1 - lam / mu) • J mu x)‖ := hJ.norm_sub_le hlam _ _
    _ = ‖(lam / mu) • (J mu x - x)‖ := by congr 1; rw [sub_smul, one_smul, smul_sub]; abel
    _ = lam * (‖J mu x - x‖ / mu) := by
          rw [norm_smul, Real.norm_of_nonneg (div_pos hlam hmu).le]; ring

/-- Every point `J mu x` (`mu > 0`) lies in `accretiveDomain J`. -/
theorem IsAccretiveResolvent.resolvent_mem_accretiveDomain {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {mu : ℝ} (hmu : 0 < mu) (x : X) :
    J mu x ∈ accretiveDomain J :=
  ⟨‖J mu x - x‖ / mu, hJ.hasBoundedGeneratorAt_resolvent hmu x⟩

/-- The resolvent `J mu` (`mu > 0`) preserves `HasBoundedGeneratorAt J · L`. -/
theorem IsAccretiveResolvent.hasBoundedGeneratorAt_apply {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {mu : ℝ} (hmu : 0 < mu) : HasBoundedGeneratorAt J (J mu x) L :=
  (hJ.hasBoundedGeneratorAt_resolvent hmu x).mono
    ((div_le_iff₀ hmu).2 (by simpa [mul_comm] using hx hmu))

/-- Every iterate `(J mu)^[n]` (`mu > 0`) preserves `HasBoundedGeneratorAt J · L`. -/
theorem IsAccretiveResolvent.hasBoundedGeneratorAt_iter {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {mu : ℝ} (hmu : 0 < mu) (n : ℕ) : HasBoundedGeneratorAt J ((J mu)^[n] x) L := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hJ.hasBoundedGeneratorAt_apply ih hmu

/-- Linear drift bound `‖(J lam)^[n] x - x‖ ≤ n * lam * L` for `HasBoundedGeneratorAt J x L`. -/
theorem IsAccretiveResolvent.norm_iter_sub_self_le {J : ℝ → X → X} (hJ : IsAccretiveResolvent J)
    {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ‖(J lam)^[n] x - x‖ ≤ n * lam * L := by
  induction n with
  | zero => simp
  | succ n ih =>
      have htri := norm_sub_le_norm_sub_add_norm_sub ((J lam)^[n + 1] x) (J lam x) x
      have hstep : ‖(J lam)^[n + 1] x - J lam x‖ ≤ ‖(J lam)^[n] x - x‖ := by
        rw [Function.iterate_succ_apply']; exact hJ.norm_sub_le hlam _ _
      have h1 : ‖J lam x - x‖ ≤ lam * L := hx hlam
      push_cast; linarith

private lemma convex_sqrt_le {α β u v w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hcomb : α * u + β * v ≤ w) :
    α * Real.sqrt u + β * Real.sqrt v ≤ Real.sqrt w := by
  have hnonneg : 0 ≤ α * Real.sqrt u + β * Real.sqrt v :=
    add_nonneg (mul_nonneg hα (Real.sqrt_nonneg u)) (mul_nonneg hβ (Real.sqrt_nonneg v))
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hsq : (α * Real.sqrt u + β * Real.sqrt v) ^ 2 +
      α * β * (Real.sqrt u - Real.sqrt v) ^ 2 = (α * u + β * v) * (α + β) := by
    ring_nf; rw [Real.sq_sqrt hu, Real.sq_sqrt hv]; ring
  have hrem : 0 ≤ α * β * (Real.sqrt u - Real.sqrt v) ^ 2 := by positivity
  rw [hsum, mul_one] at hsq
  linarith

private lemma mul_le_sqrt_sq_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ Real.sqrt (a ^ 2 + b) :=
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt (a ^ 2 + b) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hb)

private lemma kcl_grid_bound_of_le {J : ℝ → X → X} (hJ : IsAccretiveResolvent J)
    {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : lam ≤ mu) (m n : ℕ) :
    ‖(J lam)^[m] x - (J mu)^[n] x‖ ≤
      L * Real.sqrt (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 +
        (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2) := by
  have hL : 0 ≤ L := hx.nonneg
  induction m generalizing n with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, zero_sub, neg_sq, add_zero]
      rw [norm_sub_rev]
      have hsq := mul_le_sqrt_sq_add (mul_nonneg (Nat.cast_nonneg n) hmu.le)
        (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg mu))
      exact (hJ.norm_iter_sub_self_le hx hmu n).trans
        (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_right hsq hL)
  | succ m ih =>
      cases n with
      | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero, add_zero]
          have hsq := mul_le_sqrt_sq_add (mul_nonneg (Nat.cast_nonneg (m + 1)) hlam.le)
            (mul_nonneg (Nat.cast_nonneg (m + 1)) (sq_nonneg lam))
          exact (hJ.norm_iter_sub_self_le hx hlam (m + 1)).trans
            (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_right hsq hL)
      | succ n =>
          set α : ℝ := lam / mu
          set β : ℝ := 1 - lam / mu
          have hα : 0 ≤ α := (div_pos hlam hmu).le
          have hβ : 0 ≤ β := sub_nonneg.2 ((div_le_one hmu).2 hle)
          have hsum : α + β = 1 := by simp [α, β]
          have hres : (J mu)^[n + 1] x = J lam (α • (J mu)^[n] x + β • (J mu)^[n + 1] x) := by
            simpa [α, β, Function.iterate_succ_apply'] using
              hJ.resolvent_eq hlam hmu ((J mu)^[n] x)
          have hstep : ‖(J lam)^[m + 1] x - (J mu)^[n + 1] x‖ ≤
              α * ‖(J lam)^[m] x - (J mu)^[n] x‖ +
                β * ‖(J lam)^[m] x - (J mu)^[n + 1] x‖ := by
            calc
              ‖(J lam)^[m + 1] x - (J mu)^[n + 1] x‖
                  = ‖J lam ((J lam)^[m] x) -
                      J lam (α • (J mu)^[n] x + β • (J mu)^[n + 1] x)‖ := by
                    rw [Function.iterate_succ_apply', ← hres]
              _ ≤ ‖(J lam)^[m] x - (α • (J mu)^[n] x + β • (J mu)^[n + 1] x)‖ :=
                    hJ.norm_sub_le hlam _ _
              _ = ‖α • ((J lam)^[m] x - (J mu)^[n] x) +
                    β • ((J lam)^[m] x - (J mu)^[n + 1] x)‖ := by
                    congr 1
                    have h1 : (J lam)^[m] x = α • (J lam)^[m] x + β • (J lam)^[m] x := by
                      rw [← add_smul, hsum, one_smul]
                    conv_lhs => rw [h1]
                    rw [smul_sub, smul_sub]; abel
              _ ≤ α * ‖(J lam)^[m] x - (J mu)^[n] x‖ +
                    β * ‖(J lam)^[m] x - (J mu)^[n + 1] x‖ := by
                    refine (norm_add_le _ _).trans_eq ?_
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
          have halg : α * (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 +
                (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2) +
              β * (((m : ℝ) * lam - ((n + 1 : ℕ) : ℝ) * mu) ^ 2 +
                (m : ℝ) * lam ^ 2 + ((n + 1 : ℕ) : ℝ) * mu ^ 2) ≤
              (((m + 1 : ℕ) : ℝ) * lam - ((n + 1 : ℕ) : ℝ) * mu) ^ 2 +
                ((m + 1 : ℕ) : ℝ) * lam ^ 2 + ((n + 1 : ℕ) : ℝ) * mu ^ 2 := by
            have hdiff :
                ((((m + 1 : ℕ) : ℝ) * lam - ((n + 1 : ℕ) : ℝ) * mu) ^ 2 +
                  ((m + 1 : ℕ) : ℝ) * lam ^ 2 + ((n + 1 : ℕ) : ℝ) * mu ^ 2) -
                (α * (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 +
                    (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2) +
                  β * (((m : ℝ) * lam - ((n + 1 : ℕ) : ℝ) * mu) ^ 2 +
                    (m : ℝ) * lam ^ 2 + ((n + 1 : ℕ) : ℝ) * mu ^ 2)) = 2 * lam ^ 2 := by
              simp only [α, β, Nat.cast_add, Nat.cast_one]; field_simp [hmu.ne']; ring
            nlinarith [sq_nonneg lam]
          have hsqrt := convex_sqrt_le hα hβ hsum (by positivity) (by positivity) halg
          have hih := add_le_add (mul_le_mul_of_nonneg_left (ih n) hα)
            (mul_le_mul_of_nonneg_left (ih (n + 1)) hβ)
          have hfac := mul_le_mul_of_nonneg_left hsqrt hL
          linarith

/-- **Kobayashi–Crandall–Liggett discrete grid comparison bound (same base point)**:
for any accretive resolvent `J`, point `x` with `HasBoundedGeneratorAt J x L`, steps `lam, mu > 0`,
and iteration counts `m, n : ℕ`,
`‖(J lam)^[m] x - (J mu)^[n] x‖ ≤ L * √((m * lam - n * mu)^2 + m * lam^2 + n * mu^2)`. -/
theorem IsAccretiveResolvent.norm_iter_sub_iter_self_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (m n : ℕ) :
    ‖(J lam)^[m] x - (J mu)^[n] x‖ ≤
      L * Real.sqrt (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 +
        (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2) := by
  rcases le_total lam mu with hle | hle
  · exact kcl_grid_bound_of_le hJ hx hlam hmu hle m n
  · rw [norm_sub_rev]
    have h := kcl_grid_bound_of_le hJ hx hmu hlam hle n m
    convert h using 2; congr 1; ring

/-- **Kobayashi–Crandall–Liggett discrete grid comparison bound (general base points)**:
for `HasBoundedGeneratorAt J x L`, `lam, mu > 0`, and `m, n : ℕ`,
`‖(J lam)^[m] x - (J mu)^[n] y‖ ≤ ‖x - y‖ + L * √((m * lam - n * mu)^2 + m * lam^2 + n * mu^2)`. -/
theorem IsAccretiveResolvent.norm_iter_sub_iter_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (m n : ℕ) (y : X) :
    ‖(J lam)^[m] x - (J mu)^[n] y‖ ≤
      ‖x - y‖ + L * Real.sqrt (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 +
        (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2) := by
  linarith [norm_sub_le_norm_sub_add_norm_sub ((J lam)^[m] x) ((J mu)^[n] x) ((J mu)^[n] y),
    hJ.norm_iter_sub_iter_self_le hx hlam hmu m n, hJ.norm_iter_sub_le hmu n x y]

end AccretiveResolvent

/-! ### 2. Crandall–Liggett Exponential Formula and Trotter–Kato Stability -/

section CrandallLiggettApprox

/-- Implicit-Euler step approximation `(J (t / n))^[n] x` for `t > 0` and `n ≠ 0`, guarded to
return `x` when `t ≤ 0` or `n = 0`. -/
def crandallLiggettApprox {X : Type*} (J : ℝ → X → X) (t : ℝ) (n : ℕ) (x : X) : X :=
  if t ≤ 0 ∨ n = 0 then x else (J (t / n))^[n] x

theorem crandallLiggettApprox_def {X : Type*} (J : ℝ → X → X) (t : ℝ) (n : ℕ) (x : X) :
    crandallLiggettApprox J t n x = if t ≤ 0 ∨ n = 0 then x else (J (t / n))^[n] x := rfl

@[simp]
theorem crandallLiggettApprox_of_nonpos {X : Type*} (J : ℝ → X → X) {t : ℝ} (ht : t ≤ 0) (n : ℕ)
    (x : X) : crandallLiggettApprox J t n x = x := by
  simp [crandallLiggettApprox_def, ht]

@[simp]
theorem crandallLiggettApprox_zero_step {X : Type*} (J : ℝ → X → X) (t : ℝ) (x : X) :
    crandallLiggettApprox J t 0 x = x := by
  simp [crandallLiggettApprox_def]

theorem crandallLiggettApprox_of_pos {X : Type*} (J : ℝ → X → X) {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : n ≠ 0) (x : X) : crandallLiggettApprox J t n x = (J (t / n))^[n] x := by
  simp [crandallLiggettApprox_def, not_le.mpr ht, hn]

/-- The Crandall–Liggett nonlinear contraction semigroup `S(t) x = lim_{n → ∞} (J (t / n))^[n] x`
for `t ≥ 0` (and `x` for `t ≤ 0`). -/
def crandallLiggettSemigroup {X : Type*} [TopologicalSpace X] [Nonempty X]
    (J : ℝ → X → X) (t : ℝ) (x : X) : X :=
  limUnder atTop (fun n ↦ crandallLiggettApprox J t n x)

theorem crandallLiggettSemigroup_def {X : Type*} [TopologicalSpace X] [Nonempty X]
    (J : ℝ → X → X) (t : ℝ) (x : X) :
    crandallLiggettSemigroup J t x =
      limUnder atTop (fun n ↦ crandallLiggettApprox J t n x) := rfl

theorem crandallLiggettSemigroup_of_nonpos {X : Type*} [TopologicalSpace X] [Nonempty X]
    [T2Space X] (J : ℝ → X → X) {t : ℝ} (ht : t ≤ 0) (x : X) :
    crandallLiggettSemigroup J t x = x := by
  rw [crandallLiggettSemigroup_def]
  have hconst : (fun n ↦ crandallLiggettApprox J t n x) = fun _ ↦ x := by
    ext n; exact crandallLiggettApprox_of_nonpos J ht n x
  rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

@[simp]
theorem crandallLiggettSemigroup_zero {X : Type*} [TopologicalSpace X] [Nonempty X] [T2Space X]
    (J : ℝ → X → X) (x : X) : crandallLiggettSemigroup J 0 x = x :=
  crandallLiggettSemigroup_of_nonpos J le_rfl x

end CrandallLiggettApprox

section CrandallLiggett

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem IsAccretiveResolvent.norm_crandallLiggettApprox_sub_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) (t : ℝ) (n : ℕ) (x y : X) :
    ‖crandallLiggettApprox J t n x - crandallLiggettApprox J t n y‖ ≤ ‖x - y‖ := by
  by_cases h : t ≤ 0 ∨ n = 0
  · simp [crandallLiggettApprox_def, h]
  · push Not at h
    rw [crandallLiggettApprox_of_pos J h.1 h.2, crandallLiggettApprox_of_pos J h.1 h.2]
    exact hJ.norm_iter_sub_le (div_pos h.1 (Nat.cast_pos.2 (Nat.pos_of_ne_zero h.2))) n x y

private lemma mul_sqrt_lt_of_bound {L u M ε : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hε : 0 < ε)
    (huM : u ≤ M) (hM : M < (ε / (L + 1)) ^ 2) : L * Real.sqrt u < ε := by
  have hsq : ((L + 1) * Real.sqrt u) ^ 2 < ε ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu]
    calc (L + 1) ^ 2 * u ≤ (L + 1) ^ 2 * M := mul_le_mul_of_nonneg_left huM (sq_nonneg _)
      _ < (L + 1) ^ 2 * (ε / (L + 1)) ^ 2 :=
          mul_lt_mul_of_pos_left hM (sq_pos_of_pos (by positivity))
      _ = ε ^ 2 := by field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]
  have hL1 : (L + 1) * Real.sqrt u < ε := by nlinarith [Real.sqrt_nonneg u]
  exact (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg u)).trans_lt hL1

private lemma cauchySeq_crandallLiggettApprox_of_bounded {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L) (t : ℝ) :
    CauchySeq (fun n ↦ crandallLiggettApprox J t n x) := by
  by_cases ht : t ≤ 0
  · simpa [crandallLiggettApprox_of_nonpos J ht] using cauchySeq_const x
  · push Not at ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hL : 0 ≤ L := hx.nonneg
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * t ^ 2 / (ε / (L + 1)) ^ 2)
    refine ⟨max N 1, fun m hm n hn ↦ ?_⟩
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    rw [dist_eq_norm, crandallLiggettApprox_of_pos J ht hm0, crandallLiggettApprox_of_pos J ht hn0]
    have hgrid := hJ.norm_iter_sub_iter_self_le hx (div_pos ht hm_pos) (div_pos ht hn_pos) m n
    have hrad : ((m : ℝ) * (t / m) - (n : ℝ) * (t / n)) ^ 2 +
        (m : ℝ) * (t / m) ^ 2 + (n : ℝ) * (t / n) ^ 2 = t ^ 2 * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
      field_simp [hm_pos.ne', hn_pos.ne']; ring
    rw [hrad] at hgrid
    have hinv : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ ≤ 2 / N := by
      have h1 := inv_anti₀ hN_pos (Nat.cast_le.2 (le_trans (le_max_left N 1) hm))
      have h2 := inv_anti₀ hN_pos (Nat.cast_le.2 (le_trans (le_max_left N 1) hn))
      linarith [div_eq_mul_inv (2 : ℝ) (N : ℝ)]
    have hM : t ^ 2 * (2 / (N : ℝ)) < (ε / (L + 1)) ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hN_pos]
      have hlt := (div_lt_iff₀ (sq_pos_of_pos (div_pos hε (by positivity : 0 < L + 1)))).1 hN
      linarith
    exact hgrid.trans_lt (mul_sqrt_lt_of_bound hL (by positivity) hε (by gcongr) hM)

/-- For any point `x ∈ closure (accretiveDomain J)`, the Crandall–Liggett approximants
`n ↦ crandallLiggettApprox J t n x` form a Cauchy sequence. -/
theorem IsAccretiveResolvent.cauchySeq_crandallLiggettApprox {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} (hx : x ∈ closure (accretiveDomain J)) (t : ℝ) :
    CauchySeq (fun n ↦ crandallLiggettApprox J t n x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨y, ⟨L, hL⟩, hy_dist⟩ := Metric.mem_closure_iff.1 hx (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1
    (cauchySeq_crandallLiggettApprox_of_bounded hJ hL t) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 : dist (crandallLiggettApprox J t m x) (crandallLiggettApprox J t m y) < ε / 3 := by
    rw [dist_eq_norm]
    exact (hJ.norm_crandallLiggettApprox_sub_le t m x y).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  have h3 : dist (crandallLiggettApprox J t n y) (crandallLiggettApprox J t n x) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact (hJ.norm_crandallLiggettApprox_sub_le t n x y).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  linarith [dist_triangle (crandallLiggettApprox J t m x) (crandallLiggettApprox J t m y)
      (crandallLiggettApprox J t n x),
    dist_triangle (crandallLiggettApprox J t m y) (crandallLiggettApprox J t n y)
      (crandallLiggettApprox J t n x), hN m hm n hn]

private lemma tendsto_iter_resolvent_of_tendsto {J : ℕ → ℝ → X → X} {J_inf : ℝ → X → X}
    (hJ : ∀ k, IsAccretiveResolvent (J k)) {lam : ℝ} (hlam : 0 < lam)
    (hconv : ∀ z : X, Tendsto (fun k ↦ J k lam z) atTop (𝓝 (J_inf lam z)))
    {z : ℕ → X} {z_inf : X} (hz : Tendsto z atTop (𝓝 z_inf)) (m : ℕ) :
    Tendsto (fun k ↦ (J k lam)^[m] (z k)) atTop (𝓝 ((J_inf lam)^[m] z_inf)) := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
      simp only [Function.iterate_succ_apply']
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 ih (ε / 2) (by positivity)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 (hconv ((J_inf lam)^[m] z_inf))
        (ε / 2) (by positivity)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have h1 :
          dist (J k lam ((J k lam)^[m] (z k))) (J k lam ((J_inf lam)^[m] z_inf)) < ε / 2 := by
        rw [dist_eq_norm]
        exact ((hJ k).norm_sub_le hlam _ _).trans_lt
          (by simpa [dist_eq_norm] using hK₁ k (le_trans (le_max_left K₁ K₂) hk))
      exact (dist_triangle _ _ _).trans_lt
        (by linarith [hK₂ k (le_trans (le_max_right K₁ K₂) hk)])

section Complete

variable [CompleteSpace X]

/-- **Crandall–Liggett exponential formula**: on a real Banach space, for
`x ∈ closure (accretiveDomain J)` and `t : ℝ`, the implicit-Euler approximants converge to
`crandallLiggettSemigroup J t x`. -/
theorem IsAccretiveResolvent.tendsto_crandallLiggettApprox {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} (hx : x ∈ closure (accretiveDomain J)) (t : ℝ) :
    Tendsto (fun n ↦ crandallLiggettApprox J t n x) atTop (𝓝 (crandallLiggettSemigroup J t x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hJ.cauchySeq_crandallLiggettApprox hx t))

/-- For `t > 0` and `x ∈ closure (accretiveDomain J)`,
`(J (t / n))^[n] x → crandallLiggettSemigroup J t x`. -/
theorem IsAccretiveResolvent.tendsto_iter_resolvent_div {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} (hx : x ∈ closure (accretiveDomain J))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (J (t / n))^[n] x) atTop (𝓝 (crandallLiggettSemigroup J t x)) := by
  refine (hJ.tendsto_crandallLiggettApprox hx t).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact crandallLiggettApprox_of_pos J ht hn x

/-- Discrete-to-continuous comparison bound between `crandallLiggettSemigroup J t x` and any
discrete iterate `(J mu)^[n] x` (`mu > 0`) when `HasBoundedGeneratorAt J x L`. -/
theorem IsAccretiveResolvent.norm_crandallLiggettSemigroup_sub_iter_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {t mu : ℝ} (ht : 0 ≤ t) (hmu : 0 < mu) (n : ℕ) :
    ‖crandallLiggettSemigroup J t x - (J mu)^[n] x‖ ≤
      L * Real.sqrt ((t - (n : ℝ) * mu) ^ 2 + (n : ℝ) * mu ^ 2) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [crandallLiggettSemigroup_zero, norm_sub_rev, zero_sub, neg_sq]
    have hsq := mul_le_sqrt_sq_add (mul_nonneg (Nat.cast_nonneg n) hmu.le)
      (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg mu))
    exact (hJ.norm_iter_sub_self_le hx hmu n).trans
      (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_right hsq hx.nonneg)
  · have hlhs : Tendsto (fun m : ℕ ↦ ‖(J (t / m))^[m] x - (J mu)^[n] x‖) atTop
        (𝓝 ‖crandallLiggettSemigroup J t x - (J mu)^[n] x‖) :=
      ((hJ.tendsto_iter_resolvent_div (subset_closure ⟨L, hx⟩) ht_pos).sub tendsto_const_nhds).norm
    have hrhs : Tendsto
        (fun m : ℕ ↦ L * Real.sqrt ((t - (n : ℝ) * mu) ^ 2 + t ^ 2 / m + (n : ℝ) * mu ^ 2))
        atTop (𝓝 (L * Real.sqrt ((t - (n : ℝ) * mu) ^ 2 + (n : ℝ) * mu ^ 2))) := by
      have harg : Tendsto
          (fun m : ℕ ↦ (t - (n : ℝ) * mu) ^ 2 + t ^ 2 / (m : ℝ) + (n : ℝ) * mu ^ 2)
          atTop (𝓝 ((t - (n : ℝ) * mu) ^ 2 + 0 + (n : ℝ) * mu ^ 2)) :=
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (t ^ 2))).add
          tendsto_const_nhds
      simpa only [Function.comp_apply, add_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp harg).const_mul L
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    have hgrid := hJ.norm_iter_sub_iter_self_le hx (div_pos ht_pos hm_pos) hmu m n
    convert hgrid using 2; congr 1; field_simp [hm_pos.ne']

/-- The Crandall–Liggett semigroup `crandallLiggettSemigroup J t` is a contraction on
`closure (accretiveDomain J)`. -/
theorem IsAccretiveResolvent.norm_crandallLiggettSemigroup_sub_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x y : X}
    (hx : x ∈ closure (accretiveDomain J)) (hy : y ∈ closure (accretiveDomain J)) (t : ℝ) :
    ‖crandallLiggettSemigroup J t x - crandallLiggettSemigroup J t y‖ ≤ ‖x - y‖ := by
  have htend : Tendsto
      (fun n ↦ ‖crandallLiggettApprox J t n x - crandallLiggettApprox J t n y‖) atTop
      (𝓝 ‖crandallLiggettSemigroup J t x - crandallLiggettSemigroup J t y‖) :=
    ((hJ.tendsto_crandallLiggettApprox hx t).sub (hJ.tendsto_crandallLiggettApprox hy t)).norm
  exact le_of_tendsto htend
    (Eventually.of_forall fun n ↦ hJ.norm_crandallLiggettApprox_sub_le t n x y)

private lemma norm_crandallLiggettSemigroup_sub_self_zero_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {t : ℝ} (ht : 0 < t) : ‖crandallLiggettSemigroup J t x - x‖ ≤ L * t := by
  have htend : Tendsto (fun n : ℕ ↦ ‖(J (t / n))^[n] x - x‖) atTop
      (𝓝 ‖crandallLiggettSemigroup J t x - x‖) :=
    ((hJ.tendsto_iter_resolvent_div (subset_closure ⟨L, hx⟩) ht).sub tendsto_const_nhds).norm
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  calc ‖(J (t / n))^[n] x - x‖ ≤ (n : ℝ) * (t / n) * L :=
        hJ.norm_iter_sub_self_le hx (div_pos ht hn_pos) n
    _ = L * t := by field_simp [hn_pos.ne']

/-- Time-Lipschitz continuity of `crandallLiggettSemigroup J · x` on `[0, ∞)` when
`HasBoundedGeneratorAt J x L`. -/
theorem IsAccretiveResolvent.norm_crandallLiggettSemigroup_sub_self_le {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖crandallLiggettSemigroup J t x - crandallLiggettSemigroup J s x‖ ≤ L * |t - s| := by
  have hx_cl : x ∈ closure (accretiveDomain J) := subset_closure ⟨L, hx⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · rw [crandallLiggettSemigroup_zero, sub_zero, abs_of_pos ht_pos]
      exact norm_crandallLiggettSemigroup_sub_self_zero_le hJ hx ht_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [crandallLiggettSemigroup_zero, norm_sub_rev, zero_sub, abs_neg, abs_of_pos hs_pos]
      exact norm_crandallLiggettSemigroup_sub_self_zero_le hJ hx hs_pos
    · have hlhs : Tendsto (fun n : ℕ ↦ ‖(J (t / n))^[n] x - (J (s / n))^[n] x‖) atTop
          (𝓝 ‖crandallLiggettSemigroup J t x - crandallLiggettSemigroup J s x‖) :=
        ((hJ.tendsto_iter_resolvent_div hx_cl ht_pos).sub
          (hJ.tendsto_iter_resolvent_div hx_cl hs_pos)).norm
      have hrhs : Tendsto
          (fun n : ℕ ↦ L * Real.sqrt ((t - s) ^ 2 + (t ^ 2 + s ^ 2) / n)) atTop
          (𝓝 (L * |t - s|)) := by
        have harg : Tendsto (fun n : ℕ ↦ (t - s) ^ 2 + (t ^ 2 + s ^ 2) / (n : ℝ)) atTop
            (𝓝 ((t - s) ^ 2 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (t ^ 2 + s ^ 2))
        simpa only [Function.comp_apply, add_zero, Real.sqrt_sq_eq_abs] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp harg).const_mul L
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hgrid := hJ.norm_iter_sub_iter_self_le hx (div_pos ht_pos hn_pos)
        (div_pos hs_pos hn_pos) n n
      convert hgrid using 2; congr 1; field_simp [hn_pos.ne']; ring

/-- Strong continuity on `[0, ∞)` of `t ↦ crandallLiggettSemigroup J t x` for every
`x ∈ closure (accretiveDomain J)`. -/
theorem IsAccretiveResolvent.continuousOn_crandallLiggettSemigroup {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} (hx : x ∈ closure (accretiveDomain J)) :
    ContinuousOn (fun t ↦ crandallLiggettSemigroup J t x) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨y, ⟨L, hL⟩, hy_dist⟩ := Metric.mem_closure_iff.1 hx (ε / 3) (by positivity)
  have hL_nonneg : 0 ≤ L := hL.nonneg
  have hy_cl : y ∈ closure (accretiveDomain J) := subset_closure ⟨L, hL⟩
  refine ⟨ε / (3 * (L + 1)), by positivity, fun s hs hst ↦ ?_⟩
  have h1 : dist (crandallLiggettSemigroup J s x) (crandallLiggettSemigroup J s y) < ε / 3 := by
    rw [dist_eq_norm]
    exact (hJ.norm_crandallLiggettSemigroup_sub_le hx hy_cl s).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  have h2 : dist (crandallLiggettSemigroup J s y) (crandallLiggettSemigroup J t y) < ε / 3 := by
    rw [dist_eq_norm]
    have hst' : |s - t| < ε / (3 * (L + 1)) := by simpa [Real.dist_eq] using hst
    have hlt : L * |s - t| < ε / 3 :=
      calc L * |s - t| ≤ (L + 1) * |s - t| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L + 1) * (ε / (3 * (L + 1))) := mul_lt_mul_of_pos_left hst' (by positivity)
        _ = ε / 3 := by field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]
    exact (hJ.norm_crandallLiggettSemigroup_sub_self_le hL ht hs).trans_lt hlt
  have h3 : dist (crandallLiggettSemigroup J t y) (crandallLiggettSemigroup J t x) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact (hJ.norm_crandallLiggettSemigroup_sub_le hx hy_cl t).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  linarith [dist_triangle (crandallLiggettSemigroup J s x) (crandallLiggettSemigroup J s y)
      (crandallLiggettSemigroup J t x),
    dist_triangle (crandallLiggettSemigroup J s y) (crandallLiggettSemigroup J t y)
      (crandallLiggettSemigroup J t x)]

/-- The Crandall–Liggett semigroup preserves `HasBoundedGeneratorAt J · L`. -/
theorem IsAccretiveResolvent.hasBoundedGeneratorAt_crandallLiggettSemigroup {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L) (t : ℝ) :
    HasBoundedGeneratorAt J (crandallLiggettSemigroup J t x) L := by
  by_cases ht : t ≤ 0
  · rwa [crandallLiggettSemigroup_of_nonpos J ht]
  · push Not at ht
    intro lam hlam
    have hcont : Continuous (fun z : X ↦ ‖J lam z - z‖) :=
      ((hJ.lipschitzWith hlam).continuous.sub continuous_id).norm
    have htend : Tendsto (fun n : ℕ ↦ ‖J lam ((J (t / n))^[n] x) - (J (t / n))^[n] x‖) atTop
        (𝓝 ‖J lam (crandallLiggettSemigroup J t x) - crandallLiggettSemigroup J t x‖) :=
      hcont.continuousAt.tendsto.comp (hJ.tendsto_iter_resolvent_div (subset_closure ⟨L, hx⟩) ht)
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (hJ.hasBoundedGeneratorAt_iter hx
      (div_pos ht (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))) n) hlam

/-- The Crandall–Liggett semigroup leaves `closure (accretiveDomain J)` invariant. -/
theorem IsAccretiveResolvent.crandallLiggettSemigroup_mem_closure_accretiveDomain
    {J : ℝ → X → X} (hJ : IsAccretiveResolvent J) {x : X}
    (hx : x ∈ closure (accretiveDomain J)) (t : ℝ) :
    crandallLiggettSemigroup J t x ∈ closure (accretiveDomain J) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, ⟨L, hL⟩, hy_dist⟩ := Metric.mem_closure_iff.1 hx ε hε
  refine ⟨crandallLiggettSemigroup J t y,
    ⟨L, hJ.hasBoundedGeneratorAt_crandallLiggettSemigroup hL t⟩, ?_⟩
  rw [dist_eq_norm]
  exact (hJ.norm_crandallLiggettSemigroup_sub_le hx (subset_closure ⟨L, hL⟩) t).trans_lt
    (by simpa [dist_eq_norm] using hy_dist)

private lemma floor_mul_bounds {t mu : ℝ} (ht : 0 ≤ t) (hmu : 0 < mu) :
    (Nat.floor (t / mu) : ℝ) * mu ≤ t ∧ t - (Nat.floor (t / mu) : ℝ) * mu < mu := by
  refine ⟨(le_div_iff₀ hmu).1 (Nat.floor_le (div_nonneg ht hmu.le)), ?_⟩
  linarith [(div_lt_iff₀ hmu).1 (Nat.lt_floor_add_one (t / mu))]

private lemma crandallLiggettSemigroup_add_of_bounded {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} {L : ℝ} (hx : HasBoundedGeneratorAt J x L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    crandallLiggettSemigroup J (s + t) x =
      crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x) := by
  have hSt := hJ.hasBoundedGeneratorAt_crandallLiggettSemigroup hx t
  have hL : 0 ≤ L := hx.nonneg
  suffices hzero : ‖crandallLiggettSemigroup J (s + t) x -
      crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x)‖ ≤ 0 from
    sub_eq_zero.1 (norm_le_zero_iff.1 hzero)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 + s + t) / (ε / 3 / (L + 1)) ^ 2)
  set mu : ℝ := 1 / ((k : ℝ) + 1)
  have hmu : 0 < mu := by positivity
  have hmu_le_one : mu ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hmu_small : mu * (4 + s + t) < (ε / 3 / (L + 1)) ^ 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [show mu * (4 + s + t) = (4 + s + t) / ((k : ℝ) + 1) by
        simp [mu, div_eq_mul_inv, mul_comm], div_lt_iff₀ hk_pos]
    have hlt := (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < ε / 3 / (L + 1)))).1 hk
    nlinarith [sq_pos_of_pos (by positivity : 0 < ε / 3 / (L + 1))]
  set m : ℕ := Nat.floor (s / mu)
  set n : ℕ := Nat.floor (t / mu)
  obtain ⟨hm_le, hs_lt⟩ := floor_mul_bounds hs hmu
  obtain ⟨hn_le, ht_lt⟩ := floor_mul_bounds ht hmu
  have h1 : ‖crandallLiggettSemigroup J (s + t) x - (J mu)^[m + n] x‖ < ε / 3 := by
    refine (hJ.norm_crandallLiggettSemigroup_sub_iter_le hx (add_nonneg hs ht) hmu
      (m + n)).trans_lt (mul_sqrt_lt_of_bound hL (by positivity) (by positivity) ?_ hmu_small)
    have hd1 : 0 ≤ (s + t) - ((m + n : ℕ) : ℝ) * mu := by push_cast; linarith
    have hd2 : (s + t) - ((m + n : ℕ) : ℝ) * mu ≤ 2 * mu := by push_cast; linarith
    have hlin : ((m + n : ℕ) : ℝ) * mu ≤ s + t := by push_cast; linarith
    nlinarith [sq_nonneg mu]
  have h2 : ‖(J mu)^[m + n] x - (J mu)^[m] (crandallLiggettSemigroup J t x)‖ < ε / 3 := by
    rw [Function.iterate_add_apply]
    have hcontr := hJ.norm_iter_sub_le hmu m ((J mu)^[n] x) (crandallLiggettSemigroup J t x)
    rw [norm_sub_rev ((J mu)^[n] x)] at hcontr
    refine hcontr.trans_lt ((hJ.norm_crandallLiggettSemigroup_sub_iter_le hx ht hmu n).trans_lt
      (mul_sqrt_lt_of_bound hL (by positivity) (by positivity) ?_ hmu_small))
    nlinarith [sq_nonneg mu]
  have h3 : ‖(J mu)^[m] (crandallLiggettSemigroup J t x) -
      crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x)‖ < ε / 3 := by
    rw [norm_sub_rev]
    refine (hJ.norm_crandallLiggettSemigroup_sub_iter_le hSt hs hmu m).trans_lt
      (mul_sqrt_lt_of_bound hL (by positivity) (by positivity) ?_ hmu_small)
    nlinarith [sq_nonneg mu]
  linarith [norm_sub_le_norm_sub_add_norm_sub (crandallLiggettSemigroup J (s + t) x)
      ((J mu)^[m + n] x) (crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x)),
    norm_sub_le_norm_sub_add_norm_sub ((J mu)^[m + n] x)
      ((J mu)^[m] (crandallLiggettSemigroup J t x))
      (crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x))]

/-- **Semigroup law** for the Crandall–Liggett semigroup: for `x ∈ closure (accretiveDomain J)`
and `s, t ≥ 0`, `S(s + t) x = S(s) (S(t) x)`. -/
theorem IsAccretiveResolvent.crandallLiggettSemigroup_add {J : ℝ → X → X}
    (hJ : IsAccretiveResolvent J) {x : X} (hx : x ∈ closure (accretiveDomain J))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    crandallLiggettSemigroup J (s + t) x =
      crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x) := by
  suffices hzero : ‖crandallLiggettSemigroup J (s + t) x -
      crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x)‖ ≤ 0 from
    sub_eq_zero.1 (norm_le_zero_iff.1 hzero)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨y, ⟨L, hL⟩, hy_dist⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  have hy_cl : y ∈ closure (accretiveDomain J) := subset_closure ⟨L, hL⟩
  have h1 :
      ‖crandallLiggettSemigroup J (s + t) x - crandallLiggettSemigroup J (s + t) y‖ < ε / 2 :=
    (hJ.norm_crandallLiggettSemigroup_sub_le hx hy_cl (s + t)).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  have h2 : ‖crandallLiggettSemigroup J (s + t) y -
      crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x)‖ < ε / 2 := by
    rw [crandallLiggettSemigroup_add_of_bounded hJ hL hs ht]
    have hStep := hJ.norm_crandallLiggettSemigroup_sub_le
      (hJ.crandallLiggettSemigroup_mem_closure_accretiveDomain hy_cl t)
      (hJ.crandallLiggettSemigroup_mem_closure_accretiveDomain hx t) s
    have hStep2 := hJ.norm_crandallLiggettSemigroup_sub_le hy_cl hx t
    rw [norm_sub_rev y x] at hStep2
    exact (hStep.trans hStep2).trans_lt (by simpa [dist_eq_norm] using hy_dist)
  linarith [norm_sub_le_norm_sub_add_norm_sub (crandallLiggettSemigroup J (s + t) x)
    (crandallLiggettSemigroup J (s + t) y)
    (crandallLiggettSemigroup J s (crandallLiggettSemigroup J t x))]

/-- **Trotter–Kato / Bénilan–Crandall resolvent-to-semigroup stability**: if `J k` and `J_inf` are
accretive resolvents on a real Banach space `X` with `J k lam z → J_inf lam z` for all `lam > 0`
and `z : X`, and `x₀ k → x_inf` with `x₀ k ∈ closure (accretiveDomain (J k))` and
`x_inf ∈ closure (accretiveDomain J_inf)`, then `crandallLiggettSemigroup (J k) t (x₀ k)` converges
uniformly on `[0, T]` to `crandallLiggettSemigroup J_inf t x_inf` for every `T ≥ 0`. -/
theorem tendstoUniformlyOn_crandallLiggettSemigroup_of_tendsto_resolvent
    {J : ℕ → ℝ → X → X} {J_inf : ℝ → X → X}
    (hJ : ∀ k, IsAccretiveResolvent (J k)) (hJ_inf : IsAccretiveResolvent J_inf)
    {x₀ : ℕ → X} {x_inf : X}
    (hx₀_dom : ∀ k, x₀ k ∈ closure (accretiveDomain (J k)))
    (hx_inf : x_inf ∈ closure (accretiveDomain J_inf))
    (hx₀ : Tendsto x₀ atTop (𝓝 x_inf))
    (hconv : ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ z : X,
      Tendsto (fun k ↦ J k lam z) atTop (𝓝 (J_inf lam z)))
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun k t ↦ crandallLiggettSemigroup (J k) t (x₀ k))
      (fun t ↦ crandallLiggettSemigroup J_inf t x_inf) atTop (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases hT.eq_or_lt with rfl | hT_pos
  · filter_upwards [eventually_norm_sub_lt hx₀ hε] with k hk t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [crandallLiggettSemigroup_zero, crandallLiggettSemigroup_zero, dist_comm, dist_eq_norm]
    exact hk
  · obtain ⟨y, ⟨L, hL⟩, hy_dist⟩ := Metric.mem_closure_iff.1 hx_inf (ε / 10) (by positivity)
    have hL_nonneg : 0 ≤ L := hL.nonneg
    set δ : ℝ := ε / (10 * (L + 1))
    have hδ : 0 < δ := by positivity
    set z_inf : X := J_inf δ y
    set z : ℕ → X := fun k ↦ J k δ y
    have hz_inf_bg : HasBoundedGeneratorAt J_inf z_inf L :=
      hJ_inf.hasBoundedGeneratorAt_apply hL hδ
    have hz_inf_cl : z_inf ∈ closure (accretiveDomain J_inf) := subset_closure ⟨L, hz_inf_bg⟩
    have hz_conv : Tendsto z atTop (𝓝 z_inf) := hconv hδ y
    have hz_inf_dist : ‖z_inf - x_inf‖ < 2 * ε / 10 := by
      have h1 : ‖z_inf - y‖ < ε / 10 :=
        calc ‖J_inf δ y - y‖ ≤ δ * L := hL hδ
          _ < δ * (L + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
          _ = ε / 10 := by simp only [δ]; field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]
      have h2 : ‖y - x_inf‖ < ε / 10 := by
        rw [norm_sub_rev]; simpa [dist_eq_norm] using hy_dist
      linarith [norm_sub_le_norm_sub_add_norm_sub z_inf y x_inf]
    have hrate_ev : ∀ᶠ k in atTop, ‖z k - y‖ / δ ≤ L + 1 := by
      have htend : Tendsto (fun k ↦ ‖z k - y‖ / δ) atTop (𝓝 (‖z_inf - y‖ / δ)) :=
        ((hz_conv.sub tendsto_const_nhds).norm).div_const δ
      have hle : ‖z_inf - y‖ / δ ≤ L := (div_le_iff₀ hδ).2 (by simpa [mul_comm] using hL hδ)
      exact ((tendsto_order.1 htend).2 (L + 1) (by linarith)).mono fun _ h ↦ h.le
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * T ^ 2 / (ε / 10 / (L + 1 + 1)) ^ 2)
    set N' : ℕ := max N 1
    have hN'_pos : (0 : ℝ) < N' := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right N 1))
    set mu : ℝ := T / N'
    have hmu : 0 < mu := div_pos hT_pos hN'_pos
    have hmu_le_T : mu ≤ T := (div_le_iff₀ hN'_pos).2 (by
      have h1 : (1 : ℝ) ≤ N' := by exact_mod_cast le_max_right N 1
      nlinarith)
    have hgrid_M : mu ^ 2 + T * mu < (ε / 10 / (L + 1 + 1)) ^ 2 := by
      have h1 : mu ^ 2 + T * mu ≤ 2 * T ^ 2 / N' := by
        have hsq : mu ^ 2 ≤ T * mu := by nlinarith
        have htm : T * mu = T ^ 2 / N' := by simp only [mu]; ring
        have h2 : 2 * T ^ 2 / (N' : ℝ) = T ^ 2 / N' + T ^ 2 / N' := by ring
        linarith
      have hN'_gt : 2 * T ^ 2 / (ε / 10 / (L + 1 + 1)) ^ 2 < N' :=
        lt_of_lt_of_le hN (Nat.cast_le.2 (le_max_left N 1))
      have h2 : 2 * T ^ 2 / (N' : ℝ) < (ε / 10 / (L + 1 + 1)) ^ 2 := by
        rw [div_lt_iff₀ hN'_pos]
        have := (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < ε / 10 / (L + 1 + 1)))).1 hN'_gt
        linarith
      exact h1.trans_lt h2
    have hiter_ev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (N' + 1),
        ‖(J k mu)^[m] (z k) - (J_inf mu)^[m] z_inf‖ < ε / 10 := by
      rw [eventually_all_finset]
      intro m _
      exact eventually_norm_sub_lt
        (tendsto_iter_resolvent_of_tendsto hJ hmu (hconv hmu) hz_conv m) (by positivity)
    filter_upwards [hrate_ev, hiter_ev,
      eventually_norm_sub_lt hz_conv (by positivity : 0 < ε / 10),
      eventually_norm_sub_lt hx₀ (by positivity : 0 < ε / 10)]
      with k hk_rate hk_iter hk_z hk_x₀ t ht
    rw [dist_comm, dist_eq_norm]
    have hz_k_bg : HasBoundedGeneratorAt (J k) (z k) (L + 1) :=
      ((hJ k).hasBoundedGeneratorAt_resolvent hδ y).mono hk_rate
    have hz_k_cl : z k ∈ closure (accretiveDomain (J k)) := subset_closure ⟨L + 1, hz_k_bg⟩
    set m : ℕ := Nat.floor (t / mu)
    have hm_mem : m ∈ Finset.range (N' + 1) := by
      refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ((div_le_iff₀ hmu).2 ?_)))
      calc t ≤ T := ht.2
        _ = (N' : ℝ) * mu := by simp only [mu]; field_simp [hN'_pos.ne']
    obtain ⟨hm_mu_le, ht_sub_lt⟩ := floor_mul_bounds ht.1 hmu
    have hrad_le : (t - (m : ℝ) * mu) ^ 2 + (m : ℝ) * mu ^ 2 ≤ mu ^ 2 + T * mu := by
      have : (m : ℝ) * mu ≤ T := hm_mu_le.trans ht.2
      nlinarith
    have hT1 :
        ‖crandallLiggettSemigroup (J k) t (x₀ k) - crandallLiggettSemigroup (J k) t (z k)‖ <
          4 * ε / 10 := by
      have hcontr := (hJ k).norm_crandallLiggettSemigroup_sub_le (hx₀_dom k) hz_k_cl t
      have h1 := norm_sub_le_norm_sub_add_norm_sub (x₀ k) x_inf (z k)
      have h2 := norm_sub_le_norm_sub_add_norm_sub x_inf z_inf (z k)
      rw [norm_sub_rev x_inf z_inf, norm_sub_rev z_inf (z k)] at h2
      linarith
    have hT2 : ‖crandallLiggettSemigroup (J k) t (z k) - (J k mu)^[m] (z k)‖ < ε / 10 :=
      ((hJ k).norm_crandallLiggettSemigroup_sub_iter_le hz_k_bg ht.1 hmu m).trans_lt
        (mul_sqrt_lt_of_bound (by linarith) (by positivity) (by positivity) hrad_le hgrid_M)
    have hT3 : ‖(J k mu)^[m] (z k) - (J_inf mu)^[m] z_inf‖ < ε / 10 := hk_iter m hm_mem
    have hT4 : ‖(J_inf mu)^[m] z_inf - crandallLiggettSemigroup J_inf t z_inf‖ < ε / 10 := by
      rw [norm_sub_rev]
      exact (hJ_inf.norm_crandallLiggettSemigroup_sub_iter_le
        (hz_inf_bg.mono (by linarith : L ≤ L + 1)) ht.1 hmu m).trans_lt
        (mul_sqrt_lt_of_bound (by linarith) (by positivity) (by positivity) hrad_le hgrid_M)
    have hT5 :
        ‖crandallLiggettSemigroup J_inf t z_inf - crandallLiggettSemigroup J_inf t x_inf‖ <
          2 * ε / 10 :=
      (hJ_inf.norm_crandallLiggettSemigroup_sub_le hz_inf_cl hx_inf t).trans_lt hz_inf_dist
    linarith [
      norm_sub_le_norm_sub_add_norm_sub (crandallLiggettSemigroup (J k) t (x₀ k))
        (crandallLiggettSemigroup (J k) t (z k)) (crandallLiggettSemigroup J_inf t x_inf),
      norm_sub_le_norm_sub_add_norm_sub (crandallLiggettSemigroup (J k) t (z k))
        ((J k mu)^[m] (z k)) (crandallLiggettSemigroup J_inf t x_inf),
      norm_sub_le_norm_sub_add_norm_sub ((J k mu)^[m] (z k))
        ((J_inf mu)^[m] z_inf) (crandallLiggettSemigroup J_inf t x_inf),
      norm_sub_le_norm_sub_add_norm_sub ((J_inf mu)^[m] z_inf)
        (crandallLiggettSemigroup J_inf t z_inf) (crandallLiggettSemigroup J_inf t x_inf)]

end Complete

end CrandallLiggett

/-! ### 3. Crandall–Tartar Lemma -/

section CrandallTartar

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma abs_sub_eq_max_add_max (a b : ℝ) :
    |a - b| = max (a - b) 0 + max (b - a) 0 := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h),
      max_eq_left (sub_nonneg.2 h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h),
      max_eq_right (sub_nonpos.2 h)]; ring

private lemma integral_abs_sub_eq_posPart_add {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    ∫ x, |u x - v x| ∂μ = (∫ x, max (u x - v x) 0 ∂μ) + (∫ x, max (v x - u x) 0 ∂μ) := by
  simp_rw [abs_sub_eq_max_add_max]
  exact integral_add ((hu.sub hv).sup (integrable_zero α ℝ μ))
    ((hv.sub hu).sup (integrable_zero α ℝ μ))

/-- **Crandall–Tartar positive-part contraction**: if `T` preserves order from `{u, v}` to
`u ⊔ v` and preserves the integrals of `v` and `u ⊔ v`, then
`∫ max (T u - T v) 0 ∂μ ≤ ∫ max (u - v) 0 ∂μ`. -/
theorem crandallTartar_posPart_le {T : (α → ℝ) → (α → ℝ)} {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hTu : Integrable (T u) μ) (hTv : Integrable (T v) μ)
    (hTmax : Integrable (T (fun x ↦ max (u x) (v x))) μ)
    (hle_u : T u ≤ᵐ[μ] T (fun x ↦ max (u x) (v x)))
    (hle_v : T v ≤ᵐ[μ] T (fun x ↦ max (u x) (v x)))
    (hint_v : ∫ x, T v x ∂μ = ∫ x, v x ∂μ)
    (hint_max : ∫ x, T (fun x ↦ max (u x) (v x)) x ∂μ = ∫ x, max (u x) (v x) ∂μ) :
    ∫ x, max (T u x - T v x) 0 ∂μ ≤ ∫ x, max (u x - v x) 0 ∂μ := by
  have hle_ae : (fun x ↦ max (T u x - T v x) 0) ≤ᵐ[μ]
      fun x ↦ T (fun y ↦ max (u y) (v y)) x - T v x := by
    filter_upwards [hle_u, hle_v] with x hxu hxv
    simp only [max_le_iff]; constructor <;> linarith
  calc
    ∫ x, max (T u x - T v x) 0 ∂μ
        ≤ ∫ x, (T (fun y ↦ max (u y) (v y)) x - T v x) ∂μ :=
          integral_mono_ae ((hTu.sub hTv).sup (integrable_zero α ℝ μ)) (hTmax.sub hTv) hle_ae
    _ = (∫ x, T (fun y ↦ max (u y) (v y)) x ∂μ) - (∫ x, T v x ∂μ) := integral_sub hTmax hTv
    _ = (∫ x, max (u x) (v x) ∂μ) - (∫ x, v x ∂μ) := by rw [hint_max, hint_v]
    _ = ∫ x, (max (u x) (v x) - v x) ∂μ := (integral_sub (hu.sup hv) hv).symm
    _ = ∫ x, max (u x - v x) 0 ∂μ := by congr 1; ext x; rw [← max_sub_sub_right, sub_self]

/-- **Crandall–Tartar `L¹` contraction**: if `T` preserves order from `{u, v}` to `u ⊔ v` and
preserves the integrals of `u`, `v`, and `u ⊔ v`, then `∫ |T u - T v| ∂μ ≤ ∫ |u - v| ∂μ`. -/
theorem crandallTartar_abs_le {T : (α → ℝ) → (α → ℝ)} {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hTu : Integrable (T u) μ) (hTv : Integrable (T v) μ)
    (hTmax : Integrable (T (fun x ↦ max (u x) (v x))) μ)
    (hle_u : T u ≤ᵐ[μ] T (fun x ↦ max (u x) (v x)))
    (hle_v : T v ≤ᵐ[μ] T (fun x ↦ max (u x) (v x)))
    (hint_u : ∫ x, T u x ∂μ = ∫ x, u x ∂μ)
    (hint_v : ∫ x, T v x ∂μ = ∫ x, v x ∂μ)
    (hint_max : ∫ x, T (fun x ↦ max (u x) (v x)) x ∂μ = ∫ x, max (u x) (v x) ∂μ) :
    ∫ x, |T u x - T v x| ∂μ ≤ ∫ x, |u x - v x| ∂μ := by
  have h1 := crandallTartar_posPart_le hu hv hTu hTv hTmax hle_u hle_v hint_v hint_max
  have hcomm : (fun x ↦ max (v x) (u x)) = fun x ↦ max (u x) (v x) := by ext x; exact max_comm _ _
  have h2 := crandallTartar_posPart_le hv hu hTv hTu (hcomm ▸ hTmax) (hcomm ▸ hle_v)
    (hcomm ▸ hle_u) hint_u (by simpa only [hcomm] using hint_max)
  rw [integral_abs_sub_eq_posPart_add hTu hTv, integral_abs_sub_eq_posPart_add hu hv]
  linarith

/-- **Full Crandall–Tartar equivalence (`TFAE`)**: for an integral-preserving map `T` on a
`⊔`-closed domain `D` of integrable functions, order preservation, positive-part contraction,
and `L¹` contraction are mutually equivalent. -/
theorem crandallTartar_tfae {D : Set (α → ℝ)} {T : (α → ℝ) → (α → ℝ)}
    (hD_int : ∀ ⦃u⦄, u ∈ D → Integrable u μ)
    (hD_sup : ∀ ⦃u v⦄, u ∈ D → v ∈ D → (fun x ↦ max (u x) (v x)) ∈ D)
    (hT_int : ∀ ⦃u⦄, u ∈ D → Integrable (T u) μ)
    (hT_eq : ∀ ⦃u⦄, u ∈ D → ∫ x, T u x ∂μ = ∫ x, u x ∂μ) :
    List.TFAE [
      ∀ ⦃u v⦄, u ∈ D → v ∈ D → u ≤ᵐ[μ] v → T u ≤ᵐ[μ] T v,
      ∀ ⦃u v⦄, u ∈ D → v ∈ D →
        ∫ x, max (T u x - T v x) 0 ∂μ ≤ ∫ x, max (u x - v x) 0 ∂μ,
      ∀ ⦃u v⦄, u ∈ D → v ∈ D → ∫ x, |T u x - T v x| ∂μ ≤ ∫ x, |u x - v x| ∂μ
    ] := by
  tfae_have 1 → 2 := fun hmono u v hu hv ↦
    crandallTartar_posPart_le (hD_int hu) (hD_int hv) (hT_int hu) (hT_int hv)
      (hT_int (hD_sup hu hv))
      (hmono hu (hD_sup hu hv) (Eventually.of_forall fun x ↦ le_max_left (u x) (v x)))
      (hmono hv (hD_sup hu hv) (Eventually.of_forall fun x ↦ le_max_right (u x) (v x)))
      (hT_eq hv) (hT_eq (hD_sup hu hv))
  tfae_have 2 → 3 := fun hpos u v hu hv ↦ by
    rw [integral_abs_sub_eq_posPart_add (hT_int hu) (hT_int hv),
      integral_abs_sub_eq_posPart_add (hD_int hu) (hD_int hv)]
    linarith [hpos hu hv, hpos hv hu]
  tfae_have 3 → 2 := fun habs u v hu hv ↦ by
    have h2pos : ∀ a b : ℝ, 2 * max (a - b) 0 = |a - b| + (a - b) := fun a b ↦ by
      rcases le_total a b with h | h
      · rw [max_eq_right (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [max_eq_left (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 h)]; ring
    have hiden : ∀ f g : α → ℝ, Integrable f μ → Integrable g μ →
        2 * ∫ x, max (f x - g x) 0 ∂μ =
          (∫ x, |f x - g x| ∂μ) + ((∫ x, f x ∂μ) - (∫ x, g x ∂μ)) := by
      intro f g hf hg
      rw [← integral_const_mul]
      simp_rw [h2pos]
      have h1 : Integrable (fun x ↦ |f x - g x|) μ := (hf.sub hg).abs
      have h2 : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
      rw [integral_add h1 h2, integral_sub hf hg]
    have hL := hiden (T u) (T v) (hT_int hu) (hT_int hv)
    have hR := hiden u v (hD_int hu) (hD_int hv)
    rw [hT_eq hu, hT_eq hv] at hL
    linarith [habs hu hv]
  tfae_have 2 → 1 := fun hpos u v hu hv huv ↦ by
    have hrhs : ∫ x, max (u x - v x) 0 ∂μ = 0 := by
      have h0 : (fun x ↦ max (u x - v x) 0) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        huv.mono fun x hx ↦ max_eq_right (sub_nonpos.2 hx)
      rw [integral_congr_ae h0, integral_zero]
    have hnonneg : 0 ≤ᵐ[μ] fun x ↦ max (T u x - T v x) 0 :=
      Eventually.of_forall fun _ ↦ le_max_right _ _
    have hint : Integrable (fun x ↦ max (T u x - T v x) 0) μ :=
      ((hT_int hu).sub (hT_int hv)).sup (integrable_zero α ℝ μ)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1
      (le_antisymm ((hpos hu hv).trans_eq hrhs) (integral_nonneg_of_ae hnonneg))
    filter_upwards [hae0] with x hx
    linarith [le_max_left (T u x - T v x) 0, show max (T u x - T v x) 0 = 0 from hx]
  tfae_finish

end CrandallTartar

/-! ### 4. Kolmogorov–Riesz `L¹(ℝ)` Precompactness -/

section KolmogorovRiesz

private lemma eLpNorm_one_eq_ofReal_integral_abs {f : ℝ → ℝ} (hf : Integrable f volume) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x, |f x|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf]
  rfl

/-- **Kolmogorov–Riesz `L¹(ℝ)` precompactness**: any sequence `f : ℕ → ℝ → ℝ` of integrable
functions that is uniformly bounded in `L¹(ℝ)`, uniformly translation-equicontinuous in `L¹(ℝ)`,
and uniformly tight at infinity admits an `L¹(ℝ)`-convergent subsequence. -/
theorem exists_subseq_tendsto_L1_of_kolmogorovRiesz (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Integrable (f n))
    (hbdd : ∃ C : ℝ, ∀ n, ∫ x, |f n x| ≤ C)
    (htrans : ∀ ε > 0, ∃ δ > 0, ∀ n (h : ℝ), |h| < δ → ∫ x, |f n (x + h) - f n x| < ε)
    (htight : ∀ ε > 0, ∃ R > 0, ∀ n, ∫ x in {x : ℝ | R < |x|}, |f n x| < ε) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ ∫ x, |f (φ n) x - g x|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let F : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun n ↦ (hf n).toL1 (f n)
  have hF_ae : ∀ n, (F n : ℝ → ℝ) =ᵐ[volume] f n := fun n ↦ (hf n).coeFn_toL1
  let S : Set (Lp ℝ 1 (volume : Measure ℝ)) := Set.range F
  have hS_bdd : ∀ u ∈ S, eLpNorm u 1 volume ≤ ENNReal.ofReal (max C 0) := by
    rintro u ⟨n, rfl⟩
    rw [eLpNorm_congr_ae (hF_ae n), eLpNorm_one_eq_ofReal_integral_abs (hf n)]
    exact ENNReal.ofReal_le_ofReal ((hC n).trans (le_max_left C 0))
  have hS_trans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ u ∈ S, ∀ h : ℝ, ‖h‖ < δ →
      eLpNorm (fun x ↦ u (x + h) - u x) 1 volume ≤ ε := by
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ le_top⟩
    · obtain ⟨δ, hδ, hδ_bound⟩ := htrans ε.toReal (ENNReal.toReal_pos hε.ne' hε_top.ne)
      refine ⟨δ, hδ, ?_⟩
      rintro u ⟨n, rfl⟩ h hh
      have hshift : (fun x ↦ (F n : ℝ → ℝ) (x + h)) =ᵐ[volume] fun x ↦ f n (x + h) :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp (hF_ae n)
      have hsub_ae : (fun x ↦ (F n : ℝ → ℝ) (x + h) - (F n : ℝ → ℝ) x) =ᵐ[volume]
          fun x ↦ f n (x + h) - f n x :=
        hshift.sub (hF_ae n)
      have hint_sub : Integrable (fun x ↦ f n (x + h) - f n x) volume :=
        ((hf n).comp_add_right h).sub (hf n)
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_one_eq_ofReal_integral_abs hint_sub]
      calc
        ENNReal.ofReal (∫ x, |f n (x + h) - f n x|)
            ≤ ENNReal.ofReal ε.toReal :=
              ENNReal.ofReal_le_ofReal (hδ_bound n h (by simpa [Real.norm_eq_abs] using hh)).le
        _ = ε := ENNReal.ofReal_toReal hε_top.ne
  have hS_tight : UnifTight (fun i : S ↦ ⇑(i : Lp ℝ 1 (volume : Measure ℝ))) 1 volume := by
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, by simp⟩
    · obtain ⟨R, hR, hR_bound⟩ := htight ε.toReal (ENNReal.toReal_pos hε.ne' hε_top.ne)
      refine ⟨Metric.closedBall (0 : ℝ) R, measure_closedBall_lt_top.ne, fun i ↦ ?_⟩
      obtain ⟨n, hn⟩ := i.property
      have hcompl : (Metric.closedBall (0 : ℝ) R)ᶜ = {x : ℝ | R < |x|} := by
        ext x; simp [Metric.mem_closedBall]
      have hind_ae : (Metric.closedBall (0 : ℝ) R)ᶜ.indicator (⇑(i : Lp ℝ 1 volume)) =ᵐ[volume]
          (Metric.closedBall (0 : ℝ) R)ᶜ.indicator (f n) := by
        rw [← hn]
        filter_upwards [hF_ae n] with x hx
        by_cases hx' : x ∈ (Metric.closedBall (0 : ℝ) R)ᶜ <;> simp [hx', hx]
      rw [eLpNorm_congr_ae hind_ae,
        eLpNorm_one_eq_ofReal_integral_abs ((hf n).indicator measurableSet_closedBall.compl)]
      have habs_ind : (fun x ↦ |(Metric.closedBall (0 : ℝ) R)ᶜ.indicator (f n) x|) =
          (Metric.closedBall (0 : ℝ) R)ᶜ.indicator (fun x ↦ |f n x|) := by
        ext x; by_cases hx' : x ∈ (Metric.closedBall (0 : ℝ) R)ᶜ <;> simp [hx']
      rw [habs_ind, integral_indicator measurableSet_closedBall.compl, hcompl]
      calc
        ENNReal.ofReal (∫ x in {x : ℝ | R < |x|}, |f n x|)
            ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (hR_bound n).le
        _ = ε := ENNReal.ofReal_toReal hε_top.ne
  have hK : IsCompact (closure S) :=
    TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight ENNReal.one_ne_top
      ENNReal.ofReal_ne_top hS_bdd hS_trans hS_tight
  obtain ⟨gL1, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hK.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  refine ⟨⇑gL1, L1.integrable_coeFn gL1, φ, hφ_mono, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.1 hφ_tendsto).congr fun n ↦ ?_
  rw [Function.comp_apply, dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (F (φ n)) gL1, hF_ae (φ n)] with x hx_sub hx_toL1
  simp only [Pi.sub_apply, Real.norm_eq_abs, hx_sub, hx_toL1]

end KolmogorovRiesz

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar exponential-decay resolvent `(I + lam I)⁻¹ x = (1 + lam)⁻¹ • x` on any real normed
space `X`. -/
def expDecayResolvent (lam : ℝ) (x : X) : X :=
  (1 + lam)⁻¹ • x

theorem expDecayResolvent_def (lam : ℝ) (x : X) :
    expDecayResolvent lam x = (1 + lam)⁻¹ • x := rfl

/-- Positive witness: `expDecayResolvent` is an accretive resolvent on every real normed space. -/
theorem isAccretiveResolvent_expDecayResolvent :
    IsAccretiveResolvent (expDecayResolvent (X := X)) := by
  refine ⟨fun lam hlam x y ↦ ?_, fun lam mu hlam hmu x ↦ ?_⟩
  · rw [expDecayResolvent_def, expDecayResolvent_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hinv : (1 + lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [norm_nonneg (x - y)]
  · simp only [expDecayResolvent_def, smul_smul, ← add_smul]
    congr 1
    field_simp [show (1 + lam : ℝ) ≠ 0 by positivity,
      show (1 + mu : ℝ) ≠ 0 by positivity, hmu.ne']
    ring

/-- Every `x : X` satisfies `HasBoundedGeneratorAt expDecayResolvent x ‖x‖`. -/
theorem hasBoundedGeneratorAt_expDecayResolvent (x : X) :
    HasBoundedGeneratorAt (expDecayResolvent (X := X)) x ‖x‖ := by
  intro lam hlam
  have hsub : (1 + lam)⁻¹ • x - x = (-(lam / (1 + lam))) • x := by
    have h1 : (1 + lam)⁻¹ • x - (1 : ℝ) • x = ((1 + lam)⁻¹ - 1) • x := (sub_smul _ _ _).symm
    rw [one_smul] at h1
    rw [h1]; congr 1
    field_simp [show (1 + lam : ℝ) ≠ 0 by positivity]; ring
  rw [expDecayResolvent_def, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos hlam (by positivity))]
  exact mul_le_mul_of_nonneg_right (div_le_self hlam.le (by linarith)) (norm_nonneg x)

/-- On any real Banach space, `expDecayResolvent` generates the exponential-decay semigroup
`t ↦ Real.exp (-t) • x` for all `t ≥ 0`. -/
theorem crandallLiggettSemigroup_expDecayResolvent [CompleteSpace X] {t : ℝ} (ht : 0 ≤ t) (x : X) :
    crandallLiggettSemigroup (expDecayResolvent (X := X)) t x = Real.exp (-t) • x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hiter : ∀ n : ℕ, (expDecayResolvent (t / n))^[n] x = (((1 + t / n) ^ n)⁻¹) • x := by
      intro n
      have haux : ∀ k : ℕ, (expDecayResolvent (t / n))^[k] x = (((1 + t / n) ^ k)⁻¹) • x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Function.iterate_succ_apply', ih, expDecayResolvent_def, smul_smul, pow_succ',
              mul_inv]
      exact haux n
    have hscalar : Tendsto (fun n : ℕ ↦ ((1 + t / n) ^ n)⁻¹) atTop (𝓝 (Real.exp (-t))) := by
      rw [Real.exp_neg]
      exact (Real.tendsto_one_add_div_pow_exp t).inv₀ (Real.exp_ne_zero t)
    have htend1 : Tendsto (fun n : ℕ ↦ (expDecayResolvent (t / n))^[n] x) atTop
        (𝓝 (Real.exp (-t) • x)) := by simpa only [hiter] using hscalar.smul_const x
    have htend2 := isAccretiveResolvent_expDecayResolvent.tendsto_iter_resolvent_div
      (subset_closure ⟨‖x‖, hasBoundedGeneratorAt_expDecayResolvent x⟩) ht_pos
    exact tendsto_nhds_unique htend2 htend1

/-- Negative witness on `ℝ`: dilation `x ↦ 2 * x` is not an accretive resolvent. -/
theorem not_isAccretiveResolvent_two_smul :
    ¬ IsAccretiveResolvent (fun _ (x : ℝ) ↦ 2 * x) := by
  intro h; have h1 := h.norm_sub_le zero_lt_one (1 : ℝ) 0; norm_num at h1

/-- Negative witness on `ℝ`: for the zero resolvent `J _ _ = 0`, the nonzero element `1` does not
satisfy `HasBoundedGeneratorAt`. -/
theorem not_hasBoundedGeneratorAt_zeroResolvent :
    ¬ ∃ L : ℝ, HasBoundedGeneratorAt (fun _ (_ : ℝ) ↦ (0 : ℝ)) 1 L := by
  rintro ⟨L, hL⟩
  have h1 := hL (by positivity : 0 < (1 / (|L| + 2) : ℝ))
  simp only [zero_sub, norm_neg, norm_one] at h1
  have hle : (1 / (|L| + 2)) * L ≤ |L| / (|L| + 2) := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_abs_self L) (by positivity)
  have hlt : |L| / (|L| + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith [abs_nonneg L])
  linarith

/-- Positive witness for Crandall–Tartar on `L¹(ℝ)`: spatial translation `u ↦ (x ↦ u (x + c))`
is order- and integral-preserving, hence `L¹`-contractive via `crandallTartar_abs_le`. -/
theorem crandallTartar_translation_witness (c : ℝ) {u v : ℝ → ℝ}
    (hu : Integrable u) (hv : Integrable v) :
    ∫ x, |u (x + c) - v (x + c)| ≤ ∫ x, |u x - v x| :=
  crandallTartar_abs_le (T := fun w x ↦ w (x + c)) hu hv
    (hu.comp_add_right c) (hv.comp_add_right c) ((hu.sup hv).comp_add_right c)
    (Eventually.of_forall fun x ↦ le_max_left (u (x + c)) (v (x + c)))
    (Eventually.of_forall fun x ↦ le_max_right (u (x + c)) (v (x + c)))
    (integral_add_right_eq_self u c) (integral_add_right_eq_self v c)
    (integral_add_right_eq_self (fun x ↦ max (u x) (v x)) c)

private lemma not_exists_L1_subseq_of_separated {f : ℕ → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ n, Integrable (f n)) (hsep : ∀ ⦃m n : ℕ⦄, m < n → c ≤ ∫ x, |f m x - f n x|) :
    ¬ (∃ g : ℝ → ℝ, Integrable g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ ∫ x, |f (φ n) x - g x|) atTop (𝓝 0)) := by
  rintro ⟨g, hg, φ, hφ_mono, hφ_tendsto⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_tendsto (c / 2) (by positivity)
  have hlower := hsep (hφ_mono (Nat.lt_succ_self N))
  have h1 : Integrable (fun x ↦ |f (φ N) x - g x|) := ((hf (φ N)).sub hg).abs
  have h2 : Integrable (fun x ↦ |f (φ (N + 1)) x - g x|) := ((hf (φ (N + 1))).sub hg).abs
  have htri : ∫ x, |f (φ N) x - f (φ (N + 1)) x| ≤
      (∫ x, |f (φ N) x - g x|) + (∫ x, |f (φ (N + 1)) x - g x|) := by
    rw [← integral_add h1 h2]
    refine integral_mono (((hf (φ N)).sub (hf (φ (N + 1)))).abs) (h1.add h2) fun x ↦ ?_
    have := abs_sub_le (f (φ N) x) (g x) (f (φ (N + 1)) x)
    rw [abs_sub_comm (g x)] at this
    exact this
  have hN0 : ∫ x, |f (φ N) x - g x| < c / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hN N le_rfl
  have hN1 : ∫ x, |f (φ (N + 1)) x - g x| < c / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using
      hN (N + 1) (Nat.le_succ N)
  linarith

/-- Translating unit bump `1_{[n, n + 1]}` on `ℝ`, witnessing that uniform tail tightness cannot
be dropped from Kolmogorov–Riesz `L¹(ℝ)` precompactness. -/
def translatingBump (n : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (n : ℝ) (n + 1)) (fun _ ↦ (1 : ℝ)) x

theorem translatingBump_def (n : ℕ) (x : ℝ) :
    translatingBump n x = Set.indicator (Set.Icc (n : ℝ) (n + 1)) (fun _ ↦ (1 : ℝ)) x := rfl

theorem integrable_translatingBump (n : ℕ) : Integrable (translatingBump n) := by
  change Integrable (Set.indicator (Set.Icc (n : ℝ) (n + 1)) (fun _ ↦ (1 : ℝ)))
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

theorem integral_abs_translatingBump (n : ℕ) : ∫ x, |translatingBump n x| = 1 := by
  have habs : (fun x ↦ |translatingBump n x|) =
      Set.indicator (Set.Icc (n : ℝ) (n + 1)) (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (n : ℝ) (n + 1) <;> simp [translatingBump_def, hx]
  rw [habs, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Sharpness witness (tail tightness): `translatingBump` satisfies integrability, uniform `L¹`
boundedness, and uniform translation equicontinuity, yet has no `L¹(ℝ)`-convergent subsequence. -/
theorem translatingBump_no_L1_subseq :
    (∀ n, Integrable (translatingBump n)) ∧
    (∃ C : ℝ, ∀ n, ∫ x, |translatingBump n x| ≤ C) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ n (h : ℝ), |h| < δ →
      ∫ x, |translatingBump n (x + h) - translatingBump n x| < ε) ∧
    ¬ (∃ g : ℝ → ℝ, Integrable g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ ∫ x, |translatingBump (φ n) x - g x|) atTop (𝓝 0)) := by
  refine ⟨integrable_translatingBump, ⟨1, fun n ↦ (integral_abs_translatingBump n).le⟩, ?_, ?_⟩
  · intro ε hε
    refine ⟨ε / 5, by positivity, fun n h hh ↦ ?_⟩
    set S : Set ℝ := Set.Icc ((n : ℝ) - |h|) ((n : ℝ) + |h|) ∪
      Set.Icc ((n : ℝ) + 1 - |h|) ((n : ℝ) + 1 + |h|)
    have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
    have hS_fin : volume S ≠ ∞ :=
      ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)).ne
    have hdom : ∀ x, |translatingBump n (x + h) - translatingBump n x| ≤
        S.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, abs_le]
        have h1 : 0 ≤ translatingBump n (x + h) ∧ translatingBump n (x + h) ≤ 1 := by
          by_cases hm : x + h ∈ Set.Icc (n : ℝ) (n + 1) <;> simp [translatingBump_def, hm]
        have h2 : 0 ≤ translatingBump n x ∧ translatingBump n x ≤ 1 := by
          by_cases hm : x ∈ Set.Icc (n : ℝ) (n + 1) <;> simp [translatingBump_def, hm]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hxS]
        have hnot1 : x ∉ Set.Icc ((n : ℝ) - |h|) ((n : ℝ) + |h|) := fun hc ↦ hxS (Or.inl hc)
        have hnot2 : x ∉ Set.Icc ((n : ℝ) + 1 - |h|) ((n : ℝ) + 1 + |h|) :=
          fun hc ↦ hxS (Or.inr hc)
        have hiff : x + h ∈ Set.Icc (n : ℝ) (n + 1) ↔ x ∈ Set.Icc (n : ℝ) (n + 1) := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hnot1 hnot2 ⊢
          have hlo : (n : ℝ) ≤ x + h ↔ (n : ℝ) ≤ x := by
            rcases hnot1 with hlt | hgt
            · exact ⟨fun hc ↦ (not_lt.2 hc (by linarith [le_abs_self h])).elim,
                fun hc ↦ (not_lt.2 hc (by linarith [abs_nonneg h])).elim⟩
            · exact ⟨fun _ ↦ by linarith [abs_nonneg h], fun _ ↦ by linarith [neg_le_abs h]⟩
          have hhi : x + h ≤ (n : ℝ) + 1 ↔ x ≤ (n : ℝ) + 1 := by
            rcases hnot2 with hlt | hgt
            · exact ⟨fun _ ↦ by linarith [abs_nonneg h], fun _ ↦ by linarith [le_abs_self h]⟩
            · exact ⟨fun hc ↦ (not_lt.2 hc (by linarith [neg_le_abs h])).elim,
                fun hc ↦ (not_lt.2 hc (by linarith [abs_nonneg h])).elim⟩
          exact and_congr hlo hhi
        by_cases hm : x ∈ Set.Icc (n : ℝ) (n + 1)
        · simp [translatingBump_def, hm, hiff.2 hm]
        · simp [translatingBump_def, hm, mt hiff.1 hm]
    have hvol : volume.real S ≤ 4 * |h| := by
      have h1 := measureReal_union_le (μ := volume)
        (Set.Icc ((n : ℝ) - |h|) ((n : ℝ) + |h|))
        (Set.Icc ((n : ℝ) + 1 - |h|) ((n : ℝ) + 1 + |h|))
      rw [Real.volume_real_Icc_of_le (by linarith [abs_nonneg h]),
        Real.volume_real_Icc_of_le (by linarith [abs_nonneg h])] at h1
      linarith
    calc
      ∫ x, |translatingBump n (x + h) - translatingBump n x|
          ≤ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x :=
            integral_mono
              ((((integrable_translatingBump n).comp_add_right h).sub
                (integrable_translatingBump n)).abs)
              ((integrableOn_const (hs := hS_fin)).integrable_indicator hS_meas) hdom
      _ = volume.real S := by
            rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ 4 * |h| := hvol
      _ < ε := by linarith
  · refine not_exists_L1_subseq_of_separated (c := 2) (by norm_num) integrable_translatingBump ?_
    intro m n hmn
    have hae : (fun x ↦ |translatingBump m x - translatingBump n x|) =ᵐ[volume]
        fun x ↦ |translatingBump m x| + |translatingBump n x| := by
      filter_upwards [compl_mem_ae_iff.2 (show volume ({((m : ℝ) + 1)} : Set ℝ) = 0 by simp)]
        with x hx
      have hne : x ≠ (m : ℝ) + 1 := by simpa using hx
      have hle_cast : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmn
      by_cases h1 : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)
      · have h2 : x ∉ Set.Icc (n : ℝ) ((n : ℝ) + 1) := fun hc ↦
          hne (le_antisymm h1.2 (hle_cast.trans hc.1))
        simp [translatingBump_def, h1, h2]
      · by_cases h2 : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) <;> simp [translatingBump_def, h1, h2]
    rw [integral_congr_ae hae,
      integral_add (integrable_translatingBump m).abs (integrable_translatingBump n).abs,
      integral_abs_translatingBump, integral_abs_translatingBump]
    norm_num

/-- Rapidly oscillating sine wave `sin (2π (n + 1) x) * 1_{[0, 1]}` on `ℝ`, witnessing that
uniform translation equicontinuity cannot be dropped from Kolmogorov–Riesz `L¹(ℝ)` compactness. -/
def oscillatingBump (n : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ Real.sin (2 * Real.pi * ((n : ℝ) + 1) * y)) x

theorem oscillatingBump_def (n : ℕ) (x : ℝ) :
    oscillatingBump n x =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ Real.sin (2 * Real.pi * ((n : ℝ) + 1) * y)) x :=
  rfl

theorem integrable_oscillatingBump (n : ℕ) : Integrable (oscillatingBump n) := by
  change Integrable (Set.indicator (Set.Icc (0 : ℝ) 1)
    (fun y ↦ Real.sin (2 * Real.pi * ((n : ℝ) + 1) * y)))
  exact (by fun_prop : Continuous _).integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma integral_cos_two_pi_int_mul (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
  set c : ℝ := 2 * Real.pi * (k : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hk)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ Real.sin (c * y) / c) (Real.cos (c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y ↦ c * y) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ hc] using
      ((Real.hasDerivAt_sin (c * x)).comp x h1).div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hsin : Real.sin c = 0 := by
    have : c = ((2 * k : ℤ) : ℝ) * Real.pi := by simp only [c]; push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  simp [hsin]

private lemma integral_sin_sub_sin_sq_eq_one {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (0 : ℝ)..1,
      (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) -
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x)) ^ 2 = 1 := by
  set a : ℤ := (m : ℤ) + 1
  set b : ℤ := (n : ℤ) + 1
  have htrig : ∀ x : ℝ,
      (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) -
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x)) ^ 2 =
      1 - (1 / 2) * Real.cos (2 * Real.pi * ((2 * a : ℤ) : ℝ) * x)
        - (1 / 2) * Real.cos (2 * Real.pi * ((2 * b : ℤ) : ℝ) * x)
        - Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * x)
        + Real.cos (2 * Real.pi * ((a + b : ℤ) : ℝ) * x) := fun x ↦ by
    set θ : ℝ := 2 * Real.pi * ((m : ℝ) + 1) * x
    set φ : ℝ := 2 * Real.pi * ((n : ℝ) + 1) * x
    have h2θ : 2 * Real.pi * ((2 * a : ℤ) : ℝ) * x = 2 * θ := by simp [a, θ]; ring
    have h2φ : 2 * Real.pi * ((2 * b : ℤ) : ℝ) * x = 2 * φ := by simp [b, φ]; ring
    have hsub : 2 * Real.pi * ((a - b : ℤ) : ℝ) * x = θ - φ := by simp [a, b, θ, φ]; ring
    have hadd : 2 * Real.pi * ((a + b : ℤ) : ℝ) * x = θ + φ := by simp [a, b, θ, φ]; ring
    rw [h2θ, h2φ, hsub, hadd, Real.cos_two_mul', Real.cos_two_mul', Real.cos_sub, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]
  simp_rw [htrig]
  have hci : ∀ r : ℝ, ∀ k : ℤ, IntervalIntegrable
      (fun x ↦ r * Real.cos (2 * Real.pi * (k : ℝ) * x)) volume 0 1 := fun _ _ ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hc : ∀ k : ℤ, IntervalIntegrable
      (fun x ↦ Real.cos (2 * Real.pi * (k : ℝ) * x)) volume 0 1 := fun _ ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add
      (((intervalIntegrable_const.sub (hci (1 / 2) (2 * a))).sub (hci (1 / 2) (2 * b))).sub
        (hc (a - b))) (hc (a + b)),
    intervalIntegral.integral_sub
      ((intervalIntegrable_const.sub (hci (1 / 2) (2 * a))).sub (hci (1 / 2) (2 * b)))
      (hc (a - b)),
    intervalIntegral.integral_sub (intervalIntegrable_const.sub (hci (1 / 2) (2 * a)))
      (hci (1 / 2) (2 * b)),
    intervalIntegral.integral_sub intervalIntegrable_const (hci (1 / 2) (2 * a)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_int_mul (2 * a) (by omega),
    integral_cos_two_pi_int_mul (2 * b) (by omega),
    integral_cos_two_pi_int_mul (a - b) (by omega),
    integral_cos_two_pi_int_mul (a + b) (by omega)]
  norm_num

/-- Sharpness witness (translation equicontinuity): `oscillatingBump` satisfies integrability,
uniform `L¹` boundedness, and uniform tail tightness, yet admits no `L¹(ℝ)`-convergent
subsequence. -/
theorem oscillatingBump_no_L1_subseq :
    (∀ n, Integrable (oscillatingBump n)) ∧
    (∃ C : ℝ, ∀ n, ∫ x, |oscillatingBump n x| ≤ C) ∧
    (∀ ε > 0, ∃ R > 0, ∀ n, ∫ x in {x : ℝ | R < |x|}, |oscillatingBump n x| < ε) ∧
    ¬ (∃ g : ℝ → ℝ, Integrable g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ ∫ x, |oscillatingBump (φ n) x - g x|) atTop (𝓝 0)) := by
  refine ⟨integrable_oscillatingBump, ⟨1, fun n ↦ ?_⟩, ?_, ?_⟩
  · have hdom : ∀ x, |oscillatingBump n x| ≤
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [oscillatingBump_def, hx, Real.abs_sin_le_one]
      · simp [oscillatingBump_def, hx]
    calc
      ∫ x, |oscillatingBump n x|
          ≤ ∫ x, Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x :=
            integral_mono (integrable_oscillatingBump n).abs
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
                measurableSet_Icc) hdom
      _ = 1 := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
              Real.volume_real_Icc_of_le (by norm_num)]
            norm_num
  · intro ε hε
    refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    have hzero : ∫ x in {x : ℝ | (1 : ℝ) < |x|}, |oscillatingBump n x| = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ Set.Icc (0 : ℝ) 1 := by
        simp only [Set.mem_ofPred_eq, lt_abs] at hx
        simp only [Set.mem_Icc, not_and_or, not_le]
        rcases hx with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (by linarith)
      simp [oscillatingBump_def, hnot]
    linarith
  · refine not_exists_L1_subseq_of_separated (c := 1 / 2) (by norm_num)
      integrable_oscillatingBump ?_
    intro m n hmn
    have hdom : ∀ x, (1 / 2 : ℝ) * (oscillatingBump m x - oscillatingBump n x) ^ 2 ≤
        |oscillatingBump m x - oscillatingBump n x| := fun x ↦ by
      have hle1 : ∀ k, |oscillatingBump k x| ≤ 1 := fun k ↦ by
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [oscillatingBump_def, hx, Real.abs_sin_le_one]
        · simp [oscillatingBump_def, hx]
      have hle2 : |oscillatingBump m x - oscillatingBump n x| ≤ 2 := by
        linarith [abs_sub (oscillatingBump m x) (oscillatingBump n x), hle1 m, hle1 n]
      have hsq := (sq_abs (oscillatingBump m x - oscillatingBump n x)).symm
      nlinarith [abs_nonneg (oscillatingBump m x - oscillatingBump n x)]
    have heq : (fun x ↦ (1 / 2 : ℝ) * (oscillatingBump m x - oscillatingBump n x) ^ 2) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦
          (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * y) -
            Real.sin (2 * Real.pi * ((n : ℝ) + 1) * y)) ^ 2) := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [oscillatingBump_def, hx]
    have hsq_int : Integrable
        (fun x ↦ (1 / 2 : ℝ) * (oscillatingBump m x - oscillatingBump n x) ^ 2) := by
      rw [heq]
      exact (by fun_prop : Continuous _).integrableOn_Icc.integrable_indicator measurableSet_Icc
    calc
      (1 / 2 : ℝ) = ∫ x, (1 / 2 : ℝ) * (oscillatingBump m x - oscillatingBump n x) ^ 2 := by
            rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
              intervalIntegral.integral_const_mul, integral_sin_sub_sin_sq_eq_one hmn.ne, mul_one]
      _ ≤ ∫ x, |oscillatingBump m x - oscillatingBump n x| :=
            integral_mono hsq_int
              ((integrable_oscillatingBump m).sub (integrable_oscillatingBump n)).abs hdom

end Witnesses

end PorousMedium

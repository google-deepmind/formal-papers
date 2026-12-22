module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Admissibility
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.LinearPMap

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Kato's Quasilinear Evolution Hypotheses, Uniqueness, and Sharpness Witnesses

This module defines the reusable operator-theoretic framework for autonomous quasilinear evolution
equations
$$
  \frac{d}{dt}(\iota u)(t) + A(u(t))\,u(t) = \iota(f(u(t))), \qquad u(0) = u_0,
$$
on an admissible Hilbert-space scale $\iota : Y \hookrightarrow X$ with topological isomorphism
$S : Y \simeq_L X$, following T.~Kato (1975). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* `QuasilinearEvolution.lifespanIco`: the half-open lifespan interval
  `[0, T) = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}` for `T : ℝ≥0∞`, together with interval,
  convexity, and interior-neighborhood lemmas.
* `QuasilinearEvolution.IsQuasiMAccretiveOnBalls`: Kato's uniform quasi-$m$-accretivity / stability
  condition `(A1)` on bounded balls in `Y`.
* `QuasilinearEvolution.IsRestrictedLipschitz`: Kato's domain inclusion and `(Y →_L X)`-Lipschitz
  condition `(A2)` on bounded balls in `Y`.
* `QuasilinearEvolution.IsIntertwinedCommutator`: Kato's $S$-intertwining bounded-commutator
  condition `(A3)` with local `Y`-Lipschitz dependence on balls.
* `QuasilinearEvolution.IsBiscaleLipschitz`: Kato's biscale `(X, Y)`-Lipschitz condition `(A4)` for
  the semilinear forcing `f : Y → Y`.
* `QuasilinearEvolution.IsQuasilinearSolutionOn`: classical solutions `u ∈ C([0, T); Y)` with
  `ι ∘ u ∈ C^1([0, T); X)` solving `(ι ∘ u)'(t) = -A_Y(u(t)) u(t) + ι(f(u(t)))` on `lifespanIco T`.
* `QuasilinearEvolution.surjective_add_smul_of_isClosed_of_denseRange`,
  `QuasilinearEvolution.exists_semigroup_neg_of_quasiMAccretive`: Hilbert-space Lumer–Phillips
  generation helpers turning lower-bounded inner-product estimates and range conditions into
  quasi-contractive $C_0$-semigroups.
* `QuasilinearEvolution.isAdmissibleSubspace_of_kato_hypotheses`: frozen-coefficient admissibility
  theorem showing `(A1)` and `(A3)` make `(Y, ι)` admissible for every frozen semigroup `T_u`.
* `QuasilinearEvolution.eqOn_of_isQuasilinearSolutionOn`: unconditional uniqueness of quasilinear
  solutions on their common lifespan interval `lifespanIco (min T₁ T₂)`.
* `QuasilinearEvolution.exists_unique_global_isQuasilinearSolutionOn_of_boundedLinear`: global
  existence and uniqueness on `[0, ∞)` for bounded linear operators on arbitrary real Hilbert
  spaces.
* `QuasilinearEvolution.not_isBiscaleLipschitz_two_mul_sqrt_abs`,
  `QuasilinearEvolution.exists_ne_global_isQuasilinearSolutionOn_two_mul_sqrt_abs`: sharpness of
  `(A4)` via two distinct global solutions starting from `0` for `f(u) = 2 √|u|`.
* `QuasilinearEvolution.not_exists_isQuasilinearSolutionOn_sq_of_one_lt`: sharpness of finite local
  lifespan `T < ⊤` via Riccati blow-up `f(u) = u^2` satisfying all of `(A1)`–`(A4)`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology NNReal ENNReal InnerProductSpace
open Filter Set NormedSpace

namespace QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Half-open lifespan intervals -/

/-- The half-open forward lifespan interval `[0, T) = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}`
associated with an extended nonnegative horizon `T : ℝ≥0∞`. -/
def lifespanIco (T : ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}

lemma lifespanIco_def (T : ℝ≥0∞) : lifespanIco T = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := rfl

@[simp, grind =]
lemma mem_lifespanIco {T : ℝ≥0∞} {t : ℝ} :
    t ∈ lifespanIco T ↔ 0 ≤ t ∧ ENNReal.ofReal t < T := Iff.rfl

@[simp]
lemma lifespanIco_zero : lifespanIco 0 = ∅ := by ext t; simp

@[simp]
lemma lifespanIco_top : lifespanIco ⊤ = Ici 0 := by ext t; simp [ENNReal.ofReal_lt_top]

/-- At a real horizon `ENNReal.ofReal T₀`, `lifespanIco (ENNReal.ofReal T₀) = Set.Ico 0 T₀`. -/
@[simp]
lemma lifespanIco_ofReal (T₀ : ℝ) : lifespanIco (ENNReal.ofReal T₀) = Ico 0 T₀ := by
  ext t
  simp only [mem_lifespanIco, mem_Ico, and_congr_right_iff]
  intro ht
  rcases le_or_gt T₀ 0 with hT₀ | hT₀
  · rw [ENNReal.ofReal_of_nonpos hT₀]
    exact ⟨fun h ↦ absurd h not_lt_zero, fun h ↦ absurd (ht.trans_lt h) (not_lt_of_ge hT₀)⟩
  · exact ENNReal.ofReal_lt_ofReal_iff hT₀

@[simp]
lemma lifespanIco_one : lifespanIco 1 = Ico 0 1 := by
  rw [← ENNReal.ofReal_one, lifespanIco_ofReal]

/-- Zero belongs to `lifespanIco T` if and only if `0 < T`. -/
lemma zero_mem_lifespanIco {T : ℝ≥0∞} : (0 : ℝ) ∈ lifespanIco T ↔ 0 < T := by simp

lemma lifespanIco_mono {T₁ T₂ : ℝ≥0∞} (h : T₁ ≤ T₂) : lifespanIco T₁ ⊆ lifespanIco T₂ :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans_le h⟩

@[simp]
lemma lifespanIco_inf (T₁ T₂ : ℝ≥0∞) :
    lifespanIco (min T₁ T₂) = lifespanIco T₁ ∩ lifespanIco T₂ := by
  ext t; simp only [mem_lifespanIco, lt_inf_iff, mem_inter_iff]; tauto

/-- Every compact subinterval `Set.Icc 0 T'` with `ENNReal.ofReal T' < T` lies inside
`lifespanIco T`. -/
lemma Icc_subset_lifespanIco {T : ℝ≥0∞} {T' : ℝ} (hT' : ENNReal.ofReal T' < T) :
    Icc 0 T' ⊆ lifespanIco T :=
  fun _ ht ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hT'⟩

/-- Convexity of `lifespanIco T` in `ℝ`. -/
lemma convex_lifespanIco (T : ℝ≥0∞) : Convex ℝ (lifespanIco T) := by
  intro s hs t ht a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1), ?_⟩
  have hle : a * s + b * t ≤ max s t := by
    calc
      a * s + b * t ≤ a * max s t + b * max s t :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left s t) ha)
          (mul_le_mul_of_nonneg_left (le_max_right s t) hb)
      _ = (a + b) * max s t := (add_mul a b (max s t)).symm
      _ = max s t := by rw [hab, one_mul]
  exact (ENNReal.ofReal_le_ofReal hle).trans_lt (max_rec' (fun x ↦ ENNReal.ofReal x < T) hs.2 ht.2)

/-- Every interior time `0 < t` with `ENNReal.ofReal t < T` has `lifespanIco T` as a neighborhood
in `ℝ`. -/
lemma lifespanIco_mem_nhds {T : ℝ≥0∞} {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    lifespanIco T ∈ nhds t := by
  obtain ⟨b, _, htb_enn, hbT⟩ := ENNReal.lt_iff_exists_real_btwn.mp htT
  have htb : t < b := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) htb_enn
  exact mem_of_superset (Ioo_mem_nhds ht0 htb) fun s hs ↦
    ⟨hs.1.le, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hbT⟩

/-- At interior points `0 < t` with `ENNReal.ofReal t < T`,
`nhdsWithin t (lifespanIco T) = nhds t`. -/
lemma nhdsWithin_lifespanIco_eq_nhds {T : ℝ≥0∞} {t : ℝ} (ht0 : 0 < t)
    (htT : ENNReal.ofReal t < T) :
    nhdsWithin t (lifespanIco T) = nhds t :=
  nhdsWithin_eq_nhds.mpr (lifespanIco_mem_nhds ht0 htT)

/-! ### 2. Kato's quasilinear evolution hypotheses `(A1)`–`(A4)` and solution concept -/

section QuasiMAccretiveOnBalls

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

/-- **Kato's condition `(A1)` (uniform quasi-$m$-accretivity on balls)**: for every radius `r > 0`,
there exists a uniform growth rate `ω ≥ 0` such that for every `u : Y` with `‖u‖ ≤ r`, the negated
operator `-(A u)` generates a strongly continuous semigroup `T_u` on `X` obeying
`‖T_u t‖ ≤ exp (ω * t)` for all `t ≥ 0`. -/
def IsQuasiMAccretiveOnBalls (A : Y → X →ₗ.[ℝ] X) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ω : ℝ, 0 ≤ ω ∧ ∀ u : Y, ‖u‖ ≤ r →
    ∃ T_u : StronglyContinuousSemigroup X,
      T_u.generator = -(A u) ∧ ∀ t : ℝ≥0, ‖T_u t‖ ≤ Real.exp (ω * (t : ℝ))

lemma isQuasiMAccretiveOnBalls_def (A : Y → X →ₗ.[ℝ] X) :
    IsQuasiMAccretiveOnBalls A =
      (∀ r : ℝ, 0 < r → ∃ ω : ℝ, 0 ≤ ω ∧ ∀ u : Y, ‖u‖ ≤ r →
        ∃ T_u : StronglyContinuousSemigroup X,
          T_u.generator = -(A u) ∧ ∀ t : ℝ≥0, ‖T_u t‖ ≤ Real.exp (ω * (t : ℝ))) := rfl

@[simp, grind =]
lemma isQuasiMAccretiveOnBalls_iff {A : Y → X →ₗ.[ℝ] X} :
    IsQuasiMAccretiveOnBalls A ↔
      ∀ r : ℝ, 0 < r → ∃ ω : ℝ, 0 ≤ ω ∧ ∀ u : Y, ‖u‖ ≤ r →
        ∃ T_u : StronglyContinuousSemigroup X,
          T_u.generator = -(A u) ∧ ∀ t : ℝ≥0, ‖T_u t‖ ≤ Real.exp (ω * (t : ℝ)) := Iff.rfl

/-- Every state `u : Y` under `IsQuasiMAccretiveOnBalls A` generates a quasi-contractive semigroup
on `X` with generator `-(A u)`. -/
theorem IsQuasiMAccretiveOnBalls.exists_semigroup {A : Y → X →ₗ.[ℝ] X}
    (hA : IsQuasiMAccretiveOnBalls A) (u : Y) :
    ∃ (ω : ℝ) (T_u : StronglyContinuousSemigroup X),
      0 ≤ ω ∧ T_u.generator = -(A u) ∧ ∀ t : ℝ≥0, ‖T_u t‖ ≤ Real.exp (ω * (t : ℝ)) := by
  obtain ⟨ω, hω, hball⟩ := hA (max ‖u‖ 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  obtain ⟨T_u, hgen, hbound⟩ := hball u (le_max_left _ _)
  exact ⟨ω, T_u, hω, hgen, hbound⟩

end QuasiMAccretiveOnBalls

section KatoNormedHypotheses

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Kato's condition `(A2)` (domain inclusion and restricted Lipschitz dependence)**: for every
`u, y : Y`, `ι y` belongs to `(A u).domain` with `A_Y u y = A u ⟨ι y, _⟩`, and on every ball of
radius `r > 0` in `Y`, `u ↦ A_Y u` is Lipschitz from `‖ι u - ι v‖` to `Y →L[ℝ] X`. -/
def IsRestrictedLipschitz (ι : Y →L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X) : Prop :=
  (∀ u y : Y, ∃ hy : ι y ∈ (A u).domain, A_Y u y = A u ⟨ι y, hy⟩) ∧
    (∀ r : ℝ, 0 < r → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖A_Y u - A_Y v‖ ≤ C₁ * ‖ι u - ι v‖)

lemma isRestrictedLipschitz_def (ι : Y →L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X) :
    IsRestrictedLipschitz ι A A_Y =
      ((∀ u y : Y, ∃ hy : ι y ∈ (A u).domain, A_Y u y = A u ⟨ι y, hy⟩) ∧
        (∀ r : ℝ, 0 < r → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖A_Y u - A_Y v‖ ≤ C₁ * ‖ι u - ι v‖)) := rfl

@[simp, grind =]
lemma isRestrictedLipschitz_iff {ι : Y →L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} :
    IsRestrictedLipschitz ι A A_Y ↔
      (∀ u y : Y, ∃ hy : ι y ∈ (A u).domain, A_Y u y = A u ⟨ι y, hy⟩) ∧
        (∀ r : ℝ, 0 < r → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖A_Y u - A_Y v‖ ≤ C₁ * ‖ι u - ι v‖) := Iff.rfl

/-- Domain membership projection for `IsRestrictedLipschitz`. -/
theorem IsRestrictedLipschitz.mem_domain {ι : Y →L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} (h : IsRestrictedLipschitz ι A A_Y) (u y : Y) :
    ι y ∈ (A u).domain := (h.1 u y).choose

/-- Operator-action identification for `IsRestrictedLipschitz`. -/
theorem IsRestrictedLipschitz.apply_eq {ι : Y →L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} (h : IsRestrictedLipschitz ι A A_Y) (u y : Y) :
    A_Y u y = A u ⟨ι y, h.mem_domain u y⟩ := (h.1 u y).choose_spec

/-- Under `IsRestrictedLipschitz ι A A_Y`, the restricted operator map `A_Y : Y → (Y →L[ℝ] X)` is
continuous. -/
theorem IsRestrictedLipschitz.continuous {ι : Y →L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} (h : IsRestrictedLipschitz ι A A_Y) : Continuous A_Y := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let r : ℝ := ‖u₀‖ + 1
  obtain ⟨C₁, hC₁, hlip⟩ := h.2 r (by positivity)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := C₁ * ‖ι‖ + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK), fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv_one : ‖v - u₀‖ < 1 := hv.trans_le (min_le_left _ _)
  have hv_eps : ‖v - u₀‖ < ε / K := hv.trans_le (min_le_right _ _)
  have hv_r : ‖v‖ ≤ r := by have := norm_sub_norm_le v u₀; linarith
  calc
    ‖A_Y v - A_Y u₀‖ ≤ C₁ * ‖ι v - ι u₀‖ := hlip v u₀ hv_r (by dsimp [r]; linarith)
    _ = C₁ * ‖ι (v - u₀)‖ := by rw [← map_sub]
    _ ≤ C₁ * (‖ι‖ * ‖v - u₀‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm _) hC₁
    _ ≤ K * ‖v - u₀‖ := by
        have : C₁ * ‖ι‖ ≤ K := by dsimp [K]; linarith
        nlinarith [norm_nonneg (v - u₀)]
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hv_eps hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- **Kato's condition `(A3)` ($S$-intertwined bounded commutator)**: for every `u : Y`, conjugating
the part of `A u` in `Y` by `S : Y ≃L[ℝ] X` yields `A u + B u` with exact domain `(A u).domain`, and
`B : Y → (X →L[ℝ] X)` is locally Lipschitz on balls in `Y`. -/
def IsIntertwinedCommutator (ι : Y →L[ℝ] X) (S : Y ≃L[ℝ] X) (A : Y → X →ₗ.[ℝ] X)
    (B : Y → X →L[ℝ] X) : Prop :=
  (∀ (u : Y) (x : X),
      (∃ hy : ι (S.symm x) ∈ (A u).domain, ∃ z : Y, ι z = A u ⟨ι (S.symm x), hy⟩) ↔
        x ∈ (A u).domain) ∧
    (∀ (u : Y) (x : (A u).domain) (hy : ι (S.symm (x : X)) ∈ (A u).domain) (z : Y),
      ι z = A u ⟨ι (S.symm (x : X)), hy⟩ → S z = A u x + B u (x : X)) ∧
    (∀ r : ℝ, 0 < r → ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖B u - B v‖ ≤ C₂ * ‖u - v‖)

lemma isIntertwinedCommutator_def (ι : Y →L[ℝ] X) (S : Y ≃L[ℝ] X) (A : Y → X →ₗ.[ℝ] X)
    (B : Y → X →L[ℝ] X) :
    IsIntertwinedCommutator ι S A B =
      ((∀ (u : Y) (x : X),
          (∃ hy : ι (S.symm x) ∈ (A u).domain, ∃ z : Y, ι z = A u ⟨ι (S.symm x), hy⟩) ↔
            x ∈ (A u).domain) ∧
        (∀ (u : Y) (x : (A u).domain) (hy : ι (S.symm (x : X)) ∈ (A u).domain) (z : Y),
          ι z = A u ⟨ι (S.symm (x : X)), hy⟩ → S z = A u x + B u (x : X)) ∧
        (∀ r : ℝ, 0 < r → ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖B u - B v‖ ≤ C₂ * ‖u - v‖)) := rfl

@[simp, grind =]
lemma isIntertwinedCommutator_iff {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {B : Y → X →L[ℝ] X} :
    IsIntertwinedCommutator ι S A B ↔
      (∀ (u : Y) (x : X),
          (∃ hy : ι (S.symm x) ∈ (A u).domain, ∃ z : Y, ι z = A u ⟨ι (S.symm x), hy⟩) ↔
            x ∈ (A u).domain) ∧
        (∀ (u : Y) (x : (A u).domain) (hy : ι (S.symm (x : X)) ∈ (A u).domain) (z : Y),
          ι z = A u ⟨ι (S.symm (x : X)), hy⟩ → S z = A u x + B u (x : X)) ∧
        (∀ r : ℝ, 0 < r → ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖B u - B v‖ ≤ C₂ * ‖u - v‖) := Iff.rfl

/-- When `ι` is injective, `IsIntertwinedCommutator ι S A B` is equivalent to the exact operator
identity `conjByEquiv S (partInSubspace (A u) ι hι) = (B u : X →ₗ[ℝ] X) +ᵥ A u` together with local
Lipschitz continuity of `B` on balls in `Y`. -/
theorem isIntertwinedCommutator_iff_conjByEquiv {ι : Y →L[ℝ] X} (hι : Function.Injective ι)
    {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {B : Y → X →L[ℝ] X} :
    IsIntertwinedCommutator ι S A B ↔
      (∀ u : Y, conjByEquiv S (partInSubspace (A u) ι hι) = (B u : X →ₗ[ℝ] X) +ᵥ A u) ∧
        (∀ r : ℝ, 0 < r → ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖B u - B v‖ ≤ C₂ * ‖u - v‖) := by
  rw [isIntertwinedCommutator_iff]
  constructor
  · rintro ⟨hdom, hact, hlip⟩
    refine ⟨fun u ↦ LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_, hlip⟩
    · ext x
      simp only [mem_conjByEquiv_domain_iff, mem_partInSubspace_domain_iff, LinearPMap.vadd_domain]
      exact hdom u x
    · rw [conjByEquiv_apply, LinearPMap.vadd_apply]
      have hz := map_partInSubspace_apply (A u) ι hι ⟨S.symm (x : X), hx₁⟩
      rw [hact u ⟨(x : X), hx₂⟩ hx₁.choose (partInSubspace (A u) ι hι ⟨S.symm (x : X), hx₁⟩) hz]
      exact add_comm _ _
  · rintro ⟨hconj, hlip⟩
    refine ⟨fun u x ↦ ?_, fun u x hy z hz ↦ ?_, hlip⟩
    · have hmem := SetLike.ext_iff.mp (congrArg LinearPMap.domain (hconj u)) x
      simpa only [mem_conjByEquiv_domain_iff, mem_partInSubspace_domain_iff,
        LinearPMap.vadd_domain] using hmem
    · have hx_conj : (x : X) ∈ (conjByEquiv S (partInSubspace (A u) ι hι)).domain := by
        rw [hconj u, LinearPMap.vadd_domain]; exact x.property
      have hval := LinearPMap.congr_fun (hconj u) hx_conj x.property
      rw [conjByEquiv_apply, LinearPMap.vadd_apply] at hval
      have hz_part : partInSubspace (A u) ι hι ⟨S.symm (x : X), hx_conj⟩ = z :=
        (partInSubspace_apply_eq_iff (A u) ι hι ⟨S.symm (x : X), hx_conj⟩ z).mpr hz
      rw [hz_part] at hval
      have hx_eq : (⟨(x : X), x.property⟩ : (A u).domain) = x := Subtype.ext rfl
      rw [hx_eq] at hval
      simpa only [ContinuousLinearMap.coe_coe, add_comm] using hval

/-- **Frozen-Coefficient Admissibility Theorem**: under `IsIntertwinedCommutator ι S A B` with
injective `ι`, for every `u : Y` and every semigroup `T_u` generated by `-(A u)` on Banach spaces
`X` and `Y`, `(Y, ι)` is `T_u`-admissible and the restricted semigroup on `Y` has generator
`-partInSubspace (A u) ι hι`. -/
theorem isAdmissibleSubspace_of_kato_hypotheses [CompleteSpace X] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι : Function.Injective ι) {S : Y ≃L[ℝ] X}
    {A : Y → X →ₗ.[ℝ] X} {B : Y → X →L[ℝ] X}
    (hA3 : IsIntertwinedCommutator ι S A B) (u : Y)
    {T_u : StronglyContinuousSemigroup X} (hgen : T_u.generator = -(A u)) :
    ∃ hadm : IsAdmissibleSubspace T_u ι,
      (admissibleSemigroup hadm).generator = -partInSubspace (A u) ι hι :=
  isAdmissibleSubspace_of_generator_eq_neg_of_conjByEquiv_eq_vadd hgen hι S
    (((isIntertwinedCommutator_iff_conjByEquiv hι).mp hA3).1 u)

/-- **Kato's condition `(A4)` (biscale Lipschitz forcing)**: the nonlinear forcing `f : Y → Y` is
locally Lipschitz on bounded balls of `Y` with respect to both `‖ι ·‖` and `‖·‖`. -/
def IsBiscaleLipschitz (ι : Y →L[ℝ] X) (f : Y → Y) : Prop :=
  (∀ r : ℝ, 0 < r → ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖ι (f u) - ι (f v)‖ ≤ C₃ * ‖ι u - ι v‖) ∧
    (∀ r : ℝ, 0 < r → ∃ C₄ : ℝ, 0 ≤ C₄ ∧
      ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ C₄ * ‖u - v‖)

lemma isBiscaleLipschitz_def (ι : Y →L[ℝ] X) (f : Y → Y) :
    IsBiscaleLipschitz ι f =
      ((∀ r : ℝ, 0 < r → ∃ C₃ : ℝ, 0 ≤ C₃ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖ι (f u) - ι (f v)‖ ≤ C₃ * ‖ι u - ι v‖) ∧
        (∀ r : ℝ, 0 < r → ∃ C₄ : ℝ, 0 ≤ C₄ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ C₄ * ‖u - v‖)) := rfl

@[simp, grind =]
lemma isBiscaleLipschitz_iff {ι : Y →L[ℝ] X} {f : Y → Y} :
    IsBiscaleLipschitz ι f ↔
      (∀ r : ℝ, 0 < r → ∃ C₃ : ℝ, 0 ≤ C₃ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖ι (f u) - ι (f v)‖ ≤ C₃ * ‖ι u - ι v‖) ∧
        (∀ r : ℝ, 0 < r → ∃ C₄ : ℝ, 0 ≤ C₄ ∧
          ∀ u v : Y, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ C₄ * ‖u - v‖) := Iff.rfl

/-- Under `IsBiscaleLipschitz ι f`, the forcing map `f : Y → Y` is continuous. -/
theorem IsBiscaleLipschitz.continuous {ι : Y →L[ℝ] X} {f : Y → Y}
    (hf : IsBiscaleLipschitz ι f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let r : ℝ := ‖u₀‖ + 1
  obtain ⟨C₄, _, hlip⟩ := hf.2 r (by positivity)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := max C₄ 0 + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK), fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv_one : ‖v - u₀‖ < 1 := hv.trans_le (min_le_left _ _)
  have hv_eps : ‖v - u₀‖ < ε / K := hv.trans_le (min_le_right _ _)
  have hv_r : ‖v‖ ≤ r := by have := norm_sub_norm_le v u₀; linarith
  calc
    ‖f v - f u₀‖ ≤ C₄ * ‖v - u₀‖ := hlip v u₀ hv_r (by dsimp [r]; linarith)
    _ ≤ K * ‖v - u₀‖ := mul_le_mul_of_nonneg_right
        (by dsimp [K]; linarith [le_max_left C₄ 0]) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hv_eps hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Classical solution of the autonomous quasilinear evolution equation
`(ι ∘ u)'(t) + A_Y(u(t)) u(t) = ι (f (u(t)))`, `u(0) = u₀`, on `lifespanIco T`. -/
def IsQuasilinearSolutionOn (ι : Y →L[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (f : Y → Y)
    (u₀ : Y) (T : ℝ≥0∞) (u : ℝ → Y) : Prop :=
  u 0 = u₀ ∧ ContinuousOn u (lifespanIco T) ∧
    ∀ t ∈ lifespanIco T,
      HasDerivWithinAt (ι ∘ u) (-(A_Y (u t) (u t)) + ι (f (u t))) (lifespanIco T) t

lemma isQuasilinearSolutionOn_def (ι : Y →L[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (f : Y → Y)
    (u₀ : Y) (T : ℝ≥0∞) (u : ℝ → Y) :
    IsQuasilinearSolutionOn ι A_Y f u₀ T u =
      (u 0 = u₀ ∧ ContinuousOn u (lifespanIco T) ∧
        ∀ t ∈ lifespanIco T,
          HasDerivWithinAt (ι ∘ u) (-(A_Y (u t) (u t)) + ι (f (u t))) (lifespanIco T) t) := rfl

@[simp, grind =]
lemma isQuasilinearSolutionOn_iff {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} :
    IsQuasilinearSolutionOn ι A_Y f u₀ T u ↔
      u 0 = u₀ ∧ ContinuousOn u (lifespanIco T) ∧
        ∀ t ∈ lifespanIco T,
          HasDerivWithinAt (ι ∘ u) (-(A_Y (u t) (u t)) + ι (f (u t))) (lifespanIco T) t := Iff.rfl

/-- Initial-value projection for `IsQuasilinearSolutionOn`. -/
theorem IsQuasilinearSolutionOn.apply_zero {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u) :
    u 0 = u₀ := hu.1

/-- Continuity into `Y` on `lifespanIco T` for `IsQuasilinearSolutionOn`. -/
theorem IsQuasilinearSolutionOn.continuousOn {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u) :
    ContinuousOn u (lifespanIco T) := hu.2.1

/-- Derivative within `lifespanIco T` for `IsQuasilinearSolutionOn`. -/
theorem IsQuasilinearSolutionOn.hasDerivWithinAt {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {f : Y → Y} {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y}
    (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u) {t : ℝ} (ht : t ∈ lifespanIco T) :
    HasDerivWithinAt (ι ∘ u) (-(A_Y (u t) (u t)) + ι (f (u t))) (lifespanIco T) t := hu.2.2 t ht

/-- Under `IsRestrictedLipschitz` and `IsBiscaleLipschitz`, the time derivative
`t ↦ -(A_Y (u t) (u t)) + ι (f (u t))` of any quasilinear solution is continuous into `X` on
`lifespanIco T`. -/
theorem IsQuasilinearSolutionOn.continuousOn_deriv {ι : Y →L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} {f : Y → Y} {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y}
    (hA_Y : IsRestrictedLipschitz ι A A_Y) (hf : IsBiscaleLipschitz ι f)
    (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u) :
    ContinuousOn (fun t ↦ -(A_Y (u t) (u t)) + ι (f (u t))) (lifespanIco T) :=
  ((hA_Y.continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn).neg.add
    (ι.continuous.comp_continuousOn (hf.continuous.comp_continuousOn hu.continuousOn))

/-- At every interior time `0 < t` with `ENNReal.ofReal t < T`, a quasilinear solution on
`lifespanIco T` has a full two-sided derivative `HasDerivAt` in `X`. -/
theorem IsQuasilinearSolutionOn.hasDerivAt {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u)
    {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    HasDerivAt (ι ∘ u) (-(A_Y (u t) (u t)) + ι (f (u t))) t :=
  (hu.hasDerivWithinAt ⟨ht0.le, htT⟩).hasDerivAt (lifespanIco_mem_nhds ht0 htT)

/-- Right-derivative extraction on `Set.Ico 0 T'` for any `T'` with `ENNReal.ofReal T' < T`. -/
theorem IsQuasilinearSolutionOn.hasDerivWithinAt_Ici {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
    {f : Y → Y} {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u)
    {t T' : ℝ} (ht0 : 0 ≤ t) (htT' : t < T') (hT' : ENNReal.ofReal T' < T) :
    HasDerivWithinAt (ι ∘ u) (-(A_Y (u t) (u t)) + ι (f (u t))) (Ici t) t := by
  have ht_mem : t ∈ lifespanIco T := ⟨ht0, (ENNReal.ofReal_le_ofReal htT'.le).trans_lt hT'⟩
  have hsub : Ici t ∩ Iio T' ⊆ lifespanIco T := fun s hs ↦
    ⟨ht0.trans hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hT'⟩
  exact (hasDerivWithinAt_inter (Iio_mem_nhds htT')).mp ((hu.hasDerivWithinAt ht_mem).mono hsub)

/-- Restricting a quasilinear solution to `T₁ ≤ T₂` preserves the solution property. -/
theorem IsQuasilinearSolutionOn.mono {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T₁ T₂ : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T₂ u)
    (hle : T₁ ≤ T₂) : IsQuasilinearSolutionOn ι A_Y f u₀ T₁ u :=
  ⟨hu.1, hu.2.1.mono (lifespanIco_mono hle),
    fun t ht ↦ (hu.2.2 t (lifespanIco_mono hle ht)).mono (lifespanIco_mono hle)⟩

end KatoNormedHypotheses

/-! ### 3. Hilbert-space Lumer–Phillips helpers and unconditional uniqueness -/

section HilbertDissipativity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma isDissipative_subScalar_neg_of_inner_ge {G : X →ₗ.[ℝ] X} {ω : ℝ}
    (hacc : ∀ w : G.domain, -ω * ‖(w : X)‖ ^ 2 ≤ ⟪G w, (w : X)⟫_ℝ) :
    IsDissipative (LinearPMap.subScalar (-G) ω) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro w
  have hwG : (w : X) ∈ G.domain := by
    simpa only [LinearPMap.subScalar_domain, LinearPMap.neg_domain] using w.property
  have hLw : LinearPMap.subScalar (-G) ω w = -G ⟨(w : X), hwG⟩ - ω • (w : X) := by
    rw [LinearPMap.subScalar_apply, LinearPMap.neg_apply]
  rw [hLw, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hacc ⟨(w : X), hwG⟩]

end HilbertDissipativity

section HilbertGeneration

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Closedness + dense-range surjectivity criterion for quasi-$m$-accretive operators**: if a
closed unbounded operator `G : X →ₗ.[ℝ] X` on a real Hilbert space satisfies
`∀ w : G.domain, -ω * ‖w‖^2 ≤ ⟪G w, w⟫_ℝ`, then for every `lam > ω`, dense range of
`w ↦ G w + lam • w` implies full surjectivity onto `X`. -/
theorem surjective_add_smul_of_isClosed_of_denseRange {G : X →ₗ.[ℝ] X} {ω lam : ℝ}
    (hclosed : G.IsClosed) (hacc : ∀ w : G.domain, -ω * ‖(w : X)‖ ^ 2 ≤ ⟪G w, (w : X)⟫_ℝ)
    (hlam : ω < lam) (hdense : DenseRange (fun w : G.domain ↦ G w + lam • (w : X))) :
    Function.Surjective (fun w : G.domain ↦ G w + lam • (w : X)) := by
  let L : X →ₗ.[ℝ] X := LinearPMap.subScalar (-G) ω
  have hL_diss : IsDissipative L := isDissipative_subScalar_neg_of_inner_ge hacc
  have hmu : 0 < lam - ω := sub_pos.mpr hlam
  have hcoercive : ∀ w : G.domain, (lam - ω) * ‖(w : X)‖ ≤ ‖G w + lam • (w : X)‖ := fun w ↦ by
    have hwL : (w : X) ∈ L.domain := by
      simpa only [L, LinearPMap.subScalar_domain, LinearPMap.neg_domain] using w.property
    have hval : (lam - ω) • (w : X) - L ⟨(w : X), hwL⟩ = G w + lam • (w : X) := by
      rw [LinearPMap.subScalar_apply, LinearPMap.neg_apply]
      have hsub : (⟨(w : X), _⟩ : (-G).domain) = ⟨(w : X), w.property⟩ := rfl
      rw [hsub]; module
    have h := hL_diss (lam - ω) hmu ⟨(w : X), hwL⟩
    rwa [hval] at h
  intro y
  obtain ⟨yseq, hyseq_mem, hyseq_lim⟩ := mem_closure_iff_seq_limit.mp (hdense y)
  choose u hu_eq using hyseq_mem
  have hu_lim : Tendsto (fun n ↦ G (u n) + lam • (u n : X)) atTop (nhds y) :=
    hyseq_lim.congr fun n ↦ (hu_eq n).symm
  have hu_cauchy : CauchySeq (fun n ↦ (u n : X)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ((lam - ω) * ε) (mul_pos hmu hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff := hcoercive (u m - u n)
    have hmap : G (u m - u n) + lam • ((u m - u n : G.domain) : X) =
        (G (u m) + lam • (u m : X)) - (G (u n) + lam • (u n : X)) := by
      rw [G.map_sub, Submodule.coe_sub]; module
    rw [hmap, Submodule.coe_sub] at hdiff
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    exact lt_of_mul_lt_mul_left (hdiff.trans_lt hdist) hmu.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hGu : Tendsto (fun n ↦ G (u n)) atTop (nhds (y - lam • x)) :=
    (hu_lim.sub (hx.const_smul lam)).congr fun _ ↦ by abel
  have hmem_graph : (x, y - lam • x) ∈ G.graph :=
    hclosed.mem_of_tendsto (hx.prodMk_nhds hGu) (Eventually.of_forall fun n ↦ G.mem_graph (u n))
  have hx_dom : x ∈ G.domain := LinearPMap.mem_domain_of_mem_graph hmem_graph
  have hGx : G ⟨x, hx_dom⟩ = y - lam • x := ((G.image_iff hx_dom).mpr hmem_graph).symm
  refine ⟨⟨x, hx_dom⟩, ?_⟩
  change G ⟨x, hx_dom⟩ + lam • x = y
  rw [hGx]; abel

/-- **Hilbert-Space Quasi-$m$-Accretive Generation Criterion**: if a densely defined unbounded
operator `G : X →ₗ.[ℝ] X` on a real Hilbert space satisfies `-ω * ‖w‖^2 ≤ ⟪G w, w⟫_ℝ` on `G.domain`
and `G + lam • I` is surjective for some `lam > ω`, then `-G` generates a strongly continuous
semigroup `T` obeying `‖T t‖ ≤ exp (ω * t)` for all `t : ℝ≥0`. -/
theorem exists_semigroup_neg_of_quasiMAccretive {G : X →ₗ.[ℝ] X} {ω : ℝ}
    (hdense : Dense (G.domain : Set X))
    (hacc : ∀ w : G.domain, -ω * ‖(w : X)‖ ^ 2 ≤ ⟪G w, (w : X)⟫_ℝ)
    (hrange : ∃ lam : ℝ, ω < lam ∧ Function.Surjective (fun w : G.domain ↦ G w + lam • (w : X))) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = -G ∧ ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)) := by
  obtain ⟨lam, hlam, hsurj⟩ := hrange
  let L : X →ₗ.[ℝ] X := LinearPMap.subScalar (-G) ω
  have hL_dense : Dense (L.domain : Set X) := by
    simpa only [L, LinearPMap.subScalar_domain, LinearPMap.neg_domain] using hdense
  have hL_mdiss : IsMDissipative L := by
    refine (isDissipative_subScalar_neg_of_inner_ge hacc).isMDissipative (sub_pos.mpr hlam)
      fun y ↦ ?_
    obtain ⟨w, hw⟩ := hsurj y
    have hwL : (w : X) ∈ L.domain := by
      simpa only [L, LinearPMap.subScalar_domain, LinearPMap.neg_domain] using w.property
    refine ⟨⟨(w : X), hwL⟩, ?_⟩
    change (lam - ω) • (w : X) - L ⟨(w : X), hwL⟩ = y
    rw [LinearPMap.subScalar_apply, LinearPMap.neg_apply, ← hw]; module
  obtain ⟨C, hC_gen⟩ := hL_mdiss.exists_contractionSemigroup_generator_eq hL_dense
  refine ⟨C.toStronglyContinuousSemigroup.expShift (-ω), ?_, fun t ↦ ?_⟩
  · rw [StronglyContinuousSemigroup.generator_expShift, hC_gen, LinearPMap.subScalar_subScalar,
      add_neg_cancel, LinearPMap.subScalar_zero]
  · rw [StronglyContinuousSemigroup.expShift_apply, neg_mul, neg_neg]
    calc
      ‖Real.exp (ω * (t : ℝ)) • C.toStronglyContinuousSemigroup t‖
          ≤ ‖Real.exp (ω * (t : ℝ))‖ * ‖C.toStronglyContinuousSemigroup t‖ :=
            ContinuousLinearMap.opNorm_smul_le _ _
      _ = Real.exp (ω * (t : ℝ)) * ‖C t‖ := by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), C.toStronglyContinuousSemigroup_apply]
      _ ≤ Real.exp (ω * (t : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (C.contracting t) (Real.exp_nonneg _)
      _ = Real.exp (ω * (t : ℝ)) := mul_one _

end HilbertGeneration

section HilbertUniqueness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Converse Hilbert-space inner-product bound for quasi-contractive generators: if `T.generator =
-G` and `‖T t‖ ≤ exp (ω * t)` for all `t : ℝ≥0`, then `-⟪G w, w⟫_ℝ ≤ ω * ‖w‖^2` on `G.domain`. -/
theorem neg_inner_le_of_generator_eq_neg {T : StronglyContinuousSemigroup X} {G : X →ₗ.[ℝ] X}
    {ω : ℝ} (hgen : T.generator = -G) (hbound : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    (w : G.domain) :
    -⟪G w, (w : X)⟫_ℝ ≤ ω * ‖(w : X)‖ ^ 2 := by
  have hb : T.HasGrowthBound ω 1 :=
    StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
      rw [one_mul, StronglyContinuousSemigroup.realOperator_def]
      have hbt := hbound t.toNNReal
      rwa [Real.coe_toNNReal t ht] at hbt
  let C : ContractionSemigroup X := T.expShiftContraction ω hb
  have hwC : (w : X) ∈ C.toStronglyContinuousSemigroup.generator.domain := by
    rw [StronglyContinuousSemigroup.expShiftContraction_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.generator_expShift, hgen, LinearPMap.subScalar_domain,
      LinearPMap.neg_domain]
    exact w.property
  have hinner := C.real_inner_generator_nonpos ⟨(w : X), hwC⟩
  have hval : C.toStronglyContinuousSemigroup.generator ⟨(w : X), hwC⟩ =
      -G w - ω • (w : X) := by
    have hgenC : C.toStronglyContinuousSemigroup.generator = LinearPMap.subScalar (-G) ω := by
      rw [StronglyContinuousSemigroup.expShiftContraction_toStronglyContinuousSemigroup,
        StronglyContinuousSemigroup.generator_expShift, hgen]
    have hwL : (w : X) ∈ (LinearPMap.subScalar (-G) ω).domain := by
      simpa only [LinearPMap.subScalar_domain, LinearPMap.neg_domain] using w.property
    rw [LinearPMap.congr_fun hgenC hwC hwL, LinearPMap.subScalar_apply, LinearPMap.neg_apply]; rfl
  rw [hval, inner_sub_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hinner
  linarith

/-- **Unconditional Uniqueness of Quasilinear Solutions**: under `Function.Injective ι`,
`IsQuasiMAccretiveOnBalls A`, `IsRestrictedLipschitz ι A A_Y`, and `IsBiscaleLipschitz ι f`, any two
solutions `u₁` on `lifespanIco T₁` and `u₂` on `lifespanIco T₂` sharing the same initial datum `u₀`
coincide on `lifespanIco (min T₁ T₂)`. -/
theorem eqOn_of_isQuasilinearSolutionOn {ι : Y →L[ℝ] X} (hι : Function.Injective ι)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A) (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hf : IsBiscaleLipschitz ι f) {u₀ : Y} {T₁ T₂ : ℝ≥0∞} {u₁ u₂ : ℝ → Y}
    (hu₁ : IsQuasilinearSolutionOn ι A_Y f u₀ T₁ u₁)
    (hu₂ : IsQuasilinearSolutionOn ι A_Y f u₀ T₂ u₂) :
    EqOn u₁ u₂ (lifespanIco (min T₁ T₂)) := by
  intro t₀ ht₀
  rw [lifespanIco_inf, mem_inter_iff] at ht₀
  rcases ht₀ with ⟨ht₀₁, ht₀₂⟩
  rcases ht₀₁.1.eq_or_lt with rfl | ht₀_pos
  · exact hu₁.apply_zero.trans hu₂.apply_zero.symm
  have hsub₁ : Icc 0 t₀ ⊆ lifespanIco T₁ := Icc_subset_lifespanIco ht₀₁.2
  have hsub₂ : Icc 0 t₀ ⊆ lifespanIco T₂ := Icc_subset_lifespanIco ht₀₂.2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu₁.continuousOn.mono hsub₁)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu₂.continuousOn.mono hsub₂)
  let R : ℝ := max (max M₁ M₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu₁_R : ∀ t ∈ Icc 0 t₀, ‖u₁ t‖ ≤ R := fun t ht ↦
    (hM₁ t ht).trans ((le_max_left M₁ M₂).trans (le_max_left _ _))
  have hu₂_R : ∀ t ∈ Icc 0 t₀, ‖u₂ t‖ ≤ R := fun t ht ↦
    (hM₂ t ht).trans ((le_max_right M₁ M₂).trans (le_max_left _ _))
  obtain ⟨ω, _, hA1_R⟩ := hA1 R hR_pos
  obtain ⟨C₁, hC₁, hA2_R⟩ := hA2.2 R hR_pos
  obtain ⟨C₃, _, hf_R⟩ := hf.1 R hR_pos
  let w : ℝ → X := fun t ↦ ι (u₁ t) - ι (u₂ t)
  let w' : ℝ → X := fun t ↦
    (-(A_Y (u₁ t) (u₁ t)) + ι (f (u₁ t))) - (-(A_Y (u₂ t) (u₂ t)) + ι (f (u₂ t)))
  let φ : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ 2 * ⟪w' t, w t⟫_ℝ
  have hφ_cont : ContinuousOn φ (Icc 0 t₀) := by
    have hw_cont : ContinuousOn w (Icc 0 t₀) :=
      (ι.continuous.comp_continuousOn (hu₁.continuousOn.mono hsub₁)).sub
        (ι.continuous.comp_continuousOn (hu₂.continuousOn.mono hsub₂))
    exact (continuous_norm.comp_continuousOn hw_cont).pow 2
  have hφ_deriv : ∀ t ∈ Ico 0 t₀, HasDerivWithinAt φ (φ' t) (Ici t) t := fun t ht ↦ by
    have hw' : HasDerivWithinAt w (w' t) (Ici t) t :=
      (hu₁.hasDerivWithinAt_Ici ht.1 ht.2 ht₀₁.2).sub (hu₂.hasDerivWithinAt_Ici ht.1 ht.2 ht₀₂.2)
    have hinner := hw'.inner ℝ hw'
    have heq_fn : (fun s ↦ ⟪w s, w s⟫_ℝ) = φ := funext fun s ↦ real_inner_self_eq_norm_sq (w s)
    have heq_d : ⟪w t, w' t⟫_ℝ + ⟪w' t, w t⟫_ℝ = φ' t := by
      rw [real_inner_comm (w' t) (w t)]; dsimp [φ']; ring
    rwa [heq_fn, heq_d] at hinner
  have hφ_slope : ∀ t ∈ Ico 0 t₀, ∀ r : ℝ, φ' t < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (φ z - φ t) < r := fun t ht r hr ↦ by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hφ_deriv t ht)
    rw [Ici_sdiff_left] at hsl
    exact ((hsl.eventually_lt_const hr).mono fun z hz ↦ by
      simpa [slope_def_field, div_eq_inv_mul] using hz).frequently
  let K : ℝ := 2 * (ω + C₁ * R + C₃)
  have hφ_bound : ∀ t ∈ Ico 0 t₀, φ' t ≤ K * φ t + 0 := fun t ht ↦ by
    have ht_Icc : t ∈ Icc 0 t₀ := ⟨ht.1, ht.2.le⟩
    obtain ⟨T_u, hT_gen, hT_bound⟩ := hA1_R (u₁ t) (hu₁_R t ht_Icc)
    have hsplit : w' t = -A_Y (u₁ t) (u₁ t - u₂ t) -
        (A_Y (u₁ t) - A_Y (u₂ t)) (u₂ t) + (ι (f (u₁ t)) - ι (f (u₂ t))) := by
      simp only [w', map_sub, sub_apply]; abel
    have hterm1 : ⟪-A_Y (u₁ t) (u₁ t - u₂ t), w t⟫_ℝ ≤ ω * ‖w t‖ ^ 2 := by
      have hwt : w t = ι (u₁ t - u₂ t) := (map_sub ι (u₁ t) (u₂ t)).symm
      rw [hwt, hA2.apply_eq (u₁ t) (u₁ t - u₂ t), inner_neg_left]
      exact neg_inner_le_of_generator_eq_neg hT_gen hT_bound
        ⟨ι (u₁ t - u₂ t), hA2.mem_domain (u₁ t) (u₁ t - u₂ t)⟩
    have hterm2 : ⟪-(A_Y (u₁ t) - A_Y (u₂ t)) (u₂ t), w t⟫_ℝ ≤ C₁ * R * ‖w t‖ ^ 2 := by
      calc
        ⟪-(A_Y (u₁ t) - A_Y (u₂ t)) (u₂ t), w t⟫_ℝ
            ≤ ‖-(A_Y (u₁ t) - A_Y (u₂ t)) (u₂ t)‖ * ‖w t‖ := real_inner_le_norm _ _
        _ = ‖(A_Y (u₁ t) - A_Y (u₂ t)) (u₂ t)‖ * ‖w t‖ := by rw [norm_neg]
        _ ≤ (‖A_Y (u₁ t) - A_Y (u₂ t)‖ * ‖u₂ t‖) * ‖w t‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((C₁ * ‖w t‖) * R) * ‖w t‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hA2_R (u₁ t) (u₂ t) (hu₁_R t ht_Icc) (hu₂_R t ht_Icc))
                  (hu₂_R t ht_Icc) (norm_nonneg _) (mul_nonneg hC₁ (norm_nonneg _)))
                (norm_nonneg _)
        _ = C₁ * R * ‖w t‖ ^ 2 := by ring
    have hterm3 : ⟪ι (f (u₁ t)) - ι (f (u₂ t)), w t⟫_ℝ ≤ C₃ * ‖w t‖ ^ 2 := by
      calc
        ⟪ι (f (u₁ t)) - ι (f (u₂ t)), w t⟫_ℝ
            ≤ ‖ι (f (u₁ t)) - ι (f (u₂ t))‖ * ‖w t‖ := real_inner_le_norm _ _
        _ ≤ (C₃ * ‖w t‖) * ‖w t‖ :=
              mul_le_mul_of_nonneg_right (hf_R (u₁ t) (u₂ t) (hu₁_R t ht_Icc) (hu₂_R t ht_Icc))
                (norm_nonneg _)
        _ = C₃ * ‖w t‖ ^ 2 := by ring
    have hsum : ⟪w' t, w t⟫_ℝ ≤ (ω + C₁ * R + C₃) * ‖w t‖ ^ 2 := by
      rw [hsplit, inner_add_left, inner_sub_left]
      have hterm2' : -⟪(A_Y (u₁ t) - A_Y (u₂ t)) (u₂ t), w t⟫_ℝ ≤ C₁ * R * ‖w t‖ ^ 2 := by
        rwa [inner_neg_left] at hterm2
      linarith
    dsimp [φ', φ, K]; linarith
  have hφ0 : φ 0 ≤ 0 := by
    dsimp [φ, w]; rw [hu₁.apply_zero, hu₂.apply_zero, sub_self, norm_zero, sq, mul_zero]
  have hgronwall := le_gronwallBound_of_liminf_deriv_right_le hφ_cont hφ_slope hφ0 hφ_bound
    t₀ ⟨ht₀_pos.le, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgronwall
  exact hι (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgronwall
    (sq_nonneg _)))))

end HilbertUniqueness

/-! ### 4. Bounded-linear global base case and hypothesis-sharpness counterexamples -/

section BaseCaseAndSharpness

section BoundedLinearNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Constant bounded linear operators `L : X →L[ℝ] X` satisfy `IsRestrictedLipschitz` on `X = Y`. -/
theorem isRestrictedLipschitz_const_bounded (L : X →L[ℝ] X) :
    IsRestrictedLipschitz (ContinuousLinearMap.id ℝ X)
      (fun _ : X ↦ (L : X →ₗ[ℝ] X).toPMap ⊤) (fun _ : X ↦ L) :=
  ⟨fun _ _ ↦ ⟨trivial, rfl⟩, fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

/-- Constant bounded linear operators `L : X →L[ℝ] X` satisfy `IsIntertwinedCommutator` with zero
commutator on `X = Y`. -/
theorem isIntertwinedCommutator_const_bounded (L : X →L[ℝ] X) :
    IsIntertwinedCommutator (ContinuousLinearMap.id ℝ X) (ContinuousLinearEquiv.refl ℝ X)
      (fun _ : X ↦ (L : X →ₗ[ℝ] X).toPMap ⊤) (fun _ : X ↦ (0 : X →L[ℝ] X)) :=
  ⟨fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, _, rfl⟩⟩,
    fun _ x _ z hz ↦ by
      change z = L (x : X) + 0
      exact hz.trans (add_zero _).symm,
    fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

/-- Every continuous linear endomorphism `M : X →L[ℝ] X` satisfies `IsBiscaleLipschitz` on
`X = Y`. -/
theorem isBiscaleLipschitz_linear (M : X →L[ℝ] X) :
    IsBiscaleLipschitz (ContinuousLinearMap.id ℝ X) (fun u : X ↦ M u) := by
  refine ⟨fun _ _ ↦ ⟨‖M‖, norm_nonneg M, fun u v _ _ ↦ ?_⟩,
    fun _ _ ↦ ⟨‖M‖, norm_nonneg M, fun u v _ _ ↦ ?_⟩⟩ <;>
  · simpa only [ContinuousLinearMap.id_apply, ← map_sub] using M.le_opNorm (u - v)

end BoundedLinearNormed

section BoundedLinearComplete

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Constant bounded linear operators `L : X →L[ℝ] X` satisfy `IsQuasiMAccretiveOnBalls` on
`X = Y`. -/
theorem isQuasiMAccretiveOnBalls_const_bounded (L : X →L[ℝ] X) :
    IsQuasiMAccretiveOnBalls (fun _ : X ↦ (L : X →ₗ[ℝ] X).toPMap ⊤) := by
  intro r _
  refine ⟨‖L‖, norm_nonneg L, fun _ _ ↦ ⟨StronglyContinuousSemigroup.ofBounded (-L), ?_, ?_⟩⟩
  · rw [StronglyContinuousSemigroup.ofBounded_generator]
    exact LinearPMap.ext rfl fun _ _ _ ↦ rfl
  · intro t
    have hb := (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (-L)).bound (t : ℝ)
      t.coe_nonneg
    simpa only [StronglyContinuousSemigroup.realOperator_coe, norm_neg, one_mul] using hb

/-- The operator-exponential trajectory `t ↦ exp (t • (-L + M)) u₀` is a global (`T = ⊤`) solution
of `u' + L u = M u` on any real Hilbert space `X`. -/
theorem isQuasilinearSolutionOn_exp_boundedLinear (L M : X →L[ℝ] X) (u₀ : X) :
    IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ X) (fun _ : X ↦ L) (fun u : X ↦ M u)
      u₀ ⊤ (fun t : ℝ ↦ exp (t • (-L + M)) u₀) := by
  let S := StronglyContinuousSemigroup.ofBounded (-L + M)
  have hu₀_dom : u₀ ∈ S.domain := StronglyContinuousSemigroup.mem_ofBounded_domain (-L + M) u₀
  have hclass := S.isClassicalSolution_realOperator ⟨u₀, hu₀_dom⟩
  have heq_on : EqOn (fun t : ℝ ↦ S.realOperator t u₀)
      (fun t : ℝ ↦ exp (t • (-L + M)) u₀) (Ici 0) :=
    fun t ht ↦ StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg (-L + M) ht u₀
  rw [isQuasilinearSolutionOn_iff, lifespanIco_top]
  refine ⟨?_, hclass.continuousOn.congr heq_on.symm, fun t ht ↦ ?_⟩
  · rw [zero_smul, exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  · have hderiv := hclass.hasDerivWithinAt ht
    have heq_t : S.realOperator t u₀ = exp (t • (-L + M)) u₀ := heq_on ht
    have hgen_val : S.generator ⟨S.realOperator t u₀, hclass.mem_domain ht⟩ =
        -(L (exp (t • (-L + M)) u₀)) + M (exp (t • (-L + M)) u₀) := by
      have htop : S.realOperator t u₀ ∈ ((↑(-L + M) : X →ₗ[ℝ] X).toPMap ⊤).domain := trivial
      rw [LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator (-L + M))
        (hclass.mem_domain ht) htop]
      change (-L + M) (S.realOperator t u₀) = _
      rw [heq_t, add_apply, neg_apply]
    rw [hgen_val] at hderiv
    exact hderiv.congr heq_on.symm heq_t.symm

/-- **Bounded-Linear Global Well-Posedness Base Case**: for any bounded linear operators
`L, M : X →L[ℝ] X` on a real Hilbert space `X`, all four Kato hypotheses `(A1)`–`(A4)` hold on
`X = Y`, and `t ↦ exp (t • (-L + M)) u₀` is the unique global (`T = ⊤`) solution on `[0, ∞)` for
every `u₀ : X`. -/
theorem exists_unique_global_isQuasilinearSolutionOn_of_boundedLinear (L M : X →L[ℝ] X)
    (u₀ : X) :
    IsQuasiMAccretiveOnBalls (fun _ : X ↦ (L : X →ₗ[ℝ] X).toPMap ⊤) ∧
      IsRestrictedLipschitz (ContinuousLinearMap.id ℝ X)
        (fun _ : X ↦ (L : X →ₗ[ℝ] X).toPMap ⊤) (fun _ : X ↦ L) ∧
      IsIntertwinedCommutator (ContinuousLinearMap.id ℝ X) (ContinuousLinearEquiv.refl ℝ X)
        (fun _ : X ↦ (L : X →ₗ[ℝ] X).toPMap ⊤) (fun _ : X ↦ (0 : X →L[ℝ] X)) ∧
      IsBiscaleLipschitz (ContinuousLinearMap.id ℝ X) (fun u : X ↦ M u) ∧
      IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ X) (fun _ : X ↦ L) (fun u : X ↦ M u)
        u₀ ⊤ (fun t : ℝ ↦ exp (t • (-L + M)) u₀) ∧
      ∀ v : ℝ → X,
        IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ X) (fun _ : X ↦ L) (fun u : X ↦ M u)
          u₀ ⊤ v →
        EqOn v (fun t : ℝ ↦ exp (t • (-L + M)) u₀) (Ici 0) := by
  have hA1 := isQuasiMAccretiveOnBalls_const_bounded L
  have hA2 := isRestrictedLipschitz_const_bounded L
  have hA3 := isIntertwinedCommutator_const_bounded L
  have hA4 := isBiscaleLipschitz_linear M
  have hsol := isQuasilinearSolutionOn_exp_boundedLinear L M u₀
  refine ⟨hA1, hA2, hA3, hA4, hsol, fun v hv ↦ ?_⟩
  have heq := eqOn_of_isQuasilinearSolutionOn Function.injective_id hA1 hA2 hA4 hv hsol
  simpa only [min_self, lifespanIco_top] using heq

end BoundedLinearComplete

section SharpnessCounterexamples

/-- Sharpness of `(A4)`: the continuous non-Lipschitz forcing `f(u) = 2 * √|u|` on `ℝ` violates
`IsBiscaleLipschitz`. -/
theorem not_isBiscaleLipschitz_two_mul_sqrt_abs :
    ¬ IsBiscaleLipschitz (ContinuousLinearMap.id ℝ ℝ) (fun u : ℝ ↦ 2 * Real.sqrt |u|) := by
  intro hf
  obtain ⟨C₄, hC₄, hlip⟩ := hf.2 1 one_pos
  let s : ℝ := 1 / (C₄ + 1)
  have hs_pos : 0 < s := by positivity
  have hs_le_one : s ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hs_sq_le_one : s ^ 2 ≤ 1 := by nlinarith
  have hbound := hlip (s ^ 2) 0 (by rwa [Real.norm_of_nonneg (sq_nonneg s)]) (by simp)
  simp only [abs_zero, Real.sqrt_zero, mul_zero, sub_zero, abs_of_nonneg (sq_nonneg s),
    Real.sqrt_sq hs_pos.le, Real.norm_of_nonneg (mul_nonneg zero_le_two hs_pos.le),
    Real.norm_of_nonneg (sq_nonneg s)] at hbound
  have hcs : C₄ * s < 1 := by
    dsimp [s]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  nlinarith

/-- **Sharpness of `(A4)` (Non-Uniqueness Without Local Lipschitz Forcing)**: on `X = Y = ℝ` with
`A = 0` and continuous forcing `f(u) = 2 * √|u|`, hypotheses `(A1)`–`(A3)` hold while `(A4)` fails,
and both `u₁(t) = 0` and `u₂(t) = t^2` are global solutions on `[0, ∞)` starting from `u₀ = 0` with
`u₁ 1 ≠ u₂ 1`. -/
theorem exists_ne_global_isQuasilinearSolutionOn_two_mul_sqrt_abs :
    IsQuasiMAccretiveOnBalls (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) ∧
      IsRestrictedLipschitz (ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) ∧
      IsIntertwinedCommutator (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearEquiv.refl ℝ ℝ)
        (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) ∧
      Continuous (fun u : ℝ ↦ 2 * Real.sqrt |u|) ∧
      ¬ IsBiscaleLipschitz (ContinuousLinearMap.id ℝ ℝ) (fun u : ℝ ↦ 2 * Real.sqrt |u|) ∧
      IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ))
        (fun u : ℝ ↦ 2 * Real.sqrt |u|) 0 ⊤ (fun _ : ℝ ↦ 0) ∧
      IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ))
        (fun u : ℝ ↦ 2 * Real.sqrt |u|) 0 ⊤ (fun t : ℝ ↦ t ^ 2) ∧
      (0 : ℝ) ≠ (1 : ℝ) ^ 2 := by
  have h0_eq : (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) =
      fun _ : ℝ ↦ ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ :=
    funext fun _ ↦ LinearPMap.ext rfl fun _ _ _ ↦ rfl
  refine ⟨h0_eq ▸ isQuasiMAccretiveOnBalls_const_bounded (0 : ℝ →L[ℝ] ℝ),
    h0_eq ▸ isRestrictedLipschitz_const_bounded (0 : ℝ →L[ℝ] ℝ),
    h0_eq ▸ isIntertwinedCommutator_const_bounded (0 : ℝ →L[ℝ] ℝ),
    continuous_const.mul (Real.continuous_sqrt.comp continuous_abs),
    not_isBiscaleLipschitz_two_mul_sqrt_abs, ?_, ?_, by norm_num⟩
  · rw [isQuasilinearSolutionOn_iff, lifespanIco_top]
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    simp only [Function.comp_def, ContinuousLinearMap.id_apply, zero_apply,
      neg_zero, abs_zero, Real.sqrt_zero, mul_zero, add_zero]
    exact hasDerivWithinAt_const t (Ici 0) 0
  · rw [isQuasilinearSolutionOn_iff, lifespanIco_top]
    refine ⟨by norm_num, (continuous_pow 2).continuousOn, fun t ht ↦ ?_⟩
    simp only [Function.comp_def, ContinuousLinearMap.id_apply, zero_apply, neg_zero, zero_add]
    have hsqrt : 2 * Real.sqrt |t ^ 2| = ((2 : ℕ) : ℝ) * t ^ (2 - 1) := by
      rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht]; norm_num
    rw [hsqrt]
    exact (hasDerivAt_pow 2 t).hasDerivWithinAt

/-- Quadratic Riccati forcing `f(u) = u^2` on `ℝ` satisfies `IsBiscaleLipschitz`. -/
theorem isBiscaleLipschitz_sq :
    IsBiscaleLipschitz (ContinuousLinearMap.id ℝ ℝ) (fun u : ℝ ↦ u ^ 2) := by
  have hbound : ∀ r : ℝ, 0 < r → ∀ u v : ℝ, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖u ^ 2 - v ^ 2‖ ≤ (2 * r) * ‖u - v‖ := fun r _ u v hu hv ↦ by
    rw [Real.norm_eq_abs] at hu hv ⊢
    rw [Real.norm_eq_abs, show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le u v).trans ((add_le_add hu hv).trans_eq (by ring))) (abs_nonneg _)
  exact ⟨fun r hr ↦ ⟨2 * r, by positivity, hbound r hr⟩,
    fun r hr ↦ ⟨2 * r, by positivity, hbound r hr⟩⟩

/-- On `[0, 1) = lifespanIco 1`, `u(t) = (1 - t)⁻¹` solves `u' = u^2`, `u(0) = 1`. -/
theorem isQuasilinearSolutionOn_inv_one_sub :
    IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ))
      (fun u : ℝ ↦ u ^ 2) 1 1 (fun t : ℝ ↦ (1 - t)⁻¹) := by
  rw [isQuasilinearSolutionOn_iff, lifespanIco_one]
  refine ⟨by norm_num,
    (continuousOn_const.sub continuousOn_id).inv₀ fun _ ht ↦ sub_ne_zero.mpr ht.2.ne',
    fun t ht ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1 : ℝ) / (1 - t) ^ 2) t :=
    ((hasDerivAt_id t).const_sub 1).inv (sub_ne_zero.mpr ht.2.ne')
  have hval : -(-1 : ℝ) / (1 - t) ^ 2 = -((0 : ℝ →L[ℝ] ℝ) (1 - t)⁻¹) +
      ContinuousLinearMap.id ℝ ℝ (((1 - t)⁻¹) ^ 2) := by
    simp [div_eq_mul_inv, inv_pow]
  rw [hval] at hd
  exact hd.hasDerivWithinAt

/-- **Sharpness of Local Lifespan (Finite-Time Blow-Up Under `(A1)`–`(A4)`)**: for `X = Y = ℝ`,
`A = 0`, and `f(u) = u^2`, all four Kato hypotheses `(A1)`–`(A4)` hold and `u(t) = (1 - t)⁻¹` solves
the equation on `[0, 1)`, yet for every horizon `T > 1`, no solution starting at `u₀ = 1` exists on
`lifespanIco T`. -/
theorem not_exists_isQuasilinearSolutionOn_sq_of_one_lt {T : ℝ≥0∞} (hT : 1 < T) :
    IsQuasiMAccretiveOnBalls (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) ∧
      IsRestrictedLipschitz (ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) ∧
      IsIntertwinedCommutator (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearEquiv.refl ℝ ℝ)
        (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) ∧
      IsBiscaleLipschitz (ContinuousLinearMap.id ℝ ℝ) (fun u : ℝ ↦ u ^ 2) ∧
      ¬ ∃ u : ℝ → ℝ,
          IsQuasilinearSolutionOn (ContinuousLinearMap.id ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ))
            (fun v : ℝ ↦ v ^ 2) 1 T u := by
  have h0_eq : (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) =
      fun _ : ℝ ↦ ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ :=
    funext fun _ ↦ LinearPMap.ext rfl fun _ _ _ ↦ rfl
  have hA1 : IsQuasiMAccretiveOnBalls (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) :=
    h0_eq ▸ isQuasiMAccretiveOnBalls_const_bounded (0 : ℝ →L[ℝ] ℝ)
  have hA2 : IsRestrictedLipschitz (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) :=
    h0_eq ▸ isRestrictedLipschitz_const_bounded (0 : ℝ →L[ℝ] ℝ)
  have hA3 : IsIntertwinedCommutator (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearEquiv.refl ℝ ℝ)
      (fun _ : ℝ ↦ (0 : ℝ →ₗ.[ℝ] ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) :=
    h0_eq ▸ isIntertwinedCommutator_const_bounded (0 : ℝ →L[ℝ] ℝ)
  refine ⟨hA1, hA2, hA3, isBiscaleLipschitz_sq, ?_⟩
  rintro ⟨u, hu⟩
  have heq := eqOn_of_isQuasilinearSolutionOn Function.injective_id hA1 hA2 isBiscaleLipschitz_sq
    hu isQuasilinearSolutionOn_inv_one_sub
  rw [min_eq_right hT.le, lifespanIco_one] at heq
  have hsub : Icc 0 1 ⊆ lifespanIco T := Icc_subset_lifespanIco (by simpa using hT)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
  let B : ℝ := max M 0 + 2
  have hB_pos : 0 < B := by positivity
  have hB_gt_one : 1 < B := by dsimp [B]; linarith [le_max_right M 0]
  let t : ℝ := 1 - B⁻¹
  have ht_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have ht_lt_one : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB_gt_one
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hut : u t = B := by rw [heq ht_Ico]; dsimp [t]; rw [sub_sub_cancel, inv_inv]
  have hbound := hM t ⟨ht_Ico.1, ht_Ico.2.le⟩
  rw [hut, Real.norm_of_nonneg hB_pos.le] at hbound
  have : M < B := by dsimp [B]; linarith [le_max_left M 0]
  linarith

end SharpnessCounterexamples

end BaseCaseAndSharpness

end QuasilinearEvolution

end

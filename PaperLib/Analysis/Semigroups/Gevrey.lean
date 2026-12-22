module

public import PaperLib.Analysis.Semigroups.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Gevrey-Class Strongly Continuous Semigroups and Instantaneous Smoothness

This module formalizes Gevrey regularity of order $\delta > 0$ for strongly continuous
one-parameter semigroups $(S(t))_{t \ge 0}$ on real Banach spaces $X$ (following Pazy, Chapter 2,
and Hao–Liu–Yong, *J. Differential Equations* **259** (2015), 4763–4798):

* `StronglyContinuousSemigroup.IsGevreyOrbitOfOrder S δ z`: for every $t > 0$ and every
  $n \in \mathbb{N}$, $S(t) z \in \mathcal{D}(A^n)$, and on every compact subinterval
  $[a, b] \subset (0, \infty)$ ($0 < a \le b$) there exist $C, R > 0$ such that
  $\|A^n S(t) z\| \le C R^n (n!)^\delta$ for all $n \in \mathbb{N}$ and $t \in [a, b]$.
* `StronglyContinuousSemigroup.IsGevreySemigroupOfOrder S δ`: every orbit $z \in X$ satisfies
  `IsGevreyOrbitOfOrder S δ z` uniformly in $\|z\|$ on compact subintervals of $(0, \infty)$.
* **Instantaneous infinite differentiability (`ContDiffOn ℝ ∞`)**: every Gevrey-$\delta$ orbit
  $t \mapsto S(t) z$ is infinitely differentiable ($C^\infty$) on $(0, \infty)$.
* Monotonicity in the Gevrey index $\delta_1 \le \delta_2$ and concrete nontrivial witnesses on
  Banach spaces (`ofBounded_isGevreySemigroupOfOrder`).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.IsGevreyOrbitOfOrder`,
  `isGevreyOrbitOfOrder_def`, `IsGevreyOrbitOfOrder.mono`,
  `hasDerivAt_generatorPow_realOperator`, `IsGevreyOrbitOfOrder.contDiffOn_Ioi`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.IsGevreySemigroupOfOrder`,
  `isGevreySemigroupOfOrder_def`, `IsGevreySemigroupOfOrder.isGevreyOrbitOfOrder`,
  `IsGevreySemigroupOfOrder.contDiffOn_Ioi`, `IsGevreySemigroupOfOrder.mono`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_isGevreySemigroupOfOrder`

## References

* Kaïs Ammari, Farhat Shel, Zhuangyi Liu, *Note on stability of an abstract coupled
  hyperbolic-parabolic system: singular case*, arXiv:2211.15821 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

section GevreyDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An orbit `t ↦ S(t) z` of a `C₀`-semigroup `S` is of **Gevrey class `δ`** (`δ > 0`) on
`(0, ∞)` if `S(t) z ∈ D(A^n)` for every `t > 0` and `n : ℕ`, and on every compact subinterval
`[a, b] ⊂ (0, ∞)` (`0 < a ≤ b`) there exist `C > 0` and `R > 0` such that
`‖A^n S(t) z‖ ≤ C * R ^ n * (n.factorial : ℝ) ^ δ` for all `n : ℕ` and `t ∈ [a, b]`. -/
@[expose]
def IsGevreyOrbitOfOrder (S : StronglyContinuousSemigroup X) (δ : ℝ) (z : X) : Prop :=
  0 < δ ∧
    (∀ (t : ℝ) (n : ℕ), 0 < t → S.realOperator t z ∈ S.generator.domainPow n) ∧
    ∀ {a b : ℝ}, 0 < a → a ≤ b → ∃ C > 0, ∃ R > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
      ∀ hmem : S.realOperator t z ∈ S.generator.domainPow n,
        ‖S.generatorPow n (S.realOperator t z) hmem‖ ≤
          C * R ^ n * (n.factorial : ℝ) ^ δ

/-- Definitional unfolding of `IsGevreyOrbitOfOrder`. -/
theorem isGevreyOrbitOfOrder_def (S : StronglyContinuousSemigroup X) (δ : ℝ) (z : X) :
    S.IsGevreyOrbitOfOrder δ z =
      (0 < δ ∧
        (∀ (t : ℝ) (n : ℕ), 0 < t → S.realOperator t z ∈ S.generator.domainPow n) ∧
        ∀ {a b : ℝ}, 0 < a → a ≤ b → ∃ C > 0, ∃ R > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
          ∀ hmem : S.realOperator t z ∈ S.generator.domainPow n,
            ‖S.generatorPow n (S.realOperator t z) hmem‖ ≤
              C * R ^ n * (n.factorial : ℝ) ^ δ) := rfl

/-- Monotonicity of Gevrey orbit regularity in the index `δ`: if `δ₁ ≤ δ₂`, then Gevrey-`δ₁`
implies Gevrey-`δ₂`. -/
theorem IsGevreyOrbitOfOrder.mono {S : StronglyContinuousSemigroup X} {δ₁ δ₂ : ℝ} {z : X}
    (h : S.IsGevreyOrbitOfOrder δ₁ z) (hle : δ₁ ≤ δ₂) :
    S.IsGevreyOrbitOfOrder δ₂ z := by
  obtain ⟨hδ₁, hdom, hb⟩ := h
  refine ⟨lt_of_lt_of_le hδ₁ hle, hdom, fun ha hab ↦ ?_⟩
  obtain ⟨C, hC, R, hR, hbound⟩ := hb ha hab
  refine ⟨C, hC, R, hR, fun n t ht hmem ↦ (hbound n t ht hmem).trans ?_⟩
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfac hle) (by positivity)

/-- A `C₀`-semigroup `S` is of **Gevrey class `δ`** (`δ > 0`) on `(0, ∞)` if `S(t)` maps `X` into
`D(A^n)` for every `t > 0` and `n : ℕ`, and on every compact subinterval `[a, b] ⊂ (0, ∞)` there
exist `C, R > 0` such that `‖A^n S(t) z‖ ≤ C * R ^ n * (n.factorial : ℝ) ^ δ * ‖z‖` for all
`n : ℕ`, `t ∈ [a, b]`, and `z : X`. -/
@[expose]
def IsGevreySemigroupOfOrder (S : StronglyContinuousSemigroup X) (δ : ℝ) : Prop :=
  0 < δ ∧
    (∀ (t : ℝ) (n : ℕ) (z : X), 0 < t → S.realOperator t z ∈ S.generator.domainPow n) ∧
    ∀ {a b : ℝ}, 0 < a → a ≤ b → ∃ C > 0, ∃ R > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
      ∀ (z : X) (hmem : S.realOperator t z ∈ S.generator.domainPow n),
        ‖S.generatorPow n (S.realOperator t z) hmem‖ ≤
          C * R ^ n * (n.factorial : ℝ) ^ δ * ‖z‖

/-- Unfolding equation for `IsGevreySemigroupOfOrder`. -/
theorem isGevreySemigroupOfOrder_def (S : StronglyContinuousSemigroup X) (δ : ℝ) :
    S.IsGevreySemigroupOfOrder δ =
      (0 < δ ∧
        (∀ (t : ℝ) (n : ℕ) (z : X), 0 < t → S.realOperator t z ∈ S.generator.domainPow n) ∧
        ∀ {a b : ℝ}, 0 < a → a ≤ b → ∃ C > 0, ∃ R > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc a b →
          ∀ (z : X) (hmem : S.realOperator t z ∈ S.generator.domainPow n),
            ‖S.generatorPow n (S.realOperator t z) hmem‖ ≤
              C * R ^ n * (n.factorial : ℝ) ^ δ * ‖z‖) := rfl

/-- Every orbit of a Gevrey-`δ` semigroup is a Gevrey-`δ` orbit. -/
theorem IsGevreySemigroupOfOrder.isGevreyOrbitOfOrder {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (z : X) :
    S.IsGevreyOrbitOfOrder δ z := by
  obtain ⟨hδ, hdom, hb⟩ := hS
  refine ⟨hδ, fun t n ht ↦ hdom t n z ht, fun ha hab ↦ ?_⟩
  obtain ⟨C, hC, R, hR, hbound⟩ := hb ha hab
  refine ⟨C * (‖z‖ + 1), by positivity, R, hR, fun n t ht hmem ↦ ?_⟩
  calc ‖S.generatorPow n (S.realOperator t z) hmem‖
      ≤ C * R ^ n * (n.factorial : ℝ) ^ δ * ‖z‖ := hbound n t ht z hmem
    _ ≤ C * R ^ n * (n.factorial : ℝ) ^ δ * (‖z‖ + 1) := by gcongr; linarith
    _ = C * (‖z‖ + 1) * R ^ n * (n.factorial : ℝ) ^ δ := by ring

/-- Monotonicity of Gevrey semigroups in the index `δ`. -/
theorem IsGevreySemigroupOfOrder.mono {S : StronglyContinuousSemigroup X} {δ₁ δ₂ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ₁) (hle : δ₁ ≤ δ₂) :
    S.IsGevreySemigroupOfOrder δ₂ := by
  obtain ⟨hδ₁, hdom, hb⟩ := hS
  refine ⟨lt_of_lt_of_le hδ₁ hle, hdom, fun ha hab ↦ ?_⟩
  obtain ⟨C, hC, R, hR, hbound⟩ := hb ha hab
  refine ⟨C, hC, R, hR, fun n t ht z hmem ↦ (hbound n t ht z hmem).trans ?_⟩
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfac hle) (by positivity))
    (norm_nonneg z)

end GevreyDefs

/-! ### Instantaneous $C^\infty$ Smoothness of Gevrey Orbits on $(0, \infty)$ -/

section Smoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Along any orbit satisfying `∀ t > 0, S(t) z ∈ D(A^n)` for all `n : ℕ`, each iterated
generator curve `t ↦ A^n S(t) z` is differentiable on `(0, ∞)` with derivative `A^{n+1} S(t) z`. -/
theorem hasDerivAt_generatorPow_realOperator {S : StronglyContinuousSemigroup X} {z : X}
    (hdom : ∀ (t : ℝ) (n : ℕ), 0 < t → S.realOperator t z ∈ S.generator.domainPow n)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then S.generatorPow n (S.realOperator s z) (hdom s n hs) else 0)
      (S.generatorPow (n + 1) (S.realOperator t z) (hdom t (n + 1) ht)) t := by
  have h_ev : (fun s : ℝ ↦
      if hs : 0 < s then S.generatorPow n (S.realOperator s z) (hdom s n hs) else 0) =ᶠ[𝓝 t]
      fun s : ℝ ↦ S.realOperator (s - t / 2)
        (S.generatorPow n (S.realOperator (t / 2) z) (hdom (t / 2) n (half_pos ht))) := by
    filter_upwards [eventually_gt_nhds (half_lt_self ht)] with s hs
    have hs_pos : 0 < s := lt_trans (half_pos ht) hs
    rw [dite_eq_left hs_pos, S.generatorPow_realOperator_comm]
    refine S.generatorPow_congr ?_
    rw [← ContinuousLinearMap.comp_apply,
      ← S.realOperator_add (s - t / 2) (t / 2) (sub_nonneg.mpr hs.le) (half_pos ht).le,
      sub_add_cancel]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
  set y : X := S.generatorPow n (S.realOperator (t / 2) z) (hdom (t / 2) n (half_pos ht))
  obtain ⟨hmem_y, heq_y⟩ :=
    S.generatorPow_succ_eq_generator n (S.realOperator (t / 2) z)
      (hdom (t / 2) (n + 1) (half_pos ht))
  have hy_dom : y ∈ S.domain := by
    rwa [← S.generator_domain]
  have hd0 := (S.realOperator_hasDerivWithinAt_Ici ⟨y, hy_dom⟩
    (sub_pos.mpr (half_lt_self ht)).le).hasDerivAt (Ici_mem_nhds (sub_pos.mpr (half_lt_self ht)))
  have hsub_d : HasDerivAt (fun s : ℝ ↦ s - t / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (t / 2)
  have hd1 := hd0.scomp t hsub_d
  simp only [Function.comp_def, one_smul] at hd1
  convert hd1 using 1
  have hgen_y : S.generator ⟨y, hmem_y⟩ =
      S.generatorPow (n + 1) (S.realOperator (t / 2) z)
        (hdom (t / 2) (n + 1) (half_pos ht)) :=
    heq_y.symm
  have hstep := S.realOperator_generator_map (s := t - t / 2) ⟨y, hy_dom⟩
  change S.generator ⟨S.realOperator (t - t / 2) y, _⟩ =
      S.realOperator (t - t / 2) (S.generator ⟨y, hmem_y⟩) at hstep
  rw [hstep, hgen_y, S.generatorPow_realOperator_comm]
  refine S.generatorPow_congr ?_
  rw [← ContinuousLinearMap.comp_apply,
    ← S.realOperator_add (t - t / 2) (t / 2) (sub_pos.mpr (half_lt_self ht)).le
      (half_pos ht).le, sub_add_cancel]

/-- **Instantaneous $C^\infty$ smoothness of Gevrey orbits.** Every Gevrey-`δ` orbit
`t ↦ S(t) z` is infinitely differentiable (`ContDiffOn ℝ (⊤ : ℕ∞)`) on `(0, ∞)`. -/
theorem IsGevreyOrbitOfOrder.contDiffOn_Ioi {S : StronglyContinuousSemigroup X} {δ : ℝ} {z : X}
    (h : S.IsGevreyOrbitOfOrder δ z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ S.realOperator t z) (Ioi 0) := by
  obtain ⟨_, hdom, _⟩ := h
  set f : ℕ → ℝ → X := fun n s ↦
    if hs : 0 < s then S.generatorPow n (S.realOperator s z) (hdom s n hs) else 0
  have hf_eq : Set.EqOn (fun t : ℝ ↦ S.realOperator t z) (f 0) (Ioi 0) := fun t ht ↦ by
    dsimp only [f]
    rw [dite_eq_left (mem_Ioi.mp ht), generatorPow_zero]
  refine ContDiffOn.congr ?_ hf_eq
  have h_all : ∀ (k r : ℕ), ContDiffOn ℝ k (f r) (Ioi 0) := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [Nat.cast_zero, contDiffOn_zero]
      intro t ht
      exact (hasDerivAt_generatorPow_realOperator hdom r
        (mem_Ioi.mp ht)).continuousAt.continuousWithinAt
    | succ k ihk =>
      intro r
      rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht ↦ (hasDerivAt_generatorPow_realOperator hdom r
          (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt,
        fun htop ↦ absurd htop (WithTop.coe_ne_top), ?_⟩
      refine ContDiffOn.congr (ihk (r + 1)) fun t ht ↦ ?_
      rw [(hasDerivAt_generatorPow_realOperator hdom r (mem_Ioi.mp ht)).deriv]
      dsimp only [f]
      rw [dite_eq_left (mem_Ioi.mp ht)]
  rw [contDiffOn_infty]
  exact fun k ↦ h_all k 0

/-- Every Gevrey-`δ` semigroup `S` has infinitely differentiable orbits `t ↦ S(t) z` on `(0, ∞)`
for all initial data `z : X`. -/
theorem IsGevreySemigroupOfOrder.contDiffOn_Ioi {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (hS : S.IsGevreySemigroupOfOrder δ) (z : X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ S.realOperator t z) (Ioi 0) :=
  (hS.isGevreyOrbitOfOrder z).contDiffOn_Ioi

end Smoothness

/-! ### Concrete Nontrivial Witness on Banach Spaces -/

section Witness

/-- Every bounded-generator semigroup `ofBounded B` on a Banach space is of Gevrey class `δ`
for every `δ ≥ 1` (in particular, `δ = 1`, i.e., real-analytic on `(0, ∞)`). -/
theorem ofBounded_isGevreySemigroupOfOrder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : X →L[ℝ] X) {δ : ℝ} (hδ : 1 ≤ δ) :
    (StronglyContinuousSemigroup.ofBounded B).IsGevreySemigroupOfOrder δ := by
  set S := StronglyContinuousSemigroup.ofBounded B
  have hgen : S.generator = (B : X →ₗ[ℝ] X).toPMap ⊤ :=
    StronglyContinuousSemigroup.ofBounded_generator B
  have hdom_all (n : ℕ) (y : X) : y ∈ S.generator.domainPow n := by
    induction n generalizing y with
    | zero => rw [LinearPMap.domainPow_zero]; exact trivial
    | succ m ihm =>
      rw [LinearPMap.mem_domainPow_succ]
      refine ⟨by rw [hgen]; exact trivial, ?_⟩
      have hB : S.generator ⟨y, by rw [hgen]; exact trivial⟩ = B y := by
        generalize_proofs h1'
        revert h1'
        rw [hgen]
        intro _
        rfl
      rw [hB]
      exact ihm (B y)
  have hpow_norm (n : ℕ) (y : X) (hm : y ∈ S.generator.domainPow n) :
      ‖S.generatorPow n y hm‖ ≤ ‖B‖ ^ n * ‖y‖ := by
    induction n generalizing y with
    | zero => simp [generatorPow_zero]
    | succ m ihm =>
      rw [generatorPow_succ]
      refine (ihm _ _).trans ?_
      have hB : S.generator ⟨y, LinearPMap.domainPow_succ_le_domain S.generator m hm⟩ = B y := by
        generalize_proofs h1'
        revert h1'
        rw [hgen]
        intro _
        rfl
      rw [hB, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (B.le_opNorm y) (pow_nonneg (norm_nonneg B) m)
  refine ⟨by linarith, fun t n z _ ↦ hdom_all n (S.realOperator t z), fun {a b} ha hab ↦ ?_⟩
  refine ⟨Real.exp (‖B‖ * b), Real.exp_pos _, ‖B‖ + 1, by positivity, fun n t ht z hmem ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := le_trans ha.le ht.1
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have hfac_pow : (1 : ℝ) ≤ (n.factorial : ℝ) ^ δ := Real.one_le_rpow hfac (by linarith)
  have hSt : ‖S.realOperator t z‖ ≤ Real.exp (‖B‖ * b) * ‖z‖ := by
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg B ht_nonneg]
    calc ‖NormedSpace.exp (t • B) z‖
        ≤ ‖NormedSpace.exp (t • B)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ ≤ Real.exp (‖B‖ * ‖t‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B t) (norm_nonneg z)
      _ ≤ Real.exp (‖B‖ * b) * ‖z‖ := by
          gcongr
          rw [Real.norm_of_nonneg ht_nonneg]
          exact ht.2
  calc ‖S.generatorPow n (S.realOperator t z) hmem‖
      ≤ ‖B‖ ^ n * ‖S.realOperator t z‖ := hpow_norm n _ hmem
    _ ≤ (‖B‖ + 1) ^ n * (Real.exp (‖B‖ * b) * ‖z‖) := by
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg B) (by linarith) n) hSt
          (norm_nonneg _) (by positivity)
    _ ≤ (‖B‖ + 1) ^ n * (Real.exp (‖B‖ * b) * ‖z‖) * (n.factorial : ℝ) ^ δ :=
        le_mul_of_one_le_right (by positivity) hfac_pow
    _ = Real.exp (‖B‖ * b) * (‖B‖ + 1) ^ n * (n.factorial : ℝ) ^ δ * ‖z‖ := by ring

end Witness

end StronglyContinuousSemigroup

end TauCeti.Semigroups

end

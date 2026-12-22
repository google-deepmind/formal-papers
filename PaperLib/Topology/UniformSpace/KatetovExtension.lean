/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Katětov's Uniform Extension Theorem for Bounded Real-Valued Functions

This module formalizes Katětov's uniform extension theorem: every bounded real-valued function
that is uniformly continuous on an arbitrary (possibly non-closed or empty) subset `S ⊆ X` of an
arbitrary uniform space `(X, 𝓤)` extends to a globally uniformly continuous function `g : X → ℝ`
preserving closed-interval bounds `[a, b]`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The proof proceeds in two reusable stages:
1. **Pseudometric extension**: a truncated McShane Lipschitz one-step approximation
   (`PseudoMetricSpace.exists_lipschitzWith_approx_step`) combined with a Tietze-style geometric
   series and the Weierstrass M-test (`PseudoMetricSpace.exists_uniformContinuous_eqOn_Icc`).
2. **Coarser pseudometrizable uniformity factorization**: any map `f : X → Y` uniformly continuous
   on `S ⊆ X` into a uniform space `Y` with countably generated uniformity factors through a
   coarser pseudometric uniformity on `X` on which `f` remains uniformly continuous on `S`
   (`UniformSpace.exists_pseudoMetricSpace_uniformContinuousOn`).

We also derive Heine–Cantor–Katětov corollaries for continuous maps on compact subsets and prove
sharpness with respect to boundedness, uniform continuity, and non-metrizability.

## Main definitions

* `UniformSpace.katetovExtendIcc`: canonical `[a, b]`-valued globally uniformly continuous
  extension of a uniformly continuous `[a, b]`-valued map on a subset `S ⊆ X`.

## Main results

* `PseudoMetricSpace.exists_lipschitzWith_approx_step`: truncated McShane Lipschitz one-step
  uniform approximation on a pseudometric space.
* `PseudoMetricSpace.exists_uniformContinuous_eqOn_Icc`: Katětov uniform extension on a
  pseudometric space preserving `[a, b]`-bounds.
* `UniformSpace.exists_pseudoMetricSpace_uniformContinuousOn`: coarser pseudometric uniformity
  factorization for maps uniformly continuous on `S ⊆ X` into countably generated uniform targets.
* `UniformSpace.exists_uniformContinuous_eqOn_Icc`,
  `UniformSpace.exists_uniformContinuous_eqOn_Icc_zero_one`,
  `UniformSpace.exists_uniformContinuous_eqOn_abs_le`,
  `UniformSpace.exists_uniformContinuous_eqOn_of_isBounded`: Katětov's uniform extension theorem
  on arbitrary uniform spaces.
* `IsCompact.exists_uniformContinuous_eqOn_Icc`, `IsCompact.exists_uniformContinuous_eqOn`:
  Heine–Cantor–Katětov extension corollaries from `ContinuousOn` on compact subsets.
* `UniformSpace.not_exists_uniformContinuous_eqOn_sq_natRange`,
  `UniformSpace.not_exists_uniformContinuous_eqOn_step_compl_zero`,
  `UniformSpace.not_metrizableSpace_pi_real`,
  `UniformSpace.exists_uniformContinuous_eqOn_pi_uncountable`,
  `UniformSpace.exists_uniformContinuous_eqOn_real_pi`: sharpness counterexamples and positive
  non-metrizable uncountable product witnesses.

## References

* M. Katětov, *On real-valued functions in topological spaces*, Fund. Math. **38** (1951),
  85–91, doi:10.4064/fm-38-1-85-91.
* M. Katětov, *Correction to "On real-valued functions in topological spaces"*, Fund. Math.
  **40** (1953), 203–205, doi:10.4064/fm-40-1-203-205.
* J. R. Isbell, *Uniform Spaces*, Mathematical Surveys **12**, American Mathematical Society,
  1964, doi:10.1090/surv/012.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989, ISBN 3-88538-006-4.
* Emanuele Zappala, *Universal approximation of continuous maps between topological vector
  spaces*, arXiv:2609.07942 (2026) (source licensed under CC BY 4.0).

## Tags

uniform space, uniform extension, Katětov extension, McShane extension, Lipschitz approximation
-/

public section

open Set Filter Topology
open scoped NNReal SetRel Uniformity

/-! ### Truncated McShane One-Step Approximation and Pseudometric Extension -/

section PseudoMetricExtension

/-- Truncated McShane one-step uniform approximation on a pseudometric space: if $r : X \to
\mathbb{R}$ is uniformly continuous on $S \subseteq X$ and bounded by $C > 0$ on $S$, then there
exists a globally $K$-Lipschitz map $\psi : X \to \mathbb{R}$ bounded globally by $C / 3$ that
approximates $r$ within $\frac{2}{3} C$ on $S$. -/
theorem PseudoMetricSpace.exists_lipschitzWith_approx_step {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {r : X → ℝ} {C : ℝ} (hC : 0 < C) (hr_uc : UniformContinuousOn r S)
    (hr_bdd : ∀ x ∈ S, |r x| ≤ C) :
    ∃ (K : ℝ≥0) (ψ : X → ℝ),
      LipschitzWith K ψ ∧ (∀ x, |ψ x| ≤ C / 3) ∧ ∀ x ∈ S, |r x - ψ x| ≤ 2 / 3 * C := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨0, fun _ ↦ 0, LipschitzWith.const 0, fun _ ↦ ?_, fun _ hx ↦ False.elim hx⟩
    rw [abs_zero]
    linarith
  · have hS_ne : Nonempty S := hS.to_subtype
    obtain ⟨δ, hδ, hδ_osc⟩ :=
      Metric.uniformContinuousOn_iff.mp hr_uc (C / 3) (by positivity)
    set L : ℝ := 2 * C / δ
    have hL_pos : 0 < L := by positivity
    have hL_nn : 0 ≤ L := hL_pos.le
    have h_osc : ∀ ⦃y₁ y₂ : X⦄, y₁ ∈ S → y₂ ∈ S → |r y₁ - r y₂| ≤ C / 3 + L * dist y₁ y₂ := by
      intro y₁ y₂ hy₁ hy₂
      rcases lt_or_ge (dist y₁ y₂) δ with hlt | hge
      · have h1 : |r y₁ - r y₂| ≤ C / 3 := by
          simpa only [Real.dist_eq] using (hδ_osc y₁ hy₁ y₂ hy₂ hlt).le
        have h2 : 0 ≤ L * dist y₁ y₂ := mul_nonneg hL_nn dist_nonneg
        linarith
      · have h1 : |r y₁ - r y₂| ≤ 2 * C := by
          calc
            |r y₁ - r y₂| ≤ |r y₁| + |r y₂| := abs_sub (r y₁) (r y₂)
            _ ≤ C + C := add_le_add (hr_bdd y₁ hy₁) (hr_bdd y₂ hy₂)
            _ = 2 * C := by ring
        have h2 : 2 * C ≤ L * dist y₁ y₂ := by
          calc
            2 * C = L * δ := (div_mul_cancel₀ (2 * C) hδ.ne').symm
            _ ≤ L * dist y₁ y₂ := mul_le_mul_of_nonneg_left hge hL_nn
        linarith
    let ψ_raw : X → ℝ := fun x ↦ ⨅ y : S, (r y + L * dist x y)
    have hBdd : ∀ x : X, BddBelow (range fun y : S ↦ r y + L * dist x y) := by
      intro x
      refine ⟨-C, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hy : -C ≤ r y := (abs_le.mp (hr_bdd y.val y.property)).1
      have hd : 0 ≤ L * dist x y := mul_nonneg hL_nn dist_nonneg
      linarith
    have hψ_raw_lip : LipschitzWith (Real.toNNReal L) ψ_raw := by
      refine LipschitzWith.of_le_add_mul (Real.toNNReal L) fun x₁ x₂ ↦ ?_
      rw [Real.coe_toNNReal L hL_nn, ← sub_le_iff_le_add]
      refine le_ciInf fun y ↦ ?_
      rw [sub_le_iff_le_add]
      calc
        ψ_raw x₁ ≤ r y + L * dist x₁ y := ciInf_le (hBdd x₁) y
        _ ≤ r y + L * (dist x₁ x₂ + dist x₂ y) := by
          gcongr
          exact dist_triangle x₁ x₂ y
        _ = r y + L * dist x₂ y + L * dist x₁ x₂ := by ring
    let ψ : X → ℝ := fun x ↦ max (-C / 3) (min (C / 3) (ψ_raw x))
    have hψ_lip : LipschitzWith (Real.toNNReal L) ψ :=
      (hψ_raw_lip.const_min (C / 3)).const_max (-C / 3)
    refine ⟨Real.toNNReal L, ψ, hψ_lip, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · refine abs_le.mpr ⟨?_, ?_⟩
      · have hle : -(C / 3) = -C / 3 := by ring
        rw [hle]
        exact le_max_left (-C / 3) _
      · exact max_le (by linarith) (min_le_left (C / 3) _)
    · have h_upper : ψ_raw x ≤ r x := by
        simpa only [dist_self, mul_zero, add_zero] using ciInf_le (hBdd x) ⟨x, hx⟩
      have h_lower : r x - C / 3 ≤ ψ_raw x := by
        refine le_ciInf fun y ↦ ?_
        have hxy : r x - r y ≤ C / 3 + L * dist x y :=
          (le_abs_self (r x - r y)).trans (h_osc hx y.property)
        linarith
      obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp (hr_bdd x hx)
      rcases le_total (C / 3) (ψ_raw x) with htop | htop
      · have hmin : min (C / 3) (ψ_raw x) = C / 3 := min_eq_left htop
        have hψ_eq : ψ x = C / 3 := by
          dsimp only [ψ]
          rw [hmin]
          exact max_eq_right (by linarith)
        rw [hψ_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hmin : min (C / 3) (ψ_raw x) = ψ_raw x := min_eq_right htop
        rcases le_total (-C / 3) (ψ_raw x) with hbot | hbot
        · have hψ_eq : ψ x = ψ_raw x := by
            dsimp only [ψ]
            rw [hmin]
            exact max_eq_right hbot
          rw [hψ_eq]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hψ_eq : ψ x = -C / 3 := by
            dsimp only [ψ]
            rw [hmin]
            exact max_eq_left hbot
          rw [hψ_eq]
          exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma uniformContinuous_finset_sum_real {X : Type*} [UniformSpace X] {ι : Type*}
    (s : Finset ι) {F : ι → X → ℝ} (hF : ∀ i ∈ s, UniformContinuous (F i)) :
    UniformContinuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using uniformContinuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma uniformContinuousOn_sub_real {X : Type*} [UniformSpace X] {S : Set X}
    {f₁ f₂ : X → ℝ} (hf₁ : UniformContinuousOn f₁ S) (hf₂ : UniformContinuousOn f₂ S) :
    UniformContinuousOn (fun x ↦ f₁ x - f₂ x) S :=
  uniformContinuousOn_iff_restrict.mpr <|
    (uniformContinuousOn_iff_restrict.mp hf₁).sub (uniformContinuousOn_iff_restrict.mp hf₂)

private lemma katetovApproxChoice {X : Type*} [PseudoMetricSpace X] {S : Set X} {r : X → ℝ}
    {C : ℝ} (hC : 0 < C) (hr_uc : UniformContinuousOn r S) (hr_bdd : ∀ x ∈ S, |r x| ≤ C) :
    ∃ ψ : X → ℝ,
      UniformContinuous ψ ∧ (∀ x, |ψ x| ≤ C / 3) ∧ ∀ x ∈ S, |r x - ψ x| ≤ 2 / 3 * C := by
  obtain ⟨K, ψ, hlip, hglob, honS⟩ :=
    PseudoMetricSpace.exists_lipschitzWith_approx_step hC hr_uc hr_bdd
  exact ⟨ψ, hlip.uniformContinuous, hglob, honS⟩

/-- Katětov's uniform extension theorem on pseudometric spaces: every map $f : X \to \mathbb{R}$
that is uniformly continuous on $S \subseteq X$ and takes values in $[a, b]$ ($a \le b$) on $S$
extends to a globally uniformly continuous map $g : X \to \mathbb{R}$ agreeing with $f$ on $S$ and
taking values in $[a, b]$ everywhere on $X$. -/
theorem PseudoMetricSpace.exists_uniformContinuous_eqOn_Icc {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {f : X → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : UniformContinuousOn f S)
    (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f S ∧ ∀ x, g x ∈ Icc a b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun _ ↦ a, uniformContinuous_const, fun x hx ↦ ?_, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    exact le_antisymm (hbdd x hx).1 (hbdd x hx).2
  · let mid : ℝ := (a + b) / 2
    have hmid : mid = (a + b) / 2 := rfl
    let C : ℝ := (b - a) / 2
    have hC_eq : C = (b - a) / 2 := rfl
    have hC : 0 < C := by linarith [hC_eq, hab_lt]
    have hCk (k : ℕ) : 0 < C * (2 / 3 : ℝ) ^ k := mul_pos hC (pow_pos (by norm_num) k)
    let State (k : ℕ) :=
      { r : X → ℝ // UniformContinuousOn r S ∧ ∀ x ∈ S, |r x| ≤ C * (2 / 3 : ℝ) ^ k }
    let approx (k : ℕ) (st : State k) : X → ℝ :=
      (katetovApproxChoice (hCk k) st.property.1 st.property.2).choose
    have happrox_spec (k : ℕ) (st : State k) :
        UniformContinuous (approx k st) ∧
          (∀ x, |approx k st x| ≤ C * (2 / 3 : ℝ) ^ k / 3) ∧
          ∀ x ∈ S, |st.val x - approx k st x| ≤ 2 / 3 * (C * (2 / 3 : ℝ) ^ k) :=
      (katetovApproxChoice (hCk k) st.property.1 st.property.2).choose_spec
    let step (k : ℕ) (st : State k) : State (k + 1) :=
      ⟨fun x ↦ st.val x - approx k st x,
        uniformContinuousOn_sub_real st.property.1 (happrox_spec k st).1.uniformContinuousOn,
        fun x hx ↦ by
          dsimp only
          calc
            |st.val x - approx k st x| ≤ 2 / 3 * (C * (2 / 3 : ℝ) ^ k) :=
              (happrox_spec k st).2.2 x hx
            _ = C * (2 / 3 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring⟩
    let state0 : State 0 :=
      ⟨fun x ↦ f x - mid,
        uniformContinuousOn_sub_real hf uniformContinuous_const.uniformContinuousOn,
        fun x hx ↦ by
          obtain ⟨hlo, hhi⟩ := hbdd x hx
          dsimp only
          rw [pow_zero, mul_one]
          exact abs_le.mpr ⟨by linarith [hmid, hC_eq], by linarith [hmid, hC_eq]⟩⟩
    let stateSeq : ∀ k : ℕ, State k := fun k ↦ Nat.rec state0 step k
    let ψ : ℕ → X → ℝ := fun k ↦ approx k (stateSeq k)
    let r : ℕ → X → ℝ := fun k ↦ (stateSeq k).val
    have hr_succ : ∀ k x, r (k + 1) x = r k x - ψ k x := fun _ _ ↦ rfl
    have htelescope : ∀ N x, (∑ k ∈ Finset.range N, ψ k x) + r N x = f x - mid := by
      intro N x
      induction N with
      | zero => simp [r, stateSeq, state0]
      | succ N ih =>
        rw [Finset.sum_range_succ, hr_succ]
        linarith
    let u : ℕ → ℝ := fun k ↦ C / 3 * (2 / 3 : ℝ) ^ k
    have hu : Summable u :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C / 3)
    have hu_tsum : ∑' k, u k = C := by
      dsimp only [u]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hψ_norm : ∀ k x, ‖ψ k x‖ ≤ u k := by
      intro k x
      rw [Real.norm_eq_abs]
      calc
        |ψ k x| ≤ C * (2 / 3 : ℝ) ^ k / 3 := (happrox_spec k (stateSeq k)).2.1 x
        _ = u k := by dsimp only [u]; ring
    have hunif :
        TendstoUniformly (fun N x ↦ ∑ k ∈ Finset.range N, ψ k x) (fun x ↦ ∑' k, ψ k x) atTop :=
      tendstoUniformly_tsum_nat hu hψ_norm
    let g₀ : X → ℝ := fun x ↦ ∑' k, ψ k x
    have hg₀_uc : UniformContinuous g₀ :=
      hunif.uniformContinuous <| Frequently.of_forall fun N ↦
        uniformContinuous_finset_sum_real (Finset.range N) fun k _ ↦
          (happrox_spec k (stateSeq k)).1
    have hg₀_bdd : ∀ x, |g₀ x| ≤ C := by
      intro x
      have hsum_x : Summable (fun k ↦ ‖ψ k x‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hψ_norm k x) hu
      rw [← Real.norm_eq_abs]
      calc
        ‖∑' k, ψ k x‖ ≤ ∑' k, ‖ψ k x‖ := norm_tsum_le_tsum_norm hsum_x
        _ ≤ ∑' k, u k := hsum_x.tsum_le_tsum (fun k ↦ hψ_norm k x) hu
        _ = C := hu_tsum
    have hg₀_eq : ∀ x ∈ S, g₀ x = f x - mid := by
      intro x hx
      have hsum_ψ : Summable (fun k ↦ ψ k x) :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hψ_norm k x) hu).of_norm
      have htend_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ψ k x) atTop (𝓝 (g₀ x)) :=
        hsum_ψ.hasSum.tendsto_sum_nat
      have htend_r : Tendsto (fun N ↦ r N x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun N ↦ C * (2 / 3 : ℝ) ^ N) (fun N ↦ ?_) ?_
        · rw [Real.norm_eq_abs]
          exact (stateSeq N).property.2 x hx
        · simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
              (by norm_num : (2 / 3 : ℝ) < 1)).const_mul C
      have htend_diff :
          Tendsto (fun N ↦ (f x - mid) - r N x) atTop (𝓝 (f x - mid)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub htend_r
      have hpartial_eq : (fun N ↦ ∑ k ∈ Finset.range N, ψ k x) = fun N ↦ (f x - mid) - r N x := by
        ext N
        linarith [htelescope N x]
      rw [hpartial_eq] at htend_sum
      exact tendsto_nhds_unique htend_sum htend_diff
    refine ⟨fun x ↦ mid + g₀ x, uniformContinuous_const.add hg₀_uc, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      rw [hg₀_eq x hx]
      ring
    · obtain ⟨hlo, hhi⟩ := abs_le.mp (hg₀_bdd x)
      dsimp only
      constructor <;> linarith [hmid, hC_eq]

end PseudoMetricExtension

/-! ### Coarser Pseudometrizable Uniformity Factorization and Katětov's Theorem -/

namespace UniformSpace

private noncomputable def symmCompSub {X : Type*} [u : UniformSpace X] {A : SetRel X X}
    (hA : A ∈ 𝓤[u]) : { W : SetRel X X // W ∈ 𝓤[u] ∧ W.IsSymm ∧ W ○ W ⊆ A } :=
  ⟨(comp_symm_mem_uniformity_sets hA).choose,
    (comp_symm_mem_uniformity_sets hA).choose_spec.1,
    (comp_symm_mem_uniformity_sets hA).choose_spec.2.1,
    (comp_symm_mem_uniformity_sets hA).choose_spec.2.2⟩

/-- Coarser pseudometrizable uniformity factorization: if $f : X \to Y$ is uniformly continuous on
$S \subseteq X$ from a uniform space $(X, u)$ into a uniform space $Y$ with countably generated
uniformity filter, then there exists a pseudometric space structure `pm` on $X$ whose uniformity
is coarser than $u$ (`𝓤[u] ≤ 𝓤[pm.toUniformSpace]`) and with respect to which $f$ remains
uniformly continuous on $S$. -/
theorem exists_pseudoMetricSpace_uniformContinuousOn {X Y : Type*} [u : UniformSpace X]
    [UniformSpace Y] [(𝓤 Y).IsCountablyGenerated] {S : Set X} {f : X → Y}
    (hf : UniformContinuousOn f S) :
    ∃ pm : PseudoMetricSpace X,
      𝓤[u] ≤ 𝓤[pm.toUniformSpace] ∧ @UniformContinuousOn X Y pm.toUniformSpace _ f S := by
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓤 Y)
  let U₀ : ℕ → SetRel X X := fun n ↦ {p : X × X | p ∈ S ×ˢ S → (f p.1, f p.2) ∈ B n}
  have hU₀_mem : ∀ n : ℕ, U₀ n ∈ 𝓤[u] :=
    fun n ↦ mem_inf_principal.mp (hf (hB.toHasBasis.mem_of_mem trivial))
  have hU₀_sub : ∀ (n : ℕ) ⦃x y : X⦄, (x, y) ∈ U₀ n → x ∈ S → y ∈ S → (f x, f y) ∈ B n :=
    fun _ _ _ hxy hx hy ↦ hxy ⟨hx, hy⟩
  let base0 : { W : SetRel X X // W ∈ 𝓤[u] ∧ W.IsSymm } :=
    ⟨(symmCompSub (hU₀_mem 0)).val, (symmCompSub (hU₀_mem 0)).property.1,
      (symmCompSub (hU₀_mem 0)).property.2.1⟩
  let stepV (m : ℕ) (prev : { W : SetRel X X // W ∈ 𝓤[u] ∧ W.IsSymm }) :
      { W : SetRel X X // W ∈ 𝓤[u] ∧ W.IsSymm } :=
    ⟨(symmCompSub (inter_mem prev.property.1 (hU₀_mem (m + 1)))).val,
      (symmCompSub (inter_mem prev.property.1 (hU₀_mem (m + 1)))).property.1,
      (symmCompSub (inter_mem prev.property.1 (hU₀_mem (m + 1)))).property.2.1⟩
  let V_pack : ℕ → { W : SetRel X X // W ∈ 𝓤[u] ∧ W.IsSymm } :=
    fun n ↦ Nat.rec base0 stepV n
  let V : ℕ → SetRel X X := fun n ↦ (V_pack n).val
  have hV_mem : ∀ n, V n ∈ 𝓤[u] := fun n ↦ (V_pack n).property.1
  have hV_symm : ∀ n, (V n).IsSymm := fun n ↦ (V_pack n).property.2
  have hV_refl : ∀ n (x : X), (x, x) ∈ V n := fun n _ ↦ refl_le_uniformity (hV_mem n) rfl
  have hV_sub_comp : ∀ n, V n ⊆ V n ○ V n :=
    fun n p hp ↦ ⟨p.2, hp, hV_refl n p.2⟩
  have hV_comp_succ : ∀ n, V (n + 1) ○ V (n + 1) ⊆ V n ∩ U₀ (n + 1) :=
    fun n ↦ (symmCompSub (inter_mem (V_pack n).property.1 (hU₀_mem (n + 1)))).property.2.2
  have hV_sub_U₀ : ∀ n, V n ⊆ U₀ n := by
    intro n
    cases n with
    | zero =>
      exact (hV_sub_comp 0).trans (symmCompSub (hU₀_mem 0)).property.2.2
    | succ n =>
      exact (hV_sub_comp (n + 1)).trans ((hV_comp_succ n).trans inter_subset_right)
  have hV_step : ∀ n, V (n + 1) ⊆ V n :=
    fun n ↦ (hV_sub_comp (n + 1)).trans ((hV_comp_succ n).trans inter_subset_left)
  have hV_anti : Antitone V := antitone_nat_of_succ_le hV_step
  have hBasis_V : (⨅ n : ℕ, 𝓟 (V n)).HasAntitoneBasis V := .iInf_principal hV_anti
  let u₀ : UniformSpace X :=
    UniformSpace.ofCore <| UniformSpace.Core.mk' (⨅ n : ℕ, 𝓟 (V n))
      (fun r hr x ↦ by
        obtain ⟨n, -, hn⟩ := hBasis_V.toHasBasis.mem_iff.mp hr
        exact hn (hV_refl n x))
      (fun r hr ↦ by
        obtain ⟨n, -, hn⟩ := hBasis_V.toHasBasis.mem_iff.mp hr
        refine mem_iInf_of_mem n (mem_principal.mpr fun p hp ↦ hn ?_)
        exact (hV_symm n).symm p.1 p.2 hp)
      (fun r hr ↦ by
        obtain ⟨n, -, hn⟩ := hBasis_V.toHasBasis.mem_iff.mp hr
        exact ⟨V (n + 1), mem_iInf_of_mem (n + 1) (mem_principal_self _),
          (hV_comp_succ n).trans (inter_subset_left.trans hn)⟩)
  have hcg : 𝓤[u₀].IsCountablyGenerated := hBasis_V.toHasBasis.isCountablyGenerated
  have hu_le : 𝓤[u] ≤ 𝓤[u₀] := le_iInf fun n ↦ le_principal_iff.mpr (hV_mem n)
  have hf_u₀ : @UniformContinuousOn X Y u₀ _ f S := by
    refine hB.toHasBasis.tendsto_right_iff.mpr fun n _ ↦ ?_
    refine mem_inf_principal.mpr ?_
    exact Filter.mem_of_superset (mem_iInf_of_mem n (mem_principal_self _))
      fun p hp hps ↦ hU₀_sub n (hV_sub_U₀ n hp) hps.1 hps.2
  obtain ⟨pm, hpm⟩ := @UniformSpace.metrizable_uniformity X u₀ hcg
  exact ⟨pm, hpm.symm ▸ hu_le, hpm.symm ▸ hf_u₀⟩

/-- Katětov's uniform extension theorem: for any uniform space $X$, any subset $S \subseteq X$,
any $a \le b$ in $\mathbb{R}$, and any map $f : X \to \mathbb{R}$ that is uniformly continuous on
$S$ and satisfies $f(x) \in [a, b]$ for all $x \in S$, there exists a globally uniformly
continuous map $g : X \to \mathbb{R}$ agreeing with $f$ on $S$ and satisfying $g(x) \in [a, b]$
for all $x \in X$. -/
theorem exists_uniformContinuous_eqOn_Icc {X : Type*} [u : UniformSpace X] {S : Set X}
    {f : X → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : UniformContinuousOn f S)
    (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f S ∧ ∀ x, g x ∈ Icc a b := by
  obtain ⟨pm, hu_le, hf_pm⟩ := exists_pseudoMetricSpace_uniformContinuousOn hf
  obtain ⟨g, hg_pm, hgf, hg_Icc⟩ :=
    @PseudoMetricSpace.exists_uniformContinuous_eqOn_Icc X pm S f a b hab hf_pm hbdd
  exact ⟨g, hg_pm.mono_left hu_le, hgf, hg_Icc⟩

/-- Canonical Katětov uniform extension of a map $f : X \to \mathbb{R}$ that is uniformly
continuous on $S \subseteq X$ and takes values in $[a, b]$ ($a \le b$) on $S$ to a globally
uniformly continuous $[a, b]$-valued map on $X$. -/
@[expose] noncomputable def katetovExtendIcc {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    X → ℝ :=
  (exists_uniformContinuous_eqOn_Icc hab hf hbdd).choose

/-- Unfolding identity for `UniformSpace.katetovExtendIcc`. -/
theorem katetovExtendIcc_def {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    katetovExtendIcc hab hf hbdd = (exists_uniformContinuous_eqOn_Icc hab hf hbdd).choose :=
  rfl

/-- Joint specification of `UniformSpace.katetovExtendIcc`: global uniform continuity, agreement
with $f$ on $S$, and global membership in $[a, b]$. -/
theorem katetovExtendIcc_spec {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    UniformContinuous (katetovExtendIcc hab hf hbdd) ∧
      EqOn (katetovExtendIcc hab hf hbdd) f S ∧
      ∀ x, katetovExtendIcc hab hf hbdd x ∈ Icc a b :=
  (exists_uniformContinuous_eqOn_Icc hab hf hbdd).choose_spec

/-- The Katětov extension `UniformSpace.katetovExtendIcc` is globally uniformly continuous. -/
theorem uniformContinuous_katetovExtendIcc {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    UniformContinuous (katetovExtendIcc hab hf hbdd) :=
  (katetovExtendIcc_spec hab hf hbdd).1

/-- The Katětov extension `UniformSpace.katetovExtendIcc` agrees with $f$ on $S$. -/
theorem katetovExtendIcc_eqOn {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) :
    EqOn (katetovExtendIcc hab hf hbdd) f S :=
  (katetovExtendIcc_spec hab hf hbdd).2.1

/-- Pointwise agreement of `UniformSpace.katetovExtendIcc` with $f$ at points of $S$. -/
@[simp, grind =]
theorem katetovExtendIcc_apply_of_mem {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b)
    {x : X} (hx : x ∈ S) :
    katetovExtendIcc hab hf hbdd x = f x :=
  katetovExtendIcc_eqOn hab hf hbdd hx

/-- The Katětov extension `UniformSpace.katetovExtendIcc` takes values in $[a, b]$ everywhere on
$X$. -/
theorem katetovExtendIcc_mem_Icc {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) (x : X) :
    katetovExtendIcc hab hf hbdd x ∈ Icc a b :=
  (katetovExtendIcc_spec hab hf hbdd).2.2 x

/-- Global lower bound $a \le \mathrm{katetovExtendIcc}(x)$ for all $x \in X$. -/
theorem le_katetovExtendIcc {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) (x : X) :
    a ≤ katetovExtendIcc hab hf hbdd x :=
  (katetovExtendIcc_mem_Icc hab hf hbdd x).1

/-- Global upper bound $\mathrm{katetovExtendIcc}(x) \le b$ for all $x \in X$. -/
theorem katetovExtendIcc_le {X : Type*} [UniformSpace X] {S : Set X} {f : X → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc a b) (x : X) :
    katetovExtendIcc hab hf hbdd x ≤ b :=
  (katetovExtendIcc_mem_Icc hab hf hbdd x).2

/-- Specialization of Katětov's uniform extension theorem to $[0, 1]$-valued functions on an
arbitrary subset $S \subseteq X$ of a uniform space $X$. -/
theorem exists_uniformContinuous_eqOn_Icc_zero_one {X : Type*} [UniformSpace X] {S : Set X}
    {f : X → ℝ} (hf : UniformContinuousOn f S) (hbdd : ∀ x ∈ S, f x ∈ Icc 0 1) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f S ∧ ∀ x, g x ∈ Icc 0 1 :=
  exists_uniformContinuous_eqOn_Icc zero_le_one hf hbdd

/-- Symmetric norm-preserving specialization of Katětov's uniform extension theorem: any map
$f : X \to \mathbb{R}$ uniformly continuous on $S \subseteq X$ satisfying $\lvert f(x) \rvert \le C$
($C \ge 0$) on $S$ extends to a globally uniformly continuous map $g : X \to \mathbb{R}$ satisfying
$\lvert g(x) \rvert \le C$ for all $x \in X$. -/
theorem exists_uniformContinuous_eqOn_abs_le {X : Type*} [UniformSpace X] {S : Set X}
    {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : UniformContinuousOn f S)
    (hbdd : ∀ x ∈ S, |f x| ≤ C) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f S ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨g, hg_uc, hgf, hg_Icc⟩ :=
    exists_uniformContinuous_eqOn_Icc (neg_le_self hC) hf fun x hx ↦ abs_le.mp (hbdd x hx)
  exact ⟨g, hg_uc, hgf, fun x ↦ abs_le.mpr (hg_Icc x)⟩

/-- Katětov's uniform extension theorem for bounded-image maps: if $f : X \to \mathbb{R}$ is
uniformly continuous on $S \subseteq X$ and $f(S)$ is bounded in $\mathbb{R}$, then $f$ extends to
a globally uniformly continuous map $g : X \to \mathbb{R}$ with bounded global range. -/
theorem exists_uniformContinuous_eqOn_of_isBounded {X : Type*} [UniformSpace X] {S : Set X}
    {f : X → ℝ} (hf : UniformContinuousOn f S) (hbdd : Bornology.IsBounded (f '' S)) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f S ∧ Bornology.IsBounded (range g) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  set C : ℝ := max R 0
  have hC : 0 ≤ C := le_max_right R 0
  have h_on_S : ∀ x ∈ S, |f x| ≤ C := by
    intro x hx
    have hx_ball : f x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx_ball
    exact hx_ball.trans (le_max_left R 0)
  obtain ⟨g, hg_uc, hgf, hg_abs⟩ := exists_uniformContinuous_eqOn_abs_le hC hf h_on_S
  refine ⟨g, hg_uc, hgf, (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C)).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hg_abs x

end UniformSpace

/-! ### Heine–Cantor–Katětov Compact Extension Corollaries -/

section CompactExtension

/-- Heine–Cantor–Katětov extension theorem with interval bounds: any $[a, b]$-valued ($a \le b$)
map $f : X \to \mathbb{R}$ that is continuous on a compact subset $K \subseteq X$ of a uniform
space $X$ extends to a globally uniformly continuous $[a, b]$-valued map on $X$. -/
theorem IsCompact.exists_uniformContinuous_eqOn_Icc {X : Type*} [UniformSpace X] {K : Set X}
    {f : X → ℝ} {a b : ℝ} (hK : IsCompact K) (hab : a ≤ b) (hf : ContinuousOn f K)
    (hbdd : ∀ x ∈ K, f x ∈ Icc a b) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f K ∧ ∀ x, g x ∈ Icc a b :=
  UniformSpace.exists_uniformContinuous_eqOn_Icc hab (hK.uniformContinuousOn_of_continuous hf) hbdd

/-- Heine–Cantor–Katětov extension theorem on compact subsets: any map $f : X \to \mathbb{R}$ that
is continuous on a compact subset $K \subseteq X$ of a uniform space $X$ extends to a globally
uniformly continuous map $g : X \to \mathbb{R}$ with bounded global range. -/
theorem IsCompact.exists_uniformContinuous_eqOn {X : Type*} [UniformSpace X] {K : Set X}
    {f : X → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ g : X → ℝ, UniformContinuous g ∧ EqOn g f K ∧ Bornology.IsBounded (range g) :=
  UniformSpace.exists_uniformContinuous_eqOn_of_isBounded
    (hK.uniformContinuousOn_of_continuous hf) (hK.image_of_continuousOn hf).isBounded

end CompactExtension

/-! ### Sharpness Counterexamples and Non-Metrizable Product Witnesses -/

namespace UniformSpace

/-- On $\mathbb{R}$, the squaring map $x \mapsto x^2$ is uniformly continuous on the uniformly
discrete subset $\mathbb{N} \subseteq \mathbb{R}$. -/
theorem uniformContinuousOn_sq_natRange :
    UniformContinuousOn (fun x : ℝ ↦ x ^ 2) (range (Nat.cast : ℕ → ℝ)) := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hdist
  rw [Real.dist_eq] at hdist
  have hmn : m = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_lt] at hdist
      linarith
    · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_lt] at hdist
      linarith
  subst hmn
  simpa only [dist_self] using hε

/-- Sharpness of boundedness in Katětov's uniform extension theorem: although $x \mapsto x^2$ is
uniformly continuous on $\mathbb{N} \subseteq \mathbb{R}$, there exists no globally uniformly
continuous map $g : \mathbb{R} \to \mathbb{R}$ agreeing with $x \mapsto x^2$ on $\mathbb{N}$. -/
theorem not_exists_uniformContinuous_eqOn_sq_natRange :
    ¬ ∃ g : ℝ → ℝ, UniformContinuous g ∧ EqOn g (fun x : ℝ ↦ x ^ 2) (range (Nat.cast : ℕ → ℝ)) := by
  rintro ⟨g, hg_uc, hg_eq⟩
  obtain ⟨δ, hδ, hδ_step⟩ := Metric.uniformContinuous_iff.mp hg_uc 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := k + 1
  have hM_cast : (M : ℝ) = (k : ℝ) + 1 := by
    dsimp only [M]
    push_cast
    ring
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep : ∀ (a : ℝ) (j : ℕ), |g (a + (j : ℝ) / (M : ℝ)) - g a| ≤ (j : ℝ) := by
    intro a j
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : dist (a + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) (a + (j : ℝ) / (M : ℝ)) < δ := by
        have hdiff :
            (a + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) - (a + (j : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
          push_cast
          ring
        rw [Real.dist_eq, hdiff, abs_of_pos (one_div_pos.mpr hM_pos), hM_cast]
        exact hk
      have hinc : |g (a + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) - g (a + (j : ℝ) / (M : ℝ))| ≤ 1 := by
        simpa only [Real.dist_eq] using (hδ_step hd).le
      calc
        |g (a + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) - g a|
            = |(g (a + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) - g (a + (j : ℝ) / (M : ℝ))) +
                (g (a + (j : ℝ) / (M : ℝ)) - g a)| := by congr 1; ring
        _ ≤ |g (a + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) - g (a + (j : ℝ) / (M : ℝ))| +
              |g (a + (j : ℝ) / (M : ℝ)) - g a| :=
          abs_add_le _ _
        _ ≤ 1 + (j : ℝ) := add_le_add hinc ih
        _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  have hbound := hstep (M : ℝ) M
  rw [div_self hM_pos.ne'] at hbound
  have hgM : g (M : ℝ) = (M : ℝ) ^ 2 := hg_eq ⟨M, rfl⟩
  have hgM1 : g ((M : ℝ) + 1) = ((M : ℝ) + 1) ^ 2 := by
    have hmem : (M : ℝ) + 1 ∈ range (Nat.cast : ℕ → ℝ) := ⟨M + 1, by push_cast; ring⟩
    exact hg_eq hmem
  rw [hgM, hgM1] at hbound
  have hlin : (2 : ℝ) * (M : ℝ) + 1 ≤ (M : ℝ) := by
    have hdiff : ((M : ℝ) + 1) ^ 2 - (M : ℝ) ^ 2 = 2 * (M : ℝ) + 1 := by ring
    rw [hdiff, abs_of_pos (by positivity)] at hbound
    exact hbound
  linarith

/-- The positive-half-line indicator $x \mapsto \mathbf{1}_{(0, \infty)}(x)$ is continuous on
$\mathbb{R} \setminus \{0\}$. -/
theorem continuousOn_step_compl_zero :
    ContinuousOn (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ({0} : Set ℝ)ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hx
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
    filter_upwards [gt_mem_nhds hneg] with y hy
    exact (ite_eq_right hy.not_gt).symm
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).congr ?_
    filter_upwards [lt_mem_nhds hpos] with y hy
    exact (ite_eq_left hy).symm

/-- The step function $x \mapsto \mathbf{1}_{(0, \infty)}(x)$ takes values in $[0, 1]$ everywhere
on $\mathbb{R}$. -/
theorem step_mem_Icc_zero_one (x : ℝ) :
    (if 0 < x then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
  split_ifs <;> norm_num

/-- The step function $x \mapsto \mathbf{1}_{(0, \infty)}(x)$ is not uniformly continuous on
$\mathbb{R} \setminus \{0\}$. -/
theorem not_uniformContinuousOn_step_compl_zero :
    ¬ UniformContinuousOn (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ({0} : Set ℝ)ᶜ := by
  intro huc
  obtain ⟨δ, hδ, hδ_osc⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 2) (by norm_num)
  set t : ℝ := δ / 3
  have ht_pos : 0 < t := by positivity
  have ht_mem : t ∈ ({0} : Set ℝ)ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ht_pos.ne'
  have hnt_mem : -t ∈ ({0} : Set ℝ)ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff, neg_eq_zero]
    exact ht_pos.ne'
  have hdist : dist t (-t) < δ := by
    rw [Real.dist_eq, sub_neg_eq_add]
    have hsum : t + t = 2 * δ / 3 := by dsimp only [t]; ring
    rw [hsum, abs_of_pos (by positivity)]
    linarith
  have hlt := hδ_osc t ht_mem (-t) hnt_mem hdist
  have hnt_not_pos : ¬ (0 < -t) := by linarith
  rw [ite_eq_left ht_pos, ite_eq_right hnt_not_pos, Real.dist_eq] at hlt
  norm_num at hlt

/-- Sharpness of uniform continuity on non-compact subsets: the bounded continuous map
$x \mapsto \mathbf{1}_{(0, \infty)}(x)$ on $\mathbb{R} \setminus \{0\}$ admits no continuous
extension to $\mathbb{R}$. -/
theorem not_exists_continuous_eqOn_step_compl_zero :
    ¬ ∃ g : ℝ → ℝ,
      Continuous g ∧ EqOn g (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ({0} : Set ℝ)ᶜ := by
  rintro ⟨g, hg_cont, hg_eq⟩
  have hu_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hv_tend : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hu_tend.neg
  have hg_u : Tendsto (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) atTop (𝓝 (g 0)) :=
    (hg_cont.tendsto 0).comp hu_tend
  have hg_v : Tendsto (fun n : ℕ ↦ g (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (g 0)) :=
    (hg_cont.tendsto 0).comp hv_tend
  have hu_val : (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) = fun _ ↦ (1 : ℝ) := by
    ext n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : 1 / ((n : ℝ) + 1) ∈ ({0} : Set ℝ)ᶜ := by
      simp only [mem_compl_iff, mem_singleton_iff]
      exact hpos.ne'
    rw [hg_eq hmem]
    dsimp only
    exact ite_eq_left hpos
  have hv_val : (fun n : ℕ ↦ g (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ (0 : ℝ) := by
    ext n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_lt_zero.mpr hpos
    have hmem : -(1 / ((n : ℝ) + 1)) ∈ ({0} : Set ℝ)ᶜ := by
      simp only [mem_compl_iff, mem_singleton_iff]
      exact hneg.ne
    rw [hg_eq hmem]
    dsimp only
    exact ite_eq_right hneg.not_gt
  rw [hu_val] at hg_u
  rw [hv_val] at hg_v
  have hg1 : g 0 = 1 := tendsto_nhds_unique hg_u tendsto_const_nhds
  have hg0 : g 0 = 0 := tendsto_nhds_unique hg_v tendsto_const_nhds
  linarith

/-- Sharpness of uniform continuity in Katětov's uniform extension theorem: the $[0, 1]$-valued
map $x \mapsto \mathbf{1}_{(0, \infty)}(x)$ is continuous on $\mathbb{R} \setminus \{0\}$, yet
admits no globally uniformly continuous extension $g : \mathbb{R} \to \mathbb{R}$. -/
theorem not_exists_uniformContinuous_eqOn_step_compl_zero :
    ¬ ∃ g : ℝ → ℝ,
      UniformContinuous g ∧ EqOn g (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ({0} : Set ℝ)ᶜ := by
  rintro ⟨g, hg_uc, hg_eq⟩
  exact not_exists_continuous_eqOn_step_compl_zero ⟨g, hg_uc.continuous, hg_eq⟩

/-- An uncountable Tychonoff product $\mathbb{R}^\iota$ is not first-countable. -/
theorem not_firstCountableTopology_pi_real {ι : Type*} [Uncountable ι] :
    ¬ FirstCountableTopology (ι → ℝ) := by
  classical
  intro hfc
  obtain ⟨B, hB⟩ := (𝓝 (0 : ι → ℝ)).exists_antitone_basis
  have hcyl : ∀ n : ℕ, ∃ (F : Finset ι) (U : ι → Set ℝ),
      (∀ i, U i ∈ 𝓝 (0 : ℝ)) ∧ Set.pi (F : Set ι) U ⊆ B n := by
    intro n
    have hmem : B n ∈ 𝓝 (0 : ι → ℝ) := hB.toHasBasis.mem_of_mem trivial
    rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at hmem
    obtain ⟨F, U, hU, hsub⟩ := hmem
    exact ⟨F, U, hU, hsub⟩
  choose F U hU_nhds hFU_sub using hcyl
  have hcnt : (⋃ n : ℕ, (F n : Set ι)).Countable :=
    countable_iUnion fun n ↦ (F n).countable_toSet
  have hne_univ : (⋃ n : ℕ, (F n : Set ι)) ≠ univ := by
    intro heq
    exact not_countable_univ (heq ▸ hcnt)
  obtain ⟨i₀, hi₀⟩ := nonempty_compl.mpr hne_univ
  have hO_nhds : (fun x : ι → ℝ ↦ x i₀) ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ι → ℝ) :=
    (continuous_apply i₀).continuousAt (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨n, -, hBn_sub⟩ := hB.toHasBasis.mem_iff.mp hO_nhds
  let y : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hy_mem : y ∈ Set.pi (F n : Set ι) (U n) := by
    intro i hi
    have hne : i ≠ i₀ := by
      intro h_eq
      subst h_eq
      exact hi₀ (mem_iUnion.mpr ⟨n, hi⟩)
    dsimp only [y]
    rw [ite_eq_right hne]
    exact mem_of_mem_nhds (hU_nhds n i)
  have hy_O : y ∈ (fun x : ι → ℝ ↦ x i₀) ⁻¹' Metric.ball (0 : ℝ) 1 :=
    hBn_sub (hFU_sub n hy_mem)
  simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, y, ↓reduceIte, abs_one,
    lt_self_iff_false] at hy_O

/-- An uncountable Tychonoff product $\mathbb{R}^\iota$ is not pseudometrizable. -/
theorem not_pseudoMetrizableSpace_pi_real {ι : Type*} [Uncountable ι] :
    ¬ TopologicalSpace.PseudoMetrizableSpace (ι → ℝ) := by
  intro hpm
  exact not_firstCountableTopology_pi_real
    (@TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology _ _ hpm)

/-- An uncountable Tychonoff product $\mathbb{R}^\iota$ is not metrizable. -/
theorem not_metrizableSpace_pi_real {ι : Type*} [Uncountable ι] :
    ¬ TopologicalSpace.MetrizableSpace (ι → ℝ) := by
  intro hm
  exact not_pseudoMetrizableSpace_pi_real hm.toPseudoMetrizableSpace

/-- The product uniformity filter on an uncountable product $\mathbb{R}^\iota$ is not countably
generated. -/
theorem not_isCountablyGenerated_uniformity_pi_real {ι : Type*} [Uncountable ι] :
    ¬ (𝓤 (ι → ℝ)).IsCountablyGenerated := by
  intro hcg
  exact not_pseudoMetrizableSpace_pi_real (@UniformSpace.pseudoMetrizableSpace (ι → ℝ) _ hcg)

/-- Positive non-metrizable witness for Katětov's uniform extension theorem: on any uncountable
product $\mathbb{R}^\iota$ equipped with the product uniformity, $\mathbb{R}^\iota$ is
non-metrizable with non-countably-generated uniformity, and for any coordinates $i, j \in \iota$,
the quadratic map $x \mapsto x_i x_j$ on the compact Tychonoff cube $[0, 1]^\iota$ extends to a
globally uniformly continuous $[0, 1]$-valued map on $\mathbb{R}^\iota$. -/
theorem exists_uniformContinuous_eqOn_pi_uncountable {ι : Type*} [Uncountable ι] (i j : ι) :
    ¬ TopologicalSpace.MetrizableSpace (ι → ℝ) ∧
      ¬ (𝓤 (ι → ℝ)).IsCountablyGenerated ∧
      ∃ g : (ι → ℝ) → ℝ,
        UniformContinuous g ∧
          EqOn g (fun x ↦ x i * x j) (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ∧
          ∀ x, g x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨not_metrizableSpace_pi_real, not_isCountablyGenerated_uniformity_pi_real, ?_⟩
  have hK : IsCompact (Set.pi univ fun _ : ι ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf_cont : ContinuousOn (fun x : ι → ℝ ↦ x i * x j) (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) :=
    ((continuous_apply i).mul (continuous_apply j)).continuousOn
  refine hK.exists_uniformContinuous_eqOn_Icc zero_le_one hf_cont fun x hx ↦ ?_
  have hxi : x i ∈ Icc (0 : ℝ) 1 := hx i trivial
  have hxj : x j ∈ Icc (0 : ℝ) 1 := hx j trivial
  exact ⟨mul_nonneg hxi.1 hxj.1, by nlinarith [hxi.1, hxi.2, hxj.1, hxj.2]⟩

/-- Concrete non-metrizable witness on $\mathbb{R} \to \mathbb{R}$: the product space $\mathbb{R}
\to \mathbb{R}$ is non-metrizable with non-countably-generated uniformity, while $x \mapsto
x(0)\,x(1)$ on $[0, 1]^{\mathbb{R}}$ extends to a globally uniformly continuous $[0, 1]$-valued map
on $\mathbb{R} \to \mathbb{R}$. -/
theorem exists_uniformContinuous_eqOn_real_pi :
    ¬ TopologicalSpace.MetrizableSpace (ℝ → ℝ) ∧
      ¬ (𝓤 (ℝ → ℝ)).IsCountablyGenerated ∧
      ∃ g : (ℝ → ℝ) → ℝ,
        UniformContinuous g ∧
          EqOn g (fun x ↦ x 0 * x 1) (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ∧
          ∀ x, g x ∈ Icc (0 : ℝ) 1 :=
  exists_uniformContinuous_eqOn_pi_uncountable 0 1

end UniformSpace

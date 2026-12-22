module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Figiel–Johnson Tsirelson Spaces, Convexifications, and Dual Spaces

Constructs the canonical Figiel–Johnson Tsirelson space `TsirelsonSpace 𝕜`, its `p`-convexifications
`TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`), and the dual Tsirelson spaces `TsirelsonDual 𝕜 s`
(`1 < s ≤ ∞`) over `[RCLike 𝕜]` under standard Lean axioms, establishing completeness, canonical
normalized
unconditional Schauder bases, reflexivity, and failure of subsymmetry.

## Main declarations

- `Tsirelson.IsAdmissible`, `Tsirelson.convexStepENorm`, `Tsirelson.convexENorm`,
  `TsirelsonConvexified`, `TsirelsonSpace`, `TsirelsonDual`, `TsirelsonConvexified.castExpEquiv`
- `TsirelsonConvexified.unconditionalBasis`, `TsirelsonDual.unconditionalBasis`,
  `TsirelsonConvexified.surjective_inclusionInDoubleDual`, `exists_strictMono_not_dominated`
-/

public section

open Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal lp

/-! ### Part 1: Schreier admissibility and inductive `p`-convexified Tsirelson norms -/

namespace Tsirelson

/-- A finite family `E : Fin k → Finset ℕ` of finite subsets of `ℕ` is Schreier admissible if
`1 ≤ k`, each `E i` is nonempty, every element of every `E i` is at least `k`, and the blocks
are strictly ordered (`E 0 < E 1 < ⋯ < E (k - 1)`). -/
def IsAdmissible {k : ℕ} (E : Fin k → Finset ℕ) : Prop :=
  1 ≤ k ∧ (∀ i, (E i).Nonempty) ∧ (∀ i, ∀ n ∈ E i, k ≤ n) ∧
    (∀ {i j : Fin k}, i < j → ∀ a ∈ E i, ∀ b ∈ E j, a < b)

@[simp] theorem isAdmissible_iff {k : ℕ} (E : Fin k → Finset ℕ) :
    IsAdmissible E ↔ 1 ≤ k ∧ (∀ i, (E i).Nonempty) ∧ (∀ i, ∀ n ∈ E i, k ≤ n) ∧
      (∀ {i j : Fin k}, i < j → ∀ a ∈ E i, ∀ b ∈ E j, a < b) := Iff.rfl

/-- Witness that Schreier admissibility is non-vacuous: the singleton `{1}` is admissible. -/
theorem isAdmissible_singleton_one : IsAdmissible (fun _ : Fin 1 ↦ ({1} : Finset ℕ)) :=
  ⟨le_rfl, fun _ ↦ Finset.singleton_nonempty 1,
    fun _ n hn ↦ by simp only [Finset.mem_singleton] at hn; omega, fun hij ↦ by omega⟩

/-- Witness that Schreier admissibility is non-tautological: `{0}` fails `1 ≤ n`. -/
theorem not_isAdmissible_singleton_zero : ¬ IsAdmissible (fun _ : Fin 1 ↦ ({0} : Finset ℕ)) := by
  rintro ⟨_, _, hge, _⟩
  have := hge ⟨0, by decide⟩ 0 (Finset.mem_singleton_self 0); omega

/-- Distinct blocks of an admissible family are pairwise disjoint. -/
theorem IsAdmissible.disjoint {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsAdmissible E)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (E i) (E j) := by
  rw [Finset.disjoint_left]; intro a ha hb
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hE.2.2.2 hlt a ha a hb).ne rfl
  · exact (hE.2.2.2 hgt a hb a ha).ne rfl

/-- Coordinate restriction of a sequence `x : ℕ → 𝕜` to a finite set `E : Finset ℕ`. -/
noncomputable def restrict {𝕜 : Type*} [Zero 𝕜] (E : Finset ℕ) (x : ℕ → 𝕜) : ℕ → 𝕜 :=
  fun n ↦ if n ∈ E then x n else 0

@[simp] theorem restrict_apply {𝕜 : Type*} [Zero 𝕜] (E : Finset ℕ) (x : ℕ → 𝕜) (n : ℕ) :
    restrict E x n = if n ∈ E then x n else 0 := by rfl

@[simp] theorem restrict_zero {𝕜 : Type*} [Zero 𝕜] (E : Finset ℕ) :
    restrict E (0 : ℕ → 𝕜) = 0 := by ext n; simp [restrict]

@[simp] theorem restrict_add {𝕜 : Type*} [AddZeroClass 𝕜] (E : Finset ℕ) (x y : ℕ → 𝕜) :
    restrict E (x + y) = restrict E x + restrict E y := by
  ext n; simp only [restrict_apply, Pi.add_apply]; split_ifs <;> simp

@[simp] theorem restrict_smul {R 𝕜 : Type*} [Zero 𝕜] [SMulZeroClass R 𝕜] (E : Finset ℕ) (c : R)
    (x : ℕ → 𝕜) : restrict E (c • x) = c • restrict E x := by
  ext n; simp only [restrict_apply, Pi.smul_apply]; split_ifs <;> simp

theorem restrict_restrict_of_subset {𝕜 : Type*} [Zero 𝕜] {E F : Finset ℕ} (h : E ⊆ F)
    (x : ℕ → 𝕜) : restrict E (restrict F x) = restrict E x := by
  ext n; simp only [restrict_apply]
  split_ifs with h1 h2 <;> [rfl; exact absurd (h h1) h2; rfl]

/-- The `m`-th inductive `p`-convexified Tsirelson extended norm on scalar sequences `ℕ → 𝕜`. -/
noncomputable def convexStepENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ) :
    ℕ → (ℕ → 𝕜) → ℝ≥0∞
  | 0, x => ⨆ n, ‖x n‖ₑ
  | m + 1, x =>
    max (convexStepENorm p m x)
      (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsAdmissible E),
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) x)) ^ p) ^ (1 / p))

/-- The `p`-convexified Tsirelson extended norm `⨆ m, convexStepENorm p m x`. -/
noncomputable def convexENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ) (x : ℕ → 𝕜) :
    ℝ≥0∞ := ⨆ m, convexStepENorm p m x

theorem convexENorm_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ) (x : ℕ → 𝕜) :
    convexENorm p x = ⨆ m, convexStepENorm p m x := by rfl

section ENormProps

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {p : ℝ}

private lemma ennrpow_iSup_eq {ι : Sort*} (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (⨆ i, f i) ^ q = ⨆ i, (f i) ^ q := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup f i) hq.le)
  rw [← ENNReal.rpow_inv_rpow hq.ne' (⨆ i, (f i) ^ q)]
  refine ENNReal.rpow_le_rpow (iSup_le fun i ↦ ?_) hq.le
  rw [← ENNReal.rpow_rpow_inv hq.ne' (f i)]
  exact ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (f j) ^ q) i) (by positivity)

private lemma sum_iSup_of_monotone {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ i, Monotone (g i)) : ∑ i ∈ s, ⨆ m, g i m = ⨆ m, ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]; simp_rw [Finset.sum_insert ha]
    refine le_antisymm ?_ (iSup_le fun m ↦ add_le_add (le_iSup (g a) m)
      (le_iSup (fun k ↦ ∑ i ∈ s, g i k) m))
    rw [ENNReal.iSup_add]; refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.add_iSup]
    exact iSup_le fun m₂ ↦ le_iSup_of_le (max m₁ m₂)
      (add_le_add (hg a (le_max_left _ _)) (Finset.sum_le_sum fun i _ ↦ hg i (le_max_right _ _)))

/-- The inductive Tsirelson norms are monotone in the step index `m`. -/
theorem convexStepENorm_monotone (p : ℝ) (x : ℕ → 𝕜) :
    Monotone (fun m ↦ convexStepENorm p m x) := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

theorem convexStepENorm_mono_step {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : ℕ → 𝕜) :
    convexStepENorm p m₁ x ≤ convexStepENorm p m₂ x := convexStepENorm_monotone p x h

theorem convexStepENorm_le_convexENorm (m : ℕ) (x : ℕ → 𝕜) :
    convexStepENorm p m x ≤ convexENorm p x := le_iSup (fun k ↦ convexStepENorm p k x) m

theorem enorm_coord_le_convexENorm (x : ℕ → 𝕜) (n : ℕ) : ‖x n‖ₑ ≤ convexENorm p x :=
  (le_iSup (fun k ↦ ‖x k‖ₑ) n).trans (convexStepENorm_le_convexENorm 0 x)

variable [Fact (1 ≤ p)]

private lemma p_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

private lemma inv_p_pos : (0 : ℝ) < 1 / p := one_div_pos.2 p_pos

/-- Coordinatewise monotonicity of the inductive Tsirelson extended norms. -/
theorem convexStepENorm_mono {m : ℕ} {x y : ℕ → 𝕜} (h : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) :
    convexStepENorm p m x ≤ convexStepENorm p m y := by
  induction m generalizing x y with
  | zero => exact iSup_mono h
  | succ m ih =>
    refine max_le_max (ih h) (iSup_mono fun k ↦ iSup_mono fun E ↦ iSup_mono fun _ ↦
      ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
        ENNReal.rpow_le_rpow (ih fun n ↦ by
          simp only [restrict_apply]; split_ifs <;> [exact h n; exact le_rfl]) p_pos.le) _)
        inv_p_pos.le)

/-- Coordinatewise monotonicity of the `p`-convexified Tsirelson extended norm. -/
theorem convexENorm_mono {x y : ℕ → 𝕜} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    convexENorm p x ≤ convexENorm p y :=
  iSup_mono fun _ ↦ convexStepENorm_mono fun n ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h n)

/-- The inductive Tsirelson extended norm vanishes at the zero sequence. -/
@[simp]
theorem convexStepENorm_zero (m : ℕ) : convexStepENorm p m (0 : ℕ → 𝕜) = 0 := by
  induction m with
  | zero => simp [convexStepENorm]
  | succ m ih =>
    simp only [convexStepENorm, ih, restrict_zero, ENNReal.zero_rpow_of_pos p_pos,
      Finset.sum_const_zero, mul_zero, ENNReal.zero_rpow_of_pos inv_p_pos]
    exact le_antisymm (max_le le_rfl (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl))
      bot_le

/-- The `p`-convexified Tsirelson extended norm vanishes at the zero sequence. -/
@[simp]
theorem convexENorm_zero : convexENorm p (0 : ℕ → 𝕜) = 0 := by simp [convexENorm]

/-- Triangle inequality for the `m`-th inductive Tsirelson extended norm. -/
theorem convexStepENorm_add_le (m : ℕ) (x y : ℕ → 𝕜) :
    convexStepENorm p m (x + y) ≤ convexStepENorm p m x + convexStepENorm p m y := by
  induction m generalizing x y with
  | zero =>
    exact iSup_le fun n ↦ (eNorm_add_le (x n) (y n)).trans
      (add_le_add (le_iSup (fun k ↦ ‖x k‖ₑ) n) (le_iSup (fun k ↦ ‖y k‖ₑ) n))
  | succ m ih =>
    refine max_le ((ih x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    have hstep : ((1 / 2 : ℝ≥0∞) *
          ∑ i : Fin k, (convexStepENorm p m (restrict (E i) (x + y))) ^ p) ^ (1 / p) ≤
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) x) +
          convexStepENorm p m (restrict (E i) y)) ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow
        (by rw [restrict_add]; exact ih _ _) p_pos.le) _) inv_p_pos.le
    have hmink : ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) x) +
            convexStepENorm p m (restrict (E i) y)) ^ p) ^ (1 / p) ≤
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) x)) ^ p) ^ (1 / p) +
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) y)) ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ inv_p_pos.le]; rw [← mul_add]
      exact mul_le_mul_right (ENNReal.Lp_add_le Finset.univ
        (fun i ↦ convexStepENorm p m (restrict (E i) x))
        (fun i ↦ convexStepENorm p m (restrict (E i) y)) (Fact.out : 1 ≤ p)) _
    have hle (z : ℕ → 𝕜) :
        ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) z)) ^ p) ^ (1 / p) ≤
          convexStepENorm p (m + 1) z :=
      le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
    exact hstep.trans (hmink.trans (add_le_add (hle x) (hle y)))

/-- Triangle inequality for the `p`-convexified Tsirelson extended norm. -/
theorem convexENorm_add_le (x y : ℕ → 𝕜) :
    convexENorm p (x + y) ≤ convexENorm p x + convexENorm p y :=
  iSup_le fun m ↦ (convexStepENorm_add_le m x y).trans
    (add_le_add (convexStepENorm_le_convexENorm m x) (convexStepENorm_le_convexENorm m y))

/-- The `m`-th inductive Tsirelson extended norm is the supremum over initial restrictions. -/
theorem convexStepENorm_eq_iSup_restrict_range (m : ℕ) (x : ℕ → 𝕜) :
    convexStepENorm p m x = ⨆ N : ℕ, convexStepENorm p m (restrict (Finset.range N) x) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ convexStepENorm_mono fun n ↦ by
    simp only [restrict_apply]; split_ifs <;> simp)
  induction m with
  | zero =>
    exact iSup_le fun n ↦ le_iSup_of_le (n + 1) <| le_iSup_of_le n (by simp [restrict_apply])
  | succ m ih =>
    refine max_le (ih.trans (iSup_mono fun _ ↦ le_max_left _ _))
      (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    let N := (Finset.univ.biUnion E).sup id + 1
    refine le_iSup_of_le N <| le_max_of_le_right <|
      le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE ?_
    have hsub (i : Fin k) : E i ⊆ Finset.range N := fun n hn ↦ Finset.mem_range.2 <|
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hn⟩))
    simp_rw [restrict_restrict_of_subset (hsub _)]; exact le_rfl

/-- The `p`-convexified Tsirelson extended norm equals the supremum over initial segments. -/
theorem convexENorm_eq_iSup_restrict_range (x : ℕ → 𝕜) :
    convexENorm p x = ⨆ N : ℕ, convexENorm p (restrict (Finset.range N) x) :=
  (iSup_congr fun m ↦ convexStepENorm_eq_iSup_restrict_range m x).trans iSup_comm

/-- Implicit fixed-point equation characterizing the `p`-convexified Tsirelson extended norm. -/
theorem convexENorm_eq (x : ℕ → 𝕜) :
    convexENorm p x =
      max (⨆ n, ‖x n‖ₑ)
        (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsAdmissible E),
          ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexENorm p (restrict (E i) x)) ^ p) ^ (1 / p)) := by
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      refine max_le ih <| le_max_of_le_right <| iSup_mono fun k ↦ iSup_mono fun E ↦ iSup_mono
        fun _ ↦ ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
          ENNReal.rpow_le_rpow (convexStepENorm_le_convexENorm m _) p_pos.le) _) inv_p_pos.le
  · refine max_le (convexStepENorm_le_convexENorm 0 x)
      (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    have hmon (i : Fin k) : Monotone (fun m ↦ (convexStepENorm p m (restrict (E i) x)) ^ p) :=
      fun _ _ h ↦ ENNReal.rpow_le_rpow (convexStepENorm_mono_step h _) p_pos.le
    simp_rw [convexENorm, ennrpow_iSup_eq _ p_pos, sum_iSup_of_monotone _ _ hmon,
      ENNReal.mul_iSup, ennrpow_iSup_eq _ inv_p_pos]
    refine iSup_le fun m ↦ le_trans ?_ (convexStepENorm_le_convexENorm (m + 1) x)
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl

/-- The `p`-convexification identity at step `m`. -/
theorem convexStepENorm_rpow_eq_one (m : ℕ) (x : ℕ → 𝕜) :
    convexStepENorm p m x ^ p = convexStepENorm 1 m (fun n ↦ ‖x n‖ ^ p) := by
  have hp0 : (0 : ℝ) < p := p_pos
  induction m generalizing x with
  | zero =>
    simp only [convexStepENorm, ennrpow_iSup_eq _ hp0]
    refine iSup_congr fun n ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  | succ m ih =>
    simp only [convexStepENorm]
    rw [Monotone.map_max (fun _ _ h ↦ ENNReal.rpow_le_rpow h hp0.le), ih, ennrpow_iSup_eq _ hp0]
    congr 1
    simp_rw [ennrpow_iSup_eq _ hp0, one_div, ENNReal.rpow_inv_rpow hp0.ne', inv_one,
      ENNReal.rpow_one]
    refine iSup_congr fun k ↦ iSup_congr fun E ↦ iSup_congr fun _ ↦ congrArg _ <|
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih]; congr 1; ext n; simp only [restrict_apply]
    split_ifs <;> simp [Real.zero_rpow hp0.ne']

/-- The `p`-convexification identity: `‖x‖_{T^{(p)}}^p = ‖(|x_n|^p)_n‖_T`. -/
theorem convexENorm_rpow_eq_one (x : ℕ → 𝕜) :
    convexENorm p x ^ p = convexENorm 1 (fun n ↦ ‖x n‖ ^ p) := by
  rw [convexENorm, ennrpow_iSup_eq _ p_pos]
  exact iSup_congr fun m ↦ convexStepENorm_rpow_eq_one m x

private lemma convexStepENorm_one_le_tsum (m : ℕ) (x : ℕ → 𝕜) :
    convexStepENorm 1 m x ≤ ∑' n, ‖x n‖ₑ := by
  induction m generalizing x with
  | zero => exact iSup_le fun n ↦ le_tsum (f := fun k ↦ ‖x k‖ₑ) n
  | succ m ih =>
    refine max_le (ih x) <| iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    simp only [div_one, ENNReal.rpow_one]
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
    refine (mul_le_mul' hhalf (Finset.sum_le_sum fun i _ ↦ ih _)).trans ?_
    rw [one_mul]
    have hsum : ∑ i : Fin k, ∑' n, ‖restrict (E i) x n‖ₑ = ∑ n ∈ Finset.univ.biUnion E, ‖x n‖ₑ := by
      rw [Finset.sum_biUnion fun i _ j _ hij ↦ hE.disjoint hij]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_eq_sum (s := E i) (fun n hn ↦ by simp [restrict_apply, hn])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [restrict_apply, hn]
    exact hsum.le.trans (sum_le_tsum _)

/-- The `p`-convexified Tsirelson norm is dominated by the `ℓ^p` norm. -/
theorem convexENorm_le_lp (x : ℕ → 𝕜) : convexENorm p x ≤ (∑' n, ‖x n‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : (0 : ℝ) < p := p_pos
  rw [← ENNReal.rpow_rpow_inv hp0.ne' (convexENorm p x), one_div]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [convexENorm_rpow_eq_one]
  refine (iSup_le fun m ↦ convexStepENorm_one_le_tsum m _).trans_eq (tsum_congr fun n ↦ ?_)
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

end ENormProps

section NormedFieldProps

variable {𝕜 : Type*} [NormedField 𝕜] {p : ℝ} [Fact (1 ≤ p)]

/-- Scalar homogeneity of the `m`-th inductive Tsirelson extended norm. -/
theorem convexStepENorm_smul (m : ℕ) (c : 𝕜) (x : ℕ → 𝕜) :
    convexStepENorm p m (c • x) = ‖c‖ₑ * convexStepENorm p m x := by
  have hp0 : (0 : ℝ) < p := p_pos
  induction m generalizing x with
  | zero => simp only [convexStepENorm, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]
  | succ m ih =>
    simp only [convexStepENorm, ih, restrict_smul]
    rw [Monotone.map_max (fun _ _ h ↦ mul_le_mul_right h _), ENNReal.mul_iSup]
    congr 1; refine iSup_congr fun k ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun E ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    have hmul : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (‖c‖ₑ * convexStepENorm p m (restrict (E i) x)) ^ p =
        ‖c‖ₑ ^ p *
          ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, (convexStepENorm p m (restrict (E i) x)) ^ p) := by
      rw [mul_left_comm]; congr 2; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    rw [hmul, ENNReal.mul_rpow_of_nonneg _ _ inv_p_pos.le, one_div, ENNReal.rpow_rpow_inv hp0.ne']

/-- Scalar homogeneity of the `p`-convexified Tsirelson extended norm. -/
theorem convexENorm_smul (c : 𝕜) (x : ℕ → 𝕜) :
    convexENorm p (c • x) = ‖c‖ₑ * convexENorm p x := by
  simp only [convexENorm, convexStepENorm_smul, ENNReal.mul_iSup]

/-- Every standard unit coordinate vector has `p`-convexified Tsirelson extended norm `1`. -/
@[simp]
theorem convexENorm_single (n : ℕ) : convexENorm p (Pi.single n (1 : 𝕜)) = 1 := by
  classical
  refine le_antisymm ?_ ((by simp : (1 : ℝ≥0∞) = ‖(Pi.single n (1 : 𝕜) : ℕ → 𝕜) n‖ₑ).trans_le
    (enorm_coord_le_convexENorm (Pi.single n (1 : 𝕜)) n))
  refine (convexENorm_le_lp (p := p) (Pi.single n (1 : 𝕜))).trans_eq ?_
  rw [tsum_eq_single n (fun k hk ↦ by
    simp [Pi.single_eq_of_ne hk, ENNReal.zero_rpow_of_pos (p_pos (p := p))])]
  simp [ENNReal.one_rpow]

end NormedFieldProps

end Tsirelson

/-! ### Part 2: The Banach space `TsirelsonConvexified 𝕜 p` and its unconditional basis -/

/-- Canonical `Fact (1 ≤ (1 : ℝ))` instance supporting `TsirelsonSpace 𝕜`. -/
instance instFactOneLeOneReal : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- The `p`-convexified Figiel–Johnson Tsirelson space `T^{(p)}(𝕜)` (`1 ≤ p < ∞`), consisting of
scalar sequences with finite `p`-convexified Tsirelson extended norm. -/
structure TsirelsonConvexified (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → 𝕜
  /-- Finiteness of the `p`-convexified Tsirelson extended norm. -/
  mem_convex : Tsirelson.convexENorm p toFun < ⊤

/-- The Figiel–Johnson Tsirelson space `T(𝕜) = T^{(1)}(𝕜)`. -/
abbrev TsirelsonSpace (𝕜 : Type*) [RCLike 𝕜] := TsirelsonConvexified 𝕜 1

namespace TsirelsonConvexified

section BanachStructure

variable {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]

/-- Coercion from `TsirelsonConvexified 𝕜 p` to sequences `ℕ → 𝕜`. -/
instance : FunLike (TsirelsonConvexified 𝕜 p) ℕ 𝕜 where
  coe := TsirelsonConvexified.toFun
  coe_injective x y h := by cases x; cases y; congr

@[ext] theorem ext {x y : TsirelsonConvexified 𝕜 p} (h : ∀ n, x n = y n) : x = y :=
  DFunLike.ext x y h

@[simp] theorem coe_mk (f : ℕ → 𝕜) (hf : Tsirelson.convexENorm p f < ⊤) :
    ⇑(⟨f, hf⟩ : TsirelsonConvexified 𝕜 p) = f := by rfl

/-- Zero vector of `TsirelsonConvexified 𝕜 p`. -/
instance : Zero (TsirelsonConvexified 𝕜 p) := ⟨⟨0, by simp⟩⟩

/-- Pointwise addition on `TsirelsonConvexified 𝕜 p`. -/
instance : Add (TsirelsonConvexified 𝕜 p) :=
  ⟨fun x y ↦ ⟨x + y, lt_of_le_of_lt (Tsirelson.convexENorm_add_le x y)
    (ENNReal.add_lt_top.2 ⟨x.mem_convex, y.mem_convex⟩)⟩⟩

/-- Pointwise negation on `TsirelsonConvexified 𝕜 p`. -/
instance : Neg (TsirelsonConvexified 𝕜 p) :=
  ⟨fun x ↦ ⟨-x, lt_of_le_of_lt
    (Tsirelson.convexENorm_mono (x := -x.toFun) (y := x.toFun) fun n ↦ by simp) x.mem_convex⟩⟩

/-- Pointwise subtraction on `TsirelsonConvexified 𝕜 p`. -/
instance : Sub (TsirelsonConvexified 𝕜 p) := ⟨fun x y ↦ x + -y⟩

/-- Pointwise scalar multiplication on `TsirelsonConvexified 𝕜 p`. -/
instance : SMul 𝕜 (TsirelsonConvexified 𝕜 p) :=
  ⟨fun c x ↦ ⟨c • x, by
    rw [Tsirelson.convexENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top x.mem_convex⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : TsirelsonConvexified 𝕜 p) n = 0 := by rfl

@[simp] theorem add_apply (x y : TsirelsonConvexified 𝕜 p) (n : ℕ) : (x + y) n = x n + y n := by rfl

@[simp] theorem neg_apply (x : TsirelsonConvexified 𝕜 p) (n : ℕ) : (-x) n = -x n := by rfl

@[simp] theorem sub_apply (x y : TsirelsonConvexified 𝕜 p) (n : ℕ) : (x - y) n = x n - y n :=
  (sub_eq_add_neg (x n) (y n)).symm

@[simp] theorem smul_apply (c : 𝕜) (x : TsirelsonConvexified 𝕜 p) (n : ℕ) :
    (c • x) n = c * x n := by rfl

/-- Additive commutative group structure on `TsirelsonConvexified 𝕜 p`. -/
instance : AddCommGroup (TsirelsonConvexified 𝕜 p) where
  add_assoc x y z := by ext n; exact add_assoc (x n) (y n) (z n)
  zero_add x := by ext n; exact zero_add (x n)
  add_zero x := by ext n; exact add_zero (x n)
  add_comm x y := by ext n; exact add_comm (x n) (y n)
  neg_add_cancel x := by ext n; exact neg_add_cancel (x n)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `𝕜`-module structure on `TsirelsonConvexified 𝕜 p`. -/
instance : Module 𝕜 (TsirelsonConvexified 𝕜 p) where
  one_smul x := by ext n; exact one_mul (x n)
  mul_smul a b x := by ext n; exact mul_assoc a b (x n)
  smul_zero a := by ext n; exact mul_zero a
  smul_add a x y := by ext n; exact mul_add a (x n) (y n)
  add_smul a b x := by ext n; exact add_mul a b (x n)
  zero_smul x := by ext n; exact zero_mul (x n)

@[simp] theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → TsirelsonConvexified 𝕜 p)
    (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Norm on `TsirelsonConvexified 𝕜 p` given by the real value of `Tsirelson.convexENorm`. -/
noncomputable instance : Norm (TsirelsonConvexified 𝕜 p) :=
  ⟨fun x ↦ (Tsirelson.convexENorm p x).toReal⟩

theorem norm_def (x : TsirelsonConvexified 𝕜 p) : ‖x‖ = (Tsirelson.convexENorm p x).toReal := by rfl

/-- Normed additive commutative group structure on `TsirelsonConvexified 𝕜 p`. -/
noncomputable instance : NormedAddCommGroup (TsirelsonConvexified 𝕜 p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, show ⇑(0 : TsirelsonConvexified 𝕜 p) = 0 from rfl, Tsirelson.convexENorm_zero]
        simp
      add_le' := fun x y ↦ (ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨x.mem_convex.ne, y.mem_convex.ne⟩)
        (Tsirelson.convexENorm_add_le x y)).trans_eq
        (ENNReal.toReal_add x.mem_convex.ne y.mem_convex.ne)
      neg' := fun x ↦ congrArg ENNReal.toReal <| le_antisymm
        (Tsirelson.convexENorm_mono fun n ↦ by simp) (Tsirelson.convexENorm_mono fun n ↦ by simp)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : Tsirelson.convexENorm p x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right x.mem_convex.ne
        refine ext fun n ↦ ?_
        have hle : ‖x n‖ₑ ≤ 0 := h0 ▸ Tsirelson.enorm_coord_le_convexENorm (p := p) x n
        simpa [zero_apply] using le_antisymm hle bot_le }

theorem enorm_eq_convexENorm (x : TsirelsonConvexified 𝕜 p) : ‖x‖ₑ = Tsirelson.convexENorm p x := by
  rw [← ofReal_norm, norm_def]; exact ENNReal.ofReal_toReal x.mem_convex.ne

/-- Normed `𝕜`-vector space structure on `TsirelsonConvexified 𝕜 p`. -/
noncomputable instance : NormedSpace 𝕜 (TsirelsonConvexified 𝕜 p) where
  norm_smul_le c x := by
    change (Tsirelson.convexENorm p ⇑(c • x)).toReal ≤ ‖c‖ * (Tsirelson.convexENorm p ⇑x).toReal
    rw [show ⇑(c • x) = c • ⇑x by ext n; exact smul_apply c x n,
      Tsirelson.convexENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Coordinatewise domination implies norm domination in `TsirelsonConvexified 𝕜 p`. -/
theorem norm_le_of_norm_coord_le {x y : TsirelsonConvexified 𝕜 p} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    ‖x‖ ≤ ‖y‖ := ENNReal.toReal_mono y.mem_convex.ne (Tsirelson.convexENorm_mono h)

/-- Each coordinate is bounded in norm by the Tsirelson norm. -/
theorem coord_norm_le_norm (x : TsirelsonConvexified 𝕜 p) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def]
  exact ENNReal.toReal_mono x.mem_convex.ne (Tsirelson.enorm_coord_le_convexENorm (p := p) x n)

/-- Completeness of `TsirelsonConvexified 𝕜 p`. -/
instance : CompleteSpace (TsirelsonConvexified 𝕜 p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hcoord (n : ℕ) : ∃ l : 𝕜, Tendsto (fun a ↦ u a n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : TsirelsonConvexified 𝕜 p ↦ z n) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa using coord_norm_le_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ a ≥ A,
      Tsirelson.convexENorm p (x - ⇑(u a)) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨A, fun a ha ↦ ?_⟩
    rw [Tsirelson.convexENorm_eq_iSup_restrict_range]
    refine iSup_le fun N ↦ ?_
    have hsplit (b : ℕ) :
        Tsirelson.convexENorm p (Tsirelson.restrict (Finset.range N) (x - ⇑(u a))) ≤
        (∑ n ∈ Finset.range N, ‖x n - u b n‖ₑ ^ p) ^ (1 / p) +
        Tsirelson.convexENorm p (⇑(u b) - ⇑(u a)) := by
      rw [show Tsirelson.restrict (Finset.range N) (x - ⇑(u a)) =
          Tsirelson.restrict (Finset.range N) (x - ⇑(u b)) +
          Tsirelson.restrict (Finset.range N) (⇑(u b) - ⇑(u a)) by
        ext n; simp only [Tsirelson.restrict_apply, Pi.add_apply, Pi.sub_apply]; split_ifs <;> abel]
      refine (Tsirelson.convexENorm_add_le _ _).trans (add_le_add ?_
        (Tsirelson.convexENorm_mono fun n ↦ by
          simp only [Tsirelson.restrict_apply]; split_ifs <;> simp))
      refine (Tsirelson.convexENorm_le_lp (p := p) _).trans_eq ?_
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
        simp [Tsirelson.restrict_apply, hn, ENNReal.zero_rpow_of_pos hp0])]
      exact congrArg (· ^ (1 / p)) (Finset.sum_congr rfl fun n hn ↦ by
        simp [Tsirelson.restrict_apply, hn])
    have htend : Tendsto (fun b ↦ (∑ n ∈ Finset.range N, ‖x n - u b n‖ₑ ^ p) ^ (1 / p))
        atTop (𝓝 0) := by
      have hterm (n : ℕ) : Tendsto (fun b ↦ ‖x n - u b n‖ₑ ^ p) atTop (𝓝 0) := by
        have hsub : Tendsto (fun b ↦ x n - u b n) atTop (𝓝 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := x n)).sub (hx n)
        rw [← ENNReal.zero_rpow_of_pos hp0]
        exact ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp (by simpa using hsub.eNorm)
      have hsum0 : ∀ M : ℕ, Tendsto (fun b ↦ ∑ n ∈ Finset.range M, ‖x n - u b n‖ₑ ^ p)
          atTop (𝓝 0) := fun M ↦ by
        induction M with
        | zero => simp
        | succ M ih => simpa [Finset.sum_range_succ] using ih.add (hterm M)
      rw [← ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
      exact ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp (hsum0 N)
    refine ge_of_tendsto (by simpa only [zero_add] using htend.add tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    refine (hsplit b).trans (add_le_add le_rfl ?_)
    rw [show ⇑(u b) - ⇑(u a) = ⇑(u b - u a) by ext n; exact (sub_apply (u b) (u a) n).symm,
      ← enorm_eq_convexENorm (u b - u a), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hxmem : Tsirelson.convexENorm p x < ⊤ := by
    rw [show x = (x - ⇑(u A₀)) + ⇑(u A₀) by ext n; simp]
    exact lt_of_le_of_lt (Tsirelson.convexENorm_add_le _ _)
      (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hA₀ A₀ le_rfl) ENNReal.ofReal_lt_top,
        (u A₀).mem_convex⟩)
  refine ⟨⟨x, hxmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def,
    show ⇑((⟨x, hxmem⟩ : TsirelsonConvexified 𝕜 p) - u a) = x - ⇑(u a) by
      ext n; exact sub_apply ⟨x, hxmem⟩ (u a) n]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha)).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)

/-- Isometric linear equivalence identifying `TsirelsonConvexified 𝕜 p` and
`TsirelsonConvexified 𝕜 q` when `p = q`. -/
noncomputable def castExpEquiv {q : ℝ} [Fact (1 ≤ q)] (h : p = q) :
    TsirelsonConvexified 𝕜 p ≃ₗᵢ[𝕜] TsirelsonConvexified 𝕜 q where
  toFun x := ⟨x.toFun, h ▸ x.mem_convex⟩
  invFun y := ⟨y.toFun, h.symm ▸ y.mem_convex⟩
  left_inv x := by ext n; rfl
  right_inv y := by ext n; rfl
  map_add' x y := by ext n; exact (add_apply _ _ n).symm
  map_smul' c x := by ext n; exact (smul_apply c _ n).symm
  norm_map' x := by subst h; rfl

@[simp] theorem castExpEquiv_apply {q : ℝ} [Fact (1 ≤ q)] (h : p = q)
    (x : TsirelsonConvexified 𝕜 p) (n : ℕ) : castExpEquiv h x n = x n := by rfl

@[simp] theorem castExpEquiv_symm_apply {q : ℝ} [Fact (1 ≤ q)] (h : p = q)
    (y : TsirelsonConvexified 𝕜 q) (n : ℕ) : (castExpEquiv h).symm y n = y n := by rfl

end BanachStructure

section Basis

variable (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)]

/-- The `n`-th standard unit basis vector of `TsirelsonConvexified 𝕜 p`. -/
noncomputable def basisVec (n : ℕ) : TsirelsonConvexified 𝕜 p :=
  ⟨Pi.single n (1 : 𝕜), by rw [Tsirelson.convexENorm_single]; exact ENNReal.one_lt_top⟩

@[simp] theorem basisVec_apply (n m : ℕ) :
    basisVec 𝕜 p n m = (Pi.single n (1 : 𝕜) : ℕ → 𝕜) m := by rfl

@[simp] theorem norm_basisVec (n : ℕ) : ‖basisVec 𝕜 p n‖ = 1 := by simp [norm_def, basisVec]

/-- The `n`-th coordinate continuous linear functional on `TsirelsonConvexified 𝕜 p`. -/
noncomputable def coordCLM (n : ℕ) : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) :=
  LinearMap.mkContinuous
    { toFun := fun (x : TsirelsonConvexified 𝕜 p) ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by simpa using coord_norm_le_norm x n)

@[simp] theorem coordCLM_apply (n : ℕ) (x : TsirelsonConvexified 𝕜 p) :
    coordCLM 𝕜 p n x = x n := by rfl

@[simp] theorem norm_coordCLM (n : ℕ) : ‖coordCLM 𝕜 p n‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using coord_norm_le_norm x n) ?_
  simpa [basisVec_apply] using (coordCLM 𝕜 p n).le_opNorm (basisVec 𝕜 p n)

private lemma finset_sum_smul_basisVec_apply (s : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ s, a i • basisVec 𝕜 p i) n = Tsirelson.restrict s a n := by
  classical
  simp only [finset_sum_apply, smul_apply, basisVec_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Tsirelson.restrict_apply]
  exact Finset.sum_ite_eq s n a

private lemma tendsto_tail_zero (x : TsirelsonConvexified 𝕜 p) :
    ∀ ε > 0, ∃ N : ℕ, Tsirelson.convexENorm p (fun n ↦ if N ≤ n then x n else 0) <
      ENNReal.ofReal ε := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  intro ε hε; by_contra hnot; push Not at hnot
  have hstep (L : ℕ) : ∃ M > L, ENNReal.ofReal (ε / 2) ≤
      Tsirelson.convexENorm p (Tsirelson.restrict (Finset.Ico L M) x) := by
    have hlt := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)) (hnot L)
    rw [Tsirelson.convexENorm_eq_iSup_restrict_range] at hlt
    obtain ⟨M, hM⟩ := lt_iSup_iff.1 hlt
    have hML : L < M := by
      by_contra hle
      have hzero : Tsirelson.restrict (Finset.range M) (fun n ↦ if L ≤ n then x n else 0) = 0 := by
        ext n; simp only [Tsirelson.restrict_apply, Finset.mem_range, Pi.zero_apply]
        by_cases h1 : n < M <;> by_cases h2 : L ≤ n <;> simp [h1, h2]; omega
      rw [hzero, Tsirelson.convexENorm_zero] at hM; exact not_lt_bot hM
    refine ⟨M, hML, hM.le.trans_eq (congrArg _ (funext fun n ↦ ?_))⟩
    simp only [Tsirelson.restrict_apply, Finset.mem_range, Finset.mem_Ico]
    by_cases h1 : n < M <;> by_cases h2 : L ≤ n <;> simp [h1, h2]
  choose nextM hnextM_gt hnextM_norm using hstep
  have hreal (k : ℕ) (hk : 1 ≤ k) : (1 / 2 : ℝ) * (k : ℝ) * (ε / 2) ^ p ≤ ‖x‖ ^ p := by
    let seq : ℕ → ℕ := Nat.rec k (fun _ prev ↦ nextM prev)
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun j ↦ hnextM_gt (seq j)
    let E : Fin k → Finset ℕ := fun i ↦ Finset.Ico (seq i.val) (seq (i.val + 1))
    have hE : Tsirelson.IsAdmissible E :=
      ⟨hk, fun i ↦ Finset.nonempty_Ico.2 (hnextM_gt (seq i.val)),
        fun i n hn ↦ (hseq_mono.monotone (Nat.zero_le i.val)).trans (Finset.mem_Ico.1 hn).1,
        fun hij a ha b hb ↦ (Finset.mem_Ico.1 ha).2.trans_le
          ((hseq_mono.monotone (Nat.succ_le_of_lt hij)).trans (Finset.mem_Ico.1 hb).1)⟩
    have hbound : ((1 / 2 : ℝ≥0∞) * (k : ℝ≥0∞) * (ENNReal.ofReal (ε / 2)) ^ p) ^ (1 / p) ≤
        Tsirelson.convexENorm p x := by
      have h1 : ((1 / 2 : ℝ≥0∞) * (k : ℝ≥0∞) * (ENNReal.ofReal (ε / 2)) ^ p) ^ (1 / p) ≤
          ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k,
            (Tsirelson.convexENorm p (Tsirelson.restrict (E i) x)) ^ p) ^ (1 / p) := by
        rw [show (1 / 2 : ℝ≥0∞) * (k : ℝ≥0∞) * (ENNReal.ofReal (ε / 2)) ^ p =
          (1 / 2 : ℝ≥0∞) * ∑ _ : Fin k, (ENNReal.ofReal (ε / 2)) ^ p by simp [mul_assoc]]
        exact ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
          ENNReal.rpow_le_rpow (hnextM_norm (seq i.val)) hp0.le) _) (one_div_pos.2 hp0).le
      refine h1.trans ?_
      rw [Tsirelson.convexENorm_eq (p := p) x]
      exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
    have hpow := ENNReal.rpow_le_rpow hbound hp0.le
    rw [show (1 / p : ℝ) = p⁻¹ from one_div p, ENNReal.rpow_inv_rpow hp0.ne',
      ← enorm_eq_convexENorm] at hpow
    have hto := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top) hpow
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      toReal_eNorm, ENNReal.toReal_ofReal (half_pos hε).le, ENNReal.toReal_natCast,
      show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hto
    exact hto
  have hpos : 0 < (1 / 2 : ℝ) * (ε / 2) ^ p := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ ^ p / ((1 / 2 : ℝ) * (ε / 2) ^ p))
  have h1 := (div_lt_iff₀ hpos).1 (hk.trans_le (Nat.cast_le.2 (le_max_left k 1)))
  linarith [hreal (max k 1) (le_max_right k 1)]

/-- The canonical unconditional Schauder basis of `TsirelsonConvexified 𝕜 p`. -/
noncomputable def unconditionalBasis :
    UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 p) where
  basis := basisVec 𝕜 p
  coord := coordCLM 𝕜 p
  ortho i j := by classical simp [coordCLM_apply, basisVec_apply, Pi.single_apply]
  expansion x := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := tendsto_tail_zero 𝕜 p x ε hε
    refine ⟨Finset.range N, fun s hs ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, norm_def]
    have hmono : Tsirelson.convexENorm p (⇑(x - ∑ i ∈ s, coordCLM 𝕜 p i x • basisVec 𝕜 p i)) ≤
        Tsirelson.convexENorm p (fun n ↦ if N ≤ n then x n else 0) :=
      Tsirelson.convexENorm_mono fun n ↦ by
        simp only [sub_apply, coordCLM_apply, finset_sum_smul_basisVec_apply,
          Tsirelson.restrict_apply]
        by_cases hn : n < N
        · simp [hs (Finset.mem_range.2 hn), not_le.2 hn]
        · push Not at hn; simp only [hn, ↓reduceIte]; split_ifs <;> simp
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (lt_of_le_of_lt hmono hN)).trans_eq
      (ENNReal.toReal_ofReal hε.le)

@[simp] theorem unconditionalBasis_apply (n : ℕ) :
    unconditionalBasis 𝕜 p n = basisVec 𝕜 p n := by rfl

@[simp] theorem unconditionalBasis_coord (n : ℕ) :
    (unconditionalBasis 𝕜 p).coord n = coordCLM 𝕜 p n := by rfl

/-- The canonical unconditional basis of `TsirelsonConvexified 𝕜 p` is normalized. -/
theorem isNormalized_unconditionalBasis : (unconditionalBasis 𝕜 p).IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.2 fun n ↦ by simp

/-- Finite projections of the canonical basis retain exactly the selected coordinates. -/
theorem unconditionalBasis_proj_apply (s : Finset ℕ) (x : TsirelsonConvexified 𝕜 p) (n : ℕ) :
    (unconditionalBasis 𝕜 p).proj s x n = Tsirelson.restrict s x n := by
  rw [GeneralSchauderBasis.proj_apply]; exact finset_sum_smul_basisVec_apply 𝕜 p s x n

/-- All finite coordinate projections of `TsirelsonConvexified 𝕜 p` have norm at most `1`. -/
theorem norm_unconditionalBasis_proj_le (s : Finset ℕ) :
    ‖(unconditionalBasis 𝕜 p).proj s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; refine norm_le_of_norm_coord_le (p := p) fun n ↦ ?_
    rw [unconditionalBasis_proj_apply, Tsirelson.restrict_apply]; split_ifs <;> simp

/-- The canonical basis of `TsirelsonConvexified 𝕜 p` is boundedly complete. -/
theorem isBoundedlyComplete_toSchauderBasis_unconditionalBasis :
    (unconditionalBasis 𝕜 p).toSchauderBasis.IsBoundedlyComplete := by
  rw [SchauderBasis.isBoundedlyComplete_iff]; rintro a ⟨C, hC⟩
  have hamem : Tsirelson.convexENorm p a < ⊤ := by
    rw [Tsirelson.convexENorm_eq_iSup_restrict_range]
    refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    have hN : ‖∑ i ∈ Finset.range N, a i • basisVec 𝕜 p i‖ ≤ C := by
      simpa [UnconditionalSchauderBasis.coe_toSchauderBasis] using hC (Set.mem_range_self N)
    rw [show Tsirelson.restrict (Finset.range N) a = ⇑(∑ i ∈ Finset.range N, a i • basisVec 𝕜 p i)
      from funext fun n ↦ (finset_sum_smul_basisVec_apply 𝕜 p (Finset.range N) a n).symm,
      ← enorm_eq_convexENorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hN
  exact ⟨⟨a, hamem⟩, fun i ↦ by simp [UnconditionalSchauderBasis.toSchauderBasis_coord]⟩

end Basis

/-! ### Part 3: The `13 / 8` block-average bound, shrinking basis, and reflexivity -/

section Reflexivity

private lemma convexStepENorm_one_finset_sum_le {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℕ → ℝ) :
    Tsirelson.convexStepENorm 1 m (∑ j ∈ s, f j) ≤
      ∑ j ∈ s, Tsirelson.convexStepENorm 1 m (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Tsirelson.convexStepENorm_add_le m _ _).trans (add_le_add le_rfl ih)

private lemma restrict_finset_sum {ι 𝕜 : Type*} [AddCommMonoid 𝕜] (E : Finset ℕ) (s : Finset ι)
    (f : ι → ℕ → 𝕜) :
    Tsirelson.restrict E (∑ j ∈ s, f j) = ∑ j ∈ s, Tsirelson.restrict E (f j) := by
  classical
  ext n; simp only [Tsirelson.restrict_apply, Finset.sum_apply]; split_ifs <;> simp

private lemma bad_blocks_card_le {k n : ℕ} {E : Fin k → Finset ℕ} (hE : Tsirelson.IsAdmissible E)
    {y : ℕ → ℕ → ℝ} (hy_ord : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ n →
      ∀ a b, y j₁ a ≠ 0 → y j₂ b ≠ 0 → a < b)
    (S : ℕ → Finset (Fin k)) (hS : ∀ j i, i ∈ S j → ∃ a ∈ E i, y j a ≠ 0) :
    ((Finset.Icc 1 n).filter fun j ↦ 2 ≤ (S j).card).card ≤ k := by
  classical
  let B : Finset ℕ := (Finset.Icc 1 n).filter fun j ↦ 2 ≤ (S j).card
  let f (j : ℕ) : Fin k := if h : (S j).Nonempty then (S j).min' h else ⟨0, hE.1⟩
  have hinj : Set.InjOn f B := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    have hj₁' := Finset.mem_filter.1 hj₁; have hj₂' := Finset.mem_filter.1 hj₂
    have hne₁ : (S j₁).Nonempty := Finset.card_pos.1 (by omega)
    have hne₂ : (S j₂).Nonempty := Finset.card_pos.1 (by omega)
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hj₂ hj₁ hfeq.symm hj₂' hj₁' hne₂ hne₁ (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨i₁', hi₁'S, hi₁'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (S j₁).card) (f j₁)
    have hfi₁ : f j₁ = (S j₁).min' hne₁ := by simp [f, hne₁]
    have hfi₂ : f j₂ = (S j₂).min' hne₂ := by simp [f, hne₂]
    have hlt_i : f j₁ < i₁' := lt_of_le_of_ne (hfi₁ ▸ Finset.min'_le _ _ hi₁'S) hi₁'ne.symm
    obtain ⟨a, haE, ha0⟩ := hS j₁ i₁' hi₁'S
    obtain ⟨b, hbE, hb0⟩ := hS j₂ (f j₂) (by rw [hfi₂]; exact Finset.min'_mem _ hne₂)
    have hab : a < b := hy_ord hlt (Finset.mem_Icc.1 hj₂'.1).2 a b ha0 hb0
    have hba : b < a := hE.2.2.2 (hfeq ▸ hlt_i) b hbE a haE
    omega
  exact (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    (Fintype.card_fin k)

private lemma convexENorm_one_block_average_step {M k m : ℕ} {E : Fin k → Finset ℕ}
    (hE : Tsirelson.IsAdmissible E) {y : ℕ → ℕ → ℝ}
    (hy_norm : ∀ j ≤ 4 * (M + 1), Tsirelson.convexENorm 1 (y j) ≤ 1)
    (hy_supp0 : ∀ a, M < a → y 0 a = 0)
    (hy_ord : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ 4 * (M + 1) →
      ∀ a b, y j₁ a ≠ 0 → y j₂ b ≠ 0 → a < b) :
    (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, Tsirelson.convexStepENorm 1 m (Tsirelson.restrict (E i)
      (y 0 + (1 / ((4 * (M + 1) : ℕ) : ℝ)) • ∑ j ∈ Finset.Icc 1 (4 * (M + 1)), y j)) ≤
      (13 / 8 : ℝ≥0∞) := by
  classical
  set n : ℕ := 4 * (M + 1); have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set c : ℝ := 1 / (n : ℝ); set z : ℕ → ℝ := y 0 + c • ∑ j ∈ Finset.Icc 1 n, y j
  let ν (v : ℕ → ℝ) (i : Fin k) : ℝ≥0∞ := Tsirelson.convexStepENorm 1 m (Tsirelson.restrict (E i) v)
  have hc_enorm : ‖c‖ₑ = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h138 : (13 / 8 : ℝ≥0∞) = ENNReal.ofReal (13 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hstep_y (j : ℕ) (hj : j ≤ n) : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y j) i ≤ 1 := by
    have h1 : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y j) i ≤ Tsirelson.convexStepENorm 1 (m + 1) (y j) :=
      le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE (by simp [ν])
    exact h1.trans ((Tsirelson.convexStepENorm_le_convexENorm (m + 1) (y j)).trans (hy_norm j hj))
  change (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν z i ≤ 13 / 8
  by_cases hhit : ∀ i : Fin k, Tsirelson.restrict (E i) (y 0) = 0
  · have hterm (i : Fin k) : ν z i ≤ ‖c‖ₑ * ∑ j ∈ Finset.Icc 1 n, ν (y j) i := by
      dsimp only [ν]
      rw [show Tsirelson.restrict (E i) z = c • ∑ j ∈ Finset.Icc 1 n, Tsirelson.restrict (E i) (y j)
        by simp [z, Tsirelson.restrict_add, hhit i, Tsirelson.restrict_smul, restrict_finset_sum],
        Tsirelson.convexStepENorm_smul]
      exact mul_le_mul_right (convexStepENorm_one_finset_sum_le _ _ _) _
    have hcomm : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν z i ≤
        ENNReal.ofReal (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ((1 / 2 : ℝ≥0∞) * ∑ i, ν (y j) i) := by
      rw [← hc_enorm]
      refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hterm i) _).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine hcomm.trans <| (mul_le_mul_right (Finset.sum_le_sum fun j hj ↦
      hstep_y j (Finset.mem_Icc.1 hj).2) _).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / n),
      one_div_mul_cancel hn_pos.ne', h138]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · push Not at hhit; obtain ⟨i₀, hi₀⟩ := hhit
    have hk_le_M : k ≤ M := by
      have hex : ∃ a, Tsirelson.restrict (E i₀) (y 0) a ≠ 0 := by
        by_contra hall; push Not at hall; exact hi₀ (funext hall)
      obtain ⟨a, ha⟩ := hex
      have haE : a ∈ E i₀ := by by_contra hne; simp [Tsirelson.restrict_apply, hne] at ha
      have ha0 : y 0 a ≠ 0 := by simpa [Tsirelson.restrict_apply, haE] using ha
      exact (hE.2.2.1 i₀ a haE).trans (not_lt.1 fun hlt ↦ ha0 (hy_supp0 a hlt))
    let S (j : ℕ) : Finset (Fin k) := Finset.univ.filter fun i ↦ Tsirelson.restrict (E i) (y j) ≠ 0
    let B : Finset ℕ := (Finset.Icc 1 n).filter fun j ↦ 2 ≤ (S j).card
    have hB_card : B.card ≤ k := bad_blocks_card_le hE hy_ord S fun j i hi ↦ by
      by_contra h; push Not at h
      exact (Finset.mem_filter.1 hi).2 (funext fun a ↦ by
        by_cases ha : a ∈ E i <;> simp [Tsirelson.restrict_apply, ha, h])
    have hterm (i : Fin k) : ν z i ≤ ν (y 0) i + ‖c‖ₑ * ∑ j ∈ Finset.Icc 1 n, ν (y j) i := by
      dsimp only [ν]
      rw [show Tsirelson.restrict (E i) z = Tsirelson.restrict (E i) (y 0) +
          c • ∑ j ∈ Finset.Icc 1 n, Tsirelson.restrict (E i) (y j) by
          simp [z, Tsirelson.restrict_add, Tsirelson.restrict_smul, restrict_finset_sum]]
      refine (Tsirelson.convexStepENorm_add_le m _ _).trans (add_le_add le_rfl ?_)
      rw [Tsirelson.convexStepENorm_smul]
      exact mul_le_mul_right (convexStepENorm_one_finset_sum_le _ _ _) _
    have hj_bound (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
        (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y j) i ≤
          (1 / 2 : ℝ≥0∞) + if j ∈ B then (1 / 2 : ℝ≥0∞) else 0 := by
      by_cases hjB : j ∈ B
      · simp only [hjB, ↓reduceIte, ENNReal.add_halves]; exact hstep_y j (Finset.mem_Icc.1 hj).2
      · simp only [hjB, ↓reduceIte, add_zero]
        have hcard : (S j).card ≤ 1 := by
          have := mt (fun h ↦ Finset.mem_filter.2 ⟨hj, h⟩) hjB; omega
        have hsum_le : ∑ i : Fin k, ν (y j) i ≤ 1 := by
          rw [← Finset.sum_subset (Finset.subset_univ (S j)) fun i _ hi ↦ by
            have hzero : Tsirelson.restrict (E i) (y j) = 0 := by simpa [S] using hi
            simp [ν, hzero]]
          refine (Finset.sum_le_sum fun i _ ↦ (Tsirelson.convexStepENorm_mono fun a ↦ by
            simp only [Tsirelson.restrict_apply]; split_ifs <;> simp).trans
            ((Tsirelson.convexStepENorm_le_convexENorm m (y j)).trans
              (hy_norm j (Finset.mem_Icc.1 hj).2))).trans ?_
          simpa using (show ((S j).card : ℝ≥0∞) ≤ 1 by exact_mod_cast hcard)
        simpa using mul_le_mul_right hsum_le (1 / 2 : ℝ≥0∞)
    have hsplit_sum : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν z i ≤
        (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y 0) i +
        ‖c‖ₑ * ∑ j ∈ Finset.Icc 1 n, ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y j) i) := by
      refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hterm i) _).trans_eq ?_
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
      congr 2; rw [Finset.mul_sum]
    have hmid : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y 0) i +
        ‖c‖ₑ * ∑ j ∈ Finset.Icc 1 n, ((1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ν (y j) i) ≤
        1 + ENNReal.ofReal (1 / (n : ℝ)) * ((n : ℝ≥0∞) * (1 / 2) + (k : ℝ≥0∞) * (1 / 2)) := by
      rw [hc_enorm]
      refine add_le_add (hstep_y 0 (Nat.zero_le _)) (mul_le_mul_right ?_ _)
      refine (Finset.sum_le_sum hj_bound).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; gcongr
    refine (hsplit_sum.trans hmid).trans ?_
    rw [hhalf, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity), h138]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4k : (4 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * k ≤ n)
    have hdiv : (1 / (n : ℝ)) * ((n : ℝ) * (1 / 2) + (k : ℝ) * (1 / 2)) ≤ 5 / 8 := by
      rw [one_div, inv_mul_le_iff₀ hn_pos]; linarith
    linarith

private lemma convexENorm_one_block_average_le {M : ℕ} (y : ℕ → ℕ → ℝ)
    (hy_norm : ∀ j ≤ 4 * (M + 1), Tsirelson.convexENorm 1 (y j) ≤ 1)
    (hy_supp0 : ∀ a, M < a → y 0 a = 0)
    (hy_ord : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ 4 * (M + 1) →
      ∀ a b, y j₁ a ≠ 0 → y j₂ b ≠ 0 → a < b) :
    Tsirelson.convexENorm 1
        (y 0 + (1 / ((4 * (M + 1) : ℕ) : ℝ)) • ∑ j ∈ Finset.Icc 1 (4 * (M + 1)), y j) ≤
      (13 / 8 : ℝ≥0∞) := by
  classical
  set n : ℕ := 4 * (M + 1); have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set c : ℝ := 1 / (n : ℝ); set z : ℕ → ℝ := y 0 + c • ∑ j ∈ Finset.Icc 1 n, y j
  have hone_le : (1 : ℝ≥0∞) ≤ 13 / 8 := by
    rw [← ENNReal.ofReal_one, show (13 / 8 : ℝ≥0∞) = ENNReal.ofReal (13 / 8) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine iSup_le fun m ↦ ?_
  induction m with
  | zero =>
    refine iSup_le fun a ↦ ?_
    by_cases h0 : y 0 a ≠ 0
    · have hj0 (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : y j a = 0 := by
        by_contra hne
        exact (hy_ord (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 a a h0 hne).ne rfl
      rw [show z a = y 0 a by simp [z, Finset.sum_apply, Finset.sum_eq_zero hj0]]
      exact (Tsirelson.enorm_coord_le_convexENorm (p := 1) (y 0) a).trans
        ((hy_norm 0 (Nat.zero_le _)).trans hone_le)
    · push Not at h0
      rw [show z a = c * ∑ j ∈ Finset.Icc 1 n, y j a by simp [z, h0, Finset.sum_apply],
        eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      have hsum_le : ‖∑ j ∈ Finset.Icc 1 n, y j a‖ₑ ≤ ENNReal.ofReal (n : ℝ) := by
        rw [ENNReal.ofReal_natCast]
        exact (eNorm_sum_le _ _).trans <| (Finset.sum_le_sum fun j hj ↦
          (Tsirelson.enorm_coord_le_convexENorm (p := 1) (y j) a).trans
            (hy_norm j (Finset.mem_Icc.1 hj).2)).trans (by simp)
      refine (mul_le_mul_right hsum_le _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hn_pos.ne', ENNReal.ofReal_one]
      exact hone_le
  | succ m ih =>
    refine max_le ih <| iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    simpa only [div_one, ENNReal.rpow_one] using
      convexENorm_one_block_average_step hE hy_norm hy_supp0 hy_ord

variable {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]

/-- Figiel–Johnson `13 / 8` block-average bound in `TsirelsonConvexified 𝕜 p`: for disjointly
supported ordered blocks `y 0 < y 1 < ⋯ < y n` with `‖y j‖ ≤ 1`, `y 0` supported in `Iic M`,
and `n = 4 * (M + 1)`, the vector `y 0 + (1 / n) • ∑ j ∈ Icc 1 n, y j` has norm at most `13 / 8`. -/
theorem norm_block_average_le {M : ℕ} (y : ℕ → TsirelsonConvexified 𝕜 p)
    (hy_norm : ∀ j ≤ 4 * (M + 1), ‖y j‖ ≤ 1) (hy_supp0 : ∀ i, M < i → y 0 i = 0)
    (hy_ord : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ 4 * (M + 1) →
      ∀ a b, y j₁ a ≠ 0 → y j₂ b ≠ 0 → a < b) :
    ‖y 0 + ((1 / ((4 * (M + 1) : ℕ) : ℝ) : ℝ) : 𝕜) •
        ∑ j ∈ Finset.Icc 1 (4 * (M + 1)), y j‖ ≤ 13 / 8 := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out; have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  set n : ℕ := 4 * (M + 1); have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set x := y 0 + ((1 / (n : ℝ) : ℝ) : 𝕜) • ∑ j ∈ Finset.Icc 1 n, y j
  let w (j a : ℕ) : ℝ := ‖y j a‖ ^ p
  have hw_norm (j : ℕ) (hj : j ≤ n) : Tsirelson.convexENorm 1 (w j) ≤ 1 := by
    rw [← Tsirelson.convexENorm_rpow_eq_one (p := p), ← enorm_eq_convexENorm]
    exact (ENNReal.rpow_le_rpow (by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hy_norm j hj))
      hp0.le).trans_eq (ENNReal.one_rpow p)
  have h138 := convexENorm_one_block_average_le w hw_norm
    (fun a ha ↦ by simp [w, hy_supp0 a ha, Real.zero_rpow hp0.ne'])
    (fun hlt hle a b ha hb ↦ hy_ord hlt hle a b
      (fun h ↦ ha (by simp [w, h, Real.zero_rpow hp0.ne']))
      (fun h ↦ hb (by simp [w, h, Real.zero_rpow hp0.ne'])))
  have hcoord (a : ℕ) :
      ‖‖x a‖ ^ p‖ ≤ ‖(w 0 + (1 / (n : ℝ)) • ∑ j ∈ Finset.Icc 1 n, w j) a‖ := by
    have hnn (j : ℕ) : 0 ≤ w j a := Real.rpow_nonneg (norm_nonneg _) _
    have hsum_nn : 0 ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, w j a :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hnn j)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact add_nonneg (hnn 0) hsum_nn)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases h0 : y 0 a ≠ 0
    · have hj0 (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : y j a = 0 := by
        by_contra hne
        exact (hy_ord (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 a a h0 hne).ne rfl
      rw [show x a = y 0 a by simp [x, finset_sum_apply, Finset.sum_eq_zero hj0]]
      exact le_add_of_nonneg_right hsum_nn
    · push Not at h0
      by_cases hex : ∃ j₀ ∈ Finset.Icc 1 n, y j₀ a ≠ 0
      · obtain ⟨j₀, hj₀, hj₀ne⟩ := hex
        have hother (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (hjne : j ≠ j₀) : y j a = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · exact (hy_ord hlt (Finset.mem_Icc.1 hj₀).2 a a hne hj₀ne).ne rfl
          · exact (hy_ord hgt (Finset.mem_Icc.1 hj).2 a a hj₀ne hne).ne rfl
        rw [show x a = ((1 / (n : ℝ) : ℝ) : 𝕜) * y j₀ a by
            simp [x, h0, finset_sum_apply, Finset.sum_eq_single j₀ hother (fun h ↦ absurd hj₀ h)],
          norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        have hinv : (1 / (n : ℝ)) ^ p ≤ 1 / (n : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_ge (by positivity)
            (div_le_one_of_le₀ hn_ge1 (by positivity)) hp1).trans_eq (Real.rpow_one _)
        exact (mul_le_mul_of_nonneg_right hinv (hnn j₀)).trans <|
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ w j a) (fun j _ ↦ hnn j) hj₀)
            (by positivity)).trans (le_add_of_nonneg_left (hnn 0))
      · push Not at hex
        rw [show x a = 0 by simp [x, h0, finset_sum_apply, Finset.sum_eq_zero hex],
          norm_zero, Real.zero_rpow hp0.ne']
        exact add_nonneg (hnn 0) hsum_nn
  have hx_pow : ‖x‖ ^ p ≤ 13 / 8 := by
    have henorm : ‖x‖ₑ ^ p ≤ (13 / 8 : ℝ≥0∞) := by
      rw [enorm_eq_convexENorm, Tsirelson.convexENorm_rpow_eq_one]
      exact (Tsirelson.convexENorm_mono hcoord).trans h138
    have hto := ENNReal.toReal_mono (ENNReal.div_ne_top (by norm_num) (by norm_num)) henorm
    rw [← ENNReal.toReal_rpow, toReal_eNorm,
      show ((13 / 8 : ℝ≥0∞).toReal) = (13 / 8 : ℝ) by rw [ENNReal.toReal_div]; norm_num] at hto
    exact hto
  calc ‖x‖ = (‖x‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (13 / 8 : ℝ) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hx_pow (by positivity)
    _ ≤ (13 / 8 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hp1 hp0.le)
    _ = 13 / 8 := Real.rpow_one _

private lemma sub_proj_range_apply (m : ℕ) (x : TsirelsonConvexified 𝕜 p) (i : ℕ) :
    (x - (unconditionalBasis 𝕜 p).toSchauderBasis.proj m x) i = if m ≤ i then x i else 0 := by
  rw [sub_apply, UnconditionalSchauderBasis.toSchauderBasis_proj,
    unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
  by_cases h : i < m <;> simp [h, not_le]

private lemma norm_sub_proj_range_le (m : ℕ) (x : TsirelsonConvexified 𝕜 p) :
    ‖x - (unconditionalBasis 𝕜 p).toSchauderBasis.proj m x‖ ≤ ‖x‖ :=
  norm_le_of_norm_coord_le (p := p) fun i ↦ by rw [sub_proj_range_apply]; split_ifs <;> simp

private lemma exists_finitely_supported_block_gt (f : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p))
    {c : ℝ} (hc : 0 < c) (L : ℕ)
    (hlt : c < ‖f - f.comp ((unconditionalBasis 𝕜 p).toSchauderBasis.proj L)‖) :
    ∃ (M : ℕ) (y : TsirelsonConvexified 𝕜 p), L < M ∧ ‖y‖ ≤ 1 ∧
      (∀ i, y i ≠ 0 → L ≤ i ∧ i < M) ∧ ∃ r : ℝ, c < r ∧ f y = (r : 𝕜) := by
  let b := (unconditionalBasis 𝕜 p).toSchauderBasis
  obtain ⟨u, hu_le, hu_gt⟩ : ∃ u : TsirelsonConvexified 𝕜 p,
      ‖u‖ ≤ 1 ∧ c < ‖(f - f.comp (b.proj L)) u‖ := by
    by_contra hall; push Not at hall
    refine not_lt_of_ge (ContinuousLinearMap.opNorm_le_bound _ hc.le fun u ↦ ?_) hlt
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have h1 := hall (((‖u‖⁻¹ : ℝ) : 𝕜) • u) (by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne'])
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos),
        inv_mul_le_iff₀ hpos] at h1
      linarith
  let v := u - b.proj L u
  have hv_norm : ‖v‖ ≤ 1 := (norm_sub_proj_range_le L u).trans hu_le
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 <| (tendsto_order.1
    (((f.continuous.tendsto v).comp (b.tendsto_proj v)).norm)).1 _
      (by simpa [v, map_sub] using hu_gt)
  let M := max M₁ (L + 1); let w := b.proj M v
  have hfw : c < ‖f w‖ := hM₁ M (le_max_left _ _)
  have hfw_ne : f w ≠ 0 := norm_pos_iff.1 (hc.trans hfw)
  let rot : 𝕜 := ((‖f w‖ : ℝ) : 𝕜) / f w
  have hrot : ‖rot‖ = 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hfw_ne)]
  refine ⟨M, rot • w, lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_right _ _), ?_, ?_,
    ‖f w‖, hfw, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw_ne]⟩
  · rw [norm_smul, hrot, one_mul]
    have hpM : ‖b.proj M‖ ≤ 1 := by
      simpa [b, UnconditionalSchauderBasis.toSchauderBasis_proj] using
        norm_unconditionalBasis_proj_le 𝕜 p (Finset.range M)
    exact ((b.proj M).le_opNorm v).trans <|
      (mul_le_mul hpM hv_norm (norm_nonneg _) zero_le_one).trans (by norm_num)
  · intro i hi
    have hri : Tsirelson.restrict (Finset.range M) v i ≠ 0 := by
      have hwi : w i ≠ 0 := fun h ↦ hi (by simp [smul_apply, h])
      rwa [show w i = Tsirelson.restrict (Finset.range M) v i by
        simp only [w, b, UnconditionalSchauderBasis.toSchauderBasis_proj,
          unconditionalBasis_proj_apply]] at hwi
    have hiM : i < M := by
      by_contra hnot; simp [Tsirelson.restrict_apply, Finset.mem_range, hnot] at hri
    have hvi : v i ≠ 0 := by simpa [Tsirelson.restrict_apply, Finset.mem_range, hiM] using hri
    exact ⟨not_lt.1 fun hlt' ↦ hvi (by rw [sub_proj_range_apply L u i]; simp [not_le.2 hlt']), hiM⟩

end Reflexivity

section ShrinkingAndReflexive

variable (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)]

/-- The canonical basis of `TsirelsonConvexified 𝕜 p` is shrinking. -/
theorem isShrinking_toSchauderBasis_unconditionalBasis :
    (unconditionalBasis 𝕜 p).toSchauderBasis.IsShrinking := by
  let b := (unconditionalBasis 𝕜 p).toSchauderBasis
  rw [SchauderBasis.isShrinking_iff_tendsto_comp_proj]; intro f
  let R (m : ℕ) : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) := f - f.comp (b.proj m)
  have hR_anti : Antitone (fun m ↦ ‖R m‖) := fun m₁ m₂ hm ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have hid : (x - b.proj m₂ x) - b.proj m₁ (x - b.proj m₂ x) = x - b.proj m₂ x := by
        ext i; rw [sub_proj_range_apply m₁, sub_proj_range_apply m₂]
        by_cases h1 : m₁ ≤ i <;> by_cases h2 : m₂ ≤ i <;> simp [h1, h2]; omega
      have hcomp : R m₂ x = R m₁ (x - b.proj m₂ x) := by
        change f x - f (b.proj m₂ x) = f (x - b.proj m₂ x) - f (b.proj m₁ (x - b.proj m₂ x))
        rw [← map_sub, ← map_sub, hid]
      rw [hcomp]
      exact ((R m₁).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_proj_range_le m₂ x) (norm_nonneg _))
  set α : ℝ := ⨅ m, ‖R m‖
  have hbdd : BddBelow (range fun m ↦ ‖R m‖) := ⟨0, by rintro _ ⟨m, rfl⟩; exact norm_nonneg _⟩
  have htend : Tendsto (fun m ↦ ‖R m‖) atTop (𝓝 α) := tendsto_atTop_ciInf hR_anti hbdd
  have hα_zero : α = 0 := by
    by_contra hne
    have hα_pos : 0 < α := lt_of_le_of_ne (le_ciInf fun _ ↦ norm_nonneg _) (Ne.symm hne)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 <|
      (tendsto_order.1 htend).2 ((17 / 16 : ℝ) * α) (by linarith)
    choose nextM nextY hnextM_gt hnextY_norm hnextY_supp hnextR using fun L ↦
      exists_finitely_supported_block_gt f (c := (15 / 16 : ℝ) * α) (by positivity) L
        (lt_of_lt_of_le (by linarith) (ciInf_le hbdd L))
    let cut : ℕ → ℕ := Nat.rec N₀ (fun _ prev ↦ nextM prev)
    have hcut_mono : StrictMono cut := strictMono_nat_of_lt_succ fun j ↦ hnextM_gt (cut j)
    let y (j : ℕ) := nextY (cut j); set n : ℕ := 4 * (cut 1 + 1)
    let x := y 0 + ((1 / (n : ℝ) : ℝ) : 𝕜) • ∑ j ∈ Finset.Icc 1 n, y j
    have hx_norm : ‖x‖ ≤ 13 / 8 := norm_block_average_le (M := cut 1) y
      (fun j _ ↦ hnextY_norm (cut j))
      (fun i hi ↦ by
        by_contra hne'; have := (hnextY_supp (cut 0) i hne').2; change i < cut 1 at this; omega)
      (fun hlt _ a b ha hb ↦ (hnextY_supp (cut _) a ha).2.trans_le
        ((hcut_mono.monotone (Nat.succ_le_of_lt hlt)).trans (hnextY_supp (cut _) b hb).1))
    have hx_tail : x - b.proj N₀ x = x := by
      ext i; rw [sub_proj_range_apply N₀ x i]
      by_cases hi : N₀ ≤ i
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hy0 (j : ℕ) : y j i = 0 := by
          by_contra hne'
          exact hi ((hcut_mono.monotone (Nat.zero_le j)).trans (hnextY_supp (cut j) i hne').1)
        simp [x, add_apply, smul_apply, finset_sum_apply, hy0]
    have hfx_upper : ‖f x‖ ≤ (17 / 16 : ℝ) * α * (13 / 8) := by
      rw [show f x = R N₀ x by change f x = f x - f (b.proj N₀ x); rw [← map_sub, hx_tail]]
      exact ((R N₀).le_opNorm x).trans
        (mul_le_mul (hN₀ N₀ le_rfl).le hx_norm (norm_nonneg _) (by positivity))
    have hfx_lower : (15 / 8 : ℝ) * α < ‖f x‖ := by
      choose r hr_gt hfr using hnextR
      have hfx_eq : f x =
          ((r (cut 0) + (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, r (cut j) : ℝ) : 𝕜) := by
        simp only [x, map_add, map_smul, map_sum, smul_eq_mul, y, hfr]; push_cast; rfl
      rw [hfx_eq, RCLike.norm_ofReal]
      have h1 : ∑ _ ∈ Finset.Icc 1 n, (15 / 16 : ℝ) * α < ∑ j ∈ Finset.Icc 1 n, r (cut j) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.2 (by omega)) fun j _ ↦ hr_gt (cut j)
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
      have hsum_gt : (15 / 16 : ℝ) * α < (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, r (cut j) := by
        rw [one_div, lt_inv_mul_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]; linarith
      have hr0_gt := hr_gt (cut 0); rw [abs_of_pos (by linarith)]; linarith
    linarith
  have htend_zero : Tendsto (fun m ↦ f.comp (b.proj m) - f) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_sub_rev] using (hα_zero ▸ htend : Tendsto (fun m ↦ ‖R m‖) atTop (𝓝 0))
  simpa [b, UnconditionalSchauderBasis.toSchauderBasis_proj] using
    htend_zero.add (tendsto_const_nhds (x := f))

/-- Every `p`-convexified Tsirelson space `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) is reflexive. -/
theorem surjective_inclusionInDoubleDual :
    Surjective (inclusionInDoubleDual 𝕜 (TsirelsonConvexified 𝕜 p)) :=
  (unconditionalBasis 𝕜 p).toSchauderBasis
    |>.surjective_inclusionInDoubleDual_of_isShrinking_of_isBoundedlyComplete
      (isShrinking_toSchauderBasis_unconditionalBasis 𝕜 p)
      (isBoundedlyComplete_toSchauderBasis_unconditionalBasis 𝕜 p)

end ShrinkingAndReflexive

end TsirelsonConvexified

/-! ### Dual Tsirelson spaces `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`) -/

namespace TsirelsonDual

/-- The Hölder conjugate exponent of `s ∈ (1, ∞]` used to define the predual of
`TsirelsonDual 𝕜 s`: `conjExp ⊤ = 1` and `conjExp s = s.toReal / (s.toReal - 1)` for `s < ⊤`. -/
noncomputable def conjExp (s : ℝ≥0∞) : ℝ := if s = ⊤ then 1 else s.toReal / (s.toReal - 1)

theorem conjExp_def (s : ℝ≥0∞) :
    conjExp s = if s = ⊤ then 1 else s.toReal / (s.toReal - 1) := by rfl

@[simp] theorem conjExp_top : conjExp ⊤ = 1 := by simp [conjExp]

@[simp] theorem conjExp_two : conjExp 2 = 2 := by
  simp only [conjExp, ENNReal.ofNat_ne_top, ↓reduceIte]; norm_num

/-- For `1 < s`, the Hölder conjugate exponent `conjExp s` satisfies `1 ≤ conjExp s`. -/
instance instFactOneLeConjExp {s : ℝ≥0∞} [Fact (1 < s)] : Fact (1 ≤ conjExp s) := by
  refine ⟨?_⟩; rw [conjExp]; split_ifs with hs
  · exact le_rfl
  · have hs1 : (1 : ℝ) < s.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs).2 Fact.out
    rw [le_div_iff₀ (by linarith)]; linarith

/-- Hölder conjugacy identity `1 / s.toReal + 1 / conjExp s = 1` for finite `s > 1`. -/
theorem inv_add_inv_conjExp {s : ℝ≥0∞} [Fact (1 < s)] (hs : s ≠ ⊤) :
    1 / s.toReal + 1 / conjExp s = 1 := by
  have hs1 : (1 : ℝ) < s.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs).2 Fact.out
  simp only [conjExp, hs, ↓reduceIte]; field_simp; ring

end TsirelsonDual

/-- The dual Tsirelson space `T_*^{(s)}(𝕜)` (`1 < s ≤ ∞`), defined as the continuous dual of
`TsirelsonConvexified 𝕜 (TsirelsonDual.conjExp s)`. -/
abbrev TsirelsonDual (𝕜 : Type*) (s : ℝ≥0∞) [RCLike 𝕜] [Fact (1 < s)] :=
  StrongDual 𝕜 (TsirelsonConvexified 𝕜 (TsirelsonDual.conjExp s))

namespace TsirelsonDual

variable (𝕜 : Type*) (s : ℝ≥0∞) [RCLike 𝕜] [Fact (1 < s)]

/-- Every dual Tsirelson space `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`) is reflexive. -/
theorem surjective_inclusionInDoubleDual :
    Surjective (inclusionInDoubleDual 𝕜 (TsirelsonDual 𝕜 s)) :=
  TauCeti.surjective_inclusionInDoubleDual_strongDual
    (TsirelsonConvexified.surjective_inclusionInDoubleDual 𝕜 (conjExp s))

/-- The canonical unconditional Schauder basis of `TsirelsonDual 𝕜 s`, formed by the coordinate
functionals of its predual `TsirelsonConvexified 𝕜 (conjExp s)`. -/
noncomputable def unconditionalBasis : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonDual 𝕜 s) where
  basis := TsirelsonConvexified.coordCLM 𝕜 (conjExp s)
  coord i := ContinuousLinearMap.apply 𝕜 𝕜 (TsirelsonConvexified.basisVec 𝕜 (conjExp s) i)
  ortho i j := by
    classical
    simp [TsirelsonConvexified.coordCLM_apply, TsirelsonConvexified.basisVec_apply,
      Pi.single_apply, eq_comm]
  expansion f := by
    let b := TsirelsonConvexified.unconditionalBasis 𝕜 (conjExp s)
    have hshrink := (SchauderBasis.isShrinking_iff_tendsto_comp_proj b.toSchauderBasis).1
      (TsirelsonConvexified.isShrinking_toSchauderBasis_unconditionalBasis 𝕜 (conjExp s)) f
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hshrink) ε hε
    refine ⟨Finset.range N, fun A hA ↦ ?_⟩
    rw [show ∑ i ∈ A,
        ContinuousLinearMap.apply 𝕜 𝕜 (TsirelsonConvexified.basisVec 𝕜 (conjExp s) i) f •
          TsirelsonConvexified.coordCLM 𝕜 (conjExp s) i = f.comp (b.proj A) from
        (b.comp_proj_eq_sum f A).symm, dist_eq_norm, norm_sub_rev]
    have hle : ‖f - f.comp (b.proj A)‖ ≤ ‖f - f.comp (b.proj (Finset.range N))‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        have hfactor : x - b.proj A x =
            (x - b.proj A x) - b.proj (Finset.range N) (x - b.proj A x) := by
          ext i
          simp only [b, TsirelsonConvexified.sub_apply,
            TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply,
            Finset.mem_range]
          by_cases hiN : i < N
          · simp [hiN, hA (Finset.mem_range.2 hiN)]
          · simp [hiN]
        have hnormA : ‖x - b.proj A x‖ ≤ ‖x‖ :=
          TsirelsonConvexified.norm_le_of_norm_coord_le fun i ↦ by
            simp only [b, TsirelsonConvexified.sub_apply,
              TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
            split_ifs <;> simp
        rw [show (f - f.comp (b.proj A)) x =
            (f - f.comp (b.proj (Finset.range N))) (x - b.proj A x) by
          change f x - f (b.proj A x) =
            f (x - b.proj A x) - f (b.proj (Finset.range N) (x - b.proj A x))
          rw [← map_sub, ← map_sub, ← hfactor]]
        exact ((f - f.comp (b.proj (Finset.range N))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hnormA (norm_nonneg _))
    exact hle.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hN N le_rfl)

@[simp] theorem unconditionalBasis_apply (n : ℕ) :
    unconditionalBasis 𝕜 s n = TsirelsonConvexified.coordCLM 𝕜 (conjExp s) n := by rfl

/-- The canonical unconditional basis of `TsirelsonDual 𝕜 s` is normalized. -/
theorem isNormalized_unconditionalBasis : (unconditionalBasis 𝕜 s).IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.2 fun n ↦ by simp

end TsirelsonDual

/-! ### Part 4: Failure of subsymmetry of the canonical basis of `TsirelsonConvexified 𝕜 p` -/

namespace TsirelsonConvexified

private lemma tsum_shift_ennreal (L : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' n, (if L ≤ n then g (n - L) else 0) = ∑' k, g k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  have hshift (N : ℕ) :
      ∑ n ∈ Finset.range (L + N), (if L ≤ n then g (n - L) else 0) = ∑ k ∈ Finset.range N, g k := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun x hx ↦ by
      simp [not_le.2 (Finset.mem_range.1 hx)]), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  exact le_antisymm (iSup_le fun N ↦ le_iSup_of_le N <| (Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.le_add_left N L))).trans_eq (hshift N))
    (iSup_le fun N ↦ le_iSup_of_le (L + N) (hshift N).ge)

private lemma exists_tail_finset_l1_ratio_gt (L : ℕ) (M : ℝ) :
    ∃ (s : Finset ℕ) (z : ℕ → ℝ), (∀ i ∈ s, L ≤ i) ∧ (∀ i ∈ s, 0 ≤ z i) ∧
      M * ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖ < ∑ i ∈ s, z i := by
  by_contra hnot; push Not at hnot
  let C : ℝ := max M 1
  have hdom (s : Finset ℕ) (hs : ∀ i ∈ s, L ≤ i) (a : ℕ → ℝ) :
      ∑ i ∈ s, ‖a i‖ ≤ C * ‖∑ i ∈ s, a i • basisVec ℝ 1 i‖ := by
    have hnorm_eq : ‖∑ i ∈ s, ‖a i‖ • basisVec ℝ 1 i‖ = ‖∑ i ∈ s, a i • basisVec ℝ 1 i‖ :=
      le_antisymm
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ by
          simp only [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]; split_ifs <;> simp)
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ by
          simp only [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]; split_ifs <;> simp)
    exact (hnorm_eq ▸ hnot s (fun i ↦ ‖a i‖) hs (fun _ _ ↦ norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let S : Submodule ℝ (TsirelsonSpace ℝ) :=
    { carrier := {x | ∀ i < L, x i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi] }
  have hS_closed : IsClosed (S : Set (TsirelsonSpace ℝ)) := by
    rw [show (S : Set (TsirelsonSpace ℝ)) = ⋂ i : Fin L, (coordCLM ℝ 1 i.val) ⁻¹' {0} by
      ext x; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        coordCLM_apply]
      exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩]
    exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (coordCLM ℝ 1 i.val).continuous
  have hshift_enorm (a : ℓ^1(ℕ, ℝ)) :
      Tsirelson.convexENorm 1 (fun n ↦ if L ≤ n then a (n - L) else 0) ≤ ENNReal.ofReal ‖a‖ := by
    have hle := Tsirelson.convexENorm_le_lp (p := 1) (fun n ↦ if L ≤ n then a (n - L) else 0)
    simp only [div_one, ENNReal.rpow_one] at hle
    have hsum : Summable (fun k ↦ ‖a k‖) := by
      simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hnorm_a : ‖a‖ = ∑' k, ‖a k‖ := by
      simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) a
    refine hle.trans_eq ?_
    rw [tsum_congr (fun n ↦ by split_ifs <;> simp : ∀ n,
      ‖if L ≤ n then a (n - L) else 0‖ₑ = if L ≤ n then ‖a (n - L)‖ₑ else 0),
      tsum_shift_ennreal L (fun k ↦ ‖a k‖ₑ),
      tsum_congr (fun k ↦ (ofReal_norm (a k)).symm),
      hnorm_a, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
  let fwd : ℓ^1(ℕ, ℝ) →L[ℝ] S := LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨⟨fun n ↦ if L ≤ n then a (n - L) else 0,
          lt_of_le_of_lt (hshift_enorm a) ENNReal.ofReal_lt_top⟩, fun i hi ↦ by simp [not_le.2 hi]⟩
      map_add' := fun a b ↦ by
        ext n; simp only [Submodule.coe_add, add_apply, FunLike.coe_add, Pi.add_apply]
        by_cases h : L ≤ n <;> simp [h]
      map_smul' := fun c a ↦ by
        ext n; simp only [Submodule.coe_smul_of_tower, smul_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        by_cases h : L ≤ n <;> simp [h] }
    1 (fun a ↦ by
      rw [one_mul]
      change ‖(⟨fun n ↦ if L ≤ n then a (n - L) else 0,
        lt_of_le_of_lt (hshift_enorm a) ENNReal.ofReal_lt_top⟩ : TsirelsonSpace ℝ)‖ ≤ ‖a‖
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hshift_enorm a)).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg a)))
  have hmem_l1 (x : S) : Memℓp (fun k ↦ x.val (k + L)) 1 ∧ ∑' k, ‖x.val (k + L)‖ ≤ C * ‖x‖ := by
    have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, ‖x.val (k + L)‖ ≤ C * ‖x‖ := by
      let emb : ℕ ↪ ℕ := ⟨fun k ↦ k + L, fun _ _ (h : _ + L = _ + L) ↦ by omega⟩
      have hs : ∀ i ∈ (Finset.range N).map emb, L ≤ i := fun i hi ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hi; exact Nat.le_add_left L k
      rw [show ∑ k ∈ Finset.range N, ‖x.val (k + L)‖ =
          ∑ i ∈ (Finset.range N).map emb, ‖x.val i‖ from
        (Finset.sum_map (Finset.range N) emb fun i ↦ ‖x.val i‖).symm]
      refine (hdom _ hs x.val).trans (mul_le_mul_of_nonneg_left
        (norm_le_of_norm_coord_le (p := 1) fun n ↦ by
          rw [finset_sum_smul_basisVec_apply, Tsirelson.restrict_apply]; split_ifs <;> simp)
        (le_trans zero_le_one (le_max_right _ _)))
    have hsum := summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpartial
    exact ⟨(memℓp_gen_iff (by norm_num)).2 (by simpa using hsum),
      Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hpartial⟩
  let bwd : S →L[ℝ] ℓ^1(ℕ, ℝ) := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x.val (k + L), (hmem_l1 x).1⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    C (fun x ↦ by
      have hnorm : ‖(⟨fun k ↦ x.val (k + L), (hmem_l1 x).1⟩ : ℓ^1(ℕ, ℝ))‖ =
          ∑' k, ‖x.val (k + L)‖ := by
        simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
          (⟨fun k ↦ x.val (k + L), (hmem_l1 x).1⟩ : ℓ^1(ℕ, ℝ))
      exact hnorm.le.trans (hmem_l1 x).2)
  let e : ℓ^1(ℕ, ℝ) ≃L[ℝ] S := ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (by
      ext x n; change (if L ≤ n then x.val (n - L + L) else 0) = x.val n
      split_ifs with hLn
      · rw [Nat.sub_add_cancel hLn]
      · exact (x.property n (not_le.1 hLn)).symm)
    (by ext a k; change (if L ≤ k + L then a (k + L - L) else 0) = a k; simp)
  exact lp.not_surjective_inclusionInDoubleDual_one (𝕜 := ℝ) (ι := ℕ)
    ((ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).2
      (S.surjective_inclusionInDoubleDual hS_closed (surjective_inclusionInDoubleDual ℝ 1)))

/-- The canonical unconditional basis of `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) is not
subsymmetric: there exists a strictly increasing subsequence `φ : ℕ → ℕ` such that the
subsequence `n ↦ basisVec 𝕜 p (φ n)` is not dominated by `n ↦ basisVec 𝕜 p n`. -/
theorem exists_strictMono_not_dominated (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ¬ ∃ C > (0 : ℝ), ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ n ∈ s, a n • basisVec 𝕜 p (φ n)‖ ≤ C * ‖∑ n ∈ s, a n • basisVec 𝕜 p n‖ := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  choose step hstep_ge hstep_nonneg hstep_gt using fun L m : ℕ ↦
    let ⟨s, z, hs, hz, hgt⟩ := exists_tail_finset_l1_ratio_gt L (2 * ((m : ℝ) + 1) ^ p)
    (⟨(s, z), hs, hz, hgt⟩ : ∃ p' : Finset ℕ × (ℕ → ℝ), (∀ i ∈ p'.1, L ≤ i) ∧
      (∀ i ∈ p'.1, 0 ≤ p'.2 i) ∧
      2 * ((m : ℝ) + 1) ^ p * ‖∑ i ∈ p'.1, p'.2 i • basisVec ℝ 1 i‖ < ∑ i ∈ p'.1, p'.2 i)
  let seq : ℕ → ℕ × Finset ℕ × (ℕ → ℝ) :=
    Nat.rec (0, step 0 0) fun m prev ↦ (prev.2.1.sup id + 1, step (prev.2.1.sup id + 1) (m + 1))
  have hseq_ge (m : ℕ) : ∀ i ∈ (seq m).2.1, (seq m).1 ≤ i := by
    cases m <;> [exact hstep_ge 0 0; exact hstep_ge _ _]
  have hseq_nonneg (m : ℕ) : ∀ i ∈ (seq m).2.1, 0 ≤ (seq m).2.2 i := by
    cases m <;> [exact hstep_nonneg 0 0; exact hstep_nonneg _ _]
  have hseq_gt (m : ℕ) :
      2 * ((m : ℝ) + 1) ^ p * ‖∑ i ∈ (seq m).2.1, (seq m).2.2 i • basisVec ℝ 1 i‖ <
        ∑ i ∈ (seq m).2.1, (seq m).2.2 i := by
    cases m <;> [exact hstep_gt 0 0; exact hstep_gt _ _]
  have hseq_nonempty (m : ℕ) : (seq m).2.1.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h := hseq_gt m; rw [hempty, Finset.sum_empty, Finset.sum_empty, norm_zero, mul_zero] at h
    exact lt_irrefl 0 h
  have hL_ge (m : ℕ) : m ≤ (seq m).1 := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      obtain ⟨i₀, hi₀⟩ := hseq_nonempty m
      have h1 := hseq_ge m i₀ hi₀; have h2 : i₀ ≤ (seq m).2.1.sup id := Finset.le_sup (f := id) hi₀
      change m + 1 ≤ (seq m).2.1.sup id + 1; omega
  let φ (n : ℕ) : ℕ := n + ∑ j ∈ Finset.range (n + 1), (seq j).2.1.card
  have hφ_mono : StrictMono φ := fun a b hab ↦ by
    have := Finset.sum_le_sum_of_subset (f := fun j ↦ (seq j).2.1.card)
      (Finset.range_mono (Nat.add_le_add_right hab.le 1))
    dsimp [φ]; omega
  refine ⟨φ, hφ_mono, ?_⟩
  rintro ⟨C, _, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
  set s := (seq m).2.1; set z := (seq m).2.2
  have hz_nn : ∀ i ∈ s, 0 ≤ z i := hseq_nonneg m
  let a (i : ℕ) : 𝕜 := (((z i) ^ (1 / p) : ℝ) : 𝕜)
  have ha_pow (i : ℕ) (hi : i ∈ s) : ‖a i‖ ^ p = z i := by
    rw [show ‖a i‖ = (z i) ^ (1 / p) by
      rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hz_nn i hi) _)],
      ← Real.rpow_mul (hz_nn i hi), one_div_mul_cancel hp0.ne', Real.rpow_one]
  let v : TsirelsonConvexified 𝕜 p := ∑ i ∈ s, a i • basisVec 𝕜 p i
  let w : TsirelsonConvexified 𝕜 p := ∑ i ∈ s, a i • basisVec 𝕜 p (φ i)
  have hv_pow : ‖v‖ ^ p = ‖∑ i ∈ s, z i • basisVec ℝ 1 i‖ := by
    have heq : Tsirelson.convexENorm p v ^ p =
        Tsirelson.convexENorm 1 ⇑(∑ i ∈ s, z i • basisVec ℝ 1 i) := by
      rw [Tsirelson.convexENorm_rpow_eq_one]; congr 1; ext n
      rw [finset_sum_smul_basisVec_apply, finset_sum_smul_basisVec_apply,
        Tsirelson.restrict_apply, Tsirelson.restrict_apply]
      split_ifs with hn <;> [exact ha_pow n hn; simp [Real.zero_rpow hp0.ne']]
    have hto := congrArg ENNReal.toReal heq
    rw [← enorm_eq_convexENorm v, ← ENNReal.toReal_rpow, toReal_eNorm,
      ← enorm_eq_convexENorm, toReal_eNorm] at hto
    exact hto
  have hw_pow : (1 / 2 : ℝ) * ∑ i ∈ s, z i ≤ ‖w‖ ^ p := by
    set k := s.card; let e : Fin k ≃o s := s.orderIsoOfFin rfl
    let E (j : Fin k) : Finset ℕ := {φ (e j).val}
    have hE : Tsirelson.IsAdmissible E :=
      ⟨(hseq_nonempty m).card_pos, fun _ ↦ Finset.singleton_nonempty _,
        fun j n hn ↦ by
          rw [Finset.mem_singleton] at hn; rw [hn]
          have hmi : m ≤ (e j).val := (hL_ge m).trans (hseq_ge m (e j).val (e j).property)
          have hcard_le : k ≤ ∑ r ∈ Finset.range ((e j).val + 1), (seq r).2.1.card :=
            Finset.single_le_sum (f := fun r ↦ (seq r).2.1.card) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.2 (by omega))
          dsimp [φ]; omega,
        fun hij x hx y hy ↦ by
          rw [Finset.mem_singleton] at hx hy; rw [hx, hy]; exact hφ_mono (e.strictMono hij)⟩
    have hw_apply (i : ℕ) (hi : i ∈ s) : w (φ i) = a i := by
      classical
      simp only [w, finset_sum_apply, smul_apply, basisVec_apply, Pi.single_apply,
        hφ_mono.injective.eq_iff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp [hi]
    have hle : ((1 / 2 : ℝ≥0∞) *
          ∑ j : Fin k, (Tsirelson.convexENorm p (Tsirelson.restrict (E j) w)) ^ p) ^ (1 / p) ≤
        ‖w‖ₑ := by
      rw [enorm_eq_convexENorm, Tsirelson.convexENorm_eq (p := p) w]
      exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
    have hpow := ENNReal.rpow_le_rpow hle hp0.le
    rw [show (1 / p : ℝ) = p⁻¹ from one_div p, ENNReal.rpow_inv_rpow hp0.ne'] at hpow
    have henorm : (1 / 2 : ℝ≥0∞) * ∑ j : Fin k, ‖a (e j).val‖ₑ ^ p ≤ ‖w‖ₑ ^ p :=
      (mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow
        ((by simp [E, Tsirelson.restrict_apply, hw_apply (e j).val (e j).property] :
          ‖a (e j).val‖ₑ = ‖Tsirelson.restrict (E j) w (φ (e j).val)‖ₑ).trans_le
          (Tsirelson.enorm_coord_le_convexENorm _ _)) hp0.le) _).trans hpow
    have hto := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top) henorm
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm,
      show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ENNReal.toReal_sum (fun j _ ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)] at hto
    have hsum_eq : ∑ j : Fin k, (‖a (e j).val‖ₑ ^ p).toReal = ∑ i ∈ s, z i := by
      simp_rw [← ENNReal.toReal_rpow, toReal_eNorm, fun j ↦ ha_pow (e j).val (e j).property]
      rw [← Finset.sum_attach s]; exact Equiv.sum_comp e.toEquiv (fun x : s ↦ z x.val)
    exact hsum_eq ▸ hto
  have hdom_pow : ‖w‖ ^ p ≤ ((m : ℝ) + 1) ^ p * ‖v‖ ^ p :=
    (Real.rpow_le_rpow (norm_nonneg _)
      ((hC s a).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hp0.le).trans_eq
      (Real.mul_rpow (by positivity) (norm_nonneg _))
  have hgt : 2 * ((m : ℝ) + 1) ^ p * ‖v‖ ^ p < ∑ i ∈ s, z i := by rw [hv_pow]; exact hseq_gt m
  linarith [hgt, hw_pow, hdom_pow]

end TsirelsonConvexified

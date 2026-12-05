module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoscoConvergence

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Monotone and Pseudomonotone Operators, Mosco Set Convergence, and Elliptic VIs

This module develops monotone, maximal monotone, strongly monotone, and pseudomonotone operators
`A : X → StrongDual ℝ X` on real normed spaces, Mosco set convergence bridged to
`TauCeti.TendstoMosco`, and unique solvability of elliptic variational inequalities governed by
pseudomonotone strongly monotone operators and convex lower semicontinuous potentials on reflexive
real normed spaces (Mosco 1969; Migórski–Ochal–Sofonea 2013, Prop. 3.66 & Thm. 3.69(i);
Migórski–Ochal–Sofonea 2018, Thm. 4).

## Main declarations

* `MonotoneOperator.IsMonotoneOp`, `MonotoneOperator.isMonotoneOp_def`,
  `MonotoneOperator.isMonotoneOp_iff`, `MonotoneOperator.IsMaximalMonotoneOp`,
  `MonotoneOperator.isMaximalMonotoneOp_def`, `MonotoneOperator.isMaximalMonotoneOp_iff`,
  `MonotoneOperator.IsStronglyMonotoneOp`, `MonotoneOperator.isStronglyMonotoneOp_def`,
  `MonotoneOperator.isStronglyMonotoneOp_iff`, `MonotoneOperator.IsPseudomonotoneOp`,
  `MonotoneOperator.isPseudomonotoneOp_def`, `MonotoneOperator.isPseudomonotoneOp_iff`.
* `MonotoneOperator.exists_norm_le_of_isBounded_of_tendsto_toWeakSpace`,
  `MonotoneOperator.isBoundedUnder_le_apply_sub_of_tendsto_toWeakSpace`,
  `MonotoneOperator.isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace`,
  `MonotoneOperator.isBoundedUnder_le_apply_of_tendsto_toWeakSpace`,
  `MonotoneOperator.isBoundedUnder_ge_apply_of_tendsto_toWeakSpace`.
* `MonotoneOperator.IsMonotoneOp.isMaximalMonotoneOp_of_hemicontinuous`,
  `MonotoneOperator.IsMonotoneOp.isMaximalMonotoneOp_of_continuous`,
  `MonotoneOperator.IsPseudomonotoneOp.tendsto_apply`,
  `MonotoneOperator.IsPseudomonotoneOp.continuous_apply_sub`,
  `MonotoneOperator.isPseudomonotoneOp_iff_of_reflexive`,
  `MonotoneOperator.IsMonotoneOp.isPseudomonotoneOp_of_hemicontinuous`,
  `MonotoneOperator.IsMonotoneOp.isPseudomonotoneOp_of_continuous`.
* `MonotoneOperator.IsMoscoSetConvergent`, `MonotoneOperator.isMoscoSetConvergent_def`,
  `MonotoneOperator.isMoscoSetConvergent_iff`,
  `MonotoneOperator.IsMoscoSetConvergent.tendstoMosco`,
  `MonotoneOperator.isMoscoSetConvergent_of_tendstoMosco`,
  `MonotoneOperator.isMoscoSetConvergent_iff_tendstoMosco`.
* `MonotoneOperator.existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone`,
  `MonotoneOperator.existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone_univ`.
* `MonotoneOperator.exists_nontrivial_hilbert_ellipticVI_witness`,
  `MonotoneOperator.exists_isPseudomonotoneOp_not_isMonotoneOp`,
  `MonotoneOperator.ellipticVI_sharpness_without_stronglyMonotone`,
  `MonotoneOperator.exists_isMoscoSetConvergent_Icc_and_lp_separation`.
-/

public section

open Bornology Filter Function Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace MonotoneOperator

/-! ### Private real `liminf` / `limsup` and boundedness helpers -/

section RealLimitHelpers

private lemma isBoundedUnder_le_of_abs_le {f : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |f n| ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop f :=
  ⟨C, eventually_map.mpr <| Eventually.of_forall fun n ↦ (le_abs_self (f n)).trans (hC n)⟩

private lemma isBoundedUnder_ge_of_abs_le {f : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |f n| ≤ C) :
    IsBoundedUnder (· ≥ ·) atTop f :=
  ⟨-C, eventually_map.mpr <| Eventually.of_forall fun n ↦
    by linarith [(neg_le_abs (f n)).trans (hC n)]⟩

private lemma isBoundedUnder_le_neg_of_ge {f : ℕ → ℝ} (hf : IsBoundedUnder (· ≥ ·) atTop f) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ -f n) :=
  let ⟨a, ha⟩ := hf; ⟨-a, ha.mono fun _ hn ↦ neg_le_neg hn⟩

private lemma isBoundedUnder_ge_neg_of_le {f : ℕ → ℝ} (hf : IsBoundedUnder (· ≤ ·) atTop f) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ -f n) :=
  let ⟨b, hb⟩ := hf; ⟨-b, hb.mono fun _ hn ↦ neg_le_neg hn⟩

private lemma limsup_neg_eq_neg_liminf {f : ℕ → ℝ} (hf_le : IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    limsup (fun n ↦ -f n) atTop = -liminf f atTop := by
  have hneg_le := isBoundedUnder_le_neg_of_ge hf_ge
  have hneg_cob := (isBoundedUnder_ge_neg_of_le hf_le).isCoboundedUnder_le
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, liminf f atTop - ε < f n :=
      eventually_lt_of_lt_liminf (by linarith) hf_ge
    exact limsup_le_of_le hneg_cob (hev.mono fun n hn ↦ by linarith)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, -f n < limsup (fun n ↦ -f n) atTop + ε :=
      eventually_lt_of_limsup_lt (by linarith) hneg_le
    have hpos : ∀ᶠ n in atTop, -(limsup (fun n ↦ -f n) atTop + ε) ≤ f n :=
      hev.mono fun n hn ↦ by linarith
    linarith [le_liminf_of_le hf_le.isCoboundedUnder_ge hpos]

private lemma liminf_neg_eq_neg_limsup {f : ℕ → ℝ} (hf_le : IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    liminf (fun n ↦ -f n) atTop = -limsup f atTop := by
  have h := limsup_neg_eq_neg_liminf (isBoundedUnder_le_neg_of_ge hf_ge)
    (isBoundedUnder_ge_neg_of_le hf_le)
  rw [show (fun n ↦ - -f n) = f from funext fun n ↦ neg_neg (f n)] at h; linarith

private lemma liminf_add_tendsto {f g : ℕ → ℝ} {a : ℝ} (hf_le : IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) (hg : Tendsto g atTop (𝓝 a)) :
    liminf (fun n ↦ f n + g n) atTop = liminf f atTop + a := by
  refine le_antisymm ?_ ?_
  · calc liminf (fun n ↦ f n + g n) atTop = liminf (fun n ↦ g n + f n) atTop :=
          liminf_congr (Eventually.of_forall fun n ↦ add_comm _ _)
      _ ≤ limsup g atTop + liminf f atTop :=
          liminf_add_le hg.isBoundedUnder_ge hg.isBoundedUnder_le hf_ge hf_le.isCoboundedUnder_ge
      _ = liminf f atTop + a := by rw [hg.limsup_eq, add_comm]
  · calc liminf f atTop + a = liminf f atTop + liminf g atTop := by rw [hg.liminf_eq]
      _ ≤ liminf (fun n ↦ f n + g n) atTop :=
          le_liminf_add hf_ge hf_le hg.isBoundedUnder_ge hg.isBoundedUnder_le.isCoboundedUnder_ge

private lemma limsup_add_tendsto {f g : ℕ → ℝ} {a : ℝ} (hf_le : IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) (hg : Tendsto g atTop (𝓝 a)) :
    limsup (fun n ↦ f n + g n) atTop = limsup f atTop + a := by
  refine le_antisymm ?_ ?_
  · calc limsup (fun n ↦ f n + g n) atTop ≤ limsup f atTop + limsup g atTop :=
          limsup_add_le hf_ge hf_le hg.isBoundedUnder_ge.isCoboundedUnder_le hg.isBoundedUnder_le
      _ = limsup f atTop + a := by rw [hg.limsup_eq]
  · calc limsup f atTop + a = limsup f atTop + liminf g atTop := by rw [hg.liminf_eq]
      _ ≤ limsup (fun n ↦ f n + g n) atTop :=
          le_limsup_add hf_le hf_ge.isCoboundedUnder_le hg.isBoundedUnder_le hg.isBoundedUnder_ge

private lemma le_liminf_const_mul {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_le : IsBoundedUnder (· ≤ ·) atTop f) (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    c * liminf f atTop ≤ liminf (fun n ↦ c * f n) atTop := by
  have hcf_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ c * f n) :=
    let ⟨b, hb⟩ := hf_le; ⟨c * b, hb.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc.le⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, liminf f atTop - ε / c < f n :=
    eventually_lt_of_lt_liminf (by linarith [div_pos hε hc]) hf_ge
  have hev' : ∀ᶠ n in atTop, c * liminf f atTop - ε ≤ c * f n := hev.mono fun n hn ↦ by
    have := (mul_lt_mul_of_pos_left hn hc).le
    rwa [mul_sub, mul_div_cancel₀ _ hc.ne'] at this
  linarith [le_liminf_of_le hcf_le.isCoboundedUnder_ge hev']

private lemma liminf_const_mul_eq {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_le : IsBoundedUnder (· ≤ ·) atTop f) (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    liminf (fun n ↦ c * f n) atTop = c * liminf f atTop := by
  have hcf_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ c * f n) :=
    let ⟨b, hb⟩ := hf_le; ⟨c * b, hb.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc.le⟩
  have hcf_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ c * f n) :=
    let ⟨a, ha⟩ := hf_ge; ⟨c * a, ha.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc.le⟩
  have h1 := le_liminf_const_mul hc hf_le hf_ge
  have h2 := le_liminf_const_mul (inv_pos.mpr hc) hcf_le hcf_ge
  rw [show (fun n ↦ c⁻¹ * (c * f n)) = f from funext fun n ↦ inv_mul_cancel_left₀ hc.ne' _] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h3
  exact le_antisymm h3 h1

end RealLimitHelpers

/-! ### Monotone, maximal monotone, strongly monotone, and pseudomonotone operators -/

section OperatorDefs

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- An operator `A : X → StrongDual ℝ X` on a real seminormed space is *monotone* if
`0 ≤ (A u - A v) (u - v)` for all `u, v : X`. -/
def IsMonotoneOp (A : X → StrongDual ℝ X) : Prop := ∀ u v : X, 0 ≤ (A u - A v) (u - v)

/-- Definitional characterization of `IsMonotoneOp A`. -/
theorem isMonotoneOp_def (A : X → StrongDual ℝ X) :
    IsMonotoneOp A ↔ ∀ u v : X, 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsMonotoneOp A`. -/
@[simp, grind =] theorem isMonotoneOp_iff {A : X → StrongDual ℝ X} :
    IsMonotoneOp A ↔ ∀ u v : X, 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Equivalent pairing inequality `A v (u - v) ≤ A u (u - v)` for a monotone operator. -/
theorem IsMonotoneOp.apply_le_apply {A : X → StrongDual ℝ X} (hA : IsMonotoneOp A) (u v : X) :
    A v (u - v) ≤ A u (u - v) :=
  sub_nonneg.mp (by simpa only [FunLike.coe_sub, Pi.sub_apply] using hA u v)

/-- Sum of two monotone operators is monotone. -/
theorem IsMonotoneOp.add {A B : X → StrongDual ℝ X} (hA : IsMonotoneOp A)
    (hB : IsMonotoneOp B) : IsMonotoneOp (fun u ↦ A u + B u) := fun u v ↦ by
  simpa only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, sub_add_sub_comm]
    using add_nonneg (hA u v) (hB u v)

/-- Nonnegative scalar multiple of a monotone operator is monotone. -/
theorem IsMonotoneOp.smul {A : X → StrongDual ℝ X} (hA : IsMonotoneOp A) {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneOp (fun u ↦ c • A u) := fun u v ↦ by
  simpa only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_sub] using mul_nonneg hc (hA u v)

/-- An operator `A : X → StrongDual ℝ X` is *maximal monotone* if it is monotone and any pair
`(v, w)` satisfying `0 ≤ (A u - w) (u - v)` for all `u : X` has `w = A v`. -/
def IsMaximalMonotoneOp (A : X → StrongDual ℝ X) : Prop :=
  IsMonotoneOp A ∧ ∀ ⦃v : X⦄ ⦃w : StrongDual ℝ X⦄, (∀ u : X, 0 ≤ (A u - w) (u - v)) → w = A v

/-- Definitional characterization of `IsMaximalMonotoneOp A`. -/
theorem isMaximalMonotoneOp_def (A : X → StrongDual ℝ X) :
    IsMaximalMonotoneOp A ↔ IsMonotoneOp A ∧
      ∀ ⦃v : X⦄ ⦃w : StrongDual ℝ X⦄, (∀ u : X, 0 ≤ (A u - w) (u - v)) → w = A v := Iff.rfl

/-- Simp characterization of `IsMaximalMonotoneOp A`. -/
@[simp, grind =] theorem isMaximalMonotoneOp_iff {A : X → StrongDual ℝ X} :
    IsMaximalMonotoneOp A ↔ IsMonotoneOp A ∧
      ∀ ⦃v : X⦄ ⦃w : StrongDual ℝ X⦄, (∀ u : X, 0 ≤ (A u - w) (u - v)) → w = A v := Iff.rfl

/-- Every maximal monotone operator is monotone. -/
theorem IsMaximalMonotoneOp.isMonotoneOp {A : X → StrongDual ℝ X} (hA : IsMaximalMonotoneOp A) :
    IsMonotoneOp A := hA.1

/-- Maximality extraction: if `0 ≤ (A u - w) (u - v)` for all `u`, then `w = A v`. -/
theorem IsMaximalMonotoneOp.eq_of_forall_nonneg {A : X → StrongDual ℝ X}
    (hA : IsMaximalMonotoneOp A) {v : X} {w : StrongDual ℝ X}
    (h : ∀ u : X, 0 ≤ (A u - w) (u - v)) : w = A v := hA.2 h

/-- An operator `A : X → StrongDual ℝ X` is *`m`-strongly monotone* if `0 < m` and
`m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)` for all `u, v : X`. -/
def IsStronglyMonotoneOp (A : X → StrongDual ℝ X) (m : ℝ) : Prop :=
  0 < m ∧ ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)

/-- Definitional characterization of `IsStronglyMonotoneOp A m`. -/
theorem isStronglyMonotoneOp_def (A : X → StrongDual ℝ X) (m : ℝ) :
    IsStronglyMonotoneOp A m ↔
      0 < m ∧ ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsStronglyMonotoneOp A m`. -/
@[simp, grind =] theorem isStronglyMonotoneOp_iff {A : X → StrongDual ℝ X} {m : ℝ} :
    IsStronglyMonotoneOp A m ↔
      0 < m ∧ ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Positivity of the strong-monotonicity constant `m`. -/
theorem IsStronglyMonotoneOp.pos {A : X → StrongDual ℝ X} {m : ℝ}
    (hA : IsStronglyMonotoneOp A m) : 0 < m := hA.1

/-- Pointwise strong-monotonicity inequality extracted from `IsStronglyMonotoneOp`. -/
theorem IsStronglyMonotoneOp.le {A : X → StrongDual ℝ X} {m : ℝ}
    (hA : IsStronglyMonotoneOp A m) (u v : X) :
    m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := hA.2 u v

/-- Every strongly monotone operator is monotone. -/
theorem IsStronglyMonotoneOp.isMonotoneOp {A : X → StrongDual ℝ X} {m : ℝ}
    (hA : IsStronglyMonotoneOp A m) : IsMonotoneOp A := fun u v ↦
  (mul_nonneg hA.1.le (sq_nonneg ‖u - v‖)).trans (hA.2 u v)

/-- An operator `A : X → StrongDual ℝ X` is *pseudomonotone* if it maps norm-bounded sets to
norm-bounded sets and whenever `u_n ⇀ x` weakly with `limsup_{n → ∞} A (u n) (u n - x) ≤ 0`, one
has `A x (x - v) ≤ liminf_{n → ∞} A (u n) (u n - v)` for every `v : X`. -/
def IsPseudomonotoneOp (A : X → StrongDual ℝ X) : Prop :=
  (∀ s : Set X, IsBounded s → IsBounded (A '' s)) ∧
    ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      limsup (fun n ↦ A (u n) (u n - x)) atTop ≤ 0 →
      ∀ v : X, A x (x - v) ≤ liminf (fun n ↦ A (u n) (u n - v)) atTop

/-- Definitional characterization of `IsPseudomonotoneOp A`. -/
theorem isPseudomonotoneOp_def (A : X → StrongDual ℝ X) :
    IsPseudomonotoneOp A ↔ (∀ s : Set X, IsBounded s → IsBounded (A '' s)) ∧
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        limsup (fun n ↦ A (u n) (u n - x)) atTop ≤ 0 →
        ∀ v : X, A x (x - v) ≤ liminf (fun n ↦ A (u n) (u n - v)) atTop := Iff.rfl

/-- Simp characterization of `IsPseudomonotoneOp A`. -/
@[simp, grind =] theorem isPseudomonotoneOp_iff {A : X → StrongDual ℝ X} :
    IsPseudomonotoneOp A ↔ (∀ s : Set X, IsBounded s → IsBounded (A '' s)) ∧
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        limsup (fun n ↦ A (u n) (u n - x)) atTop ≤ 0 →
        ∀ v : X, A x (x - v) ≤ liminf (fun n ↦ A (u n) (u n - v)) atTop := Iff.rfl

/-- Boundedness property extracted from `IsPseudomonotoneOp`. -/
theorem IsPseudomonotoneOp.isBounded_image {A : X → StrongDual ℝ X} (hA : IsPseudomonotoneOp A)
    {s : Set X} (hs : IsBounded s) : IsBounded (A '' s) := hA.1 s hs

/-- Sequential pseudomonotonicity `liminf` inequality extracted from `IsPseudomonotoneOp`. -/
theorem IsPseudomonotoneOp.le_liminf {A : X → StrongDual ℝ X} (hA : IsPseudomonotoneOp A)
    {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hlim : limsup (fun n ↦ A (u n) (u n - x)) atTop ≤ 0) (v : X) :
    A x (x - v) ≤ liminf (fun n ↦ A (u n) (u n - v)) atTop := hA.2 hu hlim v

end OperatorDefs

/-! ### Boundedness of dual pairings along weakly convergent sequences -/

section BoundedPairings

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `A` maps bounded sets to bounded sets and `u_n ⇀ x` weakly, then both `n ↦ ‖u n‖` and
`n ↦ ‖A (u n)‖` are uniformly bounded. -/
theorem exists_norm_le_of_isBounded_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    ∃ R M : ℝ, (∀ n, ‖u n‖ ≤ R) ∧ ∀ n, ‖A (u n)‖ ≤ M := by
  have hu_bdd : IsBounded (range u) := hu.isBounded_range_of_toWeakSpace
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hbdd (range u) hu_bdd)
  exact ⟨R, M, fun n ↦ hR (u n) (mem_range_self n),
    fun n ↦ hM (A (u n)) ⟨u n, mem_range_self n, rfl⟩⟩

private lemma abs_apply_sub_le_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (v : X) :
    ∃ C : ℝ, ∀ n, |A (u n) (u n - v)| ≤ C := by
  obtain ⟨R, M, hR, hM⟩ := exists_norm_le_of_isBounded_of_tendsto_toWeakSpace hbdd hu
  refine ⟨max M 0 * (max R 0 + ‖v‖), fun n ↦ ?_⟩
  have h1 : |A (u n) (u n - v)| ≤ ‖A (u n)‖ * ‖u n - v‖ := by
    simpa only [Real.norm_eq_abs] using (A (u n)).le_opNorm (u n - v)
  have h2 : ‖u n - v‖ ≤ max R 0 + ‖v‖ :=
    (norm_sub_le (u n) v).trans (add_le_add ((hR n).trans (le_max_left R 0)) le_rfl)
  exact h1.trans (mul_le_mul ((hM n).trans (le_max_left M 0)) h2 (norm_nonneg _)
    (le_max_right M 0))

private lemma abs_apply_le_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (w : X) :
    ∃ C : ℝ, ∀ n, |A (u n) w| ≤ C := by
  obtain ⟨_, M, -, hM⟩ := exists_norm_le_of_isBounded_of_tendsto_toWeakSpace hbdd hu
  refine ⟨max M 0 * ‖w‖, fun n ↦ ?_⟩
  have h1 : |A (u n) w| ≤ ‖A (u n)‖ * ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (A (u n)).le_opNorm w
  exact h1.trans (mul_le_mul_of_nonneg_right ((hM n).trans (le_max_left M 0)) (norm_nonneg w))

/-- Upper boundedness (`IsBoundedUnder (· ≤ ·)`) of `n ↦ A (u n) (u n - v)` for bounded `A`
and `u_n ⇀ x`. -/
theorem isBoundedUnder_le_apply_sub_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (v : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ A (u n) (u n - v)) :=
  isBoundedUnder_le_of_abs_le (abs_apply_sub_le_of_tendsto_toWeakSpace hbdd hu v).choose_spec

/-- Lower boundedness (`IsBoundedUnder (· ≥ ·)`) of `n ↦ A (u n) (u n - v)` for bounded `A`
and `u_n ⇀ x`. -/
theorem isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (v : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ A (u n) (u n - v)) :=
  isBoundedUnder_ge_of_abs_le (abs_apply_sub_le_of_tendsto_toWeakSpace hbdd hu v).choose_spec

/-- Upper boundedness (`IsBoundedUnder (· ≤ ·)`) of `n ↦ A (u n) w` for bounded `A` and
`u_n ⇀ x`. -/
theorem isBoundedUnder_le_apply_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (w : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ A (u n) w) :=
  isBoundedUnder_le_of_abs_le (abs_apply_le_of_tendsto_toWeakSpace hbdd hu w).choose_spec

/-- Lower boundedness (`IsBoundedUnder (· ≥ ·)`) of `n ↦ A (u n) w` for bounded `A` and
`u_n ⇀ x`. -/
theorem isBoundedUnder_ge_apply_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s)) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (w : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ A (u n) w) :=
  isBoundedUnder_ge_of_abs_le (abs_apply_le_of_tendsto_toWeakSpace hbdd hu w).choose_spec

end BoundedPairings

/-! ### Maximal monotonicity, demicontinuity, reflexive characterization, and Minty–Browder -/

section OperatorTheory

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma continuousWithinAt_apply_ray {A : X → StrongDual ℝ X}
    (hcont : Continuous A) (u v w : X) :
    ContinuousWithinAt (fun t : ℝ ↦ A (u + t • v) w) (Ici 0) 0 :=
  (((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp hcont).comp
    ((continuous_const (y := u)).add
      (continuous_id.smul (continuous_const (y := v))))).continuousWithinAt

/-- Every monotone operator `A : X → StrongDual ℝ X` that is right-continuous at `0` along rays
`t ↦ A (u + t • v) w` (`t ≥ 0`) is maximal monotone. -/
theorem IsMonotoneOp.isMaximalMonotoneOp_of_hemicontinuous {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOp A)
    (hhemi : ∀ u v w : X, ContinuousWithinAt (fun t : ℝ ↦ A (u + t • v) w) (Ici 0) 0) :
    IsMaximalMonotoneOp A := by
  refine ⟨hmono, fun v w hvw ↦ ?_⟩
  have hle (z : X) : w z ≤ A v z := by
    have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, w z ≤ A (v + t • z) z := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h0 := hvw (v + t • z)
      rw [add_sub_cancel_left] at h0
      simp only [FunLike.coe_sub, Pi.sub_apply, map_smul, smul_eq_mul] at h0
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) (mem_Ioi.mp ht))
    have hcont : Tendsto (fun t : ℝ ↦ A (v + t • z) z) (𝓝[>] 0) (𝓝 (A v z)) := by
      simpa only [zero_smul, add_zero] using
        (hhemi v z z).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact ge_of_tendsto hcont hray
  ext z
  have hneg := hle (-z); rw [map_neg, map_neg] at hneg
  exact le_antisymm (hle z) (by linarith)

/-- Every globally norm-continuous monotone operator `A : X → StrongDual ℝ X` is maximal
monotone. -/
theorem IsMonotoneOp.isMaximalMonotoneOp_of_continuous {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOp A) (hcont : Continuous A) : IsMaximalMonotoneOp A :=
  hmono.isMaximalMonotoneOp_of_hemicontinuous (continuousWithinAt_apply_ray hcont)

private lemma tendsto_apply_sub_zero_of_tendsto {A : X → StrongDual ℝ X}
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s))
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ A (u n) (u n - x)) atTop (𝓝 0) := by
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) :=
    ((toWeakSpaceCLM ℝ X).continuous.tendsto x).comp hu
  obtain ⟨_, M, -, hM⟩ := exists_norm_le_of_isBounded_of_tendsto_toWeakSpace hbdd hu_weak
  have hlim_norm : Tendsto (fun n ↦ max M 0 * ‖u n - x‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  refine squeeze_zero_norm (fun n ↦ ?_) hlim_norm
  rw [Real.norm_eq_abs]
  have h1 : |A (u n) (u n - x)| ≤ ‖A (u n)‖ * ‖u n - x‖ := by
    simpa only [Real.norm_eq_abs] using (A (u n)).le_opNorm (u n - x)
  exact h1.trans (mul_le_mul_of_nonneg_right ((hM n).trans (le_max_left M 0)) (norm_nonneg _))

private lemma forall_eval_tendsto_of_pseudomonotone_aux {A : X → StrongDual ℝ X}
    (hA : IsPseudomonotoneOp A) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hlim : limsup (fun n ↦ A (u n) (u n - x)) atTop ≤ 0) :
    Tendsto (fun n ↦ A (u n) (u n - x)) atTop (𝓝 0) ∧
      ∀ w : X, Tendsto (fun n ↦ A (u n) w) atTop (𝓝 (A x w)) := by
  have hle_x := isBoundedUnder_le_apply_sub_of_tendsto_toWeakSpace hA.1 hu x
  have hge_x := isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace hA.1 hu x
  have h0_le : 0 ≤ liminf (fun n ↦ A (u n) (u n - x)) atTop := by
    simpa only [sub_self, map_zero] using hA.le_liminf hu hlim x
  have hlim_zero : Tendsto (fun n ↦ A (u n) (u n - x)) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le h0_le hlim hle_x hge_x
  refine ⟨hlim_zero, fun w ↦ ?_⟩
  have hle_w := isBoundedUnder_le_apply_of_tendsto_toWeakSpace hA.1 hu w
  have hge_w := isBoundedUnder_ge_apply_of_tendsto_toWeakSpace hA.1 hu w
  have hAx_le_liminf : A x w ≤ liminf (fun n ↦ A (u n) w) atTop := by
    have hps := hA.le_liminf hu hlim (x - w)
    have heq : (fun n ↦ A (u n) (u n - (x - w))) = fun n ↦ A (u n) w + A (u n) (u n - x) := by
      ext n; rw [show u n - (x - w) = w + (u n - x) by abel, map_add]
    rw [sub_sub_cancel, heq, liminf_add_tendsto hle_w hge_w hlim_zero, add_zero] at hps
    exact hps
  have hlimsup_le_Ax : limsup (fun n ↦ A (u n) w) atTop ≤ A x w := by
    have hps := hA.le_liminf hu hlim (x + w)
    rw [show x - (x + w) = -w by abel, map_neg] at hps
    have hcongr : liminf (fun n ↦ A (u n) (u n - (x + w))) atTop =
        liminf (fun n ↦ -A (u n) w + A (u n) (u n - x)) atTop := by
      refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
      rw [show u n - (x + w) = -w + (u n - x) by abel, map_add, map_neg]
    rw [hcongr, liminf_add_tendsto (isBoundedUnder_le_neg_of_ge hge_w)
      (isBoundedUnder_ge_neg_of_le hle_w) hlim_zero, add_zero,
      liminf_neg_eq_neg_limsup hle_w hge_w] at hps
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hAx_le_liminf hlimsup_le_Ax hle_w hge_w

private lemma tendsto_sub_eval_zero {A : X → StrongDual ℝ X} {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (w : X) :
    Tendsto (fun n ↦ A w (u n - x)) atTop (𝓝 0) := by
  have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (A w)
  simpa only [map_sub, sub_self] using h1.sub (tendsto_const_nhds (x := A w x))

/-- **Demicontinuity of pseudomonotone operators**: if `A : X → StrongDual ℝ X` is
pseudomonotone and `u_n → x` in norm, then `A (u n) y → A x y` for every `y : X`. -/
theorem IsPseudomonotoneOp.tendsto_apply {A : X → StrongDual ℝ X} (hA : IsPseudomonotoneOp A)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) (y : X) :
    Tendsto (fun n ↦ A (u n) y) atTop (𝓝 (A x y)) :=
  (forall_eval_tendsto_of_pseudomonotone_aux hA
    (((toWeakSpaceCLM ℝ X).continuous.tendsto x).comp hu)
    (tendsto_apply_sub_zero_of_tendsto hA.1 hu).limsup_eq.le).2 y

/-- For a pseudomonotone operator `A : X → StrongDual ℝ X` and fixed `z : X`, the scalar
function `u ↦ A u (u - z)` is norm-continuous on `X`. -/
theorem IsPseudomonotoneOp.continuous_apply_sub {A : X → StrongDual ℝ X}
    (hA : IsPseudomonotoneOp A) (z : X) : Continuous (fun u : X ↦ A u (u - z)) := by
  refine continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_
  change Tendsto (fun n ↦ A (u n) (u n - z)) atTop (𝓝 (A x (x - z)))
  have heq : (fun n ↦ A (u n) (u n - z)) = fun n ↦ A (u n) (u n - x) + A (u n) (x - z) :=
    funext fun n ↦ by rw [← map_add, sub_add_sub_cancel]
  rw [heq, show A x (x - z) = 0 + A x (x - z) by ring]
  exact (tendsto_apply_sub_zero_of_tendsto hA.1 hu).add (hA.tendsto_apply hu (x - z))

/-- **Reflexive characterization of pseudomonotonicity (Migórski–Ochal–Sofonea 2013, Prop. 3.66).**
In a reflexive real seminormed space `X`, `A : X → StrongDual ℝ X` is pseudomonotone if and only if
`A` maps bounded sets to bounded sets and whenever `u_n ⇀ x` with
`limsup_{n → ∞} A (u n) (u n - x) ≤ 0`, one has `A (u n) (u n - x) → 0` and `A (u n) ⇀ A x` weakly
in `StrongDual ℝ X`. -/
theorem isPseudomonotoneOp_iff_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {A : X → StrongDual ℝ X} :
    IsPseudomonotoneOp A ↔
      (∀ s : Set X, IsBounded s → IsBounded (A '' s)) ∧
        ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
          limsup (fun n ↦ A (u n) (u n - x)) atTop ≤ 0 →
          Tendsto (fun n ↦ A (u n) (u n - x)) atTop (𝓝 0) ∧
            Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (A (u n))) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) (A x))) := by
  constructor
  · refine fun hA ↦ ⟨hA.1, fun u x hu hlim ↦ ?_⟩
    obtain ⟨h0, heval⟩ := forall_eval_tendsto_of_pseudomonotone_aux hA hu hlim
    refine ⟨h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Φ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := hX Φ; simpa only [NormedSpace.dual_def] using heval w
  · refine fun ⟨hbdd, hchar⟩ ↦ ⟨hbdd, fun u x hu hlim v ↦ ?_⟩
    obtain ⟨h0, hweak_dual⟩ := hchar hu hlim
    have heval : Tendsto (fun n ↦ A (u n) (x - v)) atTop (𝓝 (A x (x - v))) := by
      simpa only [NormedSpace.dual_def] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        hweak_dual (NormedSpace.inclusionInDoubleDual ℝ X (x - v))
    have heq : (fun n ↦ A (u n) (u n - v)) = fun n ↦ A (u n) (u n - x) + A (u n) (x - v) :=
      funext fun n ↦ by rw [← map_add, sub_add_sub_cancel]
    have hsum : Tendsto (fun n ↦ A (u n) (u n - v)) atTop (𝓝 (0 + A x (x - v))) :=
      heq ▸ h0.add heval
    rw [zero_add] at hsum; exact hsum.liminf_eq.symm.le

/-- **Bounded monotone ray-hemicontinuous operators are pseudomonotone
(Migórski–Ochal–Sofonea 2013, Thm. 3.69(i)).** Every monotone operator `A : X → StrongDual ℝ X`
that maps bounded sets to bounded sets and is right-continuous at `0` along rays
`t ↦ A (u + t • v) w` (`t ≥ 0`) is pseudomonotone. -/
theorem IsMonotoneOp.isPseudomonotoneOp_of_hemicontinuous {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOp A)
    (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s))
    (hhemi : ∀ u v w : X, ContinuousWithinAt (fun t : ℝ ↦ A (u + t • v) w) (Ici 0) 0) :
    IsPseudomonotoneOp A := by
  refine ⟨hbdd, fun u x hu hlim v ↦ ?_⟩
  have hle_x := isBoundedUnder_le_apply_sub_of_tendsto_toWeakSpace hbdd hu x
  have hge_x := isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace hbdd hu x
  have hAx_lim : Tendsto (fun n ↦ A x (u n - x)) atTop (𝓝 0) := tendsto_sub_eval_zero hu x
  have h0_le : 0 ≤ liminf (fun n ↦ A (u n) (u n - x)) atTop := by
    have h := liminf_le_liminf (Eventually.of_forall fun n ↦ hmono.apply_le_apply (u n) x)
      hAx_lim.isBoundedUnder_ge hle_x.isCoboundedUnder_ge
    rwa [hAx_lim.liminf_eq] at h
  have hlim_zero : Tendsto (fun n ↦ A (u n) (u n - x)) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le h0_le hlim hle_x hge_x
  have hle_v := isBoundedUnder_le_apply_sub_of_tendsto_toWeakSpace hbdd hu v
  have hge_v := isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace hbdd hu v
  have hray : ∀ᶠ t : ℝ in 𝓝[>] 0,
      A (x + t • (v - x)) (x - v) ≤ liminf (fun n ↦ A (u n) (u n - v)) atTop := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : (0 : ℝ) < t := mem_Ioi.mp ht
    let w : X := x + t • (v - x)
    have hw_lim : Tendsto (fun n ↦ A w (u n - w)) atTop (𝓝 (t * A w (x - v))) := by
      have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (A w)
      have h2 := h1.sub (tendsto_const_nhds (x := A w w))
      have hdiff : x - w = t • (x - v) := by dsimp [w]; module
      rw [show A w x - A w w = t * A w (x - v) by rw [← map_sub, hdiff, map_smul, smul_eq_mul]]
        at h2
      simpa only [map_sub] using h2
    have hmono_w : ∀ n, A w (u n - w) ≤ t * A (u n) (u n - v) + (1 - t) * A (u n) (u n - x) :=
      fun n ↦ (hmono.apply_le_apply (u n) w).trans_eq <| by
        rw [show u n - w = t • (u n - v) + (1 - t) • (u n - x) by dsimp [w]; module,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ht_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ t * A (u n) (u n - v)) :=
      let ⟨b, hb⟩ := hge_v; ⟨t * b, hb.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn ht_pos.le⟩
    have ht_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ t * A (u n) (u n - v)) :=
      let ⟨b, hb⟩ := hle_v; ⟨t * b, hb.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn ht_pos.le⟩
    have hzero_mul : Tendsto (fun n ↦ (1 - t) * A (u n) (u n - x)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hlim_zero
    have hlim_le := liminf_le_liminf (Eventually.of_forall hmono_w) hw_lim.isBoundedUnder_ge
      (isBoundedUnder_le_add ht_le hzero_mul.isBoundedUnder_le).isCoboundedUnder_ge
    rw [hw_lim.liminf_eq, liminf_add_tendsto ht_le ht_ge hzero_mul, add_zero,
      liminf_const_mul_eq ht_pos hle_v hge_v] at hlim_le
    exact (mul_le_mul_iff_right₀ ht_pos).mp hlim_le
  have hcont : Tendsto (fun t : ℝ ↦ A (x + t • (v - x)) (x - v)) (𝓝[>] 0) (𝓝 (A x (x - v))) := by
    simpa only [zero_smul, add_zero] using
      (hhemi x (v - x) (x - v)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact le_of_tendsto hcont hray

/-- Every globally norm-continuous bounded monotone operator `A : X → StrongDual ℝ X` is
pseudomonotone. -/
theorem IsMonotoneOp.isPseudomonotoneOp_of_continuous {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOp A) (hbdd : ∀ s : Set X, IsBounded s → IsBounded (A '' s))
    (hcont : Continuous A) : IsPseudomonotoneOp A :=
  hmono.isPseudomonotoneOp_of_hemicontinuous hbdd (continuousWithinAt_apply_ray hcont)

end OperatorTheory

/-! ### Mosco set convergence bridged to `TauCeti.TendstoMosco` -/

section MoscoSetConvergence

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence of sets `C : ℕ → Set E` *converges in the Mosco sense* to `C₀ : Set E`
(Mosco 1969) if:
1. (`m₁`) for every strictly increasing `φ : ℕ → ℕ` and sequence `u k ∈ C (φ k)` converging weakly
   to `x`, one has `x ∈ C₀`; and
2. (`m₂`) every `z ∈ C₀` admits a strong recovery sequence `u n ∈ C n` with `u n → z` in norm. -/
def IsMoscoSetConvergent (C : ℕ → Set E) (C₀ : Set E) : Prop :=
  (∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
    (∀ k, u k ∈ C (φ k)) →
    Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C₀) ∧
  ∀ z ∈ C₀, ∃ u : ℕ → E, (∀ n, u n ∈ C n) ∧ Tendsto u atTop (𝓝 z)

/-- Definitional characterization of `IsMoscoSetConvergent C C₀`. -/
theorem isMoscoSetConvergent_def (C : ℕ → Set E) (C₀ : Set E) :
    IsMoscoSetConvergent C C₀ ↔
      (∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        (∀ k, u k ∈ C (φ k)) →
        Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C₀) ∧
      ∀ z ∈ C₀, ∃ u : ℕ → E, (∀ n, u n ∈ C n) ∧ Tendsto u atTop (𝓝 z) := Iff.rfl

/-- Simp characterization of `IsMoscoSetConvergent C C₀`. -/
@[simp, grind =] theorem isMoscoSetConvergent_iff {C : ℕ → Set E} {C₀ : Set E} :
    IsMoscoSetConvergent C C₀ ↔
      (∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        (∀ k, u k ∈ C (φ k)) →
        Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C₀) ∧
      ∀ z ∈ C₀, ∃ u : ℕ → E, (∀ n, u n ∈ C n) ∧ Tendsto u atTop (𝓝 z) := Iff.rfl

/-- Extraction of `(m₁)`: weak subsequential limits along `C (φ k)` lie in `C₀`. -/
theorem IsMoscoSetConvergent.mem_of_tendsto_toWeakSpace {C : ℕ → Set E} {C₀ : Set E}
    (h : IsMoscoSetConvergent C C₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → E} {x : E}
    (hu : ∀ k, u k ∈ C (φ k))
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    x ∈ C₀ := h.1 hφ hu hlim

/-- Weak limits of sequences `u n ∈ C n` lie in `C₀`. -/
theorem IsMoscoSetConvergent.mem_of_tendsto_toWeakSpace_id {C : ℕ → Set E} {C₀ : Set E}
    (h : IsMoscoSetConvergent C C₀) {u : ℕ → E} {x : E} (hu : ∀ n, u n ∈ C n)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    x ∈ C₀ := h.1 strictMono_id hu hlim

/-- Extraction of `(m₂)`: every `z ∈ C₀` has a strongly convergent recovery sequence `u n ∈ C n`. -/
theorem IsMoscoSetConvergent.exists_tendsto {C : ℕ → Set E} {C₀ : Set E}
    (h : IsMoscoSetConvergent C C₀) {z : E} (hz : z ∈ C₀) :
    ∃ u : ℕ → E, (∀ n, u n ∈ C n) ∧ Tendsto u atTop (𝓝 z) := h.2 z hz

/-- Mosco set convergence implies functional Mosco convergence `TauCeti.TendstoMosco` of the
indicator functionals `TauCeti.erealIndicator (C n)` to `TauCeti.erealIndicator C₀`. -/
theorem IsMoscoSetConvergent.tendstoMosco {C : ℕ → Set E} {C₀ : Set E}
    (h : IsMoscoSetConvergent C C₀) :
    TendstoMosco (fun n ↦ erealIndicator (C n)) (erealIndicator C₀) := by
  refine tendstoMosco_iff.mpr ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · by_cases hfreq : ∃ᶠ n in atTop, u n ∈ C n
    · obtain ⟨φ, hφ, hφu⟩ := extraction_of_frequently_atTop hfreq
      rw [erealIndicator_of_mem (h.1 hφ hφu (hu.comp hφ.tendsto_atTop))]
      exact (liminf_const (0 : EReal)).symm.trans_le
        (liminf_le_liminf (Eventually.of_forall fun n ↦ erealIndicator_nonneg (C n) (u n)))
    · have hev : ∀ᶠ n in atTop, erealIndicator (C n) (u n) = ⊤ :=
        (not_frequently.mp hfreq).mono fun n hn ↦ erealIndicator_of_notMem hn
      exact (liminf_congr hev).trans (liminf_const (⊤ : EReal)) ▸ le_top
  · by_cases hx : x ∈ C₀
    · obtain ⟨u, huC, hu_lim⟩ := h.2 x hx
      refine ⟨u, hu_lim, ?_⟩
      rw [show (fun n ↦ erealIndicator (C n) (u n)) = fun _ ↦ (0 : EReal) from
        funext fun n ↦ erealIndicator_of_mem (huC n), limsup_const, erealIndicator_of_mem hx]
    · exact ⟨fun _ ↦ x, tendsto_const_nhds, erealIndicator_of_notMem hx ▸ le_top⟩

/-- Conversely, when every `C n` is nonempty, `TauCeti.TendstoMosco` of the indicator functionals
implies `IsMoscoSetConvergent C C₀`. -/
theorem isMoscoSetConvergent_of_tendstoMosco {C : ℕ → Set E} {C₀ : Set E}
    (hM : TendstoMosco (fun n ↦ erealIndicator (C n)) (erealIndicator C₀))
    (hne : ∀ n, (C n).Nonempty) : IsMoscoSetConvergent C C₀ := by
  classical
  refine ⟨fun φ hφ u x hu hlim ↦ ?_, fun z hz ↦ ?_⟩
  · have hle := (hM.comp hφ.tendsto_atTop).le_liminf hlim
    rw [show (fun k ↦ erealIndicator (C (φ k)) (u k)) = fun _ ↦ (0 : EReal) from
      funext fun k ↦ erealIndicator_of_mem (hu k), liminf_const] at hle
    by_contra hx
    rw [erealIndicator_of_notMem hx] at hle
    exact not_le_of_gt (EReal.coe_lt_top 0) hle
  · obtain ⟨v, hv_lim, hv_sup⟩ := hM.exists_tendsto_limsup_le z
    rw [erealIndicator_of_mem hz] at hv_sup
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| eventually_lt_of_limsup_lt
      (hv_sup.trans_lt (EReal.coe_lt_coe_iff.mpr zero_lt_one))
    have hvC : ∀ n, N ≤ n → v n ∈ C n := fun n hn ↦ by
      by_contra hnot
      have h := hN n hn; rw [erealIndicator_of_notMem hnot] at h; exact not_top_lt h
    let u : ℕ → E := fun n ↦ if n < N then (hne n).some else v n
    refine ⟨u, fun n ↦ ?_, hv_lim.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
    · by_cases hn : n < N
      · simp only [u, ite_eq_left hn]; exact (hne n).some_mem
      · simp only [u, ite_eq_right hn]; exact hvC n (not_lt.mp hn)
    · simp only [u, ite_eq_right (not_lt.mpr hn)]

/-- When every `C n` is nonempty, `IsMoscoSetConvergent C C₀` is equivalent to
`TauCeti.TendstoMosco` of `TauCeti.erealIndicator`. -/
theorem isMoscoSetConvergent_iff_tendstoMosco {C : ℕ → Set E} {C₀ : Set E}
    (hne : ∀ n, (C n).Nonempty) :
    IsMoscoSetConvergent C C₀ ↔ TendstoMosco (fun n ↦ erealIndicator (C n)) (erealIndicator C₀) :=
  ⟨IsMoscoSetConvergent.tendstoMosco, fun hM ↦ isMoscoSetConvergent_of_tendstoMosco hM hne⟩

/-- The Mosco limit set `C₀` of any Mosco-convergent sequence of sets is norm-closed. -/
theorem IsMoscoSetConvergent.isClosed {C : ℕ → Set E} {C₀ : Set E}
    (h : IsMoscoSetConvergent C C₀) : IsClosed C₀ :=
  lowerSemicontinuous_erealIndicator_iff.mp h.tendstoMosco.lowerSemicontinuous

/-- The Mosco limit set `C₀` of a sequence of convex sets is convex. -/
theorem IsMoscoSetConvergent.convex {C : ℕ → Set E} {C₀ : Set E}
    (h : IsMoscoSetConvergent C C₀) (hconv : ∀ n, Convex ℝ (C n)) : Convex ℝ C₀ :=
  convex_epigraph_erealIndicator_iff.mp <|
    h.tendstoMosco.convex_epigraph fun n ↦ convex_epigraph_erealIndicator_iff.mpr (hconv n)

/-- A constant sequence `fun _ ↦ C₀` is Mosco set-convergent to `C₀` if and only if `C₀` is
sequentially weakly closed. -/
theorem isMoscoSetConvergent_const_iff {C₀ : Set E} :
    IsMoscoSetConvergent (fun _ : ℕ ↦ C₀) C₀ ↔ IsWeakSeqClosed C₀ := by
  rw [isWeakSeqClosed_iff]
  exact ⟨fun h u x hu hlim ↦ h.mem_of_tendsto_toWeakSpace_id hu hlim,
    fun hC₀ ↦ ⟨fun _ _ _ _ hu hlim ↦ hC₀ hu hlim,
      fun z hz ↦ ⟨fun _ ↦ z, fun _ ↦ hz, tendsto_const_nhds⟩⟩⟩

end MoscoSetConvergence

/-! ### Pseudomonotone strongly-monotone elliptic variational inequality -/

section EllipticVI

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma exists_affine_minorant_on_closed_convex {K₁ : Set V} (hK₁_ne : K₁.Nonempty)
    (hK₁_closed : IsClosed K₁) {φ : V → ℝ} (hφ_conv : ConvexOn ℝ K₁ φ)
    (hφ_lsc : LowerSemicontinuousOn φ K₁) :
    ∃ (ℓ : StrongDual ℝ V) (c : ℝ), ∀ z ∈ K₁, ℓ z + c ≤ φ z := by
  classical
  obtain ⟨x₀, hx₀⟩ := hK₁_ne
  let Φ : V → EReal := fun x ↦ if x ∈ K₁ then (φ x : EReal) else ⊤
  have hΦ_lsc : LowerSemicontinuous Φ := lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ by
    induction a with
    | top => exact (show Φ ⁻¹' Iic ⊤ = univ by simp) ▸ isClosed_univ
    | bot =>
      refine (show Φ ⁻¹' Iic ⊥ = ∅ by ext x; simp [Φ, TauCeti.ite_ne_bot x]) ▸ isClosed_empty
    | coe r =>
      obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hφ_lsc r
      exact ((show Φ ⁻¹' Iic (r : EReal) = K₁ ∩ φ ⁻¹' Iic r by
        ext x; by_cases hx : x ∈ K₁ <;> simp [Φ, hx]).trans hv_eq) ▸ hK₁_closed.inter hv_closed
  have hΦ_conv : Convex ℝ {p : V × ℝ | Φ p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hφ_conv
  have ht : ((φ x₀ - 1 : ℝ) : EReal) < Φ x₀ := by
    simp only [Φ, ite_eq_left hx₀, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hΦ_conv hΦ_lsc TauCeti.ite_ne_bot ht
  exact ⟨ℓ, c, fun z hz ↦ by
    have h := hle z; simp only [Φ, ite_eq_left hz, EReal.coe_le_coe_iff] at h; exact h⟩

private lemma norm_le_of_ellipticVI_on_subset {K₁ K : Set V} {x₀ : V} (hx₀ : x₀ ∈ K)
    (hKK₁ : K ⊆ K₁) {A : V → StrongDual ℝ V} {m : ℝ} (hA_str : IsStronglyMonotoneOp A m)
    {φ : V → ℝ} {ℓ : StrongDual ℝ V} {c : ℝ} (hminor : ∀ z ∈ K₁, ℓ z + c ≤ φ z)
    (f : StrongDual ℝ V) {u : V} (huK : u ∈ K)
    (hu_vi : ∀ z ∈ K, 0 ≤ (A u - f) (z - u) + φ z - φ u) :
    ‖u‖ ≤ ‖x₀‖ +
      Real.sqrt ((‖f - A x₀‖ + ‖ℓ‖) ^ 2 / m ^ 2 + max (φ x₀ - ℓ x₀ - c) 0 * 2 / m) := by
  have hm : 0 < m := hA_str.pos
  have htest := hu_vi x₀ hx₀
  have hstr := hA_str.le u x₀
  have hmin_u := hminor u (hKK₁ huK)
  have hdual_f : (f - A x₀) (u - x₀) ≤ ‖f - A x₀‖ * ‖u - x₀‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (f - A x₀).le_opNorm (u - x₀))
  have hdual_l : -ℓ (u - x₀) ≤ ‖ℓ‖ * ‖u - x₀‖ :=
    (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (u - x₀))
  have hcombine : m * ‖u - x₀‖ ^ 2 ≤ (‖f - A x₀‖ + ‖ℓ‖) * ‖u - x₀‖ + (φ x₀ - ℓ x₀ - c) := by
    have hlin1 : (A u - A x₀) (u - x₀) ≤ (f - A x₀) (u - x₀) + φ x₀ - φ u := by
      simp only [FunLike.coe_sub, Pi.sub_apply, map_sub] at htest ⊢; linarith
    have hlin2 : -ℓ u = -ℓ (u - x₀) - ℓ x₀ := by rw [map_sub]; ring
    linarith
  set C₁ : ℝ := ‖f - A x₀‖ + ‖ℓ‖
  set C₂ : ℝ := max (φ x₀ - ℓ x₀ - c) 0
  have hyoung : C₁ * ‖u - x₀‖ ≤ (m / 2) * ‖u - x₀‖ ^ 2 + C₁ ^ 2 / (2 * m) := by
    rw [add_div', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    · nlinarith [sq_nonneg (m * ‖u - x₀‖ - C₁)]
    · positivity
  have hhalf : (m / 2) * ‖u - x₀‖ ^ 2 ≤ C₁ ^ 2 / (2 * m) + C₂ :=
    by linarith [le_max_left (φ x₀ - ℓ x₀ - c) 0]
  have hsq : ‖u - x₀‖ ^ 2 ≤ C₁ ^ 2 / m ^ 2 + C₂ * 2 / m := by
    have hdiv := div_le_div_of_nonneg_right hhalf (half_pos hm).le
    rwa [show (m / 2) * ‖u - x₀‖ ^ 2 / (m / 2) = ‖u - x₀‖ ^ 2 by field_simp,
      show (C₁ ^ 2 / (2 * m) + C₂) / (m / 2) = C₁ ^ 2 / m ^ 2 + C₂ * 2 / m by field_simp] at hdiv
  have hnorm_sub : ‖u - x₀‖ ≤ Real.sqrt (C₁ ^ 2 / m ^ 2 + C₂ * 2 / m) :=
    (Real.sqrt_sq (norm_nonneg (u - x₀))).symm ▸ Real.sqrt_le_sqrt hsq
  linarith [show ‖u‖ ≤ ‖u - x₀‖ + ‖x₀‖ from by
    simpa [sub_add_cancel] using norm_add_le (u - x₀) x₀]

private lemma exists_ellipticVI_finite_convexHull {K₁ : Set V} {A : V → StrongDual ℝ V}
    (hA_ps : IsPseudomonotoneOp A) {φ : V → ℝ} (hφ_conv : ConvexOn ℝ K₁ φ)
    (hφ_lsc : LowerSemicontinuousOn φ K₁) (f : StrongDual ℝ V)
    {F : Finset V} (hFK₁ : (F : Set V) ⊆ K₁) (hF_ne : F.Nonempty) :
    ∃ u ∈ convexHull ℝ (F : Set V),
      ∀ z ∈ convexHull ℝ (F : Set V), 0 ≤ (A u - f) (z - u) + φ z - φ u := by
  let K : Set V := convexHull ℝ (F : Set V)
  have hKK₁ : K ⊆ K₁ := convexHull_min hFK₁ hφ_conv.1
  let ψ : V → V → ℝ := fun z u ↦ (A u - f) (u - z) + φ u - φ z
  have hconc : ∀ u ∈ K, ConcaveOn ℝ K (fun z ↦ ψ z u) := fun u _ ↦ by
    refine ⟨convex_convexHull ℝ (F : Set V), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hconv_φ := hφ_conv.2 (hKK₁ hz₁) (hKK₁ hz₂) ha hb hab
    have hvec : u - (a • z₁ + b • z₂) = a • (u - z₁) + b • (u - z₂) := by
      calc u - (a • z₁ + b • z₂) = (a + b) • u - (a • z₁ + b • z₂) := by rw [hab, one_smul]
        _ = a • (u - z₁) + b • (u - z₂) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hlin : (A u - f) (u - (a • z₁ + b • z₂)) =
        a * (A u - f) (u - z₁) + b * (A u - f) (u - z₂) := by
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hu_eq : a * φ u + b * φ u = φ u := by linear_combination φ u * hab
    dsimp only [ψ, smul_eq_mul] at hconv_φ ⊢; linarith
  have hlsc : ∀ z ∈ K, LowerSemicontinuousOn (fun u ↦ ψ z u) K := fun z _ ↦ by
    rw [show (fun u ↦ ψ z u) = fun u ↦ (A u (u - z) + -f (u - z)) + (φ u + -φ z) from
      funext fun u ↦ by simp only [ψ, FunLike.coe_sub, Pi.sub_apply]; ring]
    have hAf : ContinuousOn (fun u ↦ A u (u - z) + -f (u - z)) K :=
      (hA_ps.continuous_apply_sub z).continuousOn.add
        (f.continuous.comp (continuous_id.sub continuous_const)).neg.continuousOn
    exact hAf.lowerSemicontinuousOn.add
      ((hφ_lsc.mono hKK₁).add continuousOn_const.lowerSemicontinuousOn)
  obtain ⟨u, huK, hu_le⟩ := exists_isKyFanEquilibriumPtOn_of_concaveOn
    (Finset.coe_nonempty.mpr hF_ne).convexHull (F.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ (F : Set V)) (fun u _ ↦ by simp [ψ]) hconc hlsc
  exact ⟨u, huK, fun z hz ↦ by
    have hle := hu_le z hz
    have hneg : (A u - f) (z - u) = -(A u - f) (u - z) := by rw [← neg_sub u z, map_neg]
    dsimp only [ψ] at hle; linarith⟩

private lemma pairing_sub_neg (a f : StrongDual ℝ V) (w y : V) :
    (a - f) (y - w) = -a (w - y) + f (w - y) := by
  rw [FunLike.coe_sub, Pi.sub_apply, ← neg_sub w y, map_neg, map_neg]; ring

private lemma isCompact_toWeakSpace_inter_closedBall
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {K₁ : Set V} (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁) (R : ℝ) :
    IsCompact (toWeakSpace ℝ V '' (K₁ ∩ closedBall (0 : V) R)) :=
  TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hV
    (hK₁_closed.inter isClosed_closedBall) (hK₁_conv.inter (convex_closedBall 0 R))
    (isBounded_closedBall.subset inter_subset_right)

private lemma exists_ellipticVI_cluster_point
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {K₁ : Set V} {x₀ : V} (hx₀ : x₀ ∈ K₁) (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    {A : V → StrongDual ℝ V} (hA_ps : IsPseudomonotoneOp A)
    {m : ℝ} (hA_str : IsStronglyMonotoneOp A m)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ K₁ φ) (hφ_lsc : LowerSemicontinuousOn φ K₁)
    {ℓ : StrongDual ℝ V} {c : ℝ} (hminor : ∀ z ∈ K₁, ℓ z + c ≤ φ z) (f : StrongDual ℝ V) :
    let R : ℝ :=
      ‖x₀‖ + Real.sqrt ((‖f - A x₀‖ + ‖ℓ‖) ^ 2 / m ^ 2 + max (φ x₀ - ℓ x₀ - c) 0 * 2 / m)
    ∃ uStar ∈ K₁ ∩ closedBall (0 : V) R,
      ∀ F : Finset V, (F : Set V) ⊆ K₁ →
        toWeakSpace ℝ V uStar ∈ closure (toWeakSpace ℝ V ''
          {u : V | u ∈ K₁ ∩ closedBall (0 : V) R ∧
            ∀ y ∈ F, 0 ≤ (A u - f) (y - u) + φ y - φ u}) := by
  classical
  intro R
  let B : Set V := K₁ ∩ closedBall (0 : V) R
  have hB_comp := isCompact_toWeakSpace_inter_closedBall hV hK₁_closed hK₁_conv R
  let W : Finset V → Set V := fun F ↦
    {u : V | u ∈ B ∧ ∀ y ∈ F, 0 ≤ (A u - f) (y - u) + φ y - φ u}
  have : CompactSpace (toWeakSpace ℝ V '' B) := isCompact_iff_compactSpace.mp hB_comp
  let S : {F : Finset V // (F : Set V) ⊆ K₁} → Set (toWeakSpace ℝ V '' B) :=
    fun i ↦ ((↑) : (toWeakSpace ℝ V '' B) → WeakSpace ℝ V) ⁻¹' closure (toWeakSpace ℝ V '' W i.1)
  have hS_fip : ∀ T : Finset {F : Finset V // (F : Set V) ⊆ K₁}, (⋂ i ∈ T, S i).Nonempty := by
    intro T
    let G : Finset V := insert x₀ (T.biUnion fun i ↦ i.1)
    have hGK₁ : (G : Set V) ⊆ K₁ := fun y hy ↦ by
      simp only [G, Finset.coe_insert, Finset.coe_biUnion, mem_insert_iff, mem_iUnion,
        Finset.mem_coe, exists_prop] at hy
      rcases hy with rfl | ⟨i, _, hyi⟩
      · exact hx₀
      · exact i.2 hyi
    obtain ⟨u_G, huG_hull, huG_vi⟩ := exists_ellipticVI_finite_convexHull hA_ps hφ_conv hφ_lsc f
      hGK₁ (Finset.insert_nonempty x₀ _)
    have huG_norm : ‖u_G‖ ≤ R := norm_le_of_ellipticVI_on_subset
      (subset_convexHull ℝ (G : Set V) (Finset.mem_coe.mpr (Finset.mem_insert_self x₀ _)))
      (convexHull_min hGK₁ hK₁_conv) hA_str hminor f huG_hull huG_vi
    have huG_B : u_G ∈ B :=
      ⟨convexHull_min hGK₁ hK₁_conv huG_hull, mem_closedBall_zero_iff.mpr huG_norm⟩
    refine ⟨⟨toWeakSpace ℝ V u_G, mem_image_of_mem _ huG_B⟩,
      mem_iInter₂.mpr fun i hiT ↦ subset_closure (mem_image_of_mem _ ⟨huG_B, fun y hyi ↦
        huG_vi y (subset_convexHull ℝ (G : Set V) (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hiT, hyi⟩))))⟩)⟩
  obtain ⟨⟨-, ⟨uStar, huStar_B, rfl⟩⟩, huStar_mem⟩ := CompactSpace.iInter_nonempty
    (fun _ ↦ isClosed_closure.preimage continuous_subtype_val) hS_fip
  exact ⟨uStar, huStar_B, fun F hFK₁ ↦ mem_iInter.mp huStar_mem ⟨F, hFK₁⟩⟩

private lemma ellipticVI_cluster_solves
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {K₁ : Set V} {x₀ : V} (hx₀ : x₀ ∈ K₁) (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    {A : V → StrongDual ℝ V} (hA_ps : IsPseudomonotoneOp A)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ K₁ φ) (hφ_lsc : LowerSemicontinuousOn φ K₁)
    {ℓ : StrongDual ℝ V} {c : ℝ} (hminor : ∀ z ∈ K₁, ℓ z + c ≤ φ z)
    (f : StrongDual ℝ V) {R : ℝ} {uStar : V} (huStar_B : uStar ∈ K₁ ∩ closedBall (0 : V) R)
    (huStar_cl : ∀ F : Finset V, (F : Set V) ⊆ K₁ →
      toWeakSpace ℝ V uStar ∈ closure (toWeakSpace ℝ V ''
        {u : V | u ∈ K₁ ∩ closedBall (0 : V) R ∧ ∀ y ∈ F, 0 ≤ (A u - f) (y - u) + φ y - φ u}))
    {z : V} (hzK₁ : z ∈ K₁) :
    0 ≤ (A uStar - f) (z - uStar) + φ z - φ uStar := by
  classical
  let B : Set V := K₁ ∩ closedBall (0 : V) R
  have hB_comp := isCompact_toWeakSpace_inter_closedBall hV hK₁_closed hK₁_conv R
  let F₀ : Finset V := {x₀, z, uStar}
  have hF₀K₁ : (F₀ : Set V) ⊆ K₁ := fun y hy ↦ by
    simp only [F₀, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> first | exact hx₀ | exact hzK₁ | exact huStar_B.1
  have hφ_mem : NormedSpace.inclusionInDoubleDualWeak ℝ V (toWeakSpace ℝ V uStar) ∈
      closure (NormedSpace.inclusionInDoubleDualWeak ℝ V '' (toWeakSpace ℝ V ''
        {u : V | u ∈ B ∧ ∀ y ∈ F₀, 0 ≤ (A u - f) (y - u) + φ y - φ u})) :=
    mem_closure_image (NormedSpace.inclusionInDoubleDualWeak ℝ V).continuous.continuousAt
      (huStar_cl F₀ hF₀K₁)
  obtain ⟨u, hu_mem, huniq_seq⟩ :=
    TauCeti.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure hφ_mem
  obtain ⟨_, ⟨q, _, rfl⟩, σ, hσ_mono, hq_lim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    hB_comp (fun n ↦ mem_image_of_mem _ (hu_mem n).1)
  have hqu : q = uStar := (toWeakSpace ℝ V).injective <|
    (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ V).injective
      (huniq_seq q σ hσ_mono hq_lim)
  let v : ℕ → V := fun k ↦ u (σ k)
  have hv_mem (k : ℕ) := hu_mem (σ k)
  have hv_norm (k : ℕ) : ‖v k‖ ≤ R := mem_closedBall_zero_iff.mp (hv_mem k).1.2
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (v k)) atTop (𝓝 (toWeakSpace ℝ V uStar)) :=
    hqu ▸ hq_lim
  have htest_uStar (k : ℕ) : 0 ≤ (A (v k) - f) (uStar - v k) + φ uStar - φ (v k) :=
    (hv_mem k).2 uStar (by simp [F₀])
  have htest_z (k : ℕ) : 0 ≤ (A (v k) - f) (z - v k) + φ z - φ (v k) :=
    (hv_mem k).2 z (by simp [F₀])
  have hφ_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ φ (v k)) :=
    ⟨-(‖ℓ‖ * max R 0) + c, eventually_map.mpr <| Eventually.of_forall fun k ↦ by
      have h1 := hminor (v k) (hv_mem k).1.1
      have h2 : -ℓ (v k) ≤ ‖ℓ‖ * max R 0 :=
        ((neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (v k))).trans
          (mul_le_mul_of_nonneg_left ((hv_norm k).trans (le_max_left R 0)) (norm_nonneg ℓ))
      linarith⟩
  have hφ_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ φ (v k)) := by
    obtain ⟨C_A, hC_A⟩ := abs_apply_sub_le_of_tendsto_toWeakSpace hA_ps.1 hv_weak uStar
    refine ⟨C_A + ‖f‖ * (‖uStar‖ + max R 0) + φ uStar,
      eventually_map.mpr <| Eventually.of_forall fun k ↦ ?_⟩
    have h_test := htest_uStar k; rw [pairing_sub_neg] at h_test
    have h_le_A : -A (v k) (v k - uStar) ≤ C_A := (neg_le_abs _).trans (hC_A k)
    have h_le_f : f (v k - uStar) ≤ ‖f‖ * (‖uStar‖ + max R 0) := by
      have h1 : |f (v k - uStar)| ≤ ‖f‖ * ‖v k - uStar‖ := by
        simpa only [Real.norm_eq_abs] using f.le_opNorm (v k - uStar)
      have h2 : ‖v k - uStar‖ ≤ ‖uStar‖ + max R 0 := by
        linarith [norm_sub_le (v k) uStar, hv_norm k, le_max_left R 0]
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg f)))
    linarith
  have hneg_φ_limsup : limsup (fun k ↦ -φ (v k)) atTop ≤ -φ uStar := by
    have hφ_liminf := hφ_conv.le_liminf_of_tendsto_toWeakSpace hK₁_closed hφ_lsc huStar_B.1
      (fun k ↦ (hv_mem k).1.1) hv_weak hφ_le.isCoboundedUnder_ge
    rw [limsup_neg_eq_neg_liminf hφ_le hφ_ge]; linarith
  have hf_sub_uStar : Tendsto (fun k ↦ f (v k - uStar) + φ uStar) atTop (𝓝 (φ uStar)) := by
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_weak f
    simpa only [map_sub, sub_self, zero_add] using
      (h1.sub (tendsto_const_nhds (x := f uStar))).add (tendsto_const_nhds (x := φ uStar))
  have hlimsup_uStar : limsup (fun k ↦ A (v k) (v k - uStar)) atTop ≤ 0 := by
    have h_pw : ∀ k, A (v k) (v k - uStar) ≤ -φ (v k) + (f (v k - uStar) + φ uStar) := fun k ↦ by
      have h := htest_uStar k; rw [pairing_sub_neg] at h; linarith
    have h1 := limsup_le_limsup (Eventually.of_forall h_pw)
      (isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace hA_ps.1 hv_weak uStar).isCoboundedUnder_le
      (isBoundedUnder_le_add (isBoundedUnder_le_neg_of_ge hφ_ge) hf_sub_uStar.isBoundedUnder_le)
    rw [limsup_add_tendsto (isBoundedUnder_le_neg_of_ge hφ_ge)
      (isBoundedUnder_ge_neg_of_le hφ_le) hf_sub_uStar] at h1
    linarith
  have hps_z := hA_ps.le_liminf hv_weak hlimsup_uStar z
  have hf_sub_z : Tendsto (fun k ↦ f (v k - z) + φ z) atTop (𝓝 (f (uStar - z) + φ z)) := by
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_weak f
    simpa only [map_sub] using
      (h1.sub (tendsto_const_nhds (x := f z))).add (tendsto_const_nhds (x := φ z))
  have hliminf_z_le :
      liminf (fun k ↦ A (v k) (v k - z)) atTop ≤ -φ uStar + (f (uStar - z) + φ z) := by
    have h_pw : ∀ k, A (v k) (v k - z) ≤ -φ (v k) + (f (v k - z) + φ z) := fun k ↦ by
      have h := htest_z k; rw [pairing_sub_neg] at h; linarith
    have h_rhs_ge : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ -φ (v k) + (f (v k - z) + φ z)) :=
      (isBoundedUnder_le_add (isBoundedUnder_le_neg_of_ge hφ_ge)
        hf_sub_z.isBoundedUnder_le).isCoboundedUnder_ge
    have h1 := liminf_le_liminf (Eventually.of_forall h_pw)
      (isBoundedUnder_ge_apply_sub_of_tendsto_toWeakSpace hA_ps.1 hv_weak z) h_rhs_ge
    rw [liminf_add_tendsto (isBoundedUnder_le_neg_of_ge hφ_ge)
      (isBoundedUnder_ge_neg_of_le hφ_le) hf_sub_z] at h1
    linarith [liminf_le_limsup (isBoundedUnder_le_neg_of_ge hφ_ge)
      (isBoundedUnder_ge_neg_of_le hφ_le)]
  have h_final := hps_z.trans hliminf_z_le
  rw [pairing_sub_neg]; linarith

/-- **Existence and uniqueness for elliptic variational inequalities governed by pseudomonotone
strongly-monotone operators (Migórski–Ochal–Sofonea 2018, Thm. 4).** In a reflexive real normed
space `V`, for any nonempty norm-closed convex `K₁ : Set V`, pseudomonotone strongly-monotone
`A : V → StrongDual ℝ V`, convex lower-semicontinuous `φ : V → ℝ` on `K₁`, and
`f : StrongDual ℝ V`, there exists a unique solution `u ∈ K₁` to
`0 ≤ (A u - f) (z - u) + φ z - φ u` for all `z ∈ K₁`. -/
theorem existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {K₁ : Set V} (hK₁_ne : K₁.Nonempty) (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    {A : V → StrongDual ℝ V} (hA_ps : IsPseudomonotoneOp A)
    {m : ℝ} (hA_str : IsStronglyMonotoneOp A m)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ K₁ φ) (hφ_lsc : LowerSemicontinuousOn φ K₁)
    (f : StrongDual ℝ V) :
    ∃! u : V, u ∈ K₁ ∧ ∀ z ∈ K₁, 0 ≤ (A u - f) (z - u) + φ z - φ u := by
  obtain ⟨x₀, hx₀⟩ := hK₁_ne
  obtain ⟨ℓ, c, hminor⟩ := exists_affine_minorant_on_closed_convex ⟨x₀, hx₀⟩ hK₁_closed hφ_conv
    hφ_lsc
  obtain ⟨uStar, huStar_B, huStar_cl⟩ := exists_ellipticVI_cluster_point hV hx₀ hK₁_closed
    hK₁_conv hA_ps hA_str hφ_conv hφ_lsc hminor f
  have huStar_vi : ∀ z ∈ K₁, 0 ≤ (A uStar - f) (z - uStar) + φ z - φ uStar := fun _ hz ↦
    ellipticVI_cluster_solves hV hx₀ hK₁_closed hK₁_conv hA_ps hφ_conv hφ_lsc hminor f huStar_B
      huStar_cl hz
  refine ⟨uStar, ⟨huStar_B.1, huStar_vi⟩, fun y ⟨hyK, hy⟩ ↦ ?_⟩
  have h1 := hy uStar huStar_B.1; have h2 := huStar_vi y hyK
  have hsum : (A y - A uStar) (y - uStar) ≤ 0 := by
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub] at h1 h2 ⊢; linarith
  have hsq : ‖y - uStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hA_str.le y uStar).trans hsum)
    hA_str.pos
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [sq_nonneg ‖y - uStar‖, norm_nonneg (y - uStar)]) (norm_nonneg _)))

/-- Global convex lower-semicontinuous specialization of
`existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone` when `φ` is convex and lower
semicontinuous on all of `V`. -/
theorem existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone_univ
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {K₁ : Set V} (hK₁_ne : K₁.Nonempty) (hK₁_closed : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    {A : V → StrongDual ℝ V} (hA_ps : IsPseudomonotoneOp A)
    {m : ℝ} (hA_str : IsStronglyMonotoneOp A m)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_lsc : LowerSemicontinuous φ)
    (f : StrongDual ℝ V) :
    ∃! u : V, u ∈ K₁ ∧ ∀ z ∈ K₁, 0 ≤ (A u - f) (z - u) + φ z - φ u :=
  existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone hV hK₁_ne hK₁_closed hK₁_conv
    hA_ps hA_str (hφ_conv.subset (subset_univ K₁) hK₁_conv) (hφ_lsc.lowerSemicontinuousOn K₁) f

end EllipticVI

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active non-vacuity witness on any nontrivial real Hilbert space `H`: on `K₁ = closedBall 0 1`
with `A = InnerProductSpace.toDual ℝ H`, nonsmooth potential `φ x = ‖x‖`, and forcing
`f = InnerProductSpace.toDual ℝ H (3 • e)` (`‖e‖ = 1`), all hypotheses of
`existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone` hold and `e ≠ 0` is the unique
boundary solution. -/
theorem exists_nontrivial_hilbert_ellipticVI_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (K₁ : Set H) (A : H → StrongDual ℝ H) (φ : H → ℝ) (f : StrongDual ℝ H) (e : H),
      K₁.Nonempty ∧ IsClosed K₁ ∧ Convex ℝ K₁ ∧
      IsPseudomonotoneOp A ∧ IsStronglyMonotoneOp A 1 ∧
      ConvexOn ℝ K₁ φ ∧ LowerSemicontinuousOn φ K₁ ∧
      e ∈ K₁ ∧ e ≠ 0 ∧
      (∀ z ∈ K₁, 0 ≤ (A e - f) (z - e) + φ z - φ e) ∧
      ∃! u : H, u ∈ K₁ ∧ ∀ z ∈ K₁, 0 ≤ (A u - f) (z - u) + φ z - φ u := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let e : H := (‖v₀‖⁻¹) • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  let K₁ : Set H := closedBall 0 1
  let A : H → StrongDual ℝ H := fun x ↦ InnerProductSpace.toDual ℝ H x
  let φ : H → ℝ := fun x ↦ ‖x‖
  let f : StrongDual ℝ H := InnerProductSpace.toDual ℝ H ((3 : ℝ) • e)
  have hA_str : IsStronglyMonotoneOp A 1 := ⟨zero_lt_one, fun u v ↦ by
    have hlin : (A u - A v) (u - v) = ⟪u - v, u - v⟫_ℝ := by
      simp only [A, FunLike.coe_sub, Pi.sub_apply, InnerProductSpace.toDual_apply_apply,
        inner_sub_left]
    rw [hlin, real_inner_self_eq_norm_sq, one_mul]⟩
  have hA_ps : IsPseudomonotoneOp A := hA_str.isMonotoneOp.isPseudomonotoneOp_of_continuous
    (fun s hs ↦ (InnerProductSpace.toDual ℝ H).lipschitzWith.isBounded_image hs)
    (InnerProductSpace.toDual ℝ H).continuous
  have hφ_conv : ConvexOn ℝ K₁ φ :=
    convexOn_univ_norm.subset (subset_univ K₁) (convex_closedBall 0 1)
  have hφ_lsc : LowerSemicontinuousOn φ K₁ :=
    continuous_norm.lowerSemicontinuous.lowerSemicontinuousOn K₁
  have huniq := existsUnique_ellipticVI_of_pseudomonotone_of_stronglyMonotone
    surjective_inclusionInDoubleDual_of_innerProductSpace
    ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall (convex_closedBall 0 1)
    hA_ps hA_str hφ_conv hφ_lsc f
  have he_vi : ∀ z ∈ K₁, 0 ≤ (A e - f) (z - e) + φ z - φ e := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hcs : ⟪e, z⟫_ℝ ≤ ‖z‖ := by
      simpa only [he_norm, one_mul] using (le_abs_self _).trans (abs_real_inner_le_norm e z)
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
    have hcalc : (A e - f) (z - e) + φ z - φ e = (‖z‖ - ⟪e, z⟫_ℝ) + (1 - ⟪e, z⟫_ℝ) := by
      simp only [A, f, φ, FunLike.coe_sub, Pi.sub_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, inner_sub_right, hee, he_norm]; ring
    rw [hcalc]; linarith
  exact ⟨K₁, A, φ, f, e, ⟨0, mem_closedBall_self zero_le_one⟩, isClosed_closedBall,
    convex_closedBall 0 1, hA_ps, hA_str, hφ_conv, hφ_lsc, mem_closedBall_zero_iff.mpr he_norm.le,
    fun h ↦ by simp [h] at he_norm, he_vi, huniq⟩

/-- Separation witness: the bounded continuous linear operator `A x = (-x) • id` on `ℝ` is
pseudomonotone yet not monotone. -/
theorem exists_isPseudomonotoneOp_not_isMonotoneOp :
    ∃ A : ℝ → StrongDual ℝ ℝ, IsPseudomonotoneOp A ∧ ¬ IsMonotoneOp A := by
  let A : ℝ → StrongDual ℝ ℝ := fun x ↦ (-x) • ContinuousLinearMap.id ℝ ℝ
  have hbdd : ∀ s : Set ℝ, IsBounded s → IsBounded (A '' s) := fun s hs ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun _ ⟨x, hx, hAx⟩ ↦ ?_⟩
    subst hAx
    calc ‖(-x) • ContinuousLinearMap.id ℝ ℝ‖ = ‖-x‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
          norm_smul (-x) _
      _ ≤ ‖x‖ * 1 := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg x)
      _ ≤ max R 0 := by rw [mul_one]; exact (hR x hx).trans (le_max_left R 0)
  have hps : IsPseudomonotoneOp A := ⟨hbdd, fun u x hu _ v ↦ by
    have hu_norm : Tendsto u atTop (𝓝 x) := by
      simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
        (ContinuousLinearMap.id ℝ ℝ)
    have hlim : Tendsto (fun n ↦ A (u n) (u n - v)) atTop (𝓝 (A x (x - v))) := by
      rw [show (fun n ↦ A (u n) (u n - v)) = fun n ↦ (-u n) * (u n - v) from funext fun n ↦ by
        simp [A]]
      simpa [A] using hu_norm.neg.mul (hu_norm.sub tendsto_const_nhds)
    exact hlim.liminf_eq.symm.le⟩
  refine ⟨A, hps, fun hm ↦ ?_⟩
  have h0 := hm 1 0
  simp only [A, FunLike.coe_sub, Pi.sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, neg_zero, zero_mul, sub_zero] at h0
  linarith

/-- **Sharpness of strong monotonicity in elliptic VIs**:
the zero operator `A = 0` on `ℝ` is maximal monotone and pseudomonotone (and fails strong
monotonicity for every `m : ℝ`), yet admits no solution on `univ` for `f = id`, and admits
distinct solutions `-1 ≠ 1` on `Icc (-1 : ℝ) 1` for `f = 0`. -/
theorem ellipticVI_sharpness_without_stronglyMonotone :
    let A : ℝ → StrongDual ℝ ℝ := 0
    IsMaximalMonotoneOp A ∧ IsPseudomonotoneOp A ∧ (∀ m : ℝ, ¬ IsStronglyMonotoneOp A m) ∧
      (¬ ∃ u : ℝ, ∀ z : ℝ, 0 ≤ (A u - ContinuousLinearMap.id ℝ ℝ) (z - u)) ∧
      ((-1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (-1 : ℝ) ≠ 1 ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ (A (-1) - 0) (z - (-1))) ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ (A 1 - 0) (z - 1))) := by
  let A : ℝ → StrongDual ℝ ℝ := 0
  have hmono : IsMonotoneOp A := fun _ _ ↦ by simp [A]
  refine ⟨hmono.isMaximalMonotoneOp_of_continuous continuous_const,
    hmono.isPseudomonotoneOp_of_continuous (fun _ _ ↦
      isBounded_iff_forall_norm_le.mpr ⟨0, fun _ ⟨_, _, h⟩ ↦ by simp [A, ← h]⟩)
      continuous_const, fun m hm ↦ ?_, fun ⟨u, hu⟩ ↦ ?_,
    ⟨by norm_num, by norm_num, by norm_num, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  · have h1 := hm.le 1 0
    simp only [Pi.zero_apply, sub_zero, zero_apply, norm_one, one_pow, mul_one] at h1
    linarith [hm.pos]
  · have h1 := hu (u + 1)
    simp only [Pi.zero_apply, zero_sub, neg_apply, ContinuousLinearMap.id_apply,
      add_sub_cancel_left] at h1
    linarith

/-- Positive and negative witnesses for `IsMoscoSetConvergent`:
1. On `ℝ`, `Icc 0 (1 + 1 / (n + 1))` Mosco-converges to `Icc 0 1`, and their indicator functionals
   converge in `TauCeti.TendstoMosco`.
2. On `ℓ²(ℕ)`, the singleton family `S n = {lp.single 2 n 1}` satisfies `(m₁)` with limit `{0}`,
   yet fails `IsMoscoSetConvergent S {0}` because `(m₂)` fails at `0`. -/
theorem exists_isMoscoSetConvergent_Icc_and_lp_separation :
    (IsMoscoSetConvergent (fun n : ℕ ↦ Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) (Icc (0 : ℝ) 1) ∧
      TendstoMosco (fun n : ℕ ↦ erealIndicator (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))))
        (erealIndicator (Icc (0 : ℝ) 1))) ∧
    ((∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄,
        (∀ k, u k ∈ ({lp.single 2 (φ k) (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2))) →
        Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u k)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x)) →
        x ∈ ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      ¬ IsMoscoSetConvergent (fun n : ℕ ↦ ({lp.single 2 n (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)))
        ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2))) := by
  let C : ℕ → Set ℝ := fun n ↦ Icc 0 (1 + 1 / ((n : ℝ) + 1))
  have hC_mosco : IsMoscoSetConvergent C (Icc (0 : ℝ) 1) := by
    refine ⟨fun φ hφ u x hu hlim ↦ ?_, fun z hz ↦ ⟨fun _ ↦ z, fun n ↦ ?_, tendsto_const_nhds⟩⟩
    · have hx_norm : Tendsto u atTop (𝓝 x) := by
        simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
          (ContinuousLinearMap.id ℝ ℝ)
      have hupper : Tendsto (fun k : ℕ ↦ 1 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, add_zero] using tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      exact ⟨ge_of_tendsto hx_norm (Eventually.of_forall fun k ↦ (hu k).1),
        le_of_tendsto_of_tendsto hx_norm hupper (Eventually.of_forall fun k ↦ (hu k).2)⟩
    · exact ⟨hz.1, hz.2.trans (le_add_of_nonneg_right (by positivity))⟩
  let S : ℕ → Set (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦ {lp.single 2 n (1 : ℝ)}
  have hm1 : ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      ∀ ⦃u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄,
      (∀ k, u k ∈ S (φ k)) → Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u k)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x)) →
      x ∈ ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := fun φ hφ u x hu hx_lim ↦ by
    have hu_eq : (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u k)) =
        fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 (φ k) (1 : ℝ)) :=
      funext fun k ↦ congrArg _ (mem_singleton_iff.mp (hu k))
    have h0_lim : Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u k)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
      rw [hu_eq]; exact tendsto_toWeakSpace_lp_single_two.comp hφ.tendsto_atTop
    exact mem_singleton_iff.mpr
      ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective (tendsto_nhds_unique hx_lim h0_lim))
  have hnot_mosco : ¬ IsMoscoSetConvergent S ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := fun hM ↦ by
    obtain ⟨u, huS, hu0⟩ := hM.exists_tendsto (mem_singleton (0 : lp (fun _ : ℕ ↦ ℝ) 2))
    have hnorm1 : ∀ n, ‖u n‖ = 1 := fun n ↦ by
      rw [mem_singleton_iff.mp (huS n)]
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1; rw [lp.norm_single two_pos, norm_one]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (by simpa only [norm_zero] using hu0.norm)
      (tendsto_const_nhds.congr fun n ↦ (hnorm1 n).symm)
    norm_num at h01
  exact ⟨⟨hC_mosco, hC_mosco.tendstoMosco⟩, ⟨hm1, hnot_mosco⟩⟩

end Witnesses

end MonotoneOperator

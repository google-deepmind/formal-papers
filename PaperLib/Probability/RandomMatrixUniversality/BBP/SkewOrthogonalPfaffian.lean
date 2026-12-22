/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.PfaffianIdentity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Bruijn's Pfaffian Integration Identity for Skew-Orthogonal / Pfaffian Ensembles

This module establishes the (under standard Lean axioms) de Bruijn Pfaffian integration identity and
its squared
determinant form, building on
`PaperLib.Probability.RandomMatrixUniversality.BBP.PfaffianIdentity`:

* `ProbabilityTheory.realSign`: sign function `sgn : ℝ → ℝ` with values in `{-1, 0, 1}`.
* `ProbabilityTheory.skewGram`: skew-symmetric Gram matrix
  `A_{i, j} = (1 / 2) * ∬_{s × s} realSign (y - x) * f i x * f j y dx dy`.
* `ProbabilityTheory.skewGram_transpose`: skew-symmetry `(skewGram s f)ᵀ = -skewGram s f`.
* `ProbabilityTheory.debruijn_integral_eq_pfaffian`: de Bruijn's identity
  `(2^m * (2m)!)⁻¹ * ∫_{s^{2m}} det(f_i(x_j)) ∏_{i<j} sgn(x_j - x_i) = Pf(skewGram s f)`.
* `ProbabilityTheory.debruijn_sq_integral_eq_det`: squared de Bruijn identity giving
  `det(skewGram s f)`.
* `ProbabilityTheory.debruijn_sq_integral_eq_four_pow_mul_det`: squared de Bruijn identity
  without the `2^m` normalization factor.
-/

public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

/-- The real sign function `sgn : ℝ → ℝ`, equal to `1` on `(0, ∞)`, `-1` on `(-∞, 0)`,
and `0` at `0`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional expansion of `ProbabilityTheory.realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rfl

/-- `realSign x = 1` whenever `0 < x`. -/
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  rw [realSign_def]; simp [hx]

/-- `realSign x = -1` whenever `x < 0`. -/
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  rw [realSign_def]; simp [hx, not_lt.mpr hx.le]

/-- `realSign 0 = 0`. -/
@[simp] theorem realSign_zero : realSign 0 = 0 := by
  rw [realSign_def]; simp

/-- `realSign` is odd: `realSign (-x) = -realSign x`. -/
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rw [realSign_def, realSign_def]
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, neg_pos.mpr h, not_lt.mpr h.le]
  · simp
  · simp [h, neg_lt_zero.mpr h, not_lt.mpr h.le]

/-- `|realSign x| ≤ 1` for every `x : ℝ`. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rw [realSign_def]; split_ifs <;> norm_num

/-- `realSign x * |x| = x` for every `x : ℝ`. -/
theorem realSign_mul_abs (x : ℝ) : realSign x * |x| = x := by
  rw [realSign_def]
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, not_lt.mpr h.le, abs_of_neg h]
  · simp
  · simp [h, abs_of_pos h]

/-- `realSign : ℝ → ℝ` is Borel measurable. -/
theorem measurable_realSign : Measurable realSign := by
  change Measurable fun x : ℝ ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0
  exact measurable_const.ite measurableSet_Ioi
    (measurable_const.ite measurableSet_Iio measurable_const)

/-- The **skew-symmetric Gram matrix** of a family `f : Fin N → ℝ → ℝ` on a measurable set
`s ⊆ ℝ`: `A_{i, j} = (1 / 2) * ∬_{s × s} realSign (y - x) * f i x * f j y dx dy`. -/
def skewGram {N : ℕ} (s : Set ℝ) (f : Fin N → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * ∫ x in s, ∫ y in s, realSign (y - x) * f i x * f j y ∂volume ∂volume

/-- Definitional expansion of `ProbabilityTheory.skewGram`. -/
theorem skewGram_def {N : ℕ} (s : Set ℝ) (f : Fin N → ℝ → ℝ) (i j : Fin N) :
    skewGram s f i j =
      (1 / 2 : ℝ) *
        ∫ x in s, ∫ y in s, realSign (y - x) * f i x * f j y ∂volume ∂volume := by
  rfl

/-- `skewGram` of the zero family vanishes. -/
@[simp] theorem skewGram_zero {N : ℕ} (s : Set ℝ) :
    skewGram s (0 : Fin N → ℝ → ℝ) = 0 := by
  ext i j; simp [skewGram_def]

private lemma integrable_bounded_mul_prod {s : Set ℝ} {φ : ℝ × ℝ → ℝ}
    {g₁ g₂ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_bd : ∀ p, |φ p| ≤ 1)
    (hg₁ : IntegrableOn g₁ s volume) (hg₂ : IntegrableOn g₂ s volume) :
    Integrable (fun p : ℝ × ℝ ↦ φ p * g₁ p.1 * g₂ p.2)
      ((volume.restrict s).prod (volume.restrict s)) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)
      ((volume.restrict s).prod (volume.restrict s)) := hg₁.mul_prod hg₂
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p * g₁ p.1 * g₂ p.2)
      ((volume.restrict s).prod (volume.restrict s)) := by
    have h1 := hφ_meas.aestronglyMeasurable (μ := (volume.restrict s).prod (volume.restrict s))
    refine (h1.mul hprod.aestronglyMeasurable).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc]
  refine MeasureTheory.Integrable.mono hprod hmeas (Eventually.of_forall fun p ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hφ_bd p)

private lemma integrableOn_ite_mul {s : Set ℝ} {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {y | p y}) (c : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g s volume) :
    IntegrableOn (fun y ↦ (if p y then (1 : ℝ) else 0) * c * g y) s volume := by
  have hm : Measurable (fun y : ℝ ↦ if p y then (1 : ℝ) else 0) :=
    measurable_const.ite hp measurable_const
  refine MeasureTheory.Integrable.mono (hg.const_mul c)
    ((hm.aestronglyMeasurable.mul (hg.const_mul c).aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply, mul_assoc]))
    (Eventually.of_forall fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by split_ifs <;> norm_num))

/-- `skewGram s f` is skew-symmetric whenever each `f i` is integrable on `s`. -/
theorem skewGram_transpose {N : ℕ} {s : Set ℝ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ i : Fin N, IntegrableOn (f i) s volume) :
    (skewGram s f)ᵀ = -skewGram s f := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, skewGram_def]
  rw [MeasureTheory.integral_integral_swap (integrable_bounded_mul_prod
    (measurable_realSign.comp (measurable_snd.sub measurable_fst))
    (fun p ↦ abs_realSign_le_one _) (hf j) (hf i)), ← mul_neg, ← MeasureTheory.integral_neg]
  congr 1; refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [show realSign (x - y) = -realSign (y - x) from by rw [← neg_sub y x, realSign_neg]]; ring

private lemma measurableSet_strictMono_pi {N : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    (τ : Equiv.Perm (Fin N)) :
    MeasurableSet {x : Fin N → ℝ | (∀ i, x i ∈ s) ∧ StrictMono (x ∘ τ)} := by
  have heq : {x : Fin N → ℝ | (∀ i, x i ∈ s) ∧ StrictMono (x ∘ τ)} =
      (Set.univ.pi fun _ : Fin N ↦ s) ∩
      ⋂ (a : Fin N), ⋂ (b : Fin N), ⋂ (_ : a < b),
        {x : Fin N → ℝ | x (τ a) < x (τ b)} := by
    ext x; simp [StrictMono]
  rw [heq]; refine (MeasurableSet.univ_pi fun _ ↦ hs).inter ?_
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt (measurable_pi_apply (τ a)) (measurable_pi_apply (τ b))

private lemma volume_eq_zero_hyperplane {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Fin N → ℝ)) {x : Fin N → ℝ | x i = x j} = 0 := by
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x : Fin N → ℝ | x i = x j}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply] at ha ⊢; rw [ha] }
  refine MeasureTheory.Measure.addHaar_submodule volume S fun htop ↦ ?_
  have hv : (fun k : Fin N ↦ if k = i then (1 : ℝ) else 0) ∈ S := htop ▸ Submodule.mem_top
  have : (if i = i then (1 : ℝ) else 0) = if j = i then 1 else 0 := hv
  simp [hij.symm] at this

private lemma setIntegral_strictMono_eq_div_factorial {N : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {F : (Fin N → ℝ) → ℝ}
    (hF_int : IntegrableOn F (Set.univ.pi fun _ : Fin N ↦ s) volume)
    (hF_symm : ∀ τ : Equiv.Perm (Fin N), ∀ x : Fin N → ℝ, F (x ∘ τ) = F x) :
    ∫ x in {x : Fin N → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x}, F x ∂volume =
      (N.factorial : ℝ)⁻¹ * ∫ x in Set.univ.pi (fun _ : Fin N ↦ s), F x ∂volume := by
  classical
  let Δ : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun τ ↦
    {x : Fin N → ℝ | (∀ i, x i ∈ s) ∧ StrictMono (x ∘ τ)}
  have hΔ_disj : Pairwise (Function.onFun Disjoint Δ) := by
    intro τ₁ τ₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2
    set ρ : Equiv.Perm (Fin N) := τ₁.symm * τ₂
    have hcomp : StrictMono ((x ∘ τ₁) ∘ ρ) := by
      have : (x ∘ τ₁) ∘ ρ = x ∘ τ₂ := funext fun i ↦ by simp [ρ, Equiv.Perm.coe_mul]
      rw [this]; exact h2.2
    have hperm : StrictMono (ρ : Fin N → Fin N) := fun a b hab ↦
      h1.2.lt_iff_lt.mp (hcomp hab)
    have hge_nat : ∀ n (hn : n < N), n ≤ (ρ ⟨n, hn⟩).val := fun n ↦ by
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1' := ih (Nat.lt_of_succ_lt hn)
        have h2' : (ρ ⟨n, Nat.lt_of_succ_lt hn⟩).val < (ρ ⟨n + 1, hn⟩).val :=
          hperm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        omega
    have hρ_id : ρ = 1 := by
      ext i; by_contra hne'
      have hge (k : Fin N) : k.val ≤ (ρ k).val := hge_nat k.val k.isLt
      have hgt : i.val < (ρ i).val := lt_of_le_of_ne (hge i) (Ne.symm hne')
      have hsum_eq : ∑ k : Fin N, (ρ k).val = ∑ k : Fin N, k.val :=
        Equiv.sum_comp ρ (fun k : Fin N ↦ k.val)
      have hsum_lt : ∑ k : Fin N, k.val < ∑ k : Fin N, (ρ k).val :=
        Finset.sum_lt_sum (fun k _ ↦ hge k) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    exact hne (by
      have h : τ₁⁻¹ * τ₂ = 1 := hρ_id
      rw [inv_mul_eq_one] at h; exact h)
  have hΔ_sub (τ : Equiv.Perm (Fin N)) : Δ τ ⊆ Set.univ.pi (fun _ : Fin N ↦ s) :=
    fun x hx i _ ↦ hx.1 i
  have hsub : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), Δ τ) ⊆
      Set.univ.pi (fun _ : Fin N ↦ s) :=
    Set.iUnion₂_subset fun τ _ ↦ hΔ_sub τ
  have hdiff_null :
      volume ((Set.univ.pi (fun _ : Fin N ↦ s)) \
        ⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), Δ τ) = 0 := by
    have hdiff_sub :
        (Set.univ.pi (fun _ : Fin N ↦ s)) \
            (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), Δ τ) ⊆
          ⋃ p ∈ ({p : Fin N × Fin N | p.1 ≠ p.2} : Set _),
            {x : Fin N → ℝ | x p.1 = x p.2} := by
      intro x ⟨hx_s, hx_not⟩
      by_contra hno; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hno
      have hinj : Function.Injective x := fun a b hab ↦ by
        by_contra hne; exact hno (a, b) hne hab
      let τ : Equiv.Perm (Fin N) := Tuple.sort x
      have hmono : Monotone (x ∘ τ) := Tuple.monotone_sort x
      have hsmono : StrictMono (x ∘ τ) :=
        hmono.strictMono_of_injective (hinj.comp τ.injective)
      exact hx_not
        (Set.mem_biUnion (Finset.mem_univ τ) ⟨fun i ↦ hx_s i (Set.mem_univ i), hsmono⟩)
    refine measure_mono_null hdiff_sub ?_
    rw [MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)]
    intro p hp; exact volume_eq_zero_hyperplane hp
  have hae : (Set.univ.pi (fun _ : Fin N ↦ s)) =ᵐ[volume]
      ⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), Δ τ :=
    MeasureTheory.ae_eq_set.mpr
      ⟨hdiff_null, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hterm (τ : Equiv.Perm (Fin N)) :
      ∫ x in Δ τ, F x ∂volume = ∫ x in Δ 1, F x ∂volume := by
    let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ (volume : Measure ℝ)) τ.symm
    have he_app (x : Fin N → ℝ) : e x = x ∘ τ := by
      ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hpre : e ⁻¹' (Δ 1) = Δ τ := by
      ext x; simp only [Set.mem_preimage, Δ, Set.mem_ofPred_eq, Equiv.Perm.coe_one,
        Function.comp_id, he_app, Function.comp_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 (τ.symm i), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 (τ i), h2⟩⟩
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding F (Δ 1)]
    refine MeasureTheory.setIntegral_congr_fun
      (hpre.symm ▸ measurableSet_strictMono_pi hs τ) fun x _ ↦ ?_
    rw [he_app, hF_symm τ x]
  have hsum : ∫ x in Set.univ.pi (fun _ : Fin N ↦ s), F x ∂volume =
      (N.factorial : ℝ) * ∫ x in Δ 1, F x ∂volume := by
    rw [MeasureTheory.setIntegral_congr_set hae,
      MeasureTheory.integral_biUnion_finset Finset.univ
        (fun τ _ ↦ measurableSet_strictMono_pi hs τ)
        (fun τ₁ _ τ₂ _ hne ↦ hΔ_disj hne)
        (fun τ _ ↦ hF_int.mono_set (hΔ_sub τ))]
    calc ∑ τ : Equiv.Perm (Fin N), ∫ x in Δ τ, F x ∂volume
        = ∑ _τ : Equiv.Perm (Fin N), ∫ x in Δ 1, F x ∂volume :=
          Finset.sum_congr rfl fun τ _ ↦ hterm τ
      _ = (N.factorial : ℝ) * ∫ x in Δ 1, F x ∂volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  have hΔ1 : Δ 1 = {x : Fin N → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x} := by
    ext x
    change ((∀ i, x i ∈ s) ∧ StrictMono (x ∘ (1 : Equiv.Perm (Fin N)))) ↔
      ((∀ i, x i ∈ s) ∧ StrictMono x)
    simp only [Equiv.Perm.coe_one, Function.comp_id]
  have hfac : (N.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne'
  rw [← hΔ1, hsum, inv_mul_cancel_left₀ hfac]

private lemma prod_realSign_comp_perm {N : ℕ} (x : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x (τ j) - x (τ i))) =
      (Equiv.Perm.sign τ : ℝ) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i) := by
  by_cases hinj : Function.Injective x
  · have hratio (y : Fin N → ℝ) :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (y j - y i)) *
            (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i|) =
          (Matrix.vandermonde y).det := by
      rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ realSign_mul_abs (y j - y i)
    have habs_pos (y : Fin N → ℝ) (hy : Function.Injective y) :
        0 < ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        abs_pos.mpr (sub_ne_zero.mpr (hy.ne (ne_of_gt (Finset.mem_Ioi.mp hj))))
    have habs_sq (y : Fin N → ℝ) :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i|) ^ 2 =
          ∏ p ∈ Finset.univ.offDiag, |y p.2 - y p.1| := by
      have hdisj : Disjoint (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
          (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      have hunion : Finset.univ.offDiag =
          (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
          (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h ↦
            (lt_or_gt_of_ne h).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hgt ↦ ⟨h, hgt⟩),
          fun h ↦ h.elim And.left And.left⟩
      have h1 : ∏ p ∈ Finset.univ.offDiag.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            |y p.2 - y p.1| = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| := by
        rw [← Finset.prod_sigma (s := Finset.univ) (t := fun i : Fin N ↦ Finset.Ioi i)
          (f := fun p : Σ _ : Fin N, Fin N ↦ |y p.2 - y p.1|)]
        refine Finset.prod_nbij (fun p ↦ (⟨p.1, p.2⟩ : Σ _ : Fin N, Fin N)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]; exact hp.2
        · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · rintro ⟨i, j⟩ hij
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
            true_and] at hij
          refine ⟨(i, j), ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
            true_and]
          exact ⟨ne_of_lt hij, hij⟩
        · intro p _; rfl
      have h2 : ∏ p ∈ Finset.univ.offDiag.filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
            |y p.2 - y p.1| = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| := by
        rw [← h1]
        refine Finset.prod_nbij Prod.swap ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1.symm, hp.2⟩
        · intro a _ b _ h; exact Prod.swap_injective h
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
            true_and] at hq
          refine ⟨q.swap, ?_, Prod.swap_swap q⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
            true_and, Prod.fst_swap, Prod.snd_swap]
          exact ⟨hq.1.symm, hq.2⟩
        · intro p _; exact abs_sub_comm (y p.2) (y p.1)
      rw [hunion, Finset.prod_union hdisj, h1, h2, sq]
    have habs_eq : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (τ j) - x (τ i)|) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
      have hsq : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (τ j) - x (τ i)|) ^ 2 =
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i|) ^ 2 := by
        have hL := habs_sq (x ∘ τ); dsimp only [Function.comp_apply] at hL
        rw [hL, habs_sq x]
        refine Finset.prod_nbij (fun p : Fin N × Fin N ↦ (τ p.1, τ p.2)) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
          exact τ.injective.ne hp
        · intro a _ b _ h; exact Prod.ext (τ.injective (Prod.mk.inj h).1)
            (τ.injective (Prod.mk.inj h).2)
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and] at hq
          refine ⟨(τ.symm q.1, τ.symm q.2), ?_, by simp⟩
          simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and]
          exact τ.symm.injective.ne hq
        · intro _ _; rfl
      have hnn1 : 0 ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (τ j) - x (τ i)| :=
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| :=
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
    have hvand : (Matrix.vandermonde (x ∘ τ)).det =
        (Equiv.Perm.sign τ : ℝ) * (Matrix.vandermonde x).det := by
      rw [show Matrix.vandermonde (x ∘ τ) = (Matrix.vandermonde x).submatrix τ id from by
        ext i j; simp [Matrix.vandermonde], Matrix.det_permute]
    have h1 := hratio (x ∘ τ); have h2 := hratio x
    dsimp only [Function.comp_apply] at h1; rw [habs_eq, hvand, ← h2] at h1
    exact mul_right_cancel₀ (habs_pos x hinj).ne' (by linarith)
  · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨a, b, hab, hne⟩ := hinj
    have hz (y : Fin N → ℝ) (c d : Fin N) (hcd : c ≠ d) (hy : y c = y d) :
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (y j - y i) = 0 := by
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · exact Finset.prod_eq_zero (Finset.mem_univ c) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
          (by rw [hy, sub_self, realSign_zero]))
      · exact Finset.prod_eq_zero (Finset.mem_univ d) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt)
          (by rw [hy, sub_self, realSign_zero]))
    have hL := hz (fun i ↦ x (τ i)) (τ.symm a) (τ.symm b)
      (τ.symm.injective.ne hne) (by simp [hab])
    rw [hL, hz x a b hne hab, mul_zero]

private lemma sum_perm_prod_eq_sum_perm_skew {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (((1 / 2 : ℝ) • (B - Bᵀ)) (σ ⟨2 * r.val, by omega⟩)
            (σ ⟨2 * r.val + 1, by omega⟩)) := by
  let flipOne (r : Fin m) : Equiv.Perm (Fin (2 * m)) :=
    Equiv.swap ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩
  let flipList (ε : Fin m → Bool) (L : List (Fin m)) : Equiv.Perm (Fin (2 * m)) :=
    (L.map fun r ↦ if ε r then flipOne r else 1).prod
  have hlist_eval (ε : Fin m → Bool) (L : List (Fin m)) (hnd : L.Nodup) (r : Fin m) :
      flipList ε L ⟨2 * r.val, by omega⟩ =
        (if r ∈ L ∧ ε r then ⟨2 * r.val + 1, by omega⟩ else ⟨2 * r.val, by omega⟩) ∧
      flipList ε L ⟨2 * r.val + 1, by omega⟩ =
        (if r ∈ L ∧ ε r then ⟨2 * r.val, by omega⟩
         else ⟨2 * r.val + 1, by omega⟩) := by
    induction L with
    | nil => simp [flipList]
    | cons a L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2⟩ := ih hnd.2
      have hstep : flipList ε (a :: L) = (if ε a then flipOne a else 1) * flipList ε L := by
        simp [flipList]
      by_cases hra : r = a
      · subst hra
        have hnot : r ∉ L := hnd.1
        rw [hstep, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, h1, h2]
        simp only [hnot, false_and, ite_false]
        cases hε : ε r <;> simp [flipOne]
      · have hne_v : a.val ≠ r.val := fun h ↦ hra (Fin.ext h.symm)
        have hfix (k : Fin (2 * m)) (hk : k.val / 2 = r.val) :
            (if ε a then flipOne a else 1) k = k := by
          split_ifs
          · dsimp only [flipOne]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by have hv := congrArg Fin.val h; simp only at hv; omega)
              (fun h ↦ by have hv := congrArg Fin.val h; simp only at hv; omega)
          · rfl
        have hmem_iff : (r ∈ a :: L ∧ ε r = true) ↔ (r ∈ L ∧ ε r = true) := by
          simp [hra]
        rw [hstep, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, h1, h2]
        simp only [hmem_iff]
        exact ⟨hfix _ (by split_ifs <;> dsimp <;> omega),
          hfix _ (by split_ifs <;> dsimp <;> omega)⟩
  let flipPerm (ε : Fin m → Bool) : Equiv.Perm (Fin (2 * m)) := flipList ε (List.finRange m)
  have hsign (ε : Fin m → Bool) :
      (Equiv.Perm.sign (flipPerm ε) : ℝ) = ∏ r : Fin m, if ε r then (-1 : ℝ) else 1 := by
    have hmap : Equiv.Perm.sign (flipPerm ε) =
        ∏ r : Fin m, Equiv.Perm.sign (if ε r then flipOne r else 1) := by
      dsimp only [flipPerm, flipList]
      rw [map_list_prod, List.map_map]
      have hfin : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := by
        simp [Fin.univ_def]
      rw [Finset.prod_eq_multiset_prod, hfin, Multiset.map_coe, Multiset.prod_coe]
      rfl
    have hcast :
        ((∏ r : Fin m, Equiv.Perm.sign (if ε r then flipOne r else 1) : ℤˣ) : ℝ) =
        ∏ r : Fin m, ((Equiv.Perm.sign (if ε r then flipOne r else 1) : ℤˣ) : ℝ) := by
      rw [← Int.cast_prod]; congr 1; exact map_prod (Units.coeHom ℤ) _ _
    rw [hmap, hcast]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    cases hε : ε r
    · simp
    · have hne : (⟨2 * r.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * r.val + 1, by omega⟩ :=
        fun h ↦ by have hv := congrArg Fin.val h; simp only at hv; omega
      simp [flipOne, Equiv.Perm.sign_swap hne]
  have heval (ε : Fin m → Bool) (r : Fin m) :
      flipPerm ε ⟨2 * r.val, by omega⟩ =
        (if ε r then ⟨2 * r.val + 1, by omega⟩ else ⟨2 * r.val, by omega⟩) ∧
      flipPerm ε ⟨2 * r.val + 1, by omega⟩ =
        (if ε r then ⟨2 * r.val, by omega⟩ else ⟨2 * r.val + 1, by omega⟩) := by
    have h := hlist_eval ε (List.finRange m) (List.nodup_finRange m) r
    simpa [flipPerm, List.mem_finRange] using h
  set S_B : ℝ := ∑ σ : Equiv.Perm (Fin (2 * m)),
    (Equiv.Perm.sign σ : ℝ) *
      ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)
  set S_A : ℝ := ∑ σ : Equiv.Perm (Fin (2 * m)),
    (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin m, (((1 / 2 : ℝ) • (B - Bᵀ))
      (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩))
  have hsum : (2 : ℝ) ^ m * S_B = (2 : ℝ) ^ m * S_A := by
    have hlhs : (2 : ℝ) ^ m * S_B = ∑ ε : Fin m → Bool, ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign (σ * flipPerm ε) : ℝ) *
          ∏ r : Fin m, B ((σ * flipPerm ε) ⟨2 * r.val, by omega⟩)
            ((σ * flipPerm ε) ⟨2 * r.val + 1, by omega⟩) := by
      have hin (ε : Fin m → Bool) :
          ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign (σ * flipPerm ε) : ℝ) *
            ∏ r : Fin m, B ((σ * flipPerm ε) ⟨2 * r.val, by omega⟩)
              ((σ * flipPerm ε) ⟨2 * r.val + 1, by omega⟩) = S_B :=
        Equiv.sum_comp (Equiv.mulRight (flipPerm ε)) (fun σ : Equiv.Perm (Fin (2 * m)) ↦
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩))
      simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have ht (ε : Fin m → Bool) :
        (Equiv.Perm.sign (σ * flipPerm ε) : ℝ) *
            ∏ r : Fin m, B ((σ * flipPerm ε) ⟨2 * r.val, by omega⟩)
              ((σ * flipPerm ε) ⟨2 * r.val + 1, by omega⟩) =
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m,
              (if ε r then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
               else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) := by
      rw [map_mul, Units.val_mul, Int.cast_mul, hsign, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, (heval ε r).1, (heval ε r).2]
      cases hε : ε r <;> simp
    simp_rw [ht, ← Finset.mul_sum]
    have hps := (Fintype.prod_sum fun (r : Fin m) (b : Bool) ↦
      if b then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
      else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)).symm
    rw [hps]
    have h2 : ∏ r : Fin m, (∑ b : Bool, if b then
          -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
          else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) =
        (2 : ℝ) ^ m * ∏ r : Fin m, (((1 / 2 : ℝ) • (B - Bᵀ))
          (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) := by
      rw [show (2 : ℝ) ^ m = ∏ _r : Fin m, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply]; ring
    rw [h2]; ring
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0) hsum

private lemma det_col_telescope {m : ℕ} (G f : Fin (2 * m) → Fin m → ℝ) :
    (Matrix.of fun (i j : Fin (2 * m)) ↦
      if j.val % 2 = 0 then
        if j.val / 2 = 0 then G i ⟨j.val / 2, by omega⟩
        else G i ⟨j.val / 2, by omega⟩ - G i ⟨j.val / 2 - 1, by omega⟩
      else f i ⟨j.val / 2, by omega⟩).det =
    (Matrix.of fun (i j : Fin (2 * m)) ↦
      if j.val % 2 = 0 then G i ⟨j.val / 2, by omega⟩
      else f i ⟨j.val / 2, by omega⟩).det := by
  let M : ℕ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun k ↦ Matrix.of fun i j ↦
    if j.val % 2 = 0 then
      if j.val / 2 < k then G i ⟨j.val / 2, by omega⟩
      else if j.val / 2 = 0 then G i ⟨j.val / 2, by omega⟩
      else G i ⟨j.val / 2, by omega⟩ - G i ⟨j.val / 2 - 1, by omega⟩
    else f i ⟨j.val / 2, by omega⟩
  have hstep : ∀ k ≤ m, (M k).det = (M 0).det := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · congr 1; ext i j; simp only [M, Matrix.of_apply]
        by_cases hev : j.val % 2 = 0
        · simp only [hev, ite_true]
          by_cases h0 : j.val / 2 = 0
          · simp [h0]
          · simp [h0, show ¬ j.val / 2 < 1 by omega]
        · simp [hev]
      · rw [← ih hk_lt.le]
        let jc : Fin (2 * m) := ⟨2 * k, by omega⟩
        let jp : Fin (2 * m) := ⟨2 * (k - 1), by omega⟩
        have hne : jc ≠ jp := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [jc, jp] at hv; omega
        have hcol : M (k + 1) = (M k).updateCol jc (fun i ↦ M k i jc + M k i jp) := by
          ext i j; by_cases hjj : j = jc
          · subst hjj; simp only [M, Matrix.of_apply, Matrix.updateCol_self, jc, jp,
              show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega,
              show 2 * (k - 1) % 2 = 0 by omega, show 2 * (k - 1) / 2 = k - 1 by omega,
              Nat.lt_succ_self, lt_irrefl, Nat.sub_lt hk_pos Nat.one_pos, hk_pos.ne',
              ite_true, ite_false]; ring
          · rw [Matrix.updateCol_ne hjj]; simp only [M, Matrix.of_apply]
            by_cases hev : j.val % 2 = 0
            · have : j.val / 2 ≠ k := fun h ↦ hjj (Fin.ext (by dsimp [jc]; omega))
              simp only [hev, ite_true, show j.val / 2 < k + 1 ↔ j.val / 2 < k by omega]
            · simp [hev]
        have hdup : ((M k).updateCol jc (fun i ↦ M k i jp)).det = 0 :=
          Matrix.det_zero_of_column_eq hne fun i ↦ by
            rw [Matrix.updateCol_self, Matrix.updateCol_ne hne.symm]
        have hself : (M k).updateCol jc (fun i ↦ M k i jc) = M k := by
          ext i j; by_cases hjj : j = jc <;> simp [hjj]
        rw [hcol, show (fun i ↦ M k i jc + M k i jp) = (fun i ↦ M k i jc) + (fun i ↦ M k i jp)
          from rfl, Matrix.det_updateCol_add, hself, hdup, add_zero]
  have hM0 : M 0 = Matrix.of fun (i j : Fin (2 * m)) ↦
      if j.val % 2 = 0 then
        if j.val / 2 = 0 then G i ⟨j.val / 2, by omega⟩
        else G i ⟨j.val / 2, by omega⟩ - G i ⟨j.val / 2 - 1, by omega⟩
      else f i ⟨j.val / 2, by omega⟩ := by ext i j; simp [M]
  have hMm : M m = Matrix.of fun (i j : Fin (2 * m)) ↦
      if j.val % 2 = 0 then G i ⟨j.val / 2, by omega⟩
      else f i ⟨j.val / 2, by omega⟩ := by
    ext i j; simp only [M, Matrix.of_apply]
    by_cases hev : j.val % 2 = 0
    · simp [hev, show j.val / 2 < m by omega]
    · simp [hev]
  rw [← hM0, ← hMm, hstep m le_rfl]

private lemma integrable_primitive_mul {s : Set ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ s volume) (hg₂ : IntegrableOn g₂ s volume) :
    IntegrableOn (fun y ↦ (∫ t in s ∩ Set.Iio y, g₁ t ∂volume) * g₂ y) s volume := by
  let Gp : ℝ → ℝ := fun y ↦ ∫ t in s ∩ Set.Iio y, max (g₁ t) 0 ∂volume
  let Gm : ℝ → ℝ := fun y ↦ ∫ t in s ∩ Set.Iio y, max (-g₁ t) 0 ∂volume
  have hp_int : IntegrableOn (fun t ↦ max (g₁ t) 0) s volume := hg₁.pos_part
  have hm_int : IntegrableOn (fun t ↦ max (-g₁ t) 0) s volume := hg₁.neg.pos_part
  have hGp_mono : Monotone Gp := fun a b hab ↦ MeasureTheory.setIntegral_mono_set
    (hp_int.mono_set Set.inter_subset_left) (Eventually.of_forall fun _ ↦ le_max_right _ _)
    (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans_le hab⟩)
  have hGm_mono : Monotone Gm := fun a b hab ↦ MeasureTheory.setIntegral_mono_set
    (hm_int.mono_set Set.inter_subset_left) (Eventually.of_forall fun _ ↦ le_max_right _ _)
    (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans_le hab⟩)
  have hG_eq : (fun y ↦ ∫ t in s ∩ Set.Iio y, g₁ t ∂volume) = fun y ↦ Gp y - Gm y := by
    ext y; dsimp only [Gp, Gm]
    rw [← MeasureTheory.integral_sub (hp_int.mono_set Set.inter_subset_left)
      (hm_int.mono_set Set.inter_subset_left)]
    congr 1; ext t; rcases le_total (g₁ t) 0 with h | h <;>
      simp [h, neg_nonneg.mpr, neg_nonpos.mpr]
  have hG_meas : Measurable fun y ↦ ∫ t in s ∩ Set.Iio y, g₁ t ∂volume := by
    rw [hG_eq]; exact hGp_mono.measurable.sub hGm_mono.measurable
  set C : ℝ := ∫ t in s, ‖g₁ t‖ ∂volume
  have hbound (y : ℝ) :
      ‖(∫ t in s ∩ Set.Iio y, g₁ t ∂volume) * g₂ y‖ ≤ C * ‖g₂ y‖ := by
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖∫ t in s ∩ Set.Iio y, g₁ t ∂volume‖
        ≤ ∫ t in s ∩ Set.Iio y, ‖g₁ t‖ ∂volume :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in s, ‖g₁ t‖ ∂volume := MeasureTheory.setIntegral_mono_set hg₁.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ht ↦ ht.1)
  refine (hg₂.norm.const_mul C).mono'
    (hG_meas.aestronglyMeasurable.mul hg₂.aestronglyMeasurable) (Eventually.of_forall hbound)

private lemma volume_restrict_pi_box {ι : Type*} [Fintype ι] (t : ι → Set ℝ) :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi t) =
      Measure.pi fun i : ι ↦ (volume : Measure ℝ).restrict (t i) := by
  change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict (Set.univ.pi t) = _
  exact Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ)) t

private def evenOddEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m where
  toFun k :=
    if k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩ else Sum.inr ⟨k.val / 2, by omega⟩
  invFun := Sum.elim (fun r ↦ ⟨2 * r.val, by omega⟩) (fun r ↦ ⟨2 * r.val + 1, by omega⟩)
  left_inv k := by dsimp only; split_ifs <;> ext <;> dsimp <;> omega
  right_inv s := by
    rcases s with r | r
    · simp [show (2 * r.val) % 2 = 0 by omega]
    · simp [show (2 * r.val + 1) / 2 = r.val by omega]

private def evenIdxEquiv (m : ℕ) : {k : Fin (2 * m) // k.val % 2 = 0} ≃ Fin m where
  toFun k := ⟨k.val.val / 2, by omega⟩
  invFun r := ⟨⟨2 * r.val, by omega⟩, by dsimp; omega⟩
  left_inv k := Subtype.ext (Fin.ext (by have := k.property; dsimp; omega))
  right_inv r := Fin.ext (by dsimp; omega)

private def oddIdxEquiv (m : ℕ) : {k : Fin (2 * m) // ¬ k.val % 2 = 0} ≃ Fin m where
  toFun k := ⟨k.val.val / 2, by omega⟩
  invFun r := ⟨⟨2 * r.val + 1, by omega⟩, by dsimp; omega⟩
  left_inv k := Subtype.ext (Fin.ext (by have := k.property; dsimp; omega))
  right_inv r := Fin.ext (by dsimp; omega)

private def evenOddProdEquiv (m : ℕ) :
    (Fin (2 * m) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin m → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * m) ↦ ℝ)
    (fun k ↦ k.val % 2 = 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (evenIdxEquiv m))
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (oddIdxEquiv m)))

private lemma measurePreserving_evenOddProdEquiv (m : ℕ) :
    MeasurePreserving (evenOddProdEquiv m) volume (volume.prod volume) := by
  dsimp only [evenOddProdEquiv]
  have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : Fin (2 * m) ↦ ℝ) (fun k : Fin (2 * m) ↦ k.val % 2 = 0)
  have hL := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin m ↦ (volume : Measure ℝ)) (evenIdxEquiv m)
  have hR := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin m ↦ (volume : Measure ℝ)) (oddIdxEquiv m)
  exact (hL.prod hR).comp h1

private lemma evenOddProdEquiv_symm_apply (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    (k : Fin (2 * m)) :
    (evenOddProdEquiv m).symm p k =
      if k.val % 2 = 0 then p.1 ⟨k.val / 2, by omega⟩ else p.2 ⟨k.val / 2, by omega⟩ := by
  change (Equiv.piEquivPiSubtypeProd (fun k : Fin (2 * m) ↦ k.val % 2 = 0)
      (fun _ : Fin (2 * m) ↦ ℝ)).symm
      (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (evenIdxEquiv m)).symm p.1),
       ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (oddIdxEquiv m)).symm p.2)) k = _
  by_cases h : k.val % 2 = 0
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, h, MeasurableEquiv.piCongrLeft, evenIdxEquiv]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, h, MeasurableEquiv.piCongrLeft, oddIdxEquiv]

private lemma abs_prod_le_one {ι : Type*} (t : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ t, |g i| ≤ 1) : |∏ i ∈ t, g i| ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hg a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)

/-- **Linear de Bruijn Pfaffian identity**: for any measurable set `s ⊆ ℝ` and integrable
`f : Fin (2 * m) → ℝ → ℝ` on `s`,
`(2^m * (2m)!)⁻¹ * ∫_{s^{2m}} det(f_i(x_j)) ∏_{i<j} sgn(x_j - x_i) = Pf(skewGram s f)`. -/
theorem debruijn_integral_eq_pfaffian {m : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {f : Fin (2 * m) → ℝ → ℝ} (hf : ∀ i : Fin (2 * m), IntegrableOn (f i) s volume) :
    ((2 : ℝ) ^ m * ((2 * m).factorial : ℝ))⁻¹ *
        ∫ x in Set.univ.pi (fun _ : Fin (2 * m) ↦ s),
          (Matrix.of fun i j ↦ f i (x j)).det *
            (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
      pfaffian (skewGram s f) := by
  classical
  let F : (Fin (2 * m) → ℝ) → ℝ := fun x ↦
    (Matrix.of fun i j ↦ f i (x j)).det *
      (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
  have hF_symm :
      ∀ τ : Equiv.Perm (Fin (2 * m)), ∀ x : Fin (2 * m) → ℝ, F (x ∘ τ) = F x := by
    intro τ x; dsimp only [F, Function.comp_apply]
    have hdet : (Matrix.of fun i j ↦ f i (x (τ j))).det =
        (Equiv.Perm.sign τ : ℝ) * (Matrix.of fun i j ↦ f i (x j)).det := by
      rw [show (Matrix.of fun i j ↦ f i (x (τ j))) =
        (Matrix.of fun i j ↦ f i (x j)).submatrix id τ from by ext i j; rfl,
        Matrix.det_permute']
    rw [hdet, prod_realSign_comp_perm]
    have hsq : (((Equiv.Perm.sign τ : ℤ) : ℝ)) ^ 2 = 1 := by
      have h1 : ((Equiv.Perm.sign τ : ℤ)) ^ 2 = 1 := by
        rw [sq, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one]
      exact_mod_cast h1
    calc (Equiv.Perm.sign τ : ℝ) * (Matrix.of fun i j ↦ f i (x j)).det *
          ((Equiv.Perm.sign τ : ℝ) * ∏ i, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
        = (((Equiv.Perm.sign τ : ℤ) : ℝ)) ^ 2 * ((Matrix.of fun i j ↦ f i (x j)).det *
            ∏ i, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) := by ring
      _ = _ := by rw [hsq, one_mul]
  have hdet_int :
      IntegrableOn (fun x : Fin (2 * m) → ℝ ↦ (Matrix.of fun i j ↦ f i (x j)).det)
        (Set.univ.pi fun _ : Fin (2 * m) ↦ s) volume := by
    simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    refine MeasureTheory.integrable_finsetSum _ fun σ _ ↦ ?_
    rw [volume_restrict_pi_box]
    exact (Integrable.fintype_prod fun j ↦ hf (σ j)).const_mul _
  have hF_int : IntegrableOn F (Set.univ.pi fun _ : Fin (2 * m) ↦ s) volume := by
    have hms : AEStronglyMeasurable
        (fun x : Fin (2 * m) → ℝ ↦ ∏ i, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
        (volume.restrict (Set.univ.pi fun _ : Fin (2 * m) ↦ s)) :=
      (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        measurable_realSign.comp ((measurable_pi_apply j).sub (measurable_pi_apply i)))
        |>.aestronglyMeasurable
    refine MeasureTheory.Integrable.mono hdet_int (hdet_int.aestronglyMeasurable.mul hms)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    exact abs_prod_le_one _ fun i _ ↦ abs_prod_le_one _ fun j _ ↦ abs_realSign_le_one _
  have hΔ_meas :
      MeasurableSet {x : Fin (2 * m) → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x} := by
    simpa using measurableSet_strictMono_pi (N := 2 * m) hs 1
  have hsimplex_eq :
      ((2 * m).factorial : ℝ)⁻¹ *
          ∫ x in Set.univ.pi (fun _ : Fin (2 * m) ↦ s), F x ∂volume =
        ∫ x in {x : Fin (2 * m) → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x},
          (Matrix.of fun i j ↦ f i (x j)).det ∂volume := by
    rw [← setIntegral_strictMono_eq_div_factorial hs hF_int hF_symm]
    refine MeasureTheory.setIntegral_congr_fun hΔ_meas fun x hx ↦ ?_
    dsimp only [F]
    have h1 : ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, realSign (x j - x i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
        realSign_of_pos (sub_pos.mpr (hx.2 (Finset.mem_Ioi.mp hj)))
    rw [h1, mul_one]
  let eEO := evenOddEquiv m
  let eProd := evenOddProdEquiv m
  have heProd_mp := measurePreserving_evenOddProdEquiv m
  let interleave : (Fin m → ℝ) × (Fin m → ℝ) → (Fin (2 * m) → ℝ) := fun p k ↦
    if k.val % 2 = 0 then p.1 ⟨k.val / 2, by omega⟩ else p.2 ⟨k.val / 2, by omega⟩
  have heProd_symm (p : (Fin m → ℝ) × (Fin m → ℝ)) : eProd.symm p = interleave p :=
    funext (evenOddProdEquiv_symm_apply m p)
  let Δm : Set (Fin m → ℝ) := {y : Fin m → ℝ | (∀ r, y r ∈ s) ∧ StrictMono y}
  have hΔm_meas : MeasurableSet Δm := by
    have h := measurableSet_strictMono_pi (N := m) hs 1
    simpa only [Equiv.Perm.coe_one, Function.comp_id] using h
  let I_r : (Fin m → ℝ) → Fin m → Set ℝ := fun y r ↦
    if r.val = 0 then s ∩ Set.Iio (y r)
    else s ∩ Set.Ioo (y ⟨r.val - 1, by omega⟩) (y r)
  have himg_iff (p : (Fin m → ℝ) × (Fin m → ℝ)) :
      interleave p ∈ {x : Fin (2 * m) → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x} ↔
        p.2 ∈ Δm ∧ p.1 ∈ Set.univ.pi (I_r p.2) := by
    rcases p with ⟨u, y⟩; dsimp only
    have hi_e (r : Fin m) : interleave (u, y) ⟨2 * r.val, by omega⟩ = u r := by
      simp [interleave, show (2 * r.val) % 2 = 0 by omega]
    have hi_o (r : Fin m) : interleave (u, y) ⟨2 * r.val + 1, by omega⟩ = y r := by
      simp [interleave, show (2 * r.val + 1) / 2 = r.val by omega]
    constructor
    · rintro ⟨hmem, hmono⟩; refine ⟨⟨fun r ↦ ?_, fun a b hab ↦ ?_⟩, fun r _ ↦ ?_⟩
      · rw [← hi_o r]; exact hmem ⟨2 * r.val + 1, by omega⟩
      · rw [← hi_o a, ← hi_o b]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
      · have hus : u r ∈ s := by rw [← hi_e r]; exact hmem ⟨2 * r.val, by omega⟩
        have hlt : u r < y r := by
          rw [← hi_e r, ← hi_o r]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
        dsimp only [I_r]; split_ifs with h0
        · exact ⟨hus, hlt⟩
        · refine ⟨hus, ?_, hlt⟩
          rw [← hi_o ⟨r.val - 1, by omega⟩, ← hi_e r]
          exact hmono (Fin.mk_lt_mk.mpr (by dsimp; omega))
    · rintro ⟨⟨hy_s, hy_m⟩, hu_m⟩
      have hu_lt (r : Fin m) : u r < y r := by
        have h := hu_m r (Set.mem_univ r); dsimp only [I_r] at h; split_ifs at h
        · exact h.2
        · exact h.2.2
      have hy_u (r : Fin m) (hr : 0 < r.val) : y ⟨r.val - 1, by omega⟩ < u r := by
        have h := hu_m r (Set.mem_univ r); dsimp only [I_r] at h; split_ifs at h with h0
        · omega
        · exact h.2.1
      refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
      · dsimp only [interleave]; split_ifs
        · have h := hu_m ⟨k.val / 2, by omega⟩ (Set.mem_univ _); dsimp only [I_r] at h
          split_ifs at h <;> exact h.1
        · exact hy_s _
      · dsimp only [interleave]; have hab' : a.val < b.val := hab
        by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;>
          simp only [ha, hb, ite_true, ite_false]
        · have hlt1 : a.val / 2 < b.val / 2 := by omega
          have hle : (⟨a.val / 2, by omega⟩ : Fin m) ≤ ⟨b.val / 2 - 1, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          have hstep := hy_u ⟨b.val / 2, by omega⟩ (by dsimp; omega)
          exact (hu_lt _).trans ((hy_m.monotone hle).trans_lt hstep)
        · exact (hu_lt _).trans_le (hy_m.monotone (Fin.mk_le_mk.mpr (by omega)))
        · have hlt1 : a.val / 2 < b.val / 2 := by omega
          have hle : (⟨a.val / 2, by omega⟩ : Fin m) ≤ ⟨b.val / 2 - 1, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          have hstep := hy_u ⟨b.val / 2, by omega⟩ (by dsimp; omega)
          exact (hy_m.monotone hle).trans_lt hstep
        · exact hy_m (Fin.mk_lt_mk.mpr (by omega))
  let G : Fin (2 * m) → ℝ → ℝ := fun i y ↦ ∫ t in s ∩ Set.Iio y, f i t ∂volume
  let H : (Fin m → ℝ) → ℝ := fun y ↦
    (Matrix.of fun (i j : Fin (2 * m)) ↦
      if j.val % 2 = 0 then G i (y ⟨j.val / 2, by omega⟩)
      else f i (y ⟨j.val / 2, by omega⟩)).det
  have hfubini :
      ∫ x in {x : Fin (2 * m) → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x},
          (Matrix.of fun i j ↦ f i (x j)).det ∂volume = ∫ y in Δm, H y ∂volume := by
    let Δ2m := {x : Fin (2 * m) → ℝ | (∀ i, x i ∈ s) ∧ StrictMono x}
    rw [← MeasureTheory.integral_indicator hΔ_meas, ← heProd_mp.symm.integral_comp']
    have hint_prod : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        Δ2m.indicator (fun x : Fin (2 * m) → ℝ ↦ (Matrix.of fun i j ↦ f i (x j)).det)
          (eProd.symm p)) (volume.prod volume) :=
      (heProd_mp.symm.integrable_comp_emb eProd.symm.measurableEmbedding).mpr
        ((MeasureTheory.integrable_indicator_iff hΔ_meas).mpr
          (hdet_int.mono_set fun x hx i _ ↦ hx.1 i))
    rw [MeasureTheory.integral_prod_symm _ hint_prod,
      ← MeasureTheory.integral_indicator hΔm_meas]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Δm
    · rw [Set.indicator_of_mem hy]
      have hind (u : Fin m → ℝ) :
          Δ2m.indicator (fun x : Fin (2 * m) → ℝ ↦ (Matrix.of fun i j ↦ f i (x j)).det)
            (eProd.symm (u, y)) =
          (Set.univ.pi (I_r y)).indicator
            (fun u ↦ (Matrix.of fun i j ↦ f i (interleave (u, y) j)).det) u := by
        rw [heProd_symm]; by_cases hu : u ∈ Set.univ.pi (I_r y)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((himg_iff (u, y)).mpr ⟨hy, hu⟩)]
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (fun h ↦ hu ((himg_iff (u, y)).mp h).2)]
      simp_rw [hind]
      have hIm (r : Fin m) : MeasurableSet (I_r y r) := by
        dsimp only [I_r]; split_ifs
        · exact hs.inter measurableSet_Iio
        · exact hs.inter measurableSet_Ioo
      rw [MeasureTheory.integral_indicator (MeasurableSet.univ_pi hIm)]
      have hexp (u : Fin m → ℝ) :
          (Matrix.of fun i j ↦ f i (interleave (u, y) j)).det =
            ∑ σ : Equiv.Perm (Fin (2 * m)),
              ((Equiv.Perm.sign σ : ℝ) *
                  ∏ r : Fin m, f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) *
                ∏ r : Fin m, f (σ ⟨2 * r.val, by omega⟩) (u r) := by
        rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, mul_assoc]; congr 1
        rw [← Equiv.prod_comp eEO.symm, Fintype.prod_sum_type]
        simp only [eEO, evenOddEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
          Matrix.of_apply, interleave,
          show ∀ r : Fin m, (2 * r.val) % 2 = 0 from fun _ ↦ by omega,
          show ∀ r : Fin m, (2 * r.val) / 2 = r.val from fun _ ↦ by omega,
          show ∀ r : Fin m, (2 * r.val + 1) % 2 ≠ 0 from fun _ ↦ by omega,
          show ∀ r : Fin m, (2 * r.val + 1) / 2 = r.val from fun _ ↦ by omega,
          ite_true, ite_false, Fin.eta]; ring
      have hIsub (r : Fin m) : I_r y r ⊆ s := by
        dsimp only [I_r]; split_ifs <;> exact Set.inter_subset_left
      simp_rw [hexp]
      rw [MeasureTheory.integral_finsetSum _ fun σ _ ↦ by
        rw [volume_restrict_pi_box]
        exact (Integrable.fintype_prod fun r ↦ (hf _).mono_set (hIsub r)).const_mul _]
      have hval (σ : Equiv.Perm (Fin (2 * m))) :
          ∫ u in Set.univ.pi (I_r y),
              ((Equiv.Perm.sign σ : ℝ) *
                  ∏ r : Fin m, f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) *
                ∏ r : Fin m, f (σ ⟨2 * r.val, by omega⟩) (u r) ∂volume =
            (Equiv.Perm.sign σ : ℝ) *
              (∏ r : Fin m, ∫ t in I_r y r, f (σ ⟨2 * r.val, by omega⟩) t ∂volume) *
              (∏ r : Fin m, f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) := by
        rw [MeasureTheory.integral_const_mul, volume_restrict_pi_box,
          MeasureTheory.integral_fintype_prod_eq_prod]; ring
      simp_rw [hval]
      have hG_diff (i : Fin (2 * m)) (r : Fin m) :
          ∫ t in I_r y r, f i t ∂volume =
            if r.val = 0 then G i (y r)
            else G i (y r) - G i (y ⟨r.val - 1, by omega⟩) := by
        dsimp only [I_r]; split_ifs with h0
        · rfl
        · have hlt : y ⟨r.val - 1, by omega⟩ < y r := hy.2 (Fin.mk_lt_mk.mpr (by omega))
          have hdisj : Disjoint (s ∩ Set.Iio (y ⟨r.val - 1, by omega⟩))
              (s ∩ Set.Ico (y ⟨r.val - 1, by omega⟩) (y r)) :=
            Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h2.2.1 h1.2
          have hunion : s ∩ Set.Iio (y r) = (s ∩ Set.Iio (y ⟨r.val - 1, by omega⟩)) ∪
              (s ∩ Set.Ico (y ⟨r.val - 1, by omega⟩) (y r)) := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_Ico]
            exact ⟨fun ⟨hts, htr⟩ ↦ (lt_or_ge t _).elim (fun h ↦ Or.inl ⟨hts, h⟩)
              (fun h ↦ Or.inr ⟨hts, h, htr⟩),
              fun h ↦ h.elim (fun ⟨hts, h1⟩ ↦ ⟨hts, h1.trans hlt⟩)
                (fun ⟨hts, _, h2⟩ ↦ ⟨hts, h2⟩)⟩
          have hae : (s ∩ Set.Ioo (y ⟨r.val - 1, by omega⟩) (y r)) =ᵐ[volume]
              (s ∩ Set.Ico (y ⟨r.val - 1, by omega⟩) (y r)) :=
            MeasureTheory.ae_eq_set.mpr
              ⟨by rw [Set.sdiff_eq_empty.mpr
                  (Set.inter_subset_inter_right s Set.Ioo_subset_Ico_self), measure_empty],
               measure_mono_null (fun t ⟨⟨hts, h1, h2⟩, hnot⟩ ↦
                 (eq_or_lt_of_le h1).elim (fun h ↦ h.symm)
                   (fun h ↦ absurd ⟨hts, h, h2⟩ hnot))
                Real.volume_singleton⟩
          have hadd : G i (y r) = G i (y ⟨r.val - 1, by omega⟩) +
              ∫ t in s ∩ Set.Ico (y ⟨r.val - 1, by omega⟩) (y r), f i t ∂volume := by
            dsimp only [G]
            rw [hunion, MeasureTheory.setIntegral_union hdisj (hs.inter measurableSet_Ico)
              ((hf i).mono_set Set.inter_subset_left) ((hf i).mono_set Set.inter_subset_left)]
          rw [MeasureTheory.setIntegral_congr_set hae]; linarith
      have hdet_pre :
          ∑ σ : Equiv.Perm (Fin (2 * m)),
              (Equiv.Perm.sign σ : ℝ) *
                (∏ r : Fin m, ∫ t in I_r y r, f (σ ⟨2 * r.val, by omega⟩) t ∂volume) *
                (∏ r : Fin m, f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) =
            (Matrix.of fun (i j : Fin (2 * m)) ↦
              if j.val % 2 = 0 then
                if j.val / 2 = 0 then G i (y ⟨j.val / 2, by omega⟩)
                else G i (y ⟨j.val / 2, by omega⟩) - G i (y ⟨j.val / 2 - 1, by omega⟩)
              else f i (y ⟨j.val / 2, by omega⟩)).det := by
        rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, mul_assoc]; congr 1
        rw [← Equiv.prod_comp eEO.symm, Fintype.prod_sum_type]
        simp only [eEO, evenOddEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
          Matrix.of_apply,
          show ∀ r : Fin m, (2 * r.val) % 2 = 0 from fun _ ↦ by omega,
          show ∀ r : Fin m, (2 * r.val) / 2 = r.val from fun _ ↦ by omega,
          show ∀ r : Fin m, (2 * r.val + 1) % 2 ≠ 0 from fun _ ↦ by omega,
          show ∀ r : Fin m, (2 * r.val + 1) / 2 = r.val from fun _ ↦ by omega,
          ite_true, ite_false, Fin.eta]
        congr 1; exact Finset.prod_congr rfl fun r _ ↦ hG_diff _ r
      rw [hdet_pre, det_col_telescope (fun i r ↦ G i (y r)) (fun i r ↦ f i (y r))]
    · rw [Set.indicator_of_notMem hy]
      have hz (u : Fin m → ℝ) :
          Δ2m.indicator (fun x : Fin (2 * m) → ℝ ↦ (Matrix.of fun i j ↦ f i (x j)).det)
            (eProd.symm (u, y)) = 0 := by
        rw [heProd_symm]
        exact Set.indicator_of_notMem (fun h ↦ hy ((himg_iff (u, y)).mp h).1) _
      simp [hz]
  have hH_symm : ∀ τ : Equiv.Perm (Fin m), ∀ y : Fin m → ℝ, H (y ∘ τ) = H y := by
    intro τ y
    let ρ : Equiv.Perm (Fin (2 * m)) := eEO.symm.permCongr (Equiv.Perm.sumCongr τ τ)
    have hρ_sign : Equiv.Perm.sign ρ = 1 := by
      simp only [ρ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      rw [← sq]; exact Int.units_sq (Equiv.Perm.sign τ)
    have hρ_app (j : Fin (2 * m)) :
        (ρ j).val % 2 = j.val % 2 ∧
        (⟨(ρ j).val / 2, by omega⟩ : Fin m) = τ ⟨j.val / 2, by omega⟩ := by
      by_cases hev : j.val % 2 = 0
      · have hval : (ρ j).val = 2 * (τ ⟨j.val / 2, by omega⟩).val := by
          have := congrArg Fin.val
            (show ρ j = ⟨2 * (τ ⟨j.val / 2, by omega⟩).val, by omega⟩ from by
              simp [ρ, Equiv.permCongr_apply, eEO, evenOddEquiv, hev])
          simpa only using this
        exact ⟨by rw [hval]; omega, Fin.ext (by simp only; rw [hval]; omega)⟩
      · have hval : (ρ j).val = 2 * (τ ⟨j.val / 2, by omega⟩).val + 1 := by
          have := congrArg Fin.val
            (show ρ j = ⟨2 * (τ ⟨j.val / 2, by omega⟩).val + 1, by omega⟩ from by
              simp [ρ, Equiv.permCongr_apply, eEO, evenOddEquiv, hev])
          simpa only using this
        exact ⟨by rw [hval]; omega, Fin.ext (by simp only; rw [hval]; omega)⟩
    dsimp only [H, Function.comp_apply]
    have hmat : (Matrix.of fun (i j : Fin (2 * m)) ↦
          if j.val % 2 = 0 then G i (y (τ ⟨j.val / 2, by omega⟩))
          else f i (y (τ ⟨j.val / 2, by omega⟩))) =
        (Matrix.of fun (i j : Fin (2 * m)) ↦
          if j.val % 2 = 0 then G i (y ⟨j.val / 2, by omega⟩)
          else f i (y ⟨j.val / 2, by omega⟩)).submatrix id ρ := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
        (hρ_app j).1, (hρ_app j).2]
    rw [hmat, Matrix.det_permute', hρ_sign, Units.val_one, Int.cast_one, one_mul]
  have hH_exp (y : Fin m → ℝ) :
      H y = ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (G (σ ⟨2 * r.val, by omega⟩) (y r) *
            f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) := by
    dsimp only [H]; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; congr 1
    rw [← Equiv.prod_comp eEO.symm, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [eEO, evenOddEquiv, show (2 * r.val) % 2 = 0 by omega,
      show (2 * r.val + 1) / 2 = r.val by omega]
  have hH_term_int (σ : Equiv.Perm (Fin (2 * m))) :
      IntegrableOn (fun y : Fin m → ℝ ↦
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, (G (σ ⟨2 * r.val, by omega⟩) (y r) *
              f (σ ⟨2 * r.val + 1, by omega⟩) (y r)))
        (Set.univ.pi fun _ : Fin m ↦ s) volume := by
    rw [IntegrableOn, volume_restrict_pi_box]
    exact (Integrable.fintype_prod fun r ↦ integrable_primitive_mul (hf _) (hf _)).const_mul _
  have hH_int : IntegrableOn H (Set.univ.pi fun _ : Fin m ↦ s) volume := by
    have hEq : H = fun y ↦ ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (G (σ ⟨2 * r.val, by omega⟩) (y r) *
            f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) := funext hH_exp
    rw [hEq]; exact MeasureTheory.integrable_finsetSum _ fun σ _ ↦ hH_term_int σ
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun i j ↦ ∫ y in s, G i y * f j y ∂volume
  have hB_skew : (1 / 2 : ℝ) • (B - Bᵀ) = skewGram s f := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, B,
      Matrix.of_apply, skewGram_def, smul_eq_mul]
    congr 1
    have hlt_int (a b : Fin (2 * m)) :
        Integrable (fun p : ℝ × ℝ ↦ (if p.1 < p.2 then (1 : ℝ) else 0) * f a p.1 * f b p.2)
          ((volume.restrict s).prod (volume.restrict s)) :=
      integrable_bounded_mul_prod
        (measurable_const.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const)
        (fun p ↦ by split_ifs <;> norm_num) (hf a) (hf b)
    have hgt_int (a b : Fin (2 * m)) :
        Integrable (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (1 : ℝ) else 0) * f a p.1 * f b p.2)
          ((volume.restrict s).prod (volume.restrict s)) :=
      integrable_bounded_mul_prod
        (measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const)
        (fun p ↦ by split_ifs <;> norm_num) (hf a) (hf b)
    have hB_eq (a b : Fin (2 * m)) :
        ∫ y in s, G a y * f b y ∂volume =
          ∫ x in s, ∫ y in s,
            (if x < y then (1 : ℝ) else 0) * f a x * f b y ∂volume ∂volume := by
      rw [MeasureTheory.integral_integral_swap (hlt_int a b)]
      refine MeasureTheory.setIntegral_congr_fun hs fun y _ ↦ ?_
      dsimp only [G]
      rw [← MeasureTheory.integral_mul_const,
        show ∫ x in s ∩ Set.Iio y, f a x * f b y ∂volume =
          ∫ x in Set.Iio y, f a x * f b y ∂(volume.restrict s) from by
            rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm],
        ← MeasureTheory.integral_indicator measurableSet_Iio]
      refine MeasureTheory.setIntegral_congr_fun hs fun x _ ↦ ?_
      by_cases h : x < y <;> simp [h]
    rw [hB_eq i j, hB_eq j i]
    have hswap_ji :
        ∫ x in s, ∫ y in s,
            (if x < y then (1 : ℝ) else 0) * f j x * f i y ∂volume ∂volume =
          ∫ x in s, ∫ y in s,
            (if y < x then (1 : ℝ) else 0) * f i x * f j y ∂volume ∂volume := by
      rw [MeasureTheory.integral_integral_swap (hlt_int j i)]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦
        MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ by ring))
    rw [hswap_ji, ← MeasureTheory.integral_sub (hlt_int i j).integral_prod_left
      (hgt_int i j).integral_prod_left]
    refine MeasureTheory.setIntegral_congr_fun hs fun x _ ↦ ?_
    have h1 := integrableOn_ite_mul (p := fun y ↦ x < y) measurableSet_Ioi (f i x) (hf j)
    have h2 := integrableOn_ite_mul (p := fun y ↦ y < x) measurableSet_Iio (f i x) (hf j)
    dsimp only; rw [← MeasureTheory.integral_sub h1 h2]
    refine MeasureTheory.setIntegral_congr_fun hs fun y _ ↦ ?_
    rw [realSign_def]; rcases lt_trichotomy x y with h | rfl | h
    · simp [h, sub_pos.mpr h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le, sub_neg.mpr h]
  have hfinal : ∫ y in Δm, H y ∂volume = (2 : ℝ) ^ m * pfaffian (skewGram s f) := by
    rw [setIntegral_strictMono_eq_div_factorial hs hH_int hH_symm]
    simp_rw [hH_exp]
    rw [MeasureTheory.integral_finsetSum _ fun σ _ ↦ hH_term_int σ]
    have hprod_y (σ : Equiv.Perm (Fin (2 * m))) :
        ∫ y in Set.univ.pi (fun _ : Fin m ↦ s),
            (Equiv.Perm.sign σ : ℝ) *
              ∏ r : Fin m, (G (σ ⟨2 * r.val, by omega⟩) (y r) *
                f (σ ⟨2 * r.val + 1, by omega⟩) (y r)) ∂volume =
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
      rw [MeasureTheory.integral_const_mul, volume_restrict_pi_box]
      congr 1
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun (r : Fin m) (y : ℝ) ↦
          G (σ ⟨2 * r.val, by omega⟩) y * f (σ ⟨2 * r.val + 1, by omega⟩) y)
    simp_rw [hprod_y, sum_perm_prod_eq_sum_perm_skew B, hB_skew, pfaffian_def]
    have hp1 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hp2 : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
    field_simp [hp1, hp2]
  have hmul : ((2 : ℝ) ^ m * ((2 * m).factorial : ℝ))⁻¹ =
      ((2 : ℝ) ^ m)⁻¹ * ((2 * m).factorial : ℝ)⁻¹ := mul_inv _ _
  rw [hmul, mul_assoc, hsimplex_eq, hfubini, hfinal, inv_mul_cancel_left₀ (by positivity)]

/-- **Squared de Bruijn Pfaffian identity**: for any measurable set `s ⊆ ℝ` and integrable
`f : Fin (2 * m) → ℝ → ℝ` on `s`,
`((2^m * (2m)!)⁻¹ * ∫_{s^{2m}} det(f_i(x_j)) ∏_{i<j} sgn(x_j - x_i))² = det(skewGram s f)`. -/
theorem debruijn_sq_integral_eq_det {m : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {f : Fin (2 * m) → ℝ → ℝ} (hf : ∀ i : Fin (2 * m), IntegrableOn (f i) s volume) :
    (((2 : ℝ) ^ m * ((2 * m).factorial : ℝ))⁻¹ *
        ∫ x in Set.univ.pi (fun _ : Fin (2 * m) ↦ s),
          (Matrix.of fun i j ↦ f i (x j)).det *
            (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume) ^ 2 =
      (skewGram s f).det := by
  rw [debruijn_integral_eq_pfaffian hs hf, pfaffian_sq_eq_det (skewGram_transpose hf)]

/-- **Squared de Bruijn identity without the `2^m` normalization**:
`((1 / (2m)!) * ∫_{s^{2m}} det(f_i(x_j)) ∏_{i<j} sgn(x_j - x_i))² = 4^m * det(skewGram s f)`. -/
theorem debruijn_sq_integral_eq_four_pow_mul_det {m : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {f : Fin (2 * m) → ℝ → ℝ} (hf : ∀ i : Fin (2 * m), IntegrableOn (f i) s volume) :
    (((1 / ((2 * m).factorial : ℝ)) *
        ∫ x in Set.univ.pi (fun _ : Fin (2 * m) ↦ s),
          (Matrix.of fun i j ↦ f i (x j)).det *
            (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume)) ^ 2 =
      (4 : ℝ) ^ m * (skewGram s f).det := by
  have h := debruijn_sq_integral_eq_det hs hf
  rw [← h]
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [h4, mul_inv, one_div]; field_simp [h2]

end ProbabilityTheory

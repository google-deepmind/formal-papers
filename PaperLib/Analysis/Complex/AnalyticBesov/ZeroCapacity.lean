/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import PaperLib.Analysis.Complex.AnalyticBesov.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Dynamics.Complex.BlaschkeProduct

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Zero-Set Capacity in $\mathcal{B}^0_{p,q}(\mathbb{D})$ and Blaschke Division

Develops multiplicity-accurate zero vanishing on `Metric.ball (0 : ℂ) 1`, finite Blaschke products
and holomorphic/Hardy $H^1$ Blaschke division, analytic Besov zero capacities
`Complex.analyticBesovCapFinite` and `Complex.analyticBesovCapSeq`, and Montel/Fatou continuity
of zero capacities (both fixed-exponent convergence `N → ∞` and uniform lower semicontinuity
along the diagonal `p ∈ [1, pMax]`).

## Main declarations

* `Complex.VanishesOnFinite`, `Complex.VanishesOnSeq`: multiplicity-accurate zero vanishing on
  finite tuples and infinite sequences in `Metric.ball (0 : ℂ) 1`, with congruence, linearity,
  radial dilation, embedding/prefix monotonicity, and local uniform limit closure.
* `Complex.finiteBlaschkeProd`, `Complex.exists_eq_finiteBlaschkeProd_mul`,
  `Complex.exists_eq_finiteBlaschkeProd_mul_of_one_lt`,
  `Complex.integral_mul_star_finiteBlaschkeProd_eq`,
  `Complex.exists_diskHardyOne_eq_blaschkeSeqMap_mul`: finite Blaschke products for `Fin N → ℂ`,
  finite Blaschke division via `dslope` and `analyticOrderAt`, circle-pairing evaluation, and
  infinite Blaschke division in `DiskHardySpace 1`.
* `Complex.finiteBlaschkeBesov`, `Complex.analyticBesovCapFinite`,
  `Complex.analyticBesovCapSeq`: Besov zero capacities with lower bound `1`, Blaschke upper
  bound `analyticBesovCapFinite_le_blaschke_div_prod`, embedding/prefix monotonicity, and
  positive/negative witnesses.
* `Complex.tendsto_analyticBesovCapFinite_eq_seq`,
  `Complex.eventually_le_analyticBesovCapFinite_diag_uniform`: Montel continuity as `N → ∞`
  and uniform diagonal continuity on compact intervals `[1, pMax]`.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Section 1: Multiplicity-Accurate Zero Vanishing -/

section Vanishing

/-- Multiplicity-accurate vanishing of `f : ℂ → ℂ` on a finite tuple `σ : Fin N → ℂ` in
`Metric.ball (0 : ℂ) 1`: at every `w ∈ ball 0 1`, `iteratedDeriv k f w = 0` for all `k` below
the multiplicity of `w` in `σ`. -/
def VanishesOnFinite {N : ℕ} (σ : Fin N → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ w ∈ ball (0 : ℂ) 1,
    ∀ k < (by classical exact (Finset.univ.filter (fun i : Fin N ↦ σ i = w)).card),
      iteratedDeriv k f w = 0

/-- Definitional unfolding of `Complex.VanishesOnFinite`. -/
theorem vanishesOnFinite_def {N : ℕ} (σ : Fin N → ℂ) (f : ℂ → ℂ) :
    VanishesOnFinite σ f =
      (∀ w ∈ ball (0 : ℂ) 1,
        ∀ k < (by classical exact (Finset.univ.filter (fun i : Fin N ↦ σ i = w)).card),
          iteratedDeriv k f w = 0) :=
  rfl

/-- Characterization of `Complex.VanishesOnFinite`. -/
@[simp, grind =]
theorem vanishesOnFinite_iff {N : ℕ} (σ : Fin N → ℂ) (f : ℂ → ℂ) :
    VanishesOnFinite σ f ↔
      ∀ w ∈ ball (0 : ℂ) 1,
        ∀ k < (by classical exact (Finset.univ.filter (fun i : Fin N ↦ σ i = w)).card),
          iteratedDeriv k f w = 0 :=
  Iff.rfl

/-- Every function vanishes on the empty tuple `Fin.elim0`. -/
theorem vanishesOnFinite_zero (f : ℂ → ℂ) : VanishesOnFinite (Fin.elim0 : Fin 0 → ℂ) f :=
  fun _ _ _ hk ↦ by simp at hk

/-- Congruence of `VanishesOnFinite` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem VanishesOnFinite.congr {N : ℕ} {σ : Fin N → ℂ} {f g : ℂ → ℂ}
    (hf : VanishesOnFinite σ f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    VanishesOnFinite σ g := fun w hw k hk ↦ by
  rw [← (eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw, fun _ h ↦ heq h⟩).iteratedDeriv_eq k]
  exact hf w hw k hk

/-- Scalar multiplication preserves `VanishesOnFinite`. -/
theorem VanishesOnFinite.const_mul {N : ℕ} {σ : Fin N → ℂ} {f : ℂ → ℂ}
    (hf : VanishesOnFinite σ f) (c : ℂ) : VanishesOnFinite σ (fun z ↦ c * f z) :=
  fun w hw k hk ↦ by rw [iteratedDeriv_const_mul_field, hf w hw k hk, mul_zero]

/-- Addition preserves `VanishesOnFinite` for holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem VanishesOnFinite.add {N : ℕ} {σ : Fin N → ℂ} {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf : VanishesOnFinite σ f) (hg : VanishesOnFinite σ g) :
    VanishesOnFinite σ (fun z ↦ f z + g z) := fun w hw k hk ↦ by
  change iteratedDeriv k (f + g) w = 0
  rw [iteratedDeriv_add (((hf_diff.analyticOnNhd isOpen_ball) w hw).contDiffAt.of_le le_top)
    (((hg_diff.analyticOnNhd isOpen_ball) w hw).contDiffAt.of_le le_top),
    hf w hw k hk, hg w hw k hk, add_zero]

private lemma iteratedDeriv_comp_const_mul_of_mem_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (fun z ↦ f (c * z)) w = c ^ k * iteratedDeriv k f (c * w) := by
  have hc_mem : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → c * z ∈ ball (0 : ℂ) 1 := fun {z} hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg z)).trans_lt
      (by simpa using mem_ball_zero_iff.mp hz)
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, (eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw, fun _ hz ↦ ih hz⟩).deriv_eq,
      deriv_const_mul_field]
    have hdk_at : DifferentiableAt ℂ (iteratedDeriv k f) (c * w) := by
      rw [iteratedDeriv_eq_iterate]
      exact (((hf.analyticOnNhd isOpen_ball).iterated_deriv k) _ (hc_mem hw)).differentiableAt
    simpa [Function.comp_def, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (c ^ k * ·) (hdk_at.hasDerivAt.comp w ((hasDerivAt_id w).const_mul c)).deriv

/-- Radial dilation scales zeros by `(r : ℂ)⁻¹` when `0 < r ≤ 1`. -/
theorem VanishesOnFinite.radDil {N : ℕ} {σ : Fin N → ℂ} {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf : VanishesOnFinite σ f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    VanishesOnFinite (fun i ↦ (r : ℂ)⁻¹ * σ i) (fun z ↦ f ((r : ℂ) * z)) := by
  classical
  intro w hw k hk
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hrc : ‖(r : ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg hr0.le]; exact hr1
  have hrw : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
    nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hcard : (Finset.univ.filter (fun i : Fin N ↦ (r : ℂ)⁻¹ * σ i = w)).card =
      (Finset.univ.filter (fun i : Fin N ↦ σ i = (r : ℂ) * w)).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul],
      fun h ↦ by rw [h, ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]⟩
  rw [iteratedDeriv_comp_const_mul_of_mem_ball hf_diff hrc k hw,
    hf ((r : ℂ) * w) hrw k (hcard ▸ hk), mul_zero]

/-- Pullback of `VanishesOnFinite` along an embedding `Fin M ↪ Fin N`. -/
theorem VanishesOnFinite.comp_embedding {M N : ℕ} {σ : Fin N → ℂ} {f : ℂ → ℂ}
    (hf : VanishesOnFinite σ f) (ι : Fin M ↪ Fin N) :
    VanishesOnFinite (σ ∘ ι) f := by
  classical
  intro w hw k hk
  refine hf w hw k (hk.trans_le (Finset.card_le_card_of_injOn ι
    (fun j hj ↦ Finset.mem_coe.mpr <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ ι.injective h)))

/-- Prefix monotonicity of `VanishesOnFinite` for sequences `ℕ → ℂ`. -/
theorem VanishesOnFinite.mono_prefix {σ : ℕ → ℂ} {f : ℂ → ℂ} {M N : ℕ} (hMN : M ≤ N)
    (hf : VanishesOnFinite (fun i : Fin N ↦ σ i) f) :
    VanishesOnFinite (fun i : Fin M ↦ σ i) f :=
  hf.comp_embedding (Fin.castLEEmb hMN)

/-- Analytic-order characterization of `VanishesOnFinite` for holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem vanishesOnFinite_iff_natCast_le_analyticOrderAt {N : ℕ} {σ : Fin N → ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    VanishesOnFinite σ f ↔
      ∀ w ∈ ball (0 : ℂ) 1,
        ((by classical exact (Finset.univ.filter (fun i : Fin N ↦ σ i = w)).card : ℕ) : ℕ∞) ≤
          analyticOrderAt f w :=
  ⟨fun h w hw ↦ (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((hf.analyticOnNhd isOpen_ball) w hw)).mpr (h w hw),
   fun h w hw ↦ (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((hf.analyticOnNhd isOpen_ball) w hw)).mp (h w hw)⟩

/-- Locally uniform convergence of holomorphic functions on an open set implies locally uniform
convergence of all iterated derivatives. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι}
    {u : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ∀ᶠ n in φ, DifferentiableOn ℂ (u n) U)
    (hloc : TendstoLocallyUniformlyOn u g φ U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (u n)) (iteratedDeriv k g) φ U := by
  induction k generalizing u g with
  | zero => simpa using hloc
  | succ k ih =>
    simpa [Function.comp_def, iteratedDeriv_succ'] using
      ih (hu.mono fun _ hn ↦ hn.deriv hU) (hloc.deriv hu hU)

/-- Closure of `VanishesOnFinite` under locally uniform limits of holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem vanishesOnFinite_of_tendstoLocallyUniformlyOn {N : ℕ} {σ : Fin N → ℂ}
    {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_diff : ∀ n, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1))
    (hloc : TendstoLocallyUniformlyOn u g atTop (ball (0 : ℂ) 1))
    (hvan : ∀ᶠ n in atTop, VanishesOnFinite σ (u n)) :
    VanishesOnFinite σ g := fun w hw k hk ↦
  tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball
      (Eventually.of_forall hu_diff) hloc k).tendsto_at hw)
    (tendsto_const_nhds.congr' (hvan.mono fun _ hn ↦ (hn w hw k hk).symm))

/-- Multiplicity-accurate vanishing of `f : ℂ → ℂ` on a sequence `σ : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1`, defined via finite prefixes. -/
def VanishesOnSeq (σ : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ N : ℕ, VanishesOnFinite (fun i : Fin N ↦ σ i) f

/-- Definitional unfolding of `Complex.VanishesOnSeq`. -/
theorem vanishesOnSeq_def (σ : ℕ → ℂ) (f : ℂ → ℂ) :
    VanishesOnSeq σ f = (∀ N : ℕ, VanishesOnFinite (fun i : Fin N ↦ σ i) f) := rfl

/-- Characterization of `Complex.VanishesOnSeq`. -/
@[simp, grind =]
theorem vanishesOnSeq_iff (σ : ℕ → ℂ) (f : ℂ → ℂ) :
    VanishesOnSeq σ f ↔ ∀ N : ℕ, VanishesOnFinite (fun i : Fin N ↦ σ i) f := Iff.rfl

/-- Prefix specialization of `Complex.VanishesOnSeq`. -/
theorem VanishesOnSeq.vanishesOnFinite {σ : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : VanishesOnSeq σ f) (N : ℕ) : VanishesOnFinite (fun i : Fin N ↦ σ i) f := hf N

/-- Congruence of `VanishesOnSeq` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem VanishesOnSeq.congr {σ : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf : VanishesOnSeq σ f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    VanishesOnSeq σ g := fun N ↦ (hf N).congr heq

/-- Scalar multiplication preserves `VanishesOnSeq`. -/
theorem VanishesOnSeq.const_mul {σ : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : VanishesOnSeq σ f) (c : ℂ) : VanishesOnSeq σ (fun z ↦ c * f z) :=
  fun N ↦ (hf N).const_mul c

/-- Addition preserves `VanishesOnSeq` for holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem VanishesOnSeq.add {σ : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf : VanishesOnSeq σ f) (hg : VanishesOnSeq σ g) :
    VanishesOnSeq σ (fun z ↦ f z + g z) := fun N ↦ (hf N).add hf_diff hg_diff (hg N)

/-- Equivalence of `VanishesOnSeq` with multiplicity vanishing on arbitrary finite index subsets
`S : Finset ℕ`. -/
theorem vanishesOnSeq_iff_finset (σ : ℕ → ℂ) (f : ℂ → ℂ) :
    VanishesOnSeq σ f ↔
      ∀ w ∈ ball (0 : ℂ) 1, ∀ S : Finset ℕ, (∀ n ∈ S, σ n = w) →
        ∀ k < S.card, iteratedDeriv k f w = 0 := by
  classical
  refine ⟨fun h w hw S hS k hk ↦ ?_, fun h N w hw k hk ↦ ?_⟩
  · obtain ⟨N, hSN⟩ := S.exists_nat_subset_range
    have hNpos : 0 < N := by
      obtain ⟨n, hn⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
      exact Nat.pos_of_ne_zero fun h0 ↦ by have := Finset.mem_range.mp (hSN hn); omega
    let g : ℕ → Fin N := fun n ↦ if hn : n < N then ⟨n, hn⟩ else ⟨0, hNpos⟩
    refine h N w hw k (hk.trans_le (Finset.card_le_card_of_injOn g
      (fun n hn ↦ by simp [g, Finset.mem_range.mp (hSN hn), hS n hn])
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        simp only [g, Finset.mem_range.mp (hSN hn₁), Finset.mem_range.mp (hSN hn₂),
          ↓reduceDIte, Fin.mk.injEq] at heq; exact heq)))
  · let S := (Finset.univ.filter (fun i : Fin N ↦ σ i = w)).image Fin.val
    refine h w hw S (fun n hn ↦ by
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
      k (Finset.card_image_of_injective _ Fin.val_injective ▸ hk)

/-- Exact multiplicity equivalence for `VanishesOnSeq` when every point of `Metric.ball (0 : ℂ) 1`
occurs only finitely often in `σ`. -/
theorem vanishesOnSeq_iff_finite_fiber {σ : ℕ → ℂ} {f : ℂ → ℂ}
    (hfin : ∀ w ∈ ball (0 : ℂ) 1, ({n : ℕ | σ n = w}).Finite) :
    VanishesOnSeq σ f ↔
      ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
        ∀ k < (hfin w hw).toFinset.card, iteratedDeriv k f w = 0 := by
  rw [vanishesOnSeq_iff_finset]
  exact ⟨fun h w hw k hk ↦ h w hw (hfin w hw).toFinset
      (fun n hn ↦ (hfin w hw).mem_toFinset.mp hn) k hk,
    fun h w hw S hS k hk ↦ h w hw k (hk.trans_le <|
      Finset.card_le_card fun n hn ↦ (hfin w hw).mem_toFinset.mpr (hS n hn))⟩

/-- Closure of `VanishesOnSeq` under locally uniform limits when `u k` vanishes on `N k` zeros
with `N k → ∞`. -/
theorem vanishesOnSeq_of_tendstoLocallyUniformlyOn {σ : ℕ → ℂ} {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_diff : ∀ k, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hloc : TendstoLocallyUniformlyOn u g atTop (ball (0 : ℂ) 1))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hvan : ∀ k, VanishesOnFinite (fun i : Fin (N k) ↦ σ i) (u k)) :
    VanishesOnSeq σ g := fun M ↦
  vanishesOnFinite_of_tendstoLocallyUniformlyOn hu_diff hloc
    ((hN.eventually_ge_atTop M).mono fun _ hk ↦ (hvan _).mono_prefix hk)

end Vanishing

/-! ### Section 2: Finite Blaschke Products and Blaschke Division -/

section BlaschkeDivision

/-- The normalized finite Blaschke product associated to a finite tuple `σ : Fin N → ℂ`,
defined as `blaschkeProduct 1 (Multiset.ofList (List.ofFn σ))`. -/
def finiteBlaschkeProd {N : ℕ} (σ : Fin N → ℂ) : ℂ → ℂ :=
  blaschkeProduct 1 (Multiset.ofList (List.ofFn σ))

/-- Definitional unfolding of `Complex.finiteBlaschkeProd`. -/
theorem finiteBlaschkeProd_def {N : ℕ} (σ : Fin N → ℂ) :
    finiteBlaschkeProd σ = blaschkeProduct 1 (Multiset.ofList (List.ofFn σ)) :=
  rfl

/-- Pointwise product formula for `Complex.finiteBlaschkeProd`. -/
@[simp, grind =]
theorem finiteBlaschkeProd_apply {N : ℕ} (σ : Fin N → ℂ) (z : ℂ) :
    finiteBlaschkeProd σ z = ∏ i : Fin N, blaschkeFactor (σ i) z := by
  rw [finiteBlaschkeProd_def, blaschkeProduct_def, Circle.coe_one, one_mul,
    Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Value of `Complex.finiteBlaschkeProd σ` at `0`. -/
theorem finiteBlaschkeProd_zero {N : ℕ} (σ : Fin N → ℂ) :
    finiteBlaschkeProd σ 0 = (-1 : ℂ) ^ N * ∏ i : Fin N, σ i := by
  rw [finiteBlaschkeProd_apply]
  simp_rw [blaschkeFactor_apply_zero, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- Modulus of `Complex.finiteBlaschkeProd σ` at `0`. -/
theorem norm_finiteBlaschkeProd_zero {N : ℕ} (σ : Fin N → ℂ) :
    ‖finiteBlaschkeProd σ 0‖ = ∏ i : Fin N, ‖σ i‖ := by
  rw [finiteBlaschkeProd_zero, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]

private lemma isUnitDiscBlaschkeZeros_ofFn {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    IsUnitDiscBlaschkeZeros (Multiset.ofList (List.ofFn σ)) := by
  intro a ha
  rw [Multiset.mem_coe, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  exact mem_ball_zero_iff.mp (hσ i)

/-- Analyticity of `finiteBlaschkeProd σ` on neighborhoods of `Metric.closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_finiteBlaschkeProd_closedBall {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (finiteBlaschkeProd σ) (closedBall (0 : ℂ) 1) :=
  analyticOnNhd_blaschkeProduct_closedBall 1 (isUnitDiscBlaschkeZeros_ofFn hσ)

/-- Complex differentiability of `finiteBlaschkeProd σ` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem differentiableOn_finiteBlaschkeProd_closedBall {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (finiteBlaschkeProd σ) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_finiteBlaschkeProd_closedBall hσ).differentiableOn

/-- Complex differentiability of `finiteBlaschkeProd σ` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_finiteBlaschkeProd_ball {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (finiteBlaschkeProd σ) (ball (0 : ℂ) 1) :=
  (differentiableOn_finiteBlaschkeProd_closedBall hσ).mono ball_subset_closedBall

/-- `finiteBlaschkeProd σ` is unimodular on `Metric.sphere (0 : ℂ) 1`. -/
theorem norm_finiteBlaschkeProd_eq_one {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖finiteBlaschkeProd σ z‖ = 1 :=
  norm_blaschkeProduct_eq_one 1 (isUnitDiscBlaschkeZeros_ofFn hσ) hz

/-- `finiteBlaschkeProd σ` has modulus at most `1` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem norm_finiteBlaschkeProd_le_one {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖finiteBlaschkeProd σ z‖ ≤ 1 := by
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with h | h
  · exact (norm_finiteBlaschkeProd_eq_one hσ (mem_sphere_zero_iff_norm.mpr h)).le
  · exact norm_blaschkeProduct_le_one 1 (isUnitDiscBlaschkeZeros_ofFn hσ) (mem_ball_zero_iff.mpr h)

private lemma analyticOrderAt_blaschkeFactor_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeFactor a) a = 1 := by
  have hden : 1 - starRingEnd ℂ a * a ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha
  have han : AnalyticAt ℂ (blaschkeFactor a) a :=
    analyticOnNhd_blaschkeFactor a a fun h ↦ hden (by rw [h, sub_self])
  refine han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (blaschkeFactor_self a) ?_
  have hd : HasDerivAt (blaschkeFactor a) ((1 - starRingEnd ℂ a * a)⁻¹) a := by
    have hdiv := ((hasDerivAt_id a).sub_const a).div
      (by simpa using ((hasDerivAt_id a).const_mul (starRingEnd ℂ a)).const_sub 1) hden
    exact hdiv.congr_deriv (by
      dsimp only [id]; rw [sub_self, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hden])
  rw [hd.deriv]; exact inv_ne_zero hden

/-- `finiteBlaschkeProd σ` vanishes on `σ` with exact multiplicity at every point of
`Metric.ball (0 : ℂ) 1`. -/
theorem vanishesOnFinite_finiteBlaschkeProd {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) : VanishesOnFinite σ (finiteBlaschkeProd σ) := by
  classical
  rw [vanishesOnFinite_iff_natCast_le_analyticOrderAt (differentiableOn_finiteBlaschkeProd_ball hσ)]
  induction N with
  | zero => intro w _; simp
  | succ N ih =>
    intro w hw
    let σ' : Fin N → ℂ := fun i ↦ σ i.castSucc
    let a : ℂ := σ (Fin.last N)
    have hσ' : ∀ i, σ' i ∈ ball (0 : ℂ) 1 := fun i ↦ hσ i.castSucc
    have ha : a ∈ ball (0 : ℂ) 1 := hσ (Fin.last N)
    have hprod_eq : finiteBlaschkeProd σ = fun z ↦ finiteBlaschkeProd σ' z * blaschkeFactor a z :=
      funext fun z ↦ by
        rw [finiteBlaschkeProd_apply, finiteBlaschkeProd_apply, Fin.prod_univ_castSucc]
    have hord_mul : analyticOrderAt (finiteBlaschkeProd σ) w =
        analyticOrderAt (finiteBlaschkeProd σ') w + analyticOrderAt (blaschkeFactor a) w :=
      hprod_eq ▸ analyticOrderAt_mul
        (analyticOnNhd_finiteBlaschkeProd_closedBall hσ' w (ball_subset_closedBall hw))
        (analyticOnNhd_blaschkeFactor a w fun h ↦
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha (by rw [h, sub_self]))
    have hcard_eq : (Finset.univ.filter (fun i : Fin (N + 1) ↦ σ i = w)).card =
        (Finset.univ.filter (fun i : Fin N ↦ σ' i = w)).card + (if a = w then 1 else 0) := by
      simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
    rw [hord_mul, hcard_eq, Nat.cast_add]
    refine add_le_add (ih hσ' w hw) ?_
    split_ifs with haw
    · subst haw; simp [analyticOrderAt_blaschkeFactor_self ha]
    · simp

private lemma exists_eq_finiteBlaschkeProd_mul_aux {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {R : ℝ} (hR : 1 ≤ R)
    (hden : ∀ i, ∀ z ∈ ball (0 : ℂ) R, 1 - starRingEnd ℂ (σ i) * z ≠ 0)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hf_van : VanishesOnFinite σ f) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) R) ∧
      ∀ z ∈ ball (0 : ℂ) R, f z = finiteBlaschkeProd σ z * g z := by
  classical
  induction N generalizing f with
  | zero => exact ⟨f, hf_diff, fun z _ ↦ by simp [finiteBlaschkeProd_apply]⟩
  | succ N ih =>
    let σ' : Fin N → ℂ := fun i ↦ σ i.castSucc
    let a : ℂ := σ (Fin.last N)
    have hσ' : ∀ i, σ' i ∈ ball (0 : ℂ) 1 := fun i ↦ hσ i.castSucc
    have ha : a ∈ ball (0 : ℂ) 1 := hσ (Fin.last N)
    have haR : a ∈ ball (0 : ℂ) R := ball_subset_ball hR ha
    have hfa : f a = 0 := by
      simpa using hf_van a ha 0 (Finset.card_pos.mpr
        ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    let f₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope f a z
    have hf₁_diff : DifferentiableOn ℂ f₁ (ball (0 : ℂ) R) :=
      ((differentiableOn_const 1).sub
        ((differentiableOn_const (starRingEnd ℂ a)).mul differentiableOn_id)).mul
        ((differentiableOn_dslope (isOpen_ball.mem_nhds haR)).mpr hf_diff)
    have hf_eq_fac : ∀ z ∈ ball (0 : ℂ) R, f z = blaschkeFactor a z * f₁ z := fun z hz ↦ by
      have hdsl : (z - a) * dslope f a z = f z := by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero hfa z
      dsimp only [f₁]
      rw [blaschkeFactor_def, div_mul_eq_mul_div, mul_left_comm (z - a),
        mul_div_cancel_left₀ _ (hden (Fin.last N) z hz), hdsl]
    have hf₁_van : VanishesOnFinite σ' f₁ := by
      have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf_diff.mono (ball_subset_ball hR)
      have hf₁_ball : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) := hf₁_diff.mono (ball_subset_ball hR)
      rw [vanishesOnFinite_iff_natCast_le_analyticOrderAt hf₁_ball]
      intro w hw
      have hcard_van := (vanishesOnFinite_iff_natCast_le_analyticOrderAt hf_ball).mp hf_van w hw
      have hwR : w ∈ ball (0 : ℂ) R := ball_subset_ball hR hw
      have han_fac : AnalyticAt ℂ (blaschkeFactor a) w :=
        analyticOnNhd_blaschkeFactor a w fun h ↦ hden (Fin.last N) w hwR (by rw [h, sub_self])
      rw [analyticOrderAt_congr (eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) R, isOpen_ball.mem_nhds hwR, hf_eq_fac⟩)] at hcard_van
      change _ ≤ analyticOrderAt (blaschkeFactor a * f₁) w at hcard_van
      rw [analyticOrderAt_mul han_fac ((hf₁_ball.analyticOnNhd isOpen_ball) w hw)] at hcard_van
      have hcard_split : (Finset.univ.filter (fun i : Fin (N + 1) ↦ σ i = w)).card =
          (Finset.univ.filter (fun i : Fin N ↦ σ' i = w)).card + (if a = w then 1 else 0) := by
        simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
      by_cases haw : a = w
      · subst haw; simp only [↓reduceIte] at hcard_split
        rw [hcard_split, Nat.cast_add, Nat.cast_one,
          analyticOrderAt_blaschkeFactor_self ha] at hcard_van
        cases h1 : analyticOrderAt f₁ a with
        | top => simp
        | coe m => rw [h1] at hcard_van; norm_cast at hcard_van ⊢; omega
      · simp only [haw, ↓reduceIte, add_zero] at hcard_split
        have hfac_zero : analyticOrderAt (blaschkeFactor a) w = 0 := by
          rw [han_fac.analyticOrderAt_eq_zero, blaschkeFactor_def, div_ne_zero_iff]
          exact ⟨sub_ne_zero.mpr (Ne.symm haw), hden (Fin.last N) w hwR⟩
        rw [hfac_zero, zero_add] at hcard_van; exact hcard_split ▸ hcard_van
    obtain ⟨g, hg_diff, hg_eq⟩ := ih σ' hσ' (fun i ↦ hden i.castSucc) hf₁_diff hf₁_van
    refine ⟨g, hg_diff, fun z hz ↦ ?_⟩
    rw [hf_eq_fac z hz, hg_eq z hz, finiteBlaschkeProd_apply, finiteBlaschkeProd_apply,
      Fin.prod_univ_castSucc]; ring

private lemma exists_radius_one_lt_of_forall_mem_ball {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {R : ℝ} (hR : 1 < R) :
    ∃ R' ∈ Set.Ioo (1 : ℝ) R, ∀ i, ∀ z ∈ ball (0 : ℂ) R', 1 - starRingEnd ℂ (σ i) * z ≠ 0 := by
  by_cases hN : N = 0
  · subst hN; exact ⟨(1 + R) / 2, ⟨by linarith, by linarith⟩, fun i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin N ↦ ‖σ i‖) Finset.univ_nonempty
    let M : ℝ := ‖σ i₀‖
    have hM0 : 0 ≤ M := norm_nonneg _
    have hM1 : M < 1 := mem_ball_zero_iff.mp (hσ i₀)
    let R' : ℝ := 1 + min ((R - 1) / 2) ((1 - M) / 2)
    have h1R' : 1 < R' := by
      dsimp only [R']
      linarith [lt_min (by linarith : 0 < (R - 1) / 2) (by linarith : 0 < (1 - M) / 2)]
    have hR'R : R' < R := by dsimp only [R']; linarith [min_le_left ((R - 1) / 2) ((1 - M) / 2)]
    refine ⟨R', ⟨h1R', hR'R⟩, fun i z hz heq ↦ ?_⟩
    have hmul : ‖starRingEnd ℂ (σ i) * z‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
    have hR'_le : R' ≤ 1 + (1 - M) / 2 := by
      dsimp only [R']; linarith [min_le_right ((R - 1) / 2) ((1 - M) / 2)]
    have hprod_lt : ‖starRingEnd ℂ (σ i) * z‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc ‖σ i‖ * ‖z‖ ≤ M * R' :=
            mul_le_mul (hi₀ i (Finset.mem_univ i)) (mem_ball_zero_iff.mp hz).le (norm_nonneg z) hM0
        _ ≤ M * (1 + (1 - M) / 2) := mul_le_mul_of_nonneg_left hR'_le hM0
        _ < 1 := by nlinarith
    linarith

/-- **Finite Blaschke division on the open unit disc**: if `∀ i, σ i ∈ ball (0 : ℂ) 1` and
`f` is holomorphic on `ball (0 : ℂ) 1` with `VanishesOnFinite σ f`, then `f = B_σ * g` for some
holomorphic `g` on `ball (0 : ℂ) 1`. -/
theorem exists_eq_finiteBlaschkeProd_mul {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf_van : VanishesOnFinite σ f) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = finiteBlaschkeProd σ z * g z :=
  exists_eq_finiteBlaschkeProd_mul_aux σ hσ le_rfl
    (fun i _ hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hσ i)) hf_diff hf_van

/-- **Finite Blaschke division on an enlarged disc**: if `∀ i, σ i ∈ ball (0 : ℂ) 1` and `f` is
holomorphic on `ball (0 : ℂ) R` (`1 < R`) with `VanishesOnFinite σ f`, then there exists
`R' ∈ Ioo 1 R` and `g` holomorphic on `ball (0 : ℂ) R'` such that `f = B_σ * g` on
`ball (0 : ℂ) R'`. -/
theorem exists_eq_finiteBlaschkeProd_mul_of_one_lt {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hf_van : VanishesOnFinite σ f) :
    ∃ R' ∈ Set.Ioo (1 : ℝ) R, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) R') ∧
      ∀ z ∈ ball (0 : ℂ) R', f z = finiteBlaschkeProd σ z * g z := by
  obtain ⟨R', hR', hden⟩ := exists_radius_one_lt_of_forall_mem_ball σ hσ hR
  obtain ⟨g, hg_diff, hg_eq⟩ := exists_eq_finiteBlaschkeProd_mul_aux σ hσ hR'.1.le hden
    (hf_diff.mono (ball_subset_ball hR'.2.le)) hf_van
  exact ⟨R', hR', g, hg_diff, hg_eq⟩

private lemma integral_circleChar_eq_circleAverage (g : ℂ → ℂ) :
    ∫ θ : AddCircle (1 : ℝ), g (PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure =
      Real.circleAverage g 0 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add, inv_one, one_smul,
    Real.circleAverage_def]
  have hcomp : ∀ t : ℝ,
      g (PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) =
        g (circleMap 0 1 (2 * Real.pi * t)) := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real, circleMap, zero_add, Complex.ofReal_one, one_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp_rw [hcomp]
  simpa [mul_one, mul_zero] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ g (circleMap 0 1 θ)) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi)
    Real.two_pi_pos.ne'

/-- Boundary-circle pairing against `star (finiteBlaschkeProd σ)` recovers `f 0 / B_σ 0` when
`f` is holomorphic on `ball (0 : ℂ) R` (`1 < R`) and vanishes on `σ` inside `ball 0 1 \ {0}`. -/
theorem integral_mul_star_finiteBlaschkeProd_eq {N : ℕ} {σ : Fin N → ℂ}
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1 \ {0}) {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hf_van : VanishesOnFinite σ f) :
    ∫ θ : AddCircle (1 : ℝ),
        f (PolydiscHardyCore.circleChar θ) *
          star (finiteBlaschkeProd σ (PolydiscHardyCore.circleChar θ))
        ∂PolydiscHardyCore.unitCircleMeasure =
      f 0 / finiteBlaschkeProd σ 0 := by
  have hσ_ball : ∀ i, σ i ∈ ball (0 : ℂ) 1 := fun i ↦ (hσ i).1
  obtain ⟨R', hR', g, hg_diff, hg_eq⟩ :=
    exists_eq_finiteBlaschkeProd_mul_of_one_lt hσ_ball hR hf_diff hf_van
  have hB0_ne : finiteBlaschkeProd σ 0 ≠ 0 := by
    rw [finiteBlaschkeProd_zero]
    exact mul_ne_zero (pow_ne_zero N (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hσ i).2)
  have hg0 : g 0 = f 0 / finiteBlaschkeProd σ 0 := by
    rw [hg_eq 0 (mem_ball_self (zero_lt_one.trans hR'.1)), mul_div_cancel_left₀ _ hB0_ne]
  have hintegrand : ∀ θ : AddCircle (1 : ℝ),
      f (PolydiscHardyCore.circleChar θ) *
          star (finiteBlaschkeProd σ (PolydiscHardyCore.circleChar θ)) =
        g (PolydiscHardyCore.circleChar θ) := fun θ ↦ by
    have hmem_sph : PolydiscHardyCore.circleChar θ ∈ sphere (0 : ℂ) 1 := by simp
    have hmem_ball : PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) R' :=
      mem_ball_zero_iff.mpr (by simpa using hR'.1)
    have hnorm1 : ‖finiteBlaschkeProd σ (PolydiscHardyCore.circleChar θ)‖ = 1 :=
      norm_finiteBlaschkeProd_eq_one hσ_ball hmem_sph
    have hmul_star :
        finiteBlaschkeProd σ (PolydiscHardyCore.circleChar θ) *
            star (finiteBlaschkeProd σ (PolydiscHardyCore.circleChar θ)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
        Complex.ofReal_one]
    rw [hg_eq _ hmem_ball, mul_right_comm, hmul_star, one_mul]
  simp_rw [hintegrand, integral_circleChar_eq_circleAverage]
  have hg_cl : DiffContOnCl ℂ g (ball (0 : ℂ) |(1 : ℝ)|) := by
    simpa only [abs_one] using
      (hg_diff.mono (closedBall_subset_ball hR'.1)).diffContOnCl_ball subset_rfl
  simpa only [hg0] using hg_cl.circleAverage

private noncomputable def factorPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (by
      have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩

private lemma normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor (a z : ℂ) :
    normalizedBlaschkeFactor a z = (factorPhase a : ℂ) * blaschkeFactor a z := by
  by_cases ha0 : a = 0
  · simp [normalizedBlaschkeFactor_def, factorPhase, ha0, blaschkeFactor_def]
  · simp only [normalizedBlaschkeFactor_def, factorPhase, ha0, ↓reduceIte, ↓reduceDIte,
      blaschkeFactor_def]
    ring

private lemma continuousOn_normalizedBlaschkeFactor_closedBall {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousOn (normalizedBlaschkeFactor a) (closedBall (0 : ℂ) 1) := by
  have heq : normalizedBlaschkeFactor a =
      fun z ↦ (factorPhase a : ℂ) * blaschkeFactor a z :=
    funext (normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor a)
  rw [heq]
  exact continuousOn_const.mul
    ((analyticOnNhd_blaschkeProduct_closedBall 1 (isUnitDiscBlaschkeZeros_singleton.mpr
      (mem_ball_zero_iff.mp ha))).continuousOn.congr fun z _ ↦ by simp [blaschkeProduct_singleton])

private lemma norm_normalizedBlaschkeFactor_sub_one_le_of_mem_closedBall {a z : ℂ} {r : ℝ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hr1 : r < 1) (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖normalizedBlaschkeFactor a z - 1‖ ≤ ((1 + r) / (1 - r)) * (1 - ‖a‖) := by
  have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hz_le.trans_lt hr1).le ha
  have hden_ge : 1 - r ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a * z))
    rw [show (1 - starRingEnd ℂ a * z) - (-(starRingEnd ℂ a * z)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le hz_le (norm_nonneg z) zero_le_one]
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z‖ ≤ 1 + r :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  have ha_nn : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha.le
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nn, div_le_iff₀ hden_pos]
  calc (1 - ‖a‖) * ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z‖
      ≤ (1 - ‖a‖) * (1 + r) := mul_le_mul_of_nonneg_left hnum_le ha_nn
    _ = (((1 + r) / (1 - r)) * (1 - ‖a‖)) * (1 - r) := by field_simp [(sub_pos.mpr hr1).ne']
    _ ≤ (((1 + r) / (1 - r)) * (1 - ‖a‖)) * ‖1 - starRingEnd ℂ a * z‖ :=
        mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (div_nonneg (by linarith [norm_nonneg z, hz_le]) (sub_nonneg.mpr hr1.le))
            ha_nn)

private lemma tendstoLocallyUniformlyOn_finsetRange_blaschkeSeqMap {σ : ℕ → ℂ}
    (hσ : IsBlaschkeSeq σ) :
    TendstoLocallyUniformlyOn
      (fun N w ↦ ∏ i ∈ Finset.range N, normalizedBlaschkeFactor (σ i) w)
      (blaschkeSeqMap 1 σ) atTop (ball (0 : ℂ) 1) := by
  have hloc : HasProdLocallyUniformlyOn (fun k w ↦ normalizedBlaschkeFactor (σ k) w)
      (fun w ↦ ∏' k, normalizedBlaschkeFactor (σ k) w) (ball (0 : ℂ) 1) := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball fun K hK_sub hK_comp ↦ by
      obtain ⟨r, hr1, hK_cb⟩ : ∃ r : ℝ, r < 1 ∧ K ⊆ closedBall (0 : ℂ) r := by
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · exact ⟨0, zero_lt_one, Set.empty_subset _⟩
        · obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
          exact ⟨‖z₀‖, mem_ball_zero_iff.mp (hK_sub hz₀),
            fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)⟩
      have hcts : ∀ i, ContinuousOn (fun w ↦ normalizedBlaschkeFactor (σ i) w - 1)
          (closedBall (0 : ℂ) r) := fun i ↦
        ((continuousOn_normalizedBlaschkeFactor_closedBall (hσ.1 i)).mono
          (closedBall_subset_closedBall hr1.le)).sub continuousOn_const
      have hbound : ∀ᶠ i in cofinite, ∀ w ∈ closedBall (0 : ℂ) r,
          ‖normalizedBlaschkeFactor (σ i) w - 1‖ ≤ ((1 + r) / (1 - r)) * (1 - ‖σ i‖) := by
        filter_upwards [hσ.2.tendsto_cofinite_zero.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi w hw
        have hi0 : σ i ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hi; linarith
        exact norm_normalizedBlaschkeFactor_sub_one_le_of_mem_closedBall hi0
          (mem_ball_zero_iff.mp (hσ.1 i)) hr1 hw
      have hunif := Summable.hasProdUniformlyOn_one_add (isCompact_closedBall 0 r)
        (hσ.2.mul_left ((1 + r) / (1 - r))) hbound hcts
      simpa only [add_sub_cancel] using hunif.mono hK_cb
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  have hcomp : TendstoLocallyUniformlyOn
      (fun N w ↦ ∏ i ∈ Finset.range N, normalizedBlaschkeFactor (σ i) w)
      (fun w ↦ ∏' k, normalizedBlaschkeFactor (σ k) w) atTop (ball (0 : ℂ) 1) := by
    intro U hU x hx
    obtain ⟨t, ht, hev⟩ := hloc U hU x hx
    exact ⟨t, ht, tendsto_finset_range.eventually hev⟩
  exact hcomp.congr_right fun w _ ↦ by simp [blaschkeSeqMap_def]

private lemma exists_radius_norm_prod_normalizedBlaschkeFactor_ge {N : ℕ} {σ : ℕ → ℂ}
    (hσ : ∀ n, σ n ∈ ball (0 : ℂ) 1) {r₀ ε : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε) :
    ∃ r ∈ Set.Ioo r₀ 1, ∀ w : ℂ, ‖w‖ = r →
      1 - ε ≤ ‖∏ i : Fin N, normalizedBlaschkeFactor (σ i) w‖ := by
  let P : ℂ → ℂ := fun w ↦ ∏ i : Fin N, normalizedBlaschkeFactor (σ i) w
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1) :=
    continuousOn_finsetProd Finset.univ fun i _ ↦
      continuousOn_normalizedBlaschkeFactor_closedBall (hσ i)
  have hP_sphere : ∀ w ∈ sphere (0 : ℂ) 1, ‖P w‖ = 1 := fun w hw ↦ by
    dsimp only [P]; rw [norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
      (mem_ball_zero_iff.mp (hσ i)) (mem_sphere_zero_iff_norm.mp hw)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP_cont) ε hε
  let r : ℝ := max ((r₀ + 1) / 2) (1 - δ / 2)
  have hr_gt : r₀ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := hr₀0.trans_lt hr_gt
  have hr_lt : r < 1 := max_lt (by linarith) (by linarith)
  refine ⟨r, ⟨hr_gt, hr_lt⟩, fun w hw ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
  let u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hdist : dist w u < δ := by
    have hrw : (r : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by
      rw [hw, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one]
    have hwu : w - u = (((r - 1 : ℝ) : ℂ)) * u := by
      dsimp only [u]
      calc w - ((‖w‖⁻¹ : ℝ) : ℂ) * w
          = (r : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) * w - ((‖w‖⁻¹ : ℝ) : ℂ) * w := by rw [hrw, one_mul]
        _ = (((r - 1 : ℝ) : ℂ)) * (((‖w‖⁻¹ : ℝ) : ℂ) * w) := by push_cast; ring
    rw [dist_eq_norm, hwu, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr_lt)]
    linarith [le_max_right ((r₀ + 1) / 2) (1 - δ / 2)]
  have hP_diff := hδ_bound w (mem_closedBall_zero_iff.mpr (hw.trans_le hr_lt.le))
    u (mem_closedBall_zero_iff.mpr hu_norm.le) hdist
  have htri := norm_sub_norm_le (P u) (P w)
  rw [dist_eq_norm] at hP_diff
  rw [hP_sphere u (mem_sphere_zero_iff_norm.mpr hu_norm), norm_sub_rev] at htri
  linarith

private lemma mul_circleChar_mem_ball_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma exists_diskHardyOne_prefix_div {σ : ℕ → ℂ} (hσ : IsBlaschkeSeq σ)
    (f : DiskHardySpace 1) (hf_van : VanishesOnSeq σ f) (N : ℕ) :
    ∃ gN : DiskHardySpace 1, ‖gN‖ ≤ ‖f‖ ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        f z = (∏ i : Fin N, normalizedBlaschkeFactor (σ i) z) * gN z := by
  let _ : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨g0, hg0_diff, hg0_eq⟩ :=
    exists_eq_finiteBlaschkeProd_mul (fun i ↦ hσ.1 i) f.differentiableOn (hf_van N)
  let uN : ℂ := ∏ i : Fin N, (factorPhase (σ i) : ℂ)
  have huN_ne : uN ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_prod, Finset.prod_eq_one fun i _ ↦ Circle.norm_coe _]; exact one_ne_zero
  let gN : ℂ → ℂ := fun z ↦ uN⁻¹ * g0 z
  have hgN_diff : DifferentiableOn ℂ gN (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul hg0_diff
  have hprod_eq : ∀ z ∈ ball (0 : ℂ) 1,
      f z = (∏ i : Fin N, normalizedBlaschkeFactor (σ i) z) * gN z := fun z hz ↦ by
    have hfac : (∏ i : Fin N, normalizedBlaschkeFactor (σ i) z) =
        uN * finiteBlaschkeProd (fun i : Fin N ↦ σ i) z := by
      rw [finiteBlaschkeProd_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦
        normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor (σ i) z
    rw [hfac, hg0_eq z hz]; dsimp only [gN]
    calc finiteBlaschkeProd (fun i : Fin N ↦ σ i) z * g0 z
        = (uN * uN⁻¹) * (finiteBlaschkeProd (fun i : Fin N ↦ σ i) z * g0 z) := by
            rw [mul_inv_cancel₀ huN_ne, one_mul]
      _ = uN * finiteBlaschkeProd (fun i : Fin N ↦ σ i) z * (uN⁻¹ * g0 z) := by ring
  have hmean_le : ∀ r ∈ Set.Ico (0 : ℝ) 1, DiskHardySpace.radialMean 1 gN r ≤ ‖f‖ := fun r hr ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖f‖ + 1)))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have h1δ_pos : 0 < 1 - δ := by
      dsimp only [δ]; linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * (‖f‖ + 1)))]
    obtain ⟨ρ, hρ, hρ_lb⟩ :=
      exists_radius_norm_prod_normalizedBlaschkeFactor_ge (N := N) hσ.1 hr.1 hr.2 hδ_pos
    have hmono := DiskHardySpace.radialMean_mono zero_lt_one hgN_diff hr.1 hρ.1.le hρ.2
    have hmul_le : (1 - δ) * DiskHardySpace.radialMean 1 gN ρ ≤
        DiskHardySpace.radialMean 1 f ρ := by
      rw [DiskHardySpace.radialMean_def, ← integral_const_mul, DiskHardySpace.radialMean_def]
      refine integral_mono ?_ ?_ fun θ ↦ ?_
      · exact (continuous_const.mul (((hgN_diff.continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          (mul_circleChar_mem_ball_zero (hr.1.trans hρ.1.le) hρ.2)).norm).rpow_const
          fun _ ↦ Or.inr zero_le_one)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (((f.continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          (mul_circleChar_mem_ball_zero (hr.1.trans hρ.1.le) hρ.2)).norm).rpow_const
          fun _ ↦ Or.inr zero_le_one).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · have hnorm_w : ‖(ρ : ℂ) * PolydiscHardyCore.circleChar θ‖ = ρ := by
          rw [norm_mul, Complex.norm_of_nonneg (hr.1.trans hρ.1.le),
            PolydiscHardyCore.norm_circleChar, mul_one]
        have hpt := mul_circleChar_mem_ball_zero (hr.1.trans hρ.1.le) hρ.2 θ
        calc (1 - δ) * ‖gN ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 : ℝ)
            = (1 - δ) * ‖gN ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ := by rw [Real.rpow_one]
          _ ≤ ‖∏ i : Fin N, normalizedBlaschkeFactor (σ i)
                  ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
                ‖gN ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ :=
              mul_le_mul_of_nonneg_right (hρ_lb _ hnorm_w) (norm_nonneg _)
          _ = ‖(∏ i : Fin N, normalizedBlaschkeFactor (σ i)
                  ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)) *
                gN ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ := (norm_mul _ _).symm
          _ = ‖f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 : ℝ) := by
              rw [← hprod_eq _ hpt, Real.rpow_one]
    have hf_rho : DiskHardySpace.radialMean 1 f ρ ≤ ‖f‖ := by
      have hle := DiskHardySpace.radialMean_le_norm_rpow f ⟨hr.1.trans hρ.1.le, hρ.2⟩
      rwa [Real.rpow_one] at hle
    have h1δ_le : DiskHardySpace.radialMean 1 gN r ≤ ‖f‖ / (1 - δ) := by
      rw [le_div_iff₀ h1δ_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_left hmono h1δ_pos.le).trans (hmul_le.trans hf_rho)
    have hdiv_le : ‖f‖ / (1 - δ) ≤ ‖f‖ + ε := by
      rw [div_le_iff₀ h1δ_pos]
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδf : δ * ‖f‖ ≤ ε / 2 :=
        (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one : ‖f‖ ≤ ‖f‖ + 1)
          (norm_nonneg f) (by positivity)).trans_eq
          (by field_simp [(by positivity : (0 : ℝ) < ‖f‖ + 1).ne'])
      nlinarith
    exact h1δ_le.trans hdiv_le
  have hgN_bound : DiskHardySpace.SatisfiesHardyBound 1 gN :=
    (DiskHardySpace.satisfiesHardyBound_iff 1 gN).mpr ⟨‖f‖, hmean_le⟩
  let G : DiskHardySpace 1 := DiskHardySpace.mkOfDifferentiableOn gN hgN_diff hgN_bound
  refine ⟨G, DiskHardySpace.norm_le_of_forall_radialMean_le G (norm_nonneg f) fun r hr ↦ ?_,
    fun z hz ↦ ?_⟩
  · have heq_mean : DiskHardySpace.radialMean 1 G r = DiskHardySpace.radialMean 1 gN r := by
      simp only [DiskHardySpace.radialMean_def]; congr 1; funext θ; dsimp only [G]
      rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
        (mul_circleChar_mem_ball_zero hr.1 hr.2 θ)]
    simpa [Real.rpow_one, heq_mean] using hmean_le r hr
  · dsimp only [G]
    rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]; exact hprod_eq z hz

/-- **Infinite Blaschke $H^1$ division**: if `σ : ℕ → ℂ` is a Blaschke sequence with `σ n ≠ 0`
for all `n`, and `f : DiskHardySpace 1` satisfies `VanishesOnSeq σ f`, then there exists
`g : DiskHardySpace 1` such that `f z = blaschkeSeqMap 1 σ z * g z` on `ball (0 : ℂ) 1` and
`g 0 = f 0 / blaschkeSeqMap 1 σ 0`. -/
theorem exists_diskHardyOne_eq_blaschkeSeqMap_mul {σ : ℕ → ℂ} (hσ : IsBlaschkeSeq σ)
    (hσ0 : ∀ n, σ n ≠ 0) (f : DiskHardySpace 1) (hf_van : VanishesOnSeq σ f) :
    ∃ g : DiskHardySpace 1,
      (∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeSeqMap 1 σ z * g z) ∧
        g 0 = f 0 / blaschkeSeqMap 1 σ 0 := by
  let _ : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  choose G hG_norm hG_prod using fun N ↦ exists_diskHardyOne_prefix_div hσ f hf_van N
  have hlb : TauCeti.IsLocallyBoundedOn (fun N z ↦ G N z) (ball (0 : ℂ) 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
    refine ⟨((1 + ‖w₀‖) / (1 - ‖w₀‖)) * ‖f‖, fun N z hz ↦ ?_⟩
    have hfac_le : (1 + ‖z‖) / (1 - ‖z‖) ≤ (1 + ‖w₀‖) / (1 - ‖w₀‖) := by
      have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
      rw [div_le_div_iff₀ (sub_pos.mpr (mem_ball_zero_iff.mp (hK hz))) (sub_pos.mpr hw₀_lt)]
      nlinarith
    have hG_pt := (G N).norm_apply_le (hK hz)
    simp only [div_one, Real.rpow_one] at hG_pt
    exact hG_pt.trans (mul_le_mul hfac_le (hG_norm N) (norm_nonneg _)
      (div_nonneg (by linarith [norm_nonneg w₀]) (sub_pos.mpr hw₀_lt).le))
  obtain ⟨φ, g₀, hφ, hg₀_diff, hg₀_lim⟩ :=
    TauCeti.montel isOpen_ball (fun N ↦ (G N).differentiableOn) hlb
  have hfg₀_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeSeqMap 1 σ z * g₀ z := fun z hz ↦ by
    have hmul_at := (((tendstoLocallyUniformlyOn_finsetRange_blaschkeSeqMap hσ).tendsto_at hz).comp
      hφ.tendsto_atTop).mul (hg₀_lim.tendsto_at hz)
    change Tendsto (fun k ↦ (∏ i ∈ Finset.range (φ k), normalizedBlaschkeFactor (σ i) z) *
      G (φ k) z) atTop (𝓝 (blaschkeSeqMap 1 σ z * g₀ z)) at hmul_at
    rw [show (fun k ↦ (∏ i ∈ Finset.range (φ k), normalizedBlaschkeFactor (σ i) z) * G (φ k) z) =
        fun _ ↦ f z from funext fun k ↦ by
          rw [← Fin.prod_univ_eq_prod_range (fun i ↦ normalizedBlaschkeFactor (σ i) z)]
          exact (hG_prod (φ k) z hz).symm] at hmul_at
    exact tendsto_nhds_unique tendsto_const_nhds hmul_at
  have hg₀_bound : DiskHardySpace.SatisfiesHardyBound 1 g₀ := ⟨‖f‖, fun r hr ↦ by
    let B : ℝ := ((1 + r) / (1 - r)) * ‖f‖
    have hdct : Tendsto (fun k ↦ DiskHardySpace.radialMean 1 (G (φ k)) r) atTop
        (𝓝 (DiskHardySpace.radialMean 1 g₀ r)) := by
      simp only [DiskHardySpace.radialMean_def, Real.rpow_one]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun k ↦ (((G (φ k)).continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          (mul_circleChar_mem_ball_zero hr.1 hr.2)).norm).aestronglyMeasurable)
        (integrable_const B) (fun k ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦
          (hg₀_lim.tendsto_at (mul_circleChar_mem_ball_zero hr.1 hr.2 θ)).norm)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hpt := (G (φ k)).norm_apply_le (mul_circleChar_mem_ball_zero hr.1 hr.2 θ)
      rw [div_one, Real.rpow_one, norm_mul, Complex.norm_of_nonneg hr.1,
        PolydiscHardyCore.norm_circleChar, mul_one] at hpt
      exact hpt.trans (mul_le_mul_of_nonneg_left (hG_norm (φ k))
        (div_nonneg (by linarith [hr.1]) (sub_pos.mpr hr.2).le))
    exact le_of_tendsto hdct (Eventually.of_forall fun k ↦ by
      have hle := DiskHardySpace.radialMean_le_norm_rpow (G (φ k)) hr
      rw [Real.rpow_one] at hle; exact hle.trans (hG_norm (φ k)))⟩
  let g : DiskHardySpace 1 := DiskHardySpace.mkOfDifferentiableOn g₀ hg₀_diff hg₀_bound
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeSeqMap 1 σ z * g z := fun z hz ↦ by
    rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]; exact hfg₀_eq z hz
  have hB0_ne : blaschkeSeqMap 1 σ 0 ≠ 0 := by
    have h0 := (coe_blaschkeSeqHInfty_eq_zero_iff 1 hσ ⟨0, mem_ball_self one_pos⟩).not.mpr
      (by rintro ⟨n, hn⟩; exact hσ0 n hn.symm)
    simpa [coe_blaschkeSeqHInfty_apply] using h0
  exact ⟨g, hfg, by rw [hfg 0 (mem_ball_self one_pos), mul_div_cancel_left₀ _ hB0_ne]⟩

end BlaschkeDivision

/-! ### Section 3: Analytic Zero Capacities `analyticBesovCapFinite` and `analyticBesovCapSeq` -/

section Capacity

/-- The finite Blaschke product `finiteBlaschkeProd σ` bundled in `DiskAnalyticBesovSpace p q`
for `σ : Fin N → ℂ` with `∀ i, σ i ∈ ball (0 : ℂ) 1` and `1 ≤ q ≤ ∞`. -/
def finiteBlaschkeBesov (p q : ℝ≥0∞) [Fact (1 ≤ q)] {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) : DiskAnalyticBesovSpace p q :=
  DiskAnalyticBesovSpace.mkOfDifferentiableOn (finiteBlaschkeProd σ)
    (differentiableOn_finiteBlaschkeProd_ball hσ)
    (by
      obtain ⟨R', hR', hden⟩ :=
        exists_radius_one_lt_of_forall_mem_ball σ hσ (by norm_num : (1 : ℝ) < 2)
      have hball_sub : ball (0 : ℂ) R' ⊆
          {z : ℂ | ∀ a ∈ Multiset.ofList (List.ofFn σ), starRingEnd ℂ a * z ≠ 1} := by
        intro z hz a ha hmul
        rw [Multiset.mem_coe, List.mem_ofFn] at ha
        rcases ha with ⟨i, rfl⟩
        exact hden i z hz (by rw [hmul, sub_self])
      exact satisfiesAnalyticBesovBound_of_differentiableOn_ball p
        (zero_lt_one.trans_le Fact.out) hR'.1
        ((analyticOnNhd_blaschkeProduct 1 (Multiset.ofList (List.ofFn σ))).mono
          hball_sub).differentiableOn)

/-- Definitional unfolding of `Complex.finiteBlaschkeBesov`. -/
theorem finiteBlaschkeBesov_def (p q : ℝ≥0∞) [Fact (1 ≤ q)] {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) (z : ℂ) :
    finiteBlaschkeBesov p q σ hσ z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then finiteBlaschkeProd σ z else 0 :=
  rfl

@[simp, grind =]
theorem finiteBlaschkeBesov_apply_of_mem (p q : ℝ≥0∞) [Fact (1 ≤ q)] {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    finiteBlaschkeBesov p q σ hσ z = finiteBlaschkeProd σ z :=
  DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `finiteBlaschkeBesov p q σ hσ` vanishes identically. -/
theorem finiteBlaschkeBesov_apply_of_notMem (p q : ℝ≥0∞) [Fact (1 ≤ q)] {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    finiteBlaschkeBesov p q σ hσ z = 0 :=
  DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_notMem _ _ _ hz

/-- Value of `finiteBlaschkeBesov p q σ hσ` at `0`. -/
theorem finiteBlaschkeBesov_zero (p q : ℝ≥0∞) [Fact (1 ≤ q)] {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    finiteBlaschkeBesov p q σ hσ 0 = (-1 : ℂ) ^ N * ∏ i : Fin N, σ i := by
  rw [finiteBlaschkeBesov_apply_of_mem _ _ _ _ (mem_ball_self one_pos), finiteBlaschkeProd_zero]

/-- `finiteBlaschkeBesov p q σ hσ` vanishes on `σ` inside `Metric.ball (0 : ℂ) 1`. -/
theorem vanishesOnFinite_finiteBlaschkeBesov (p q : ℝ≥0∞) [Fact (1 ≤ q)] {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    VanishesOnFinite σ (finiteBlaschkeBesov p q σ hσ) :=
  (vanishesOnFinite_finiteBlaschkeProd hσ).congr
    fun _ hz ↦ (finiteBlaschkeBesov_apply_of_mem p q σ hσ hz).symm

/-- The $\mathcal{B}^0_{p,q}$ analytic zero capacity of a finite tuple `σ : Fin N → ℂ`, defined
as the infimum of `ENNReal.ofReal (‖f 0‖ + f.seminorm)` (= `ENNReal.ofReal ‖f‖`) over all
`f : DiskAnalyticBesovSpace p q` with `f 0 = 1` and `VanishesOnFinite σ f`. -/
def analyticBesovCapFinite (p q : ℝ≥0∞) {N : ℕ} (σ : Fin N → ℂ) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
    f 0 = 1 ∧ VanishesOnFinite σ f ∧ c = ENNReal.ofReal (‖f 0‖ + f.seminorm) }

/-- The $\mathcal{B}^0_{p,q}$ analytic zero capacity of a sequence `σ : ℕ → ℂ`, defined as the
infimum of `ENNReal.ofReal (‖f 0‖ + f.seminorm)` (= `ENNReal.ofReal ‖f‖`) over all
`f : DiskAnalyticBesovSpace p q` with `f 0 = 1` and `VanishesOnSeq σ f`. -/
def analyticBesovCapSeq (p q : ℝ≥0∞) (σ : ℕ → ℂ) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
    f 0 = 1 ∧ VanishesOnSeq σ f ∧ c = ENNReal.ofReal (‖f 0‖ + f.seminorm) }

/-- Definitional unfolding of `Complex.analyticBesovCapFinite`. -/
theorem analyticBesovCapFinite_def (p q : ℝ≥0∞) {N : ℕ} (σ : Fin N → ℂ) :
    analyticBesovCapFinite p q σ =
      sInf { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
        f 0 = 1 ∧ VanishesOnFinite σ f ∧ c = ENNReal.ofReal (‖f 0‖ + f.seminorm) } :=
  rfl

/-- Definitional unfolding of `Complex.analyticBesovCapSeq`. -/
theorem analyticBesovCapSeq_def (p q : ℝ≥0∞) (σ : ℕ → ℂ) :
    analyticBesovCapSeq p q σ =
      sInf { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
        f 0 = 1 ∧ VanishesOnSeq σ f ∧ c = ENNReal.ofReal (‖f 0‖ + f.seminorm) } :=
  rfl

/-- Norm-based characterization of `Complex.analyticBesovCapFinite` when `1 ≤ p, q ≤ ∞`. -/
theorem analyticBesovCapFinite_eq_sInf_norm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {N : ℕ} (σ : Fin N → ℂ) :
    analyticBesovCapFinite p q σ =
      sInf { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
        f 0 = 1 ∧ VanishesOnFinite σ f ∧ c = ENNReal.ofReal ‖f‖ } :=
  rfl

/-- Norm-based characterization of `Complex.analyticBesovCapSeq` when `1 ≤ p, q ≤ ∞`. -/
theorem analyticBesovCapSeq_eq_sInf_norm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (σ : ℕ → ℂ) :
    analyticBesovCapSeq p q σ =
      sInf { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
        f 0 = 1 ∧ VanishesOnSeq σ f ∧ c = ENNReal.ofReal ‖f‖ } :=
  rfl

/-- Upper bound on `analyticBesovCapFinite` from any admissible test function `f`. -/
theorem analyticBesovCapFinite_le_of_vanishes {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {N : ℕ} {σ : Fin N → ℂ} {f : DiskAnalyticBesovSpace p q}
    (hf0 : f 0 = 1) (hf_van : VanishesOnFinite σ f) :
    analyticBesovCapFinite p q σ ≤ ENNReal.ofReal ‖f‖ :=
  sInf_le ⟨f, hf0, hf_van, rfl⟩

/-- Upper bound on `analyticBesovCapSeq` from any admissible test function `f`. -/
theorem analyticBesovCapSeq_le_of_vanishes {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {σ : ℕ → ℂ} {f : DiskAnalyticBesovSpace p q}
    (hf0 : f 0 = 1) (hf_van : VanishesOnSeq σ f) :
    analyticBesovCapSeq p q σ ≤ ENNReal.ofReal ‖f‖ :=
  sInf_le ⟨f, hf0, hf_van, rfl⟩

/-- Universal lower bound `1 ≤ analyticBesovCapFinite p q σ`. -/
theorem one_le_analyticBesovCapFinite (p q : ℝ≥0∞) {N : ℕ} (σ : Fin N → ℂ) :
    1 ≤ analyticBesovCapFinite p q σ := by
  refine le_sInf fun c ⟨f, hf0, _, hceq⟩ ↦ hceq ▸ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ?_
  rw [hf0, norm_one]; linarith [f.seminorm_nonneg]

/-- Universal lower bound `1 ≤ analyticBesovCapSeq p q σ`. -/
theorem one_le_analyticBesovCapSeq (p q : ℝ≥0∞) (σ : ℕ → ℂ) :
    1 ≤ analyticBesovCapSeq p q σ := by
  refine le_sInf fun c ⟨f, hf0, _, hceq⟩ ↦ hceq ▸ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ?_
  rw [hf0, norm_one]; linarith [f.seminorm_nonneg]

/-- Blaschke upper bound on finite zero capacity: for `σ : Fin N → ℂ` in `ball (0 : ℂ) 1 \ {0}`,
`analyticBesovCapFinite p q σ ≤ ENNReal.ofReal (‖finiteBlaschkeBesov p q σ ...‖ / ∏ i, ‖σ i‖)`. -/
theorem analyticBesovCapFinite_le_blaschke_div_prod (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {N : ℕ} {σ : Fin N → ℂ} (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1 \ {0}) :
    analyticBesovCapFinite p q σ ≤
      ENNReal.ofReal (‖finiteBlaschkeBesov p q σ (fun i ↦ (hσ i).1)‖ / ∏ i : Fin N, ‖σ i‖) := by
  let Bσ := finiteBlaschkeBesov p q σ (fun i ↦ (hσ i).1)
  have hB0_ne : Bσ 0 ≠ 0 := by
    rw [finiteBlaschkeBesov_zero]
    exact mul_ne_zero (pow_ne_zero N (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hσ i).2)
  let f : DiskAnalyticBesovSpace p q := (Bσ 0)⁻¹ • Bσ
  have hf0 : f 0 = 1 := by simp [f, inv_mul_cancel₀ hB0_ne]
  have hf_van : VanishesOnFinite σ f :=
    ((vanishesOnFinite_finiteBlaschkeBesov p q σ (fun i ↦ (hσ i).1)).const_mul (Bσ 0)⁻¹).congr
      fun _ _ ↦ rfl
  have hf_norm : ‖f‖ = ‖Bσ‖ / ∏ i : Fin N, ‖σ i‖ := by
    simp [f, norm_smul, Bσ, finiteBlaschkeBesov_apply_of_mem _ _ _ _ (mem_ball_self one_pos),
      inv_mul_eq_div]
  exact hf_norm ▸ analyticBesovCapFinite_le_of_vanishes hf0 hf_van

/-- Monotonicity of `analyticBesovCapFinite` under embeddings `Fin M ↪ Fin N`. -/
theorem analyticBesovCapFinite_le_of_embedding (p q : ℝ≥0∞) {M N : ℕ}
    {σ₁ : Fin M → ℂ} {σ₂ : Fin N → ℂ} (ι : Fin M ↪ Fin N) (hσ : σ₁ = σ₂ ∘ ι) :
    analyticBesovCapFinite p q σ₁ ≤ analyticBesovCapFinite p q σ₂ :=
  le_sInf fun _ ⟨f, hf0, hf_van, hc⟩ ↦ hc ▸ sInf_le ⟨f, hf0, hσ ▸ hf_van.comp_embedding ι, rfl⟩

/-- Prefix monotonicity of `analyticBesovCapFinite` for `σ : ℕ → ℂ`. -/
theorem analyticBesovCapFinite_mono_prefix (p q : ℝ≥0∞) (σ : ℕ → ℂ) {M N : ℕ}
    (hMN : M ≤ N) :
    analyticBesovCapFinite p q (fun i : Fin M ↦ σ i) ≤
      analyticBesovCapFinite p q (fun i : Fin N ↦ σ i) :=
  analyticBesovCapFinite_le_of_embedding p q (Fin.castLEEmb hMN) rfl

/-- Every finite prefix capacity bounds the sequence capacity from below. -/
theorem analyticBesovCapFinite_prefix_le_seq (p q : ℝ≥0∞) (σ : ℕ → ℂ) (N : ℕ) :
    analyticBesovCapFinite p q (fun i : Fin N ↦ σ i) ≤ analyticBesovCapSeq p q σ :=
  le_sInf fun _ ⟨f, hf0, hf_van, hc⟩ ↦ hc ▸ sInf_le ⟨f, hf0, hf_van.vanishesOnFinite N, rfl⟩

/-- Positive witness: the empty tuple `Fin.elim0` has zero capacity `1`. -/
theorem analyticBesovCapFinite_elim0 (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    analyticBesovCapFinite p q (Fin.elim0 : Fin 0 → ℂ) = 1 := by
  refine le_antisymm ?_ (one_le_analyticBesovCapFinite p q Fin.elim0)
  let f : DiskAnalyticBesovSpace p q := DiskAnalyticBesovSpace.monomial p q 0
  have hf0 : f 0 = 1 := by
    simp [f, DiskAnalyticBesovSpace.monomial_apply_of_mem 0 (mem_ball_self one_pos)]
  have hf_eq : Set.EqOn f (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) := fun w hw ↦ by
    simp [f, DiskAnalyticBesovSpace.monomial_apply_of_mem 0 hw]
  have heq : Set.EqOn (deriv f) (deriv fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [(hf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, deriv_const, deriv_const]
  have hsem : f.seminorm = 0 := by
    rw [DiskAnalyticBesovSpace.seminorm_def]
    have hcongr : analyticBesovESeminorm p q f =
        analyticBesovESeminorm p q (fun _ : ℂ ↦ (0 : ℂ)) := by
      by_cases hq : q = ⊤
      · subst hq; simp only [analyticBesovESeminorm_top]; congr 1; funext r
        rw [radialSliceELpNorm_congr_ball p heq r.property.1.le r.property.2]
      · simp only [analyticBesovESeminorm_of_ne_top p hq]; congr 1
        refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
        rw [radialSliceELpNorm_congr_ball p heq hρ.1.le hρ.2]
    rw [hcongr, analyticBesovESeminorm_zero_fun p (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne',
      ENNReal.toReal_zero]
  simpa [DiskAnalyticBesovSpace.norm_def, hf0, hsem] using
    analyticBesovCapFinite_le_of_vanishes hf0 (vanishesOnFinite_zero f)

/-- Negative witness: any finite tuple containing `0` (such as constant `0` of length `N + 1`)
has capacity `⊤`. -/
theorem analyticBesovCapFinite_const_zero (p q : ℝ≥0∞) (N : ℕ) :
    analyticBesovCapFinite p q (fun _ : Fin (N + 1) ↦ (0 : ℂ)) = ⊤ := by
  classical
  rw [analyticBesovCapFinite_def, show { c : ℝ≥0∞ | ∃ f : DiskAnalyticBesovSpace p q,
      f 0 = 1 ∧ VanishesOnFinite (fun _ : Fin (N + 1) ↦ (0 : ℂ)) f ∧
        c = ENNReal.ofReal (‖f 0‖ + f.seminorm) } = ∅ from by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro f hf0 hf_van _
    have h0 : f 0 = 0 := by simpa using hf_van 0 (mem_ball_self one_pos) 0 (by simp)
    exact one_ne_zero (hf0.symm.trans h0),
    sInf_empty]

/-- Finiteness witness: every finite tuple in `ball (0 : ℂ) 1 \ {0}` has finite capacity. -/
theorem analyticBesovCapFinite_lt_top (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {N : ℕ} {σ : Fin N → ℂ} (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1 \ {0}) :
    analyticBesovCapFinite p q σ < ⊤ :=
  (analyticBesovCapFinite_le_blaschke_div_prod p q hσ).trans_lt ENNReal.ofReal_lt_top

end Capacity

/-! ### Section 4: Continuity of Zero Capacity (Montel & Fatou) -/

section Continuity

private lemma isLocallyBoundedOn_of_closedBall_bound {ι : Type*} (u : ι → ℂ → ℂ) {C : ℝ}
    (hu : ∀ n, ∀ ⦃R : ℝ⦄, R < 1 → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖u n z‖ ≤ (12 / (1 - R)) * C) :
    TauCeti.IsLocallyBoundedOn (fun n z ↦ u n z) (ball (0 : ℂ) 1) := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ h ↦ h.elim⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
  exact ⟨(12 / (1 - ‖w₀‖)) * C, fun n z hz ↦
    hu n (mem_ball_zero_iff.mp (hK hw₀)) z (mem_closedBall_zero_iff.mpr (hmax hz))⟩

/-- **Continuity of zero capacity as `N → ∞`**: for `1 ≤ p, q ≤ ∞` and any sequence `σ : ℕ → ℂ`,
the prefix capacities `analyticBesovCapFinite p q (fun i : Fin N ↦ σ i)` converge monotonically
to `analyticBesovCapSeq p q σ`. -/
theorem tendsto_analyticBesovCapFinite_eq_seq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (σ : ℕ → ℂ) :
    Tendsto (fun N ↦ analyticBesovCapFinite p q (fun i : Fin N ↦ σ i))
      atTop (𝓝 (analyticBesovCapSeq p q σ)) := by
  let cN : ℕ → ℝ≥0∞ := fun N ↦ analyticBesovCapFinite p q (fun i : Fin N ↦ σ i)
  have hmono : Monotone cN := fun M N hMN ↦ analyticBesovCapFinite_mono_prefix p q σ hMN
  have hsup_le : ⨆ N, cN N ≤ analyticBesovCapSeq p q σ :=
    iSup_le fun N ↦ analyticBesovCapFinite_prefix_le_seq p q σ N
  have hle_sup : analyticBesovCapSeq p q σ ≤ ⨆ N, cN N := by
    by_contra! hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    let B : ℝ := b.toReal
    have hB_eq : ENNReal.ofReal B = b := ENNReal.ofReal_toReal hb2.ne_top
    have hchoose : ∀ N : ℕ, ∃ f : DiskAnalyticBesovSpace p q,
        f 0 = 1 ∧ VanishesOnFinite (fun i : Fin N ↦ σ i) f ∧ ‖f‖ < B := fun N ↦ by
      have hN_lt : cN N < ENNReal.ofReal B := (le_iSup cN N).trans_lt (hB_eq.symm ▸ hb1)
      dsimp only [cN] at hN_lt
      rw [analyticBesovCapFinite_eq_sInf_norm, sInf_lt_iff] at hN_lt
      obtain ⟨c, ⟨f, hf0, hf_van, rfl⟩, hc_lt⟩ := hN_lt
      refine ⟨f, hf0, hf_van, ?_⟩
      by_contra! hle
      exact hc_lt.not_ge (ENNReal.ofReal_le_ofReal hle)
    choose u hu0 hu_van hu_norm using hchoose
    have hlb : TauCeti.IsLocallyBoundedOn (fun N z ↦ u N z) (ball (0 : ℂ) 1) :=
      isLocallyBoundedOn_of_closedBall_bound (fun N z ↦ u N z) fun N R hR1 z hz ↦
        ((u N).norm_apply_le_of_mem_closedBall hR1 hz).trans
          (mul_le_mul_of_nonneg_left (hu_norm N).le (div_nonneg (by norm_num) (sub_pos.mpr hR1).le))
    obtain ⟨φ, g, hφ, -, hg_lim⟩ :=
      TauCeti.montel isOpen_ball (fun N ↦ (u N).differentiableOn) hlb
    have hg_lim' : TendstoLocallyUniformlyOn (fun k z ↦ u (φ k) z) g atTop (ball (0 : ℂ) 1) :=
      hg_lim
    obtain ⟨hg_diff, hg_bound, _, hf_norm⟩ :=
      DiskAnalyticBesovSpace.exists_mem_of_tendstoLocallyUniformlyOn hg_lim'
        (fun k ↦ (u (φ k)).seminorm_le_norm.trans (hu_norm (φ k)).le)
        (fun k ↦ (hu_norm (φ k)).le)
    let f : DiskAnalyticBesovSpace p q :=
      DiskAnalyticBesovSpace.mkOfDifferentiableOn g hg_diff hg_bound
    have hf0 : f 0 = 1 := by
      rw [DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos)]
      have ht := hg_lim'.tendsto_at (mem_ball_self one_pos)
      have hconst : (fun k ↦ u (φ k) 0) = fun _ ↦ (1 : ℂ) := funext fun k ↦ hu0 (φ k)
      rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hf_van : VanishesOnSeq σ f :=
      (vanishesOnSeq_of_tendstoLocallyUniformlyOn (fun k ↦ (u (φ k)).differentiableOn)
        hg_lim' hφ.tendsto_atTop (fun k ↦ hu_van (φ k))).congr fun z hz ↦
        (DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem _ _ _ hz).symm
    have hle_B : analyticBesovCapSeq p q σ ≤ ENNReal.ofReal B :=
      (analyticBesovCapSeq_le_of_vanishes hf0 hf_van).trans (ENNReal.ofReal_le_ofReal hf_norm)
    rw [hB_eq] at hle_B
    exact (hb2.trans_le hle_B).false
  simpa [le_antisymm hsup_le hle_sup] using tendsto_atTop_iSup hmono

private lemma continuousOn_diag_integrand {q : ℝ} (hq : 0 < q) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ContinuousOn
      (fun x : ℝ × AddCircle (1 : ℝ) ↦ ENNReal.ofReal ((1 - x.1) ^ (q - 1) *
        ‖deriv g ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ q))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_)
  · exact (continuousOn_const.sub continuous_fst.continuousOn).rpow_const fun x hx ↦
      Or.inl (sub_pos.mpr hx.1.2).ne'
  · have hmap : ContinuousOn (fun x : ℝ × AddCircle (1 : ℝ) ↦
        (x.1 : ℂ) * PolydiscHardyCore.circleChar x.2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (PolydiscHardyCore.continuous_circleChar.comp continuous_snd)).continuousOn
    exact (continuous_norm.comp_continuousOn ((hg.deriv isOpen_ball).continuousOn.comp hmap
      fun x hx ↦ mul_circleChar_mem_ball_zero hx.1.1.le hx.1.2 x.2)).rpow_const
      fun _ _ ↦ Or.inr hq.le

private lemma analyticBesovESeminorm_diag_rpow_eq_prod_lintegral {q : ℝ} (hq : 1 ≤ q)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm (ENNReal.ofReal q) (ENNReal.ofReal q) g ^ q =
      ∫⁻ x : ℝ × AddCircle (1 : ℝ),
        Set.piecewise (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)
          (fun x ↦ ENNReal.ofReal ((1 - x.1) ^ (q - 1) *
            ‖deriv g ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ q))
          0 x
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod PolydiscHardyCore.unitCircleMeasure) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq_ne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  let F : ℝ × AddCircle (1 : ℝ) → ℝ≥0∞ :=
    Set.piecewise (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)
      (fun x ↦ ENNReal.ofReal ((1 - x.1) ^ (q - 1) *
        ‖deriv g ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ q))
      0
  have hF_meas : Measurable F :=
    (continuousOn_diag_integrand hq0 hg).measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ioo.prod MeasurableSet.univ)
  rw [lintegral_prod F hF_meas.aemeasurable,
    analyticBesovESeminorm_of_ne_top (ENNReal.ofReal q) hq_ne_top, hq_toReal,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hslice : (radialSliceELpNorm (ENNReal.ofReal q) (deriv g) ρ) ^ q =
      ENNReal.ofReal (DiskHardySpace.radialMean q (deriv g) ρ) := by
    simpa [hq_toReal] using radialSliceELpNorm_rpow_eq_ofReal_radialMean hq_ne_zero hq_ne_top
      (hg.deriv isOpen_ball).continuousOn hρ.1.le hρ.2
  have hc : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖deriv g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q :=
    (((hg.deriv isOpen_ball).continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (mul_circleChar_mem_ball_zero hρ.1.le hρ.2)).norm).rpow_const fun _ ↦ Or.inr hq0.le
  have hinner_eq : (∫⁻ θ : AddCircle (1 : ℝ), F (ρ, θ) ∂PolydiscHardyCore.unitCircleMeasure) =
      ENNReal.ofReal ((1 - ρ) ^ (q - 1)) *
        ∫⁻ θ : AddCircle (1 : ℝ),
          ENNReal.ofReal (‖deriv g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q)
          ∂PolydiscHardyCore.unitCircleMeasure := by
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        F (ρ, θ) = ENNReal.ofReal ((1 - ρ) ^ (q - 1)) *
          ENNReal.ofReal (‖deriv g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q) := fun θ ↦ by
      simp only [F, Set.piecewise, Set.mem_prod, hρ, Set.mem_univ, and_self, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _)]
    simp_rw [hpt]
    exact lintegral_const_mul'' _ (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
  have hradial_eq : ∫⁻ θ : AddCircle (1 : ℝ),
        ENNReal.ofReal (‖deriv g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q)
        ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (DiskHardySpace.radialMean q (deriv g) ρ) := by
    rw [DiskHardySpace.radialMean_def, ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) q)]
  rw [hinner_eq, hradial_eq, hslice]

private lemma analyticBesovESeminorm_diag_liminf_le {C p₀ : ℝ} (hp₀_ge : 1 ≤ p₀)
    (hC_gt_one : 1 < C) {p : ℕ → ℝ} (hp_ge : ∀ m, 1 ≤ p m)
    (hp_lim : Tendsto p atTop (𝓝 p₀)) {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf_diff : ∀ m, DifferentiableOn ℂ (fun z ↦ f m z) (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_lim : TendstoLocallyUniformlyOn (fun m z ↦ f m z) g atTop (ball (0 : ℂ) 1))
    (hf_sem : ∀ m, analyticBesovESeminorm (ENNReal.ofReal (p m)) (ENNReal.ofReal (p m))
      (fun z ↦ f m z) ≤ ENNReal.ofReal (C - 1)) :
    analyticBesovESeminorm (ENNReal.ofReal p₀) (ENNReal.ofReal p₀) g ≤
      ENNReal.ofReal (C - 1) := by
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀_ge
  have hC1_nn : 0 ≤ C - 1 := sub_nonneg.mpr hC_gt_one.le
  let μ : Measure (ℝ × AddCircle (1 : ℝ)) :=
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod PolydiscHardyCore.unitCircleMeasure
  let F : ℕ → ℝ × AddCircle (1 : ℝ) → ℝ≥0∞ := fun m ↦
    Set.piecewise (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)
      (fun x ↦ ENNReal.ofReal ((1 - x.1) ^ (p m - 1) *
        ‖deriv (fun z ↦ f m z) ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ p m)) 0
  let G : ℝ × AddCircle (1 : ℝ) → ℝ≥0∞ :=
    Set.piecewise (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)
      (fun x ↦ ENNReal.ofReal ((1 - x.1) ^ (p₀ - 1) *
        ‖deriv g ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ p₀)) 0
  have hF_meas : ∀ m, Measurable (F m) := fun m ↦
    (continuousOn_diag_integrand (lt_of_lt_of_le zero_lt_one (hp_ge m))
      (hf_diff m)).measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hF_tendsto : ∀ x, Tendsto (fun m ↦ F m x) atTop (𝓝 (G x)) := fun x ↦ by
    by_cases hx : x.1 ∈ Set.Ioo (0 : ℝ) 1
    · have hx_prod : x ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ := ⟨hx, Set.mem_univ _⟩
      simp only [F, G, Set.piecewise, hx_prod, ↓reduceIte]
      have hpow1 : Tendsto (fun m ↦ (1 - x.1) ^ (p m - 1)) atTop
          (𝓝 ((1 - x.1) ^ (p₀ - 1))) :=
        (Real.continuousAt_rpow (1 - x.1, p₀ - 1) (Or.inl (sub_pos.mpr hx.2).ne')).tendsto.comp
          (tendsto_const_nhds.prodMk_nhds (hp_lim.sub tendsto_const_nhds))
      have hd_loc := hg_lim.deriv (Eventually.of_forall hf_diff) isOpen_ball
      have hd_norm := (hd_loc.tendsto_at (mul_circleChar_mem_ball_zero hx.1.le hx.2 x.2)).norm
      have hpow2 : Tendsto
          (fun m ↦ ‖deriv (fun z ↦ f m z)
            ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ p m)
          atTop (𝓝 (‖deriv g ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖ ^ p₀)) :=
        (Real.continuousAt_rpow
          (‖deriv g ((x.1 : ℂ) * PolydiscHardyCore.circleChar x.2)‖, p₀)
          (Or.inr hp₀_pos)).tendsto.comp (hd_norm.prodMk_nhds hp_lim)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpow1.mul hpow2)
    · have hx_prod : x ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ := fun h ↦ hx h.1
      simp only [F, G, Set.piecewise, hx_prod, ↓reduceIte, Pi.zero_apply]
      exact tendsto_const_nhds
  have hfatou : ∫⁻ x, G x ∂μ ≤ liminf (fun m ↦ ∫⁻ x, F m x ∂μ) atTop :=
    (lintegral_mono fun x ↦ (hF_tendsto x).liminf_eq.symm.le).trans (lintegral_liminf_le hF_meas)
  have hG_eq : ∫⁻ x, G x ∂μ =
      analyticBesovESeminorm (ENNReal.ofReal p₀) (ENNReal.ofReal p₀) g ^ p₀ :=
    (analyticBesovESeminorm_diag_rpow_eq_prod_lintegral hp₀_ge hg_diff).symm
  have hF_eq : ∀ m, ∫⁻ x, F m x ∂μ ≤ ENNReal.ofReal ((C - 1) ^ p m) := fun m ↦ by
    rw [(analyticBesovESeminorm_diag_rpow_eq_prod_lintegral (hp_ge m) (hf_diff m)).symm,
      ← ENNReal.ofReal_rpow_of_nonneg hC1_nn (lt_of_lt_of_le zero_lt_one (hp_ge m)).le]
    exact ENNReal.rpow_le_rpow (hf_sem m) (lt_of_lt_of_le zero_lt_one (hp_ge m)).le
  have hlim_rhs : liminf (fun m ↦ ∫⁻ x, F m x ∂μ) atTop ≤ ENNReal.ofReal ((C - 1) ^ p₀) := by
    have ht_rhs : Tendsto (fun m ↦ ENNReal.ofReal ((C - 1) ^ p m)) atTop
        (𝓝 (ENNReal.ofReal ((C - 1) ^ p₀))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp <|
        (Real.continuousAt_rpow (C - 1, p₀) (Or.inr hp₀_pos)).tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hp_lim)
    exact (liminf_le_liminf (Eventually.of_forall hF_eq) (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq ht_rhs.liminf_eq
  have hg_esem_pow :
      analyticBesovESeminorm (ENNReal.ofReal p₀) (ENNReal.ofReal p₀) g ^ p₀ ≤
        ENNReal.ofReal ((C - 1) ^ p₀) :=
    hG_eq ▸ hfatou.trans hlim_rhs
  have hpow := ENNReal.rpow_le_rpow hg_esem_pow (by positivity : 0 ≤ 1 / p₀)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC1_nn _) (by positivity),
    ← Real.rpow_mul hC1_nn, mul_one_div_cancel hp₀_pos.ne', Real.rpow_one] at hpow

/-- **Uniform diagonal lower semicontinuity on compact intervals `[1, pMax]`**: if
`c < analyticBesovCapSeq (ENNReal.ofReal p) (ENNReal.ofReal p) σ` for every `p ∈ [1, pMax]`,
then there exists `N₀` such that `c ≤ analyticBesovCapFinite (ENNReal.ofReal p) (ENNReal.ofReal p)`
on the `N`-th prefix for all `N ≥ N₀` and all `p ∈ [1, pMax]`. -/
theorem eventually_le_analyticBesovCapFinite_diag_uniform (σ : ℕ → ℂ)
    {pMax : ℝ} (hp1 : 1 ≤ pMax) {c : ℝ≥0∞}
    (hc : ∀ p ∈ Set.Icc (1 : ℝ) pMax,
      c < analyticBesovCapSeq (ENNReal.ofReal p) (ENNReal.ofReal p) σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ Set.Icc (1 : ℝ) pMax,
      c ≤ analyticBesovCapFinite (ENNReal.ofReal p) (ENNReal.ofReal p) (fun i : Fin N ↦ σ i) := by
  classical
  by_contra! hnot
  have hc_lt_top : c < ⊤ := (hc 1 ⟨le_rfl, hp1⟩).trans_le le_top
  let C : ℝ := c.toReal
  have hC_eq : ENNReal.ofReal C = c := ENNReal.ofReal_toReal hc_lt_top.ne
  have hstep : ∀ k : ℕ, ∃ (Nk : ℕ) (pk : ℝ) (_ : k ≤ Nk) (_ : pk ∈ Set.Icc (1 : ℝ) pMax)
      (fk : DiskAnalyticBesovSpace (ENNReal.ofReal pk) (ENNReal.ofReal pk)),
      fk 0 = 1 ∧ VanishesOnFinite (fun i : Fin Nk ↦ σ i) fk ∧
        ‖fk 0‖ + fk.seminorm < C := fun k ↦ by
    obtain ⟨Nk, hNk, pk, hpk, hcap_lt⟩ := hnot k
    rw [analyticBesovCapFinite_def, sInf_lt_iff] at hcap_lt
    obtain ⟨b, ⟨fk, hfk0, hfk_van, rfl⟩, hb_lt⟩ := hcap_lt
    refine ⟨Nk, pk, hNk, hpk, fk, hfk0, hfk_van, ?_⟩
    by_contra! hle
    exact hb_lt.not_ge (hC_eq ▸ ENNReal.ofReal_le_ofReal hle)
  choose N p hNk hpk f hf0 hf_van hf_norm using hstep
  obtain ⟨p₀, hp₀_mem, ψ, hψ_mono, hp_lim⟩ := isCompact_Icc.tendsto_subseq hpk
  have hlb : TauCeti.IsLocallyBoundedOn (fun j z ↦ f (ψ j) z) (ball (0 : ℂ) 1) :=
    isLocallyBoundedOn_of_closedBall_bound (fun j z ↦ f (ψ j) z) fun j R hR1 z hz ↦ by
      let _ : Fact (1 ≤ ENNReal.ofReal (p (ψ j))) :=
        ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hpk (ψ j)).1⟩
      have hle := (f (ψ j)).norm_apply_le_of_mem_closedBall hR1 hz
      rw [DiskAnalyticBesovSpace.norm_def] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hf_norm (ψ j)).le
        (div_nonneg (by norm_num) (sub_pos.mpr hR1).le))
  obtain ⟨η, g, hη_mono, hg_diff, hg_lim⟩ :=
    TauCeti.montel isOpen_ball (fun j ↦ (f (ψ j)).differentiableOn) hlb
  let φ : ℕ → ℕ := ψ ∘ η
  have hφ_mono : StrictMono φ := hψ_mono.comp hη_mono
  have hp_lim' : Tendsto (fun m ↦ p (φ m)) atTop (𝓝 p₀) := hp_lim.comp hη_mono.tendsto_atTop
  have hN_top : Tendsto (fun m ↦ N (φ m)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ hNk (φ m)) hφ_mono.tendsto_atTop
  have hg_lim' : TendstoLocallyUniformlyOn (fun m z ↦ f (φ m) z) g atTop (ball (0 : ℂ) 1) :=
    hg_lim
  have hg0 : g 0 = 1 := by
    have ht := hg_lim'.tendsto_at (mem_ball_self one_pos)
    have hconst : (fun m ↦ f (φ m) 0) = fun _ ↦ (1 : ℂ) := funext fun m ↦ hf0 (φ m)
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hg_van : VanishesOnSeq σ g :=
    vanishesOnSeq_of_tendstoLocallyUniformlyOn (fun m ↦ (f (φ m)).differentiableOn)
      hg_lim' hN_top (fun m ↦ hf_van (φ m))
  have hC_gt_one : 1 < C := by
    have h0 := hf_norm (φ 0); rw [hf0 (φ 0), norm_one] at h0; linarith [(f (φ 0)).seminorm_nonneg]
  have hC1_nn : 0 ≤ C - 1 := sub_nonneg.mpr hC_gt_one.le
  have hg_esem_le := analyticBesovESeminorm_diag_liminf_le hp₀_mem.1 hC_gt_one
    (fun m ↦ (hpk (φ m)).1) hp_lim' (fun m ↦ (f (φ m)).differentiableOn) hg_diff hg_lim'
    fun m ↦ by
      rw [← (f (φ m)).ofReal_seminorm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm_m := hf_norm (φ m)
      rw [hf0 (φ m), norm_one] at hnorm_m
      linarith
  have hg_bound : SatisfiesAnalyticBesovBound (ENNReal.ofReal p₀) (ENNReal.ofReal p₀) g :=
    (satisfiesAnalyticBesovBound_def _ _ _).mpr (hg_esem_le.trans_lt ENNReal.ofReal_lt_top)
  let _ : Fact (1 ≤ ENNReal.ofReal p₀) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp₀_mem.1⟩
  let f₀ : DiskAnalyticBesovSpace (ENNReal.ofReal p₀) (ENNReal.ofReal p₀) :=
    DiskAnalyticBesovSpace.mkOfDifferentiableOn g hg_diff hg_bound
  have hf₀_0 : f₀ 0 = 1 := by
    rw [DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), hg0]
  have hf₀_van : VanishesOnSeq σ f₀ :=
    hg_van.congr fun z hz ↦ (DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem _ _ _ hz).symm
  have hf₀_sem : f₀.seminorm ≤ C - 1 := by
    rw [DiskAnalyticBesovSpace.seminorm_le_iff _ hC1_nn,
      analyticBesovESeminorm_congr _ _ (fun _ hz ↦
        DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem _ _ _ hz)]
    exact hg_esem_le
  have hf₀_norm : ‖f₀‖ ≤ C := by
    rw [DiskAnalyticBesovSpace.norm_def, hf₀_0, norm_one]; linarith
  have hcap_le : analyticBesovCapSeq (ENNReal.ofReal p₀) (ENNReal.ofReal p₀) σ ≤ c := by
    rw [← hC_eq]
    exact (analyticBesovCapSeq_le_of_vanishes hf₀_0 hf₀_van).trans
      (ENNReal.ofReal_le_ofReal hf₀_norm)
  exact ((hc p₀ hp₀_mem).trans_le hcap_le).false

end Continuity

end Complex

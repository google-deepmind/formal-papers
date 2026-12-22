/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Random.EulerTilt

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import PaperLib.NumberTheory.Multiplicative.Random.EulerDerivative
import PaperLib.NumberTheory.Multiplicative.Random.PrimeOscillation
import PaperLib.NumberTheory.Multiplicative.Random.SinglePrimeTilt

/-!
# Sobolev Majorants, Prime-Range Factorizations, and Disjoint-Prime Independence

This module provides the analytic and probabilistic infrastructure underlying the critical
multiplicative chaos barrier method, proved completely under standard Lean axioms:

- `primesBetween` prime-range splitting identities and Euler-product factorizations;
- disjoint-prime independence (`integral_mul_eq_mul_integral_of_disjoint_primes` and
  `iIndepFun_disjoint_blocks`), joint measurability (`measurable_steinhausProd_coord`,
  `measurable_rademacherProd_coord`), and Fubini interchange on compact intervals;
- Sobolev majorants `steinhausSobolevMaj` and `rademacherSobolevMaj` with pointwise domination
  and $L^1$ bounds on short intervals of length $\le 1 / \log z$;
- Mertens prime-reciprocal sum and Euler mean-square ratio estimates on prime intervals $(x, y]$.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace PaperLib.RandomMultiplicative

open _root_.RandomMultiplicative

/-! ### 1. Prime Ranges and Euler-Product Factorizations -/

/-- The finite set of primes $p$ in the half-open interval $(x, y]$, defined via
`Nat.primesLE`. -/
@[expose] noncomputable def primesBetween (x y : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊

/-- Definitional unfolding lemma for `primesBetween`. -/
theorem primesBetween_def (x y : ℝ) :
    primesBetween x y = Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ := rfl

/-- The prime interval $(x, x]$ is empty. -/
@[simp] theorem primesBetween_self (x : ℝ) : primesBetween x x = ∅ := by
  simp [primesBetween]

theorem mem_primesBetween {x y : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesBetween x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [primesBetween, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpy, hp⟩, hnot⟩
    have hy0 : 0 ≤ y := by
      by_contra hlt
      push Not at hlt
      have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (hlt.trans zero_lt_one)
      have hppos : 0 < p := hp.pos
      omega
    have hle : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hpy
    have hgt : x < (p : ℝ) := by
      by_contra hle'
      push Not at hle'
      exact hnot ⟨(Nat.le_floor_iff hx).mpr hle', hp⟩
    exact ⟨hp, hgt, hle⟩
  · rintro ⟨hp, hgt, hle⟩
    have hy0 : 0 ≤ y := hx.trans (hgt.le.trans hle)
    refine ⟨⟨(Nat.le_floor_iff hy0).mpr hle, hp⟩, ?_⟩
    rintro ⟨hpx, _⟩
    exact not_le_of_gt hgt ((Nat.le_floor_iff hx).mp hpx)

theorem primesBetween_prime {x y : ℝ} {p : ℕ} (hp : p ∈ primesBetween x y) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

theorem primesBetween_subset_primesLE (x y : ℝ) : primesBetween x y ⊆ Nat.primesLE ⌊y⌋₊ :=
  Finset.sdiff_subset

theorem disjoint_primesLE_primesBetween (x y : ℝ) :
    Disjoint (Nat.primesLE ⌊x⌋₊) (primesBetween x y) :=
  Finset.disjoint_sdiff

theorem primesLE_union_primesBetween {x y : ℝ} (hxy : x ≤ y) :
    Nat.primesLE ⌊x⌋₊ ∪ primesBetween x y = Nat.primesLE ⌊y⌋₊ := by
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩
  exact Finset.union_sdiff_of_subset hsub

theorem disjoint_primesBetween (x y z : ℝ) :
    Disjoint (primesBetween x y) (primesBetween y z) :=
  Disjoint.mono_left (primesBetween_subset_primesLE x y) (disjoint_primesLE_primesBetween y z)

theorem primesBetween_union {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    primesBetween x y ∪ primesBetween y z = primesBetween x z := by
  ext p
  simp only [Finset.mem_union, primesBetween, Finset.mem_sdiff, Nat.mem_primesLE]
  have h1 : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have h2 : ⌊y⌋₊ ≤ ⌊z⌋₊ := Nat.floor_mono hyz
  constructor
  · rintro (⟨⟨hpy, hp⟩, hpx⟩ | ⟨⟨hpz, hp⟩, hpy⟩)
    · exact ⟨⟨hpy.trans h2, hp⟩, hpx⟩
    · refine ⟨⟨hpz, hp⟩, fun h ↦ hpy ⟨h.1.trans h1, hp⟩⟩
  · rintro ⟨⟨hpz, hp⟩, hpx⟩
    by_cases hpy : p ≤ ⌊y⌋₊
    · exact Or.inl ⟨⟨hpy, hp⟩, hpx⟩
    · exact Or.inr ⟨⟨hpz, hp⟩, fun h ↦ hpy h.1⟩

theorem steinhausProd_union {Ω : Type*} (f : ℕ → Ω → ℂ) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) (t : ℝ) (ω : Ω) :
    steinhausProd f (S₁ ∪ S₂) t ω = steinhausProd f S₁ t ω * steinhausProd f S₂ t ω :=
  Finset.prod_union hdisj

theorem rademacherProd_union {Ω : Type*} (f : ℕ → Ω → ℂ) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) (t : ℝ) (ω : Ω) :
    rademacherProd f (S₁ ∪ S₂) t ω = rademacherProd f S₁ t ω * rademacherProd f S₂ t ω :=
  Finset.prod_union hdisj

theorem steinhausMeanSqSet_union {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    steinhausMeanSqSet (S₁ ∪ S₂) = steinhausMeanSqSet S₁ * steinhausMeanSqSet S₂ :=
  Finset.prod_union hdisj

theorem rademacherMeanSqSet_union {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    rademacherMeanSqSet (S₁ ∪ S₂) = rademacherMeanSqSet S₁ * rademacherMeanSqSet S₂ :=
  Finset.prod_union hdisj

theorem steinhausMeanSqSet_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < steinhausMeanSqSet S := by
  refine Finset.prod_pos fun p hp ↦ inv_pos.mpr ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
  linarith

theorem rademacherMeanSqSet_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < rademacherMeanSqSet S := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
  positivity

theorem eulerProd_eq_steinhausProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {y : ℝ} (hy : 1 ≤ y) (t : ℝ) (ω : Ω) :
    eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω =
      steinhausProd f (Nat.primesLE ⌊y⌋₊) t ω := by
  rw [hf.eulerProd_eq_prod hy (by simp) ω]
  rfl

theorem eulerProd_eq_rademacherProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f) {y : ℝ} (hy : 1 ≤ y) (t : ℝ) (ω : Ω) :
    eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω =
      rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω := by
  rw [hf.eulerProd_eq_prod hy _ ω]
  rfl

/-! ### 2. Disjoint-Prime Independence, Joint Measurability, and Fubini on `[a, b]` -/

/-- Expectation of a product of measurable functions depending on disjoint finite sets of prime
coordinates factors as the product of expectations. -/
theorem integral_mul_eq_mul_integral_of_disjoint_primes {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ)
    {S₁ S₂ : Finset ℕ} (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime)
    (hdisj : Disjoint S₁ S₂) {φ₁ : (S₁ → ℂ) → ℝ} {φ₂ : (S₂ → ℂ) → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    ∫ ω, φ₁ (fun p ↦ f p.val ω) * φ₂ (fun p ↦ f p.val ω) ∂μ =
      (∫ ω, φ₁ (fun p ↦ f p.val ω) ∂μ) * (∫ ω, φ₂ (fun p ↦ f p.val ω) ∂μ) := by
  classical
  let P₁ : Finset {p : ℕ // p.Prime} := S₁.attach.map
    ⟨fun x : S₁ ↦ ⟨x.val, hS₁ x.val x.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {p : ℕ // p.Prime} → ℕ) h)⟩
  let P₂ : Finset {p : ℕ // p.Prime} := S₂.attach.map
    ⟨fun x : S₂ ↦ ⟨x.val, hS₂ x.val x.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {p : ℕ // p.Prime} → ℕ) h)⟩
  have hPdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨⟨p₁, hp₁⟩, _, h1⟩
    rcases Finset.mem_map.mp hx2 with ⟨⟨p₂, hp₂⟩, _, h2⟩
    have hp_eq : p₁ = p₂ := by
      have e1 : p₁ = x.val := congrArg Subtype.val h1
      have e2 : p₂ = x.val := congrArg Subtype.val h2
      exact e1.trans e2.symm
    exact Finset.disjoint_left.mp hdisj hp₁ (hp_eq ▸ hp₂)
  have hind := hf_ind.indepFun_finset P₁ P₂ hPdisj (fun p ↦ hf_meas p.val)
  let ψ₁ : (P₁ → ℂ) → ℝ := fun g ↦
    φ₁ (fun p : S₁ ↦ g ⟨⟨p.val, hS₁ p.val p.property⟩, Finset.mem_map.mpr ⟨p, Finset.mem_attach _
        _, rfl⟩⟩)
  let ψ₂ : (P₂ → ℂ) → ℝ := fun g ↦
    φ₂ (fun p : S₂ ↦ g ⟨⟨p.val, hS₂ p.val p.property⟩, Finset.mem_map.mpr ⟨p, Finset.mem_attach _
        _, rfl⟩⟩)
  have hψ₁ : Measurable ψ₁ := hφ₁.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hψ₂ : Measurable ψ₂ := hφ₂.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hind_ψ : IndepFun (fun ω ↦ φ₁ (fun p ↦ f p.val ω)) (fun ω ↦ φ₂ (fun p ↦ f p.val ω)) μ := by
    simpa [ψ₁, ψ₂, Function.comp_def] using hind.comp hψ₁ hψ₂
  have hm1 : Measurable (fun ω ↦ φ₁ (fun p ↦ f p.val ω)) :=
    hφ₁.comp (Measurable.of_eval fun p ↦ hf_meas p.val)
  have hm2 : Measurable (fun ω ↦ φ₂ (fun p ↦ f p.val ω)) :=
    hφ₂.comp (Measurable.of_eval fun p ↦ hf_meas p.val)
  simpa [Pi.mul_apply] using
    hind_ψ.integral_mul_eq_mul_integral hm1.aestronglyMeasurable hm2.aestronglyMeasurable

/-- Sums of measurable functions over pairwise disjoint prime blocks
$B_0, \dots, B_{K-1} \subseteq S$ are mutually independent under any measure for which the prime
coordinates in $S$ are mutually independent. -/
theorem iIndepFun_disjoint_blocks {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    {S : Finset ℕ} (hν_ind : iIndepFun (fun p : S ↦ f p.val) ν)
    {K : ℕ} (B : ℕ → Finset ℕ) (hBS : ∀ j < K, B j ⊆ S)
    (hBdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (B i) (B j))
    (g : ℕ → ℂ → ℝ) (hg_meas : ∀ j < K, ∀ p ∈ B j, Measurable (g p)) :
    iIndepFun (fun j : Fin K ↦ fun ω ↦ ∑ p ∈ B j.val, g p (f p ω)) ν := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I E hE
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i J hiJ ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hiJ]
    let liftB : ∀ j : Fin K, Finset S := fun j ↦ (B j.val).attach.map
      ⟨fun x : B j.val ↦ ⟨x.val, hBS j.val j.isLt x.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)⟩
    let T₁ : Finset S := liftB i
    let T₂ : Finset S := J.biUnion liftB
    have hTdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_biUnion_right]
      intro j hjJ
      have hij : i.val ≠ j.val := fun h ↦ hiJ (Fin.ext h ▸ hjJ)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨⟨p₁, hp₁⟩, _, h1⟩
      rcases Finset.mem_map.mp hx2 with ⟨⟨p₂, hp₂⟩, _, h2⟩
      have hp_eq : p₁ = p₂ :=
        (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm
      exact Finset.disjoint_left.mp (hBdisj i.val i.isLt j.val j.isLt hij) hp₁ (hp_eq ▸ hp₂)
    have hind := hν_ind.indepFun_finset T₁ T₂ hTdisj (fun p ↦ hf_meas p.val)
    let Φ₁ : (T₁ → ℂ) → ℝ := fun u ↦ ∑ p : T₁, g p.val.val (u p)
    have hΦ₁_meas : Measurable Φ₁ :=
      Finset.measurable_sum Finset.univ fun p _ ↦ by
        rcases Finset.mem_map.mp p.property with ⟨⟨x, hx⟩, _, hx_eq⟩
        have hx' : x = p.val.val := congrArg Subtype.val hx_eq
        exact (hg_meas i.val i.isLt p.val.val (hx' ▸ hx)).comp (measurable_pi_apply p)
    have hpre1 : (fun ω ↦ ∑ p ∈ B i.val, g p (f p ω)) ⁻¹' (E i) =
        (fun ω (p : T₁) ↦ f p.val.val ω) ⁻¹' (Φ₁ ⁻¹' (E i)) := by
      ext ω
      simp only [Set.mem_preimage, Φ₁]
      have hsum : ∑ p : T₁, g p.val.val (f p.val.val ω) = ∑ p ∈ B i.val, g p (f p ω) := by
        rw [Finset.sum_coe_sort T₁ (fun p : S ↦ g p.val (f p.val ω))]
        simp only [T₁, liftB, Finset.sum_map]
        exact Finset.sum_attach (B i.val) fun p ↦ g p (f p ω)
      rw [hsum]
    let Φ₂ : (T₂ → ℂ) → (J → ℝ) := fun u j ↦
      ∑ p ∈ (B j.val.val).attach,
        g p.val (u ⟨⟨p.val, hBS j.val.val j.val.isLt p.property⟩,
          Finset.mem_biUnion.mpr ⟨j.val, j.property,
            Finset.mem_map.mpr ⟨p, Finset.mem_attach _ _, rfl⟩⟩⟩)
    have hΦ₂_meas : Measurable Φ₂ :=
      Measurable.of_eval fun j ↦
        Finset.measurable_sum _ fun p _ ↦
          (hg_meas j.val.val j.val.isLt p.val p.property).comp (measurable_pi_apply _)
    let target₂ : Set (J → ℝ) := Set.univ.pi fun j ↦ E j.val
    have htarget₂_meas : MeasurableSet target₂ :=
      MeasurableSet.univ_pi fun j ↦ hE j.val (Finset.mem_insert_of_mem j.property)
    have hpre2 : (⋂ j ∈ J, (fun ω ↦ ∑ p ∈ B j.val, g p (f p ω)) ⁻¹' (E j)) =
        (fun ω (p : T₂) ↦ f p.val.val ω) ⁻¹' (Φ₂ ⁻¹' target₂) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, target₂, Set.mem_univ_pi, Φ₂]
      constructor
      · intro h j
        have hsum := Finset.sum_attach (B j.val.val) fun p ↦ g p (f p ω)
        simpa only [hsum] using h j.val j.property
      · intro h j hj
        have hsum := Finset.sum_attach (B j.val) fun p ↦ g p (f p ω)
        simpa only [hsum] using h ⟨j, hj⟩
    rw [hpre1, hpre2]
    have hmul := hind.measure_inter_preimage_eq_mul (Φ₁ ⁻¹' (E i)) (Φ₂ ⁻¹' target₂)
      (hΦ₁_meas (hE i (Finset.mem_insert_self i J))) (hΦ₂_meas htarget₂_meas)
    rw [hmul, ← hpre1, ← hpre2, ih (fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))]

/-- Integrating a jointly measurable function over a compact interval $[a, b]$ preserves
measurability in the parameter. -/
theorem measurable_setIntegral_Icc_of_joint {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable (fun ω ↦ ∫ t in Set.Icc a b, F ω t) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc a b))).measurable

/-- Fubini interchange on $G \times [a, b]$ for a bounded jointly measurable function on a
probability space. -/
theorem setIntegral_integral_Icc_swap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    {M : ℝ} (hM : ∀ ω t, |F ω t| ≤ M) {G : Set Ω} (a b : ℝ) :
    ∫ ω in G, (∫ t in Set.Icc a b, F ω t) ∂μ =
      ∫ t in Set.Icc a b, (∫ ω in G, F ω t ∂μ) := by
  have : IsFiniteMeasure (μ.restrict G) := inferInstance
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (Function.uncurry F)
      ((μ.restrict G).prod (volume.restrict (Set.Icc a b))) :=
    Integrable.of_bound hF.aestronglyMeasurable M
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
  exact integral_integral_swap hint

private lemma continuous_prime_cpow_neg_half (p : ℕ) :
    Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := by
  by_cases hp : p = 0
  · subst hp
    have hne : ∀ t : ℝ, -((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
    have hconst : (fun t : ℝ ↦ ((0 : ℕ) : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
        fun _ ↦ 0 := funext fun t ↦ by rw [Nat.cast_zero, Complex.zero_cpow (hne t)]
    rw [hconst]; exact continuous_const
  · refine Continuous.cpow continuous_const ?_
      (fun _ ↦ Or.inl (by exact_mod_cast Nat.pos_of_ne_zero hp))
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg

private lemma measurable_coord_prime_term (S : Finset ℕ) (p : S) :
    Measurable (fun x : (S → ℂ) × ℝ ↦
      x.1 p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (x.2 : ℂ) * Complex.I))) :=
  ((measurable_pi_apply p).comp measurable_fst).mul
    ((continuous_prime_cpow_neg_half p.val).measurable.comp measurable_snd)

theorem measurable_steinhausProd_coord (S : Finset ℕ) :
    Measurable (Function.uncurry fun (g : S → ℂ) (t : ℝ) ↦
      ∏ p : S, (1 - g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹) :=
  Finset.measurable_prod Finset.univ fun p _ ↦
    (measurable_const.sub (measurable_coord_prime_term S p)).inv

theorem measurable_rademacherProd_coord (S : Finset ℕ) :
    Measurable (Function.uncurry fun (g : S → ℂ) (t : ℝ) ↦
      ∏ p : S, (1 + g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) :=
  Finset.measurable_prod Finset.univ fun p _ ↦
    measurable_const.add (measurable_coord_prime_term S p)

private lemma measurable_steinhausProdDeriv_coord (S : Finset ℕ) :
    Measurable (Function.uncurry fun (g : S → ℂ) (t : ℝ) ↦
      ∑ p : S,
        (-((Real.log (p.val : ℝ) : ℂ) * Complex.I) *
          (g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          (1 - g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ) *
          ∏ q ∈ Finset.univ.erase p,
            (1 - g q * (q.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹) :=
  Finset.measurable_sum Finset.univ fun p _ ↦
    ((measurable_const.mul (measurable_coord_prime_term S p)).mul
      ((measurable_const.sub (measurable_coord_prime_term S p)).pow_const (-2 : ℤ))).mul
      (Finset.measurable_prod _ fun q _ ↦
        (measurable_const.sub (measurable_coord_prime_term S q)).inv)

private lemma measurable_rademacherProdDeriv_coord (S : Finset ℕ) :
    Measurable (Function.uncurry fun (g : S → ℂ) (t : ℝ) ↦
      ∑ p : S,
        (-((Real.log (p.val : ℝ) : ℂ) * Complex.I) *
          (g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          ∏ q ∈ Finset.univ.erase p,
            (1 + g q * (q.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) :=
  Finset.measurable_sum Finset.univ fun p _ ↦
    (measurable_const.mul (measurable_coord_prime_term S p)).mul
      (Finset.measurable_prod _ fun q _ ↦
        measurable_const.add (measurable_coord_prime_term S q))

theorem steinhausProd_eq_coord {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) :
    steinhausProd f S t ω =
      ∏ p : S, (1 - f p.val ω * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ := by
  rw [steinhausProd_def, ← Finset.prod_coe_sort S]

theorem rademacherProd_eq_coord {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) :
    rademacherProd f S t ω =
      ∏ p : S, (1 + f p.val ω * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := by
  rw [rademacherProd_def, ← Finset.prod_coe_sort S]

private lemma prod_erase_eq_univ_erase {S : Finset ℕ} (p : S) (h : ℕ → ℂ) :
    ∏ q ∈ S.erase p.val, h q = ∏ q ∈ Finset.univ.erase p, h q.val := by
  classical
  refine Finset.prod_bij (fun q hq ↦ (⟨q, (Finset.mem_erase.mp hq).2⟩ : S)) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro q hq
    exact Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hq).1 (congrArg Subtype.val heq),
      Finset.mem_univ _⟩
  · intro q₁ _ q₂ _ heq; exact congrArg Subtype.val heq
  · intro q hq
    refine ⟨q.val, Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hq).1
        (Subtype.ext heq), q.property⟩,
      Subtype.ext rfl⟩

private lemma steinhausProdDeriv_eq_coord {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ)
    (ω : Ω) :
    steinhausProdDeriv f S t ω =
      ∑ p : S,
        (-((Real.log (p.val : ℝ) : ℂ) * Complex.I) *
          (f p.val ω * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          (1 - f p.val ω * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ) *
          ∏ q ∈ Finset.univ.erase p,
            (1 - f q.val ω * (q.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ := by
  classical
  rw [steinhausProdDeriv_def, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact prod_erase_eq_univ_erase p _

private lemma rademacherProdDeriv_eq_coord {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ)
    (ω : Ω) :
    rademacherProdDeriv f S t ω =
      ∑ p : S,
        (-((Real.log (p.val : ℝ) : ℂ) * Complex.I) *
          (f p.val ω * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          ∏ q ∈ Finset.univ.erase p,
            (1 + f q.val ω * (q.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := by
  classical
  rw [rademacherProdDeriv_def, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact prod_erase_eq_univ_erase p _

theorem norm_steinhausProd_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω t, ‖steinhausProd f S t ω‖ ^ 2 ≤ M := by
  refine ⟨(∏ p ∈ S, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2, sq_nonneg _, fun ω t ↦ ?_⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [steinhausProd_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp_prime := hS p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hsp : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hpos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by
    have : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsp
    linarith
  have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
      (Real.sqrt (p : ℝ))⁻¹ := by
    rw [norm_mul, hf.norm_prime hp_prime ω, one_mul, norm_prime_cpow_half p hp_prime t]
  rw [norm_inv]
  refine inv_anti₀ hpos ?_
  have hrev := norm_sub_norm_le (1 : ℂ) (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
  rw [norm_one, hnorm] at hrev
  linarith

private lemma norm_steinhausProdDeriv_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω t, ‖steinhausProdDeriv f S t ω‖ ^ 2 ≤ M := by
  let P : ℝ := ∏ p ∈ S, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
    exact inv_pos.mpr (by linarith [inv_lt_one_of_one_lt₀ hsp])
  let B : ℝ := ∑ p ∈ S, Real.log (p : ℝ) * ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2 * P
  refine ⟨B ^ 2, sq_nonneg _, fun ω t ↦ ?_⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [steinhausProdDeriv_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hp_prime := hS p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hpos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hsp]
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hnorm_z : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
      (Real.sqrt (p : ℝ))⁻¹ := by
    rw [norm_mul, hf.norm_prime hp_prime ω, one_mul, norm_prime_cpow_half p hp_prime t]
  have hinv_le : ∀ q ∈ S,
      ‖(1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := fun q hq ↦ by
    have hq_p := hS q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_p.two_le
    have hsq : 1 < Real.sqrt (q : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hqpos : 0 < 1 - (Real.sqrt (q : ℝ))⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hsq]
    have hqz : ‖f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
        (Real.sqrt (q : ℝ))⁻¹ := by
      rw [norm_mul, hf.norm_prime hq_p ω, one_mul, norm_prime_cpow_half q hq_p t]
    rw [norm_inv]
    refine inv_anti₀ hqpos ?_
    have hrev := norm_sub_norm_le (1 : ℂ)
      (f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
    rw [norm_one, hqz] at hrev; linarith
  have hzpow : ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ)‖ ≤
      ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2 := by
    rw [zpow_neg, zpow_two, norm_inv, norm_mul, mul_inv, ← norm_inv, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hinv_le p hp) 2
  have herase_le : ∏ q ∈ S.erase p,
      ‖(1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤ P := by
    have h1 : ∏ q ∈ S.erase p,
          ‖(1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        ∏ q ∈ S.erase p, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q hq ↦
        hinv_le q (Finset.mem_of_mem_erase hq)
    refine h1.trans ?_
    have hP_split : P = (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ *
        ∏ q ∈ S.erase p, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := (Finset.mul_prod_erase S _ hp).symm
    have hge1 : 1 ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
      (one_le_inv₀ hpos).mpr (by linarith [inv_pos.mpr (by linarith : 0 < Real.sqrt (p : ℝ))])
    have herase_nn : 0 ≤ ∏ q ∈ S.erase p, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ :=
      Finset.prod_nonneg fun q hq ↦ by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS q (Finset.mem_of_mem_erase hq)).two_le
        have hsq : 1 < Real.sqrt (q : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
        exact inv_nonneg.mpr (by linarith [inv_lt_one_of_one_lt₀ hsq])
    rw [hP_split]
    exact le_mul_of_one_le_left herase_nn hge1
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog, Complex.norm_I, mul_one, hnorm_z, norm_prod]
  have h1 : Real.log (p : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ≤ Real.log (p : ℝ) :=
    mul_le_of_le_one_right hlog (inv_lt_one_of_one_lt₀ hsp).le
  exact mul_le_mul (mul_le_mul h1 hzpow (norm_nonneg _) hlog) herase_le
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

theorem norm_rademacherProd_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω t, ‖rademacherProd f S t ω‖ ^ 2 ≤ M := by
  refine ⟨((2 : ℝ) ^ S.card) ^ 2, sq_nonneg _, fun ω t ↦ ?_⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [rademacherProd_def, norm_prod, ← Finset.prod_const (2 : ℝ)]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp_prime := hS p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hnorm_z : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
      (Real.sqrt (p : ℝ))⁻¹ := by
    rw [norm_mul, hf.norm_prime hp_prime ω, one_mul, norm_prime_cpow_half p hp_prime t]
  calc ‖1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖
      ≤ ‖(1 : ℂ)‖ + ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ :=
        norm_add_le _ _
    _ = 1 + (Real.sqrt (p : ℝ))⁻¹ := by rw [norm_one, hnorm_z]
    _ ≤ 2 := by linarith [inv_lt_one_of_one_lt₀ hsp]

private lemma norm_rademacherProdDeriv_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω t, ‖rademacherProdDeriv f S t ω‖ ^ 2 ≤ M := by
  let B : ℝ := (∑ p ∈ S, Real.log (p : ℝ)) * (2 : ℝ) ^ S.card
  have hB_nn : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun p hp ↦
    Real.log_nonneg (by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      linarith)) (by positivity)
  refine ⟨B ^ 2, sq_nonneg _, fun ω t ↦ ?_⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [rademacherProdDeriv_def]
  refine (norm_sum_le _ _).trans ?_
  rw [show B = ∑ p ∈ S, Real.log (p : ℝ) * (2 : ℝ) ^ S.card by simp only [B, Finset.sum_mul]]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_prime := hS p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hsp : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hnorm_z : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ =
      (Real.sqrt (p : ℝ))⁻¹ := by
    rw [norm_mul, hf.norm_prime hp_prime ω, one_mul, norm_prime_cpow_half p hp_prime t]
  rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog, Complex.norm_I, mul_one, hnorm_z, norm_prod]
  have h1 : Real.log (p : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ≤ Real.log (p : ℝ) :=
    mul_le_of_le_one_right hlog (inv_lt_one_of_one_lt₀ hsp).le
  have h2 : ∏ q ∈ S.erase p,
        ‖1 + f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ≤ (2 : ℝ) ^ S.card := by
    have hprod_le : ∏ q ∈ S.erase p,
          ‖1 + f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ≤
        (2 : ℝ) ^ (S.erase p).card := by
      rw [← Finset.prod_const (2 : ℝ)]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q hq ↦ ?_
      have hq_prime := hS q (Finset.mem_of_mem_erase hq)
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
      have hsq : 1 < Real.sqrt (q : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
      calc ‖1 + f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖
          ≤ 1 + ‖f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ := by
            simpa only [norm_one] using norm_add_le (1 : ℂ) _
        _ = 1 + (Real.sqrt (q : ℝ))⁻¹ := by
            rw [norm_mul, hf.norm_prime hq_prime ω, one_mul, norm_prime_cpow_half q hq_prime t]
        _ ≤ 2 := by linarith [inv_lt_one_of_one_lt₀ hsq]
    exact hprod_le.trans (pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le))
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hlog

/-! ### 3. Sobolev Majorants and $L^1$ Bounds -/

/-- Sobolev majorant dominating $\sup_{t \in [a, b]} |F_S^{(S)}(1/2 + it, \omega)|^2$ via
`sobolev_sq_le_intervalIntegral`. -/
@[expose] noncomputable def steinhausSobolevMaj {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (a b : ℝ)
    (ω : Ω) : ℝ :=
  (2 / (b - a)) * (∫ t in Set.Icc a b, ‖steinhausProd f S t ω‖ ^ 2) +
    (b - a) * (∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2)

/-- Sobolev majorant dominating $\sup_{t \in [a, b]} |F_S^{(R)}(1/2 + it, \omega)|^2$ via
`sobolev_sq_le_intervalIntegral`. -/
@[expose] noncomputable def rademacherSobolevMaj {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ)
    (a b : ℝ) (ω : Ω) : ℝ :=
  (2 / (b - a)) * (∫ t in Set.Icc a b, ‖rademacherProd f S t ω‖ ^ 2) +
    (b - a) * (∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2)

theorem steinhausSobolevMaj_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) {a b : ℝ}
    (hab : a < b) (ω : Ω) :
    0 ≤ steinhausSobolevMaj f S a b ω := by
  have hL : 0 < b - a := sub_pos.mpr hab
  refine add_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    sq_nonneg _)) (mul_nonneg hL.le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))

theorem rademacherSobolevMaj_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) {a b : ℝ}
    (hab : a < b) (ω : Ω) :
    0 ≤ rademacherSobolevMaj f S a b ω := by
  have hL : 0 < b - a := sub_pos.mpr hab
  refine add_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    sq_nonneg _)) (mul_nonneg hL.le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))

theorem norm_steinhausProd_sq_le_sobolevMaj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) (ω : Ω) :
    ‖steinhausProd f S t ω‖ ^ 2 ≤ steinhausSobolevMaj f S a b ω := by
  have h := sobolev_sq_le_intervalIntegral hab
    (fun u _ ↦ (hasDerivAt_steinhausProd hf hS ω u).continuousAt.continuousWithinAt)
    (continuous_steinhausProdDeriv hf hS ω).continuousOn
    (fun u _ ↦ hasDerivAt_steinhausProd hf hS ω u) ht
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h
  exact h

theorem norm_rademacherProd_sq_le_sobolevMaj {Ω : Type*} (f : ℕ → Ω → ℂ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b)
    (ω : Ω) :
    ‖rademacherProd f S t ω‖ ^ 2 ≤ rademacherSobolevMaj f S a b ω := by
  have h := sobolev_sq_le_intervalIntegral hab
    (fun u _ ↦ (hasDerivAt_rademacherProd f hS ω u).continuousAt.continuousWithinAt)
    (continuous_rademacherProdDeriv f hS ω).continuousOn
    (fun u _ ↦ hasDerivAt_rademacherProd f hS ω u) ht
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h
  exact h

/-- `steinhausSobolevMaj` is a measurable function of the prime coordinates `(f p ω)_{p ∈ S}`. -/
theorem exists_measurable_coord_steinhausSobolevMaj (S : Finset ℕ) (a b : ℝ) :
    ∃ φ : (S → ℂ) → ℝ, Measurable φ ∧
      ∀ {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω),
        steinhausSobolevMaj f S a b ω = φ (fun p ↦ f p.val ω) := by
  refine ⟨fun g ↦
    (2 / (b - a)) * (∫ t in Set.Icc a b,
      ‖∏ p : S, (1 - g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2) +
    (b - a) * (∫ t in Set.Icc a b,
      ‖∑ p : S,
        (-((Real.log (p.val : ℝ) : ℂ) * Complex.I) *
          (g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          (1 - g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ) *
          ∏ q ∈ Finset.univ.erase p,
            (1 - g q * (q.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2), ?_, ?_⟩
  · refine (measurable_const.mul (measurable_setIntegral_Icc_of_joint
      ((measurable_steinhausProd_coord S).norm.pow_const 2) a b)).add
      (measurable_const.mul (measurable_setIntegral_Icc_of_joint
        ((measurable_steinhausProdDeriv_coord S).norm.pow_const 2) a b))
  · intro Ω f ω
    simp only [steinhausSobolevMaj, steinhausProd_eq_coord, steinhausProdDeriv_eq_coord]

/-- `rademacherSobolevMaj` is a measurable function of the prime coordinates `(f p ω)_{p ∈ S}`. -/
theorem exists_measurable_coord_rademacherSobolevMaj (S : Finset ℕ) (a b : ℝ) :
    ∃ φ : (S → ℂ) → ℝ, Measurable φ ∧
      ∀ {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω),
        rademacherSobolevMaj f S a b ω = φ (fun p ↦ f p.val ω) := by
  refine ⟨fun g ↦
    (2 / (b - a)) * (∫ t in Set.Icc a b,
      ‖∏ p : S, (1 + g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))‖ ^ 2) +
    (b - a) * (∫ t in Set.Icc a b,
      ‖∑ p : S,
        (-((Real.log (p.val : ℝ) : ℂ) * Complex.I) *
          (g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          ∏ q ∈ Finset.univ.erase p,
            (1 + g q * (q.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))‖ ^ 2), ?_, ?_⟩
  · refine (measurable_const.mul (measurable_setIntegral_Icc_of_joint
      ((measurable_rademacherProd_coord S).norm.pow_const 2) a b)).add
      (measurable_const.mul (measurable_setIntegral_Icc_of_joint
        ((measurable_rademacherProdDeriv_coord S).norm.pow_const 2) a b))
  · intro Ω f ω
    simp only [rademacherSobolevMaj, rademacherProd_eq_coord, rademacherProdDeriv_eq_coord]

/-- The local interval energy `∫ t in Icc a b, ‖steinhausProd f S t ω‖ ^ 2` is a measurable
function of the prime coordinates `(f p ω)_{p ∈ S}`. -/
theorem exists_measurable_coord_steinhausEnergy (S : Finset ℕ) (a b : ℝ) :
    ∃ φ : (S → ℂ) → ℝ, Measurable φ ∧
      ∀ {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω),
        (∫ t in Set.Icc a b, ‖steinhausProd f S t ω‖ ^ 2) = φ (fun p ↦ f p.val ω) := by
  refine ⟨fun g ↦ ∫ t in Set.Icc a b,
      ‖∏ p : S, (1 - g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2,
    measurable_setIntegral_Icc_of_joint ((measurable_steinhausProd_coord S).norm.pow_const 2) a b,
    fun f ω ↦ by simp only [steinhausProd_eq_coord]⟩

/-- The local interval energy `∫ t in Icc a b, ‖rademacherProd f S t ω‖ ^ 2` is a measurable
function of the prime coordinates `(f p ω)_{p ∈ S}`. -/
theorem exists_measurable_coord_rademacherEnergy (S : Finset ℕ) (a b : ℝ) :
    ∃ φ : (S → ℂ) → ℝ, Measurable φ ∧
      ∀ {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω),
        (∫ t in Set.Icc a b, ‖rademacherProd f S t ω‖ ^ 2) = φ (fun p ↦ f p.val ω) := by
  refine ⟨fun g ↦ ∫ t in Set.Icc a b,
      ‖∏ p : S, (1 + g p * (p.val : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))‖ ^ 2,
    measurable_setIntegral_Icc_of_joint ((measurable_rademacherProd_coord S).norm.pow_const 2) a b,
    fun f ω ↦ by simp only [rademacherProd_eq_coord]⟩

/-- Expectation bound for `steinhausSobolevMaj` on an interval of length $\le 1 / \log z$. -/
theorem IsSteinhausRandomMult.integral_steinhausSobolevMaj_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f)
    {S : Finset ℕ} {z a b : ℝ} (hS : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hSz : S ⊆ Nat.primesLE ⌊z⌋₊) (hz : 2 ≤ z) (hab : a < b)
    (hlen : (b - a) * Real.log z ≤ 1) :
    Integrable (steinhausSobolevMaj f S a b) μ ∧
      ∫ ω, steinhausSobolevMaj f S a b ω ∂μ ≤ 9000 * steinhausMeanSqSet S := by
  have := hf.isProbabilityMeasure
  have hS' : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  have hL : 0 < b - a := sub_pos.mpr hab
  have hvol : volume.real (Set.Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hL.le]
  obtain ⟨M₁, hM₁, hbd₁⟩ := norm_steinhausProd_sq_bound hf hS'
  obtain ⟨M₂, hM₂, hbd₂⟩ := norm_steinhausProdDeriv_sq_bound hf hS'
  have hF₁_meas : Measurable (Function.uncurry fun ω t ↦ ‖steinhausProd f S t ω‖ ^ 2) := by
    have h := ((measurable_steinhausProd_coord S).norm.pow_const 2).comp
      ((Measurable.of_eval fun p : S ↦ (hf.measurable p.val).comp measurable_fst).prodMk
        measurable_snd)
    convert h using 1; ext ⟨ω, t⟩; simp [steinhausProd_eq_coord]
  have hF₂_meas : Measurable (Function.uncurry fun ω t ↦ ‖steinhausProdDeriv f S t ω‖ ^ 2) := by
    have h := ((measurable_steinhausProdDeriv_coord S).norm.pow_const 2).comp
      ((Measurable.of_eval fun p : S ↦ (hf.measurable p.val).comp measurable_fst).prodMk
        measurable_snd)
    convert h using 1; ext ⟨ω, t⟩; simp [steinhausProdDeriv_eq_coord]
  have hint₁ : Integrable (fun ω ↦ ∫ t in Set.Icc a b, ‖steinhausProd f S t ω‖ ^ 2) μ :=
    Integrable.of_bound (measurable_setIntegral_Icc_of_joint hF₁_meas a b).aestronglyMeasurable
      ((b - a) * M₁) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          sq_nonneg _)]
        calc ∫ t in Set.Icc a b, ‖steinhausProd f S t ω‖ ^ 2
            ≤ ∫ _t in Set.Icc a b, M₁ := setIntegral_mono_on
              (Integrable.of_bound
                ((hF₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M₁
                (Eventually.of_forall fun t ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd₁ ω t))
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t _ ↦ hbd₁ ω t
          _ = (b - a) * M₁ := by rw [setIntegral_const, smul_eq_mul, hvol])
  have hint₂ : Integrable (fun ω ↦ ∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2) μ :=
    Integrable.of_bound (measurable_setIntegral_Icc_of_joint hF₂_meas a b).aestronglyMeasurable
      ((b - a) * M₂) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          sq_nonneg _)]
        calc ∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2
            ≤ ∫ _t in Set.Icc a b, M₂ := setIntegral_mono_on
              (Integrable.of_bound
                ((hF₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M₂
                (Eventually.of_forall fun t ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd₂ ω t))
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t _ ↦ hbd₂ ω t
          _ = (b - a) * M₂ := by rw [setIntegral_const, smul_eq_mul, hvol])
  have hmaj_int : Integrable (steinhausSobolevMaj f S a b) μ :=
    (hint₁.const_mul (2 / (b - a))).add (hint₂.const_mul (b - a))
  refine ⟨hmaj_int, ?_⟩
  have hswap₁ : ∫ ω, (∫ t in Set.Icc a b, ‖steinhausProd f S t ω‖ ^ 2) ∂μ =
      (b - a) * steinhausMeanSqSet S := by
    have hs := setIntegral_integral_Icc_swap (μ := μ) hF₁_meas
      (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd₁ ω t) (G := Set.univ) a b
    simp only [Measure.restrict_univ] at hs
    rw [hs]
    have heq : (fun t ↦ ∫ ω, ‖steinhausProd f S t ω‖ ^ 2 ∂μ) = fun _ ↦ steinhausMeanSqSet S :=
      funext fun t ↦ IsSteinhausRandomMult.integral_norm_steinhausProd_sq hf hS' t
    rw [heq, setIntegral_const, smul_eq_mul, hvol]
  have hD_le : ∀ t : ℝ, ∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ ≤
      8000 * (Real.log z) ^ 2 * steinhausMeanSqSet S := fun t ↦ by
    have h1 := IsSteinhausRandomMult.integral_norm_steinhausProdDeriv_sq_le hf hS t
    have hsum1 : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 4 * Real.log z :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSz fun p hp _ ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)).trans
        (PaperLib.AnalyticNumberTheory.sum_primesLE_log_div_le hz)
    have hsum2 : ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 4 * (Real.log z) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSz fun p hp _ ↦ by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
        positivity).trans (PaperLib.AnalyticNumberTheory.sum_primesLE_log_sq_div_le hz)
    have hsum1_nn : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := Finset.sum_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS' p hp).two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hsq1 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2 ≤ (4 * Real.log z) ^ 2 :=
      pow_le_pow_left₀ hsum1_nn hsum1 2
    have hM_nn : 0 ≤ steinhausMeanSqSet S := (steinhausMeanSqSet_pos hS').le
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hM_nn)
    nlinarith
  have hswap₂ : ∫ ω, (∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2) ∂μ ≤
      (b - a) * (8000 * (Real.log z) ^ 2 * steinhausMeanSqSet S) := by
    have hs := setIntegral_integral_Icc_swap (μ := μ) hF₂_meas
      (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd₂ ω t) (G := Set.univ) a b
    simp only [Measure.restrict_univ] at hs
    rw [hs]
    have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hmeas_t : Measurable (fun t ↦ ∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ) :=
      (hF₂_meas.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
    have hint_t : IntegrableOn (fun t ↦ ∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ)
        (Set.Icc a b) volume :=
      Integrable.of_bound hmeas_t.aestronglyMeasurable M₂ (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        calc ∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ
            ≤ ∫ _ω, M₂ ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const M₂) (Eventually.of_forall fun ω ↦ hbd₂ ω t)
          _ = M₂ := by simp)
    calc ∫ t in Set.Icc a b, (∫ ω, ‖steinhausProdDeriv f S t ω‖ ^ 2 ∂μ)
        ≤ ∫ _t in Set.Icc a b, (8000 * (Real.log z) ^ 2 * steinhausMeanSqSet S) :=
          setIntegral_mono_on hint_t (integrableOn_const
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t _ ↦ hD_le t
      _ = (b - a) * (8000 * (Real.log z) ^ 2 * steinhausMeanSqSet S) := by
          rw [setIntegral_const, smul_eq_mul, hvol]
  have hadd : ∫ ω, steinhausSobolevMaj f S a b ω ∂μ =
      (2 / (b - a)) * (∫ ω, (∫ t in Set.Icc a b, ‖steinhausProd f S t ω‖ ^ 2) ∂μ) +
        (b - a) * (∫ ω, (∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2) ∂μ) := by
    have h1 := integral_add (hint₁.const_mul (2 / (b - a))) (hint₂.const_mul (b - a))
    simpa only [steinhausSobolevMaj, integral_const_mul] using h1
  rw [hadd, hswap₁]
  have h1 : (2 / (b - a)) * ((b - a) * steinhausMeanSqSet S) = 2 * steinhausMeanSqSet S := by
    field_simp [hL.ne']
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hlen_sq : ((b - a) * Real.log z) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hL.le hlogz_nn]
  have hM_nn : 0 ≤ steinhausMeanSqSet S := (steinhausMeanSqSet_pos hS').le
  have h2 : (b - a) * (∫ ω, (∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2) ∂μ) ≤
      8000 * steinhausMeanSqSet S := by
    calc (b - a) * (∫ ω, (∫ t in Set.Icc a b, ‖steinhausProdDeriv f S t ω‖ ^ 2) ∂μ)
        ≤ (b - a) * ((b - a) * (8000 * (Real.log z) ^ 2 * steinhausMeanSqSet S)) :=
          mul_le_mul_of_nonneg_left hswap₂ hL.le
      _ = 8000 * ((b - a) * Real.log z) ^ 2 * steinhausMeanSqSet S := by ring
      _ ≤ 8000 * 1 * steinhausMeanSqSet S := by nlinarith
      _ = 8000 * steinhausMeanSqSet S := by ring
  linarith

/-- Expectation bound for `rademacherSobolevMaj` on an interval of length $\le 1 / \log z$. -/
theorem IsRademacherRandomMult.integral_rademacherSobolevMaj_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f)
    {S : Finset ℕ} {z a b : ℝ} (hS : ∀ p ∈ S, p.Prime)
    (hSz : S ⊆ Nat.primesLE ⌊z⌋₊) (hz : 2 ≤ z) (hab : a < b)
    (hlen : (b - a) * Real.log z ≤ 1) :
    Integrable (rademacherSobolevMaj f S a b) μ ∧
      ∫ ω, rademacherSobolevMaj f S a b ω ∂μ ≤ 9000 * rademacherMeanSqSet S := by
  have := hf.isProbabilityMeasure
  have hL : 0 < b - a := sub_pos.mpr hab
  have hvol : volume.real (Set.Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hL.le]
  obtain ⟨M₁, hM₁, hbd₁⟩ := norm_rademacherProd_sq_bound hf hS
  obtain ⟨M₂, hM₂, hbd₂⟩ := norm_rademacherProdDeriv_sq_bound hf hS
  have hF₁_meas : Measurable (Function.uncurry fun ω t ↦ ‖rademacherProd f S t ω‖ ^ 2) := by
    have h := ((measurable_rademacherProd_coord S).norm.pow_const 2).comp
      ((Measurable.of_eval fun p : S ↦ (hf.measurable p.val).comp measurable_fst).prodMk
        measurable_snd)
    convert h using 1; ext ⟨ω, t⟩; simp [rademacherProd_eq_coord]
  have hF₂_meas : Measurable (Function.uncurry fun ω t ↦ ‖rademacherProdDeriv f S t ω‖ ^ 2) := by
    have h := ((measurable_rademacherProdDeriv_coord S).norm.pow_const 2).comp
      ((Measurable.of_eval fun p : S ↦ (hf.measurable p.val).comp measurable_fst).prodMk
        measurable_snd)
    convert h using 1; ext ⟨ω, t⟩; simp [rademacherProdDeriv_eq_coord]
  have hint₁ : Integrable (fun ω ↦ ∫ t in Set.Icc a b, ‖rademacherProd f S t ω‖ ^ 2) μ :=
    Integrable.of_bound (measurable_setIntegral_Icc_of_joint hF₁_meas a b).aestronglyMeasurable
      ((b - a) * M₁) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          sq_nonneg _)]
        calc ∫ t in Set.Icc a b, ‖rademacherProd f S t ω‖ ^ 2
            ≤ ∫ _t in Set.Icc a b, M₁ := setIntegral_mono_on
              (Integrable.of_bound
                ((hF₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M₁
                (Eventually.of_forall fun t ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd₁ ω t))
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t _ ↦ hbd₁ ω t
          _ = (b - a) * M₁ := by rw [setIntegral_const, smul_eq_mul, hvol])
  have hint₂ : Integrable (fun ω ↦ ∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2) μ :=
    Integrable.of_bound (measurable_setIntegral_Icc_of_joint hF₂_meas a b).aestronglyMeasurable
      ((b - a) * M₂) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          sq_nonneg _)]
        calc ∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2
            ≤ ∫ _t in Set.Icc a b, M₂ := setIntegral_mono_on
              (Integrable.of_bound
                ((hF₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M₂
                (Eventually.of_forall fun t ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd₂ ω t))
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun t _ ↦ hbd₂ ω t
          _ = (b - a) * M₂ := by rw [setIntegral_const, smul_eq_mul, hvol])
  have hmaj_int : Integrable (rademacherSobolevMaj f S a b) μ :=
    (hint₁.const_mul (2 / (b - a))).add (hint₂.const_mul (b - a))
  refine ⟨hmaj_int, ?_⟩
  have hswap₁ : ∫ ω, (∫ t in Set.Icc a b, ‖rademacherProd f S t ω‖ ^ 2) ∂μ =
      (b - a) * rademacherMeanSqSet S := by
    have hs := setIntegral_integral_Icc_swap (μ := μ) hF₁_meas
      (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd₁ ω t) (G := Set.univ) a b
    simp only [Measure.restrict_univ] at hs
    rw [hs]
    have heq : (fun t ↦ ∫ ω, ‖rademacherProd f S t ω‖ ^ 2 ∂μ) = fun _ ↦ rademacherMeanSqSet S :=
      funext fun t ↦ IsRademacherRandomMult.integral_norm_rademacherProd_sq hf hS t
    rw [heq, setIntegral_const, smul_eq_mul, hvol]
  have hD_le : ∀ t : ℝ, ∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ ≤
      20 * (Real.log z) ^ 2 * rademacherMeanSqSet S := fun t ↦ by
    have h1 := IsRademacherRandomMult.integral_norm_rademacherProdDeriv_sq_le hf hS t
    have hsum1 : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 4 * Real.log z :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSz fun p hp _ ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)).trans
        (PaperLib.AnalyticNumberTheory.sum_primesLE_log_div_le hz)
    have hsum2 : ∑ p ∈ S, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 4 * (Real.log z) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSz fun p hp _ ↦ by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
        positivity).trans (PaperLib.AnalyticNumberTheory.sum_primesLE_log_sq_div_le hz)
    have hsum1_nn : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := Finset.sum_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hsq1 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ^ 2 ≤ (4 * Real.log z) ^ 2 :=
      pow_le_pow_left₀ hsum1_nn hsum1 2
    have hM_nn : 0 ≤ rademacherMeanSqSet S := (rademacherMeanSqSet_pos hS).le
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hM_nn)
    nlinarith
  have hswap₂ : ∫ ω, (∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2) ∂μ ≤
      (b - a) * (20 * (Real.log z) ^ 2 * rademacherMeanSqSet S) := by
    have hs := setIntegral_integral_Icc_swap (μ := μ) hF₂_meas
      (fun ω t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd₂ ω t) (G := Set.univ) a b
    simp only [Measure.restrict_univ] at hs
    rw [hs]
    have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hmeas_t : Measurable (fun t ↦ ∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ) :=
      (hF₂_meas.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
    have hint_t : IntegrableOn (fun t ↦ ∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ)
        (Set.Icc a b) volume :=
      Integrable.of_bound hmeas_t.aestronglyMeasurable M₂ (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        calc ∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ
            ≤ ∫ _ω, M₂ ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const M₂) (Eventually.of_forall fun ω ↦ hbd₂ ω t)
          _ = M₂ := by simp)
    calc ∫ t in Set.Icc a b, (∫ ω, ‖rademacherProdDeriv f S t ω‖ ^ 2 ∂μ)
        ≤ ∫ _t in Set.Icc a b, (20 * (Real.log z) ^ 2 * rademacherMeanSqSet S) :=
          setIntegral_mono_on hint_t (integrableOn_const
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t _ ↦ hD_le t
      _ = (b - a) * (20 * (Real.log z) ^ 2 * rademacherMeanSqSet S) := by
          rw [setIntegral_const, smul_eq_mul, hvol]
  have hadd : ∫ ω, rademacherSobolevMaj f S a b ω ∂μ =
      (2 / (b - a)) * (∫ ω, (∫ t in Set.Icc a b, ‖rademacherProd f S t ω‖ ^ 2) ∂μ) +
        (b - a) * (∫ ω, (∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2) ∂μ) := by
    have h1 := integral_add (hint₁.const_mul (2 / (b - a))) (hint₂.const_mul (b - a))
    simpa only [rademacherSobolevMaj, integral_const_mul] using h1
  rw [hadd, hswap₁]
  have h1 : (2 / (b - a)) * ((b - a) * rademacherMeanSqSet S) = 2 * rademacherMeanSqSet S := by
    field_simp [hL.ne']
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hlen_sq : ((b - a) * Real.log z) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hL.le hlogz_nn]
  have hM_nn : 0 ≤ rademacherMeanSqSet S := (rademacherMeanSqSet_pos hS).le
  have h2 : (b - a) * (∫ ω, (∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2) ∂μ) ≤
      20 * rademacherMeanSqSet S := by
    calc (b - a) * (∫ ω, (∫ t in Set.Icc a b, ‖rademacherProdDeriv f S t ω‖ ^ 2) ∂μ)
        ≤ (b - a) * ((b - a) * (20 * (Real.log z) ^ 2 * rademacherMeanSqSet S)) :=
          mul_le_mul_of_nonneg_left hswap₂ hL.le
      _ = 20 * ((b - a) * Real.log z) ^ 2 * rademacherMeanSqSet S := by ring
      _ ≤ 20 * 1 * rademacherMeanSqSet S := by nlinarith
      _ = 20 * rademacherMeanSqSet S := by ring
  linarith

/-! ### 4. Mertens Prime-Sum Comparison Helpers -/

theorem sum_inv_prime_between_bounds {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmert : ∀ u : ℝ, 2 ≤ u →
      c₁ * Real.log u ≤ steinhausMeanSqSet (Nat.primesLE ⌊u⌋₊) ∧
        steinhausMeanSqSet (Nat.primesLE ⌊u⌋₊) ≤ c₂ * Real.log u)
    {x y : ℝ} (hx : 11 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log y / Real.log x) - Real.log (c₂ / c₁) - 2 ≤
        ∑ p ∈ primesBetween x y, 1 / (p : ℝ) ∧
      ∑ p ∈ primesBetween x y, 1 / (p : ℝ) ≤
        Real.log (Real.log y / Real.log x) + Real.log (c₂ / c₁) := by
  have hx2 : 2 ≤ x := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hdisj := disjoint_primesLE_primesBetween x y
  have hunion := primesLE_union_primesBetween hxy
  have hprod_eq : steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) =
      steinhausMeanSqSet (Nat.primesLE ⌊x⌋₊) * steinhausMeanSqSet (primesBetween x y) := by
    rw [← hunion, steinhausMeanSqSet_union hdisj]
  have hMx_pos : 0 < steinhausMeanSqSet (Nat.primesLE ⌊x⌋₊) :=
    steinhausMeanSqSet_pos fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hMxy_pos : 0 < steinhausMeanSqSet (primesBetween x y) :=
    steinhausMeanSqSet_pos fun p hp ↦ primesBetween_prime hp
  have hMxy_eq : steinhausMeanSqSet (primesBetween x y) =
      steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) / steinhausMeanSqSet (Nat.primesLE ⌊x⌋₊) := by
    rw [hprod_eq, mul_div_cancel_left₀ _ hMx_pos.ne']
  have hMxy_lo : (c₁ / c₂) * (Real.log y / Real.log x) ≤
      steinhausMeanSqSet (primesBetween x y) := by
    rw [hMxy_eq]
    have h1 := (hmert y hy2).1
    have h2 := (hmert x hx2).2
    have hnum_nn : 0 ≤ steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) :=
      (steinhausMeanSqSet_pos fun p hp ↦ (Nat.mem_primesLE.mp hp).2).le
    rw [show (c₁ / c₂) * (Real.log y / Real.log x) = (c₁ * Real.log y) / (c₂ * Real.log x) by ring]
    exact div_le_div₀ hnum_nn h1 hMx_pos h2
  have hMxy_hi : steinhausMeanSqSet (primesBetween x y) ≤
      (c₂ / c₁) * (Real.log y / Real.log x) := by
    rw [hMxy_eq]
    have h1 := (hmert y hy2).2
    have h2 := (hmert x hx2).1
    rw [show (c₂ / c₁) * (Real.log y / Real.log x) = (c₂ * Real.log y) / (c₁ * Real.log x) by ring]
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hlogM_eq : Real.log (steinhausMeanSqSet (primesBetween x y)) =
      ∑ p ∈ primesBetween x y, (-Real.log (1 - 1 / (p : ℝ))) := by
    rw [steinhausMeanSqSet_def, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ ↦ Real.log_inv _
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesBetween_prime hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
      exact inv_ne_zero (by linarith)
  have hterm_lo : ∀ p ∈ primesBetween x y, 1 / (p : ℝ) ≤ -Real.log (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesBetween_prime hp).two_le
    have h1 : 1 - 1 / (p : ℝ) > 0 := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
      linarith
    have h2 := Real.log_le_sub_one_of_pos h1
    linarith
  have hterm_hi : ∀ p ∈ primesBetween x y,
      -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) + 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    intro p hp
    have hp_mem := (mem_primesBetween (by linarith)).mp hp
    have hp11 : (11 : ℝ) < (p : ℝ) := by linarith [hp_mem.2.1]
    have hu : |1 / (p : ℝ)| ≤ 4 / 5 := by
      rw [abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have happrox := abs_neg_log_one_sub_sub_le hu
    have hle := (abs_le.mp happrox).2
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))] at hle
    have hsp : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hsp2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hquad : (1 / (p : ℝ)) ^ 2 / 2 + 5 * (1 / (p : ℝ)) ^ 3 ≤
        1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have h1 : 5 * (1 / (p : ℝ)) ^ 3 ≤ (1 / (p : ℝ)) ^ 2 / 2 := by
        have : (1 / (p : ℝ)) ^ 3 = (1 / (p : ℝ)) ^ 2 * (1 / (p : ℝ)) := by ring
        rw [this]
        have : 5 * (1 / (p : ℝ)) ≤ 1 / 2 := by
          rw [show 5 * (1 / (p : ℝ)) = 5 / (p : ℝ) by ring,
            div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith [sq_nonneg (1 / (p : ℝ))]
      have h2 : (1 / (p : ℝ)) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        rw [show (1 / (p : ℝ)) ^ 2 = 1 / ((p : ℝ) * (p : ℝ)) by ring]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsp (by linarith))
      linarith
    linarith
  have htail_le : ∑ p ∈ primesBetween x y, 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 :=
    sum_rpow_neg_three_halves_le fun p hp ↦ (primesBetween_prime hp).two_le
  have hlog_lo : Real.log (Real.log y / Real.log x) - Real.log (c₂ / c₁) ≤
      Real.log (steinhausMeanSqSet (primesBetween x y)) := by
    have h1 := Real.log_le_log (by positivity) hMxy_lo
    rw [Real.log_mul (by positivity) (by positivity),
      show c₁ / c₂ = (c₂ / c₁)⁻¹ by field_simp, Real.log_inv] at h1
    linarith
  have hlog_hi : Real.log (steinhausMeanSqSet (primesBetween x y)) ≤
      Real.log (Real.log y / Real.log x) + Real.log (c₂ / c₁) := by
    have h1 := Real.log_le_log hMxy_pos hMxy_hi
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    linarith
  constructor
  · have hsum_hi : Real.log (steinhausMeanSqSet (primesBetween x y)) ≤
        (∑ p ∈ primesBetween x y, 1 / (p : ℝ)) +
          ∑ p ∈ primesBetween x y, 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [hlogM_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm_hi
    linarith
  · have hsum_lo : ∑ p ∈ primesBetween x y, 1 / (p : ℝ) ≤
        Real.log (steinhausMeanSqSet (primesBetween x y)) := by
      rw [hlogM_eq]
      exact Finset.sum_le_sum hterm_lo
    linarith

theorem steinhaus_meanSq_ratio_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmert : ∀ u : ℝ, 2 ≤ u →
      c₁ * Real.log u ≤ steinhausMeanSqSet (Nat.primesLE ⌊u⌋₊) ∧
        steinhausMeanSqSet (Nat.primesLE ⌊u⌋₊) ≤ c₂ * Real.log u)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    steinhausMeanSqSet (primesBetween x y) ≤ (c₂ / c₁) * (Real.log y / Real.log x) := by
  have hy : 2 ≤ y := hx.trans hxy
  have hMx_pos : 0 < steinhausMeanSqSet (Nat.primesLE ⌊x⌋₊) :=
    steinhausMeanSqSet_pos fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hprod : steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) =
      steinhausMeanSqSet (Nat.primesLE ⌊x⌋₊) * steinhausMeanSqSet (primesBetween x y) := by
    rw [← primesLE_union_primesBetween hxy,
      steinhausMeanSqSet_union (disjoint_primesLE_primesBetween x y)]
  rw [show steinhausMeanSqSet (primesBetween x y) =
      steinhausMeanSqSet (Nat.primesLE ⌊y⌋₊) / steinhausMeanSqSet (Nat.primesLE ⌊x⌋₊) by
    rw [hprod, mul_div_cancel_left₀ _ hMx_pos.ne']]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  rw [show (c₂ / c₁) * (Real.log y / Real.log x) = (c₂ * Real.log y) / (c₁ * Real.log x) by ring]
  exact div_le_div₀ (by positivity) (hmert y hy).2 (by positivity) (hmert x hx).1

theorem rademacher_meanSq_ratio_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmert : ∀ u : ℝ, 2 ≤ u →
      c₁ * Real.log u ≤ rademacherMeanSqSet (Nat.primesLE ⌊u⌋₊) ∧
        rademacherMeanSqSet (Nat.primesLE ⌊u⌋₊) ≤ c₂ * Real.log u)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    rademacherMeanSqSet (primesBetween x y) ≤ (c₂ / c₁) * (Real.log y / Real.log x) := by
  have hy : 2 ≤ y := hx.trans hxy
  have hMx_pos : 0 < rademacherMeanSqSet (Nat.primesLE ⌊x⌋₊) :=
    rademacherMeanSqSet_pos fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hprod : rademacherMeanSqSet (Nat.primesLE ⌊y⌋₊) =
      rademacherMeanSqSet (Nat.primesLE ⌊x⌋₊) * rademacherMeanSqSet (primesBetween x y) := by
    rw [← primesLE_union_primesBetween hxy,
      rademacherMeanSqSet_union (disjoint_primesLE_primesBetween x y)]
  rw [show rademacherMeanSqSet (primesBetween x y) =
      rademacherMeanSqSet (Nat.primesLE ⌊y⌋₊) / rademacherMeanSqSet (Nat.primesLE ⌊x⌋₊) by
    rw [hprod, mul_div_cancel_left₀ _ hMx_pos.ne']]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  rw [show (c₂ / c₁) * (Real.log y / Real.log x) = (c₂ * Real.log y) / (c₁ * Real.log x) by ring]
  exact div_le_div₀ (by positivity) (hmert y hy).2 (by positivity) (hmert x hx).1


end PaperLib.RandomMultiplicative

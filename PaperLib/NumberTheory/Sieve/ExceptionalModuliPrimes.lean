module

public import PaperLib.NumberTheory.Sieve.SharpBrunTitchmarsh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
import PaperLib.NumberTheory.LFunctions.InghamZeroDensity
import PaperLib.NumberTheory.LSeries.DirichletConvexity
import PaperLib.NumberTheory.LSeries.HighSigmaDensity
import PaperLib.NumberTheory.LSeries.FamilyZeroDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exceptional-Modulus Prime Lower Bound at Level `x ^ (373 / 1000)`

This file proves an unconditional exceptional-modulus lower bound for primes in arithmetic
progressions `Nat.primeCountingMod x n c` at level `n ≤ x ^ (373 / 1000)` for moduli with
bounded Euler factor `∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ E₀`, under
standard Lean axioms.

## Main declarations

- `PaperLib.Nat.exists_exceptionalModuli_primeCountingMod_ge`: unconditional lower bound
  `Nat.primeCountingMod x n c ≥ x / (2 * n.totient * Real.log x)` for all
  `1 ≤ n ≤ x ^ (373 / 1000)` with bounded Euler factor and no divisor in an exceptional set
  `calE` of cardinality at most `C_E * (Real.log x) ^ C₂` with elements exceeding
  `(Real.log x) ^ K₁`.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset PaperLib
open scoped Topology ComplexConjugate

/-! ### Section 1: Elementary analytic and summation helpers -/

private lemma sum_union_le_add {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s₁ ∪ s₂, 0 ≤ f a) :
    (∑ a ∈ s₁ ∪ s₂, f a) ≤ (∑ a ∈ s₁, f a) + (∑ a ∈ s₂, f a) := by
  have := sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a :=
    sum_nonneg fun a ha ↦ hf a (mem_union_left _ (mem_of_mem_inter_left ha))
  linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_add fun b _ ↦ hf b).trans (add_le_add le_rfl ih)

private lemma card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod q)) 1
  simp only [ZMod.inv_one, map_one, mul_one, sum_const, card_univ, nsmul_eq_mul, ↓reduceIte] at h
  exact_mod_cast h

private lemma harmonic_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Icc 1 N, ((k : ℝ))⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp; ring
      linarith [ih hm1]

private lemma seven_le_of_exp_two_le {x : ℝ} (hx : Real.exp 2 ≤ x) : (7 : ℝ) ≤ x := by
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [h2, hsq, hx]

private lemma two_le_log_of_exp_two_le {x : ℝ} (hx : Real.exp 2 ≤ x) : 2 ≤ Real.log x := by
  have := Real.log_le_log (Real.exp_pos 2) hx; rwa [Real.log_exp] at this

private lemma log_le_two_log {a x : ℝ} (ha : 0 < a) (hax : a ≤ x ^ 2) :
    Real.log a ≤ 2 * Real.log x := by
  have h := Real.log_le_log ha hax; rwa [Real.log_pow, Nat.cast_ofNat] at h

private lemma rpow_le_self_of_le_one {x a : ℝ} (hx : 1 ≤ x) (ha : a ≤ 1) : x ^ a ≤ x :=
  (Real.rpow_le_rpow_of_exponent_le hx ha).trans (by rw [Real.rpow_one])

private lemma dyadic_pow_bounds {y : ℝ} (hy : 1 ≤ y) :
    (2 : ℝ) ^ Nat.log 2 ⌊y⌋₊ ≤ y ∧ y ≤ (2 : ℝ) ^ (Nat.log 2 ⌊y⌋₊ + 1) := by
  have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_cast)
  exact ⟨(by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊y⌋₊ ≠ 0) :
      (2 : ℝ) ^ Nat.log 2 ⌊y⌋₊ ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith)),
    (Nat.lt_floor_add_one y).le.trans
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) ⌊y⌋₊)⟩

private lemma mul_rpow_combine_le {a c x β γ f B : ℝ} (hx : 0 < x)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (ha : a ≤ x ^ β) (hB : c * x ^ (β + γ) * f ≤ B) :
    a * (c * x ^ γ * f) ≤ B := by
  have h1 := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ c * x ^ γ * f by have := Real.rpow_nonneg hx.le γ; positivity)
  rw [show x ^ β * (c * x ^ γ * f) = c * x ^ (β + γ) * f by rw [Real.rpow_add hx]; ring] at h1
  linarith

private lemma strip_dyadic_box_count_le {x y : ℝ} (hx : Real.exp 2 ≤ x)
    (hy1 : 1 ≤ y) (hyx : y ≤ x) :
    ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * ((Nat.log 2 ⌊y⌋₊ + 2 : ℕ) : ℝ) ≤ 8 * (Real.log x) ^ 2 := by
  have hlog2 := two_le_log_of_exp_two_le hx
  have hlog_y := Real.log_le_log (by positivity) (dyadic_pow_bounds hy1).1
  rw [Real.log_pow] at hlog_y
  have hlog2_y : ((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log y := by nlinarith [Real.half_le_log_two]
  have hM : ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have := Nat.floor_le (by linarith : 0 ≤ Real.log x); push_cast; linarith
  have hJ : ((Nat.log 2 ⌊y⌋₊ + 2 : ℕ) : ℝ) ≤ 4 * Real.log x := by
    have := Real.log_le_log (by linarith) hyx; push_cast; linarith
  linarith [mul_le_mul hM hJ (Nat.cast_nonneg _) (by positivity)]

private lemma rpow_log_log_div_log {x : ℝ} (hx : Real.exp 1 < x) (a : ℝ) :
    x ^ (a * Real.log (Real.log x) / Real.log x) = (Real.log x) ^ a := by
  have hlog_pos : 0 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos 1) hx; rw [Real.log_exp] at this; linarith
  rw [Real.rpow_def_of_pos (lt_trans (Real.exp_pos 1) hx), Real.rpow_def_of_pos hlog_pos]
  congr 1; field_simp

private lemma eventually_mul_log_rpow_le_rpow (C A δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ A ≤ x ^ δ := by
  have hm_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A hδ).bound (inv_pos.mpr hm_pos),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le A),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) δ)] at hx
  have h1 := mul_le_mul_of_nonneg_left hx hm_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h1
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hlog_pos.le A)).trans h1

private lemma eventually_mul_rpow_log_rpow_le (C β A ε : ℝ) (hβ : β < 1) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * x ^ β * (Real.log x) ^ A ≤ ε * x := by
  filter_upwards [eventually_mul_log_rpow_le_rpow (C / ε) A (1 - β) (by linarith),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx_pos : 0 < x := by linarith
  have h1 := mul_le_mul_of_nonneg_left hx hε.le
  rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le β)
  rw [show x ^ β * (ε * x ^ (1 - β)) = ε * (x ^ β * x ^ (1 - β)) by ring,
    ← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one] at hmul; linarith

private lemma eventually_mul_log_rpow_exp_neg_sqrt_le (C c A ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ A * Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε := by
  have hm_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * A) c hc).comp
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).eventually
      (Iio_mem_nhds (div_pos hε hm_pos)), eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  change (Real.sqrt (Real.log x)) ^ (2 * A) * Real.exp (-c * Real.sqrt (Real.log x)) <
    ε / max C 1 at hx
  rw [show (Real.sqrt (Real.log x)) ^ (2 * A) = (Real.log x) ^ A by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_pos.le]; congr 1; ring] at hx
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C 1)
    (show 0 ≤ (Real.log x) ^ A * Real.exp (-c * Real.sqrt (Real.log x)) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hx.le hm_pos.le
  rw [mul_div_cancel₀ ε hm_pos.ne'] at h2; linarith

private lemma eventually_mul_log_log_div_log_le (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * Real.log (Real.log x) / Real.log x ≤ ε := by
  have hm_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop (r := 1)
      one_pos).bound (div_pos hε hm_pos)), eventually_gt_atTop (Real.exp 1)] with x hx hx1
  have hlog1 : 1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos 1) hx1; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1.le
  rw [Real.rpow_one, Real.norm_of_nonneg hll_nn, Real.norm_of_nonneg hlog_pos.le] at hx
  rw [div_le_iff₀ hlog_pos]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C 1) hll_nn
  have h2 := mul_le_mul_of_nonneg_left hx hm_pos.le
  rw [show max C 1 * (ε / max C 1 * Real.log x) = ε * Real.log x by field_simp] at h2; linarith

/-! ### Section 2: Exceptional conductor set and zero-free consequences -/

private noncomputable abbrev etaParam (B₀ : ℕ) (x : ℝ) : ℝ :=
  ((375 * (B₀ + 20) : ℕ) : ℝ) * Real.log (Real.log x) / Real.log x

private noncomputable abbrev T1Param (B₀ : ℕ) (x : ℝ) : ℝ := (Real.log x) ^ (2 * B₀ + 20)

private noncomputable abbrev primZeroCount {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (σ T : ℝ) : ℕ :=
  @DirichletCharacter.zeroDensityCount χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter σ T

private noncomputable abbrev primZeroFinset {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (T₁ T₂ : ℝ) : Finset ℂ :=
  @DirichletCharacter.dirichletZeroFinset χ.conductor ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter T₁ T₂

private noncomputable abbrev primZeroOrder {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (ρ : ℂ) : ℕ :=
  @DirichletCharacter.dirichletZeroOrder χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ρ

private noncomputable def excSet (x K₁ η T₁ : ℝ) (Q : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun e ↦ (Real.log x) ^ K₁ < (e : ℝ) ∧
      ∃ (he : NeZero e) (ψ : DirichletCharacter ℂ e),
        ψ.IsPrimitive ∧ ψ ≠ 1 ∧
        1 ≤ @DirichletCharacter.zeroDensityCount e he ψ (1 - η) T₁)
    (Classical.decPred _) (Icc 1 Q)

private lemma mem_excSet_iff {x K₁ η T₁ : ℝ} {Q e : ℕ} :
    e ∈ excSet x K₁ η T₁ Q ↔
      e ∈ Icc 1 Q ∧ (Real.log x) ^ K₁ < (e : ℝ) ∧
        ∃ (he : NeZero e) (ψ : DirichletCharacter ℂ e),
          ψ.IsPrimitive ∧ ψ ≠ 1 ∧
          1 ≤ @DirichletCharacter.zeroDensityCount e he ψ (1 - η) T₁ := by
  simp only [excSet, mem_filter]

private lemma excSet_card_le_familyPrimitiveZeroDensitySum (x K₁ η T₁ : ℝ) (Q : ℕ) :
    ((excSet x K₁ η T₁ Q).card : ℝ) ≤
      DirichletCharacter.familyPrimitiveZeroDensitySum Q (1 - η) T₁ := by
  classical
  rw [DirichletCharacter.familyPrimitiveZeroDensitySum_def]
  have hsub : excSet x K₁ η T₁ Q ⊆ Icc 1 Q := fun _ h ↦ (mem_excSet_iff.mp h).1
  rw [show ((excSet x K₁ η T₁ Q).card : ℝ) =
      ∑ q ∈ (Icc 1 Q).attach, if q.val ∈ excSet x K₁ η T₁ Q then (1 : ℝ) else 0 by
    rw [sum_attach (Icc 1 Q) (fun q ↦ if q ∈ excSet x K₁ η T₁ Q then (1 : ℝ) else 0),
      sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]]
  refine sum_le_sum fun q _ ↦ ?_
  split_ifs with hq
  · obtain ⟨_, _, he, ψ, hprim, hne, hcnt⟩ := mem_excSet_iff.mp hq
    have hge : (1 : ℝ) ≤ (@DirichletCharacter.zeroDensityCount q.val
        ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩ ψ (1 - η) T₁ : ℝ) := by
      rw [show (⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩ : NeZero q.val) = he from
        Subsingleton.elim _ _]
      exact_mod_cast hcnt
    exact hge.trans (single_le_sum
      (f := fun χ : DirichletCharacter ℂ q.val ↦
        (@DirichletCharacter.zeroDensityCount q.val ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩
          χ (1 - η) T₁ : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hprim, hne⟩))
  · exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma excSet_card_bound {B₀ B₁ : ℕ} {x K₁ C_fam : ℝ}
    (hx_e2 : Real.exp 2 ≤ x) (hQ_ge1 : 1 ≤ x ^ (373 / 1000 : ℝ))
    (hT1_rpow : 2 * T1Param B₀ x ≤ x ^ (25 / 100 : ℝ))
    (hη_le : etaParam B₀ x ≤ 1 / 100) (hη_pos : 0 < etaParam B₀ x) (hC_fam : 0 < C_fam)
    (hfam : ∀ (Q : ℕ) (σ T : ℝ), 1 ≤ Q → 99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ T →
      DirichletCharacter.familyPrimitiveZeroDensitySum Q σ T ≤
        C_fam * (Real.log ((Q : ℝ) * T + 2)) ^ B₁ * (((Q : ℝ) ^ 2 * T) ^ ((5 : ℝ) * (1 - σ)))) :
    ((excSet x K₁ (etaParam B₀ x) (T1Param B₀ x) ⌊x ^ (373 / 1000 : ℝ)⌋₊).card : ℝ) ≤
      C_fam * (2 : ℝ) ^ B₁ * (Real.log x) ^ (B₁ + 5 * (375 * (B₀ + 20))) := by
  set Q : ℕ := ⌊x ^ (373 / 1000 : ℝ)⌋₊; set T₁ : ℝ := T1Param B₀ x
  set C₀ : ℕ := 375 * (B₀ + 20); set η : ℝ := etaParam B₀ x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hx_ge7 := seven_le_of_exp_two_le hx_e2; have hx1 : 1 ≤ x := by linarith
  have hx_e1 : Real.exp 1 < x :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)) hx_e2
  have hlog2 := two_le_log_of_exp_two_le hx_e2
  have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_cast)
  have hT1_ge1 : 1 ≤ T₁ := one_le_pow₀ (by linarith)
  have hQ2T1 : (Q : ℝ) ^ 2 * T₁ ≤ x :=
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg Q) (Nat.floor_le (by positivity)) 2)
      (by linarith : T₁ ≤ x ^ (25 / 100 : ℝ)) (by positivity) (by positivity)).trans <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      exact rpow_le_self_of_le_one hx1 (by norm_num)
  have hQT1_le : (Q : ℝ) * T₁ + 2 ≤ x ^ 2 := by
    have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hQ1
    have hle : (Q : ℝ) * T₁ ≤ (Q : ℝ) ^ 2 * T₁ := by
      have := mul_le_mul_of_nonneg_right hQ1' (show 0 ≤ (Q : ℝ) * T₁ by positivity)
      linarith [sq (Q : ℝ)]
    have hx2 : x + 2 ≤ x ^ 2 := by rw [sq]; nlinarith [hx_ge7]
    linarith
  have hx_5eta : x ^ ((5 : ℝ) * η) = (Real.log x) ^ (5 * C₀) := by
    rw [show (5 : ℝ) * η = ((5 * C₀ : ℕ) : ℝ) * Real.log (Real.log x) / Real.log x by
      dsimp [η, etaParam, C₀]; push_cast; ring, rpow_log_log_div_log hx_e1, Real.rpow_natCast]
  have hfam_bd := hfam Q (1 - η) T₁ hQ1 (by linarith) (by linarith) hT1_ge1
  rw [sub_sub_cancel] at hfam_bd
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  refine ((excSet_card_le_familyPrimitiveZeroDensitySum x K₁ η T₁ Q).trans hfam_bd).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) * T₁ by positivity]))
      (log_le_two_log (by positivity) hQT1_le) B₁) hC_fam.le)
    (Real.rpow_le_rpow (by positivity) hQ2T1 (by positivity)) (by positivity) (by positivity)).trans
    (le_of_eq (by rw [hx_5eta, mul_pow, pow_add]; ring))

private lemma primitiveCharacter_ne_one_of_ne_one {n : ℕ}
    {χ : DirichletCharacter ℂ n} (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := fun h ↦ hχ <| by
  have h1 := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
  rw [h, DirichletCharacter.changeLevel_one] at h1; exact h1.symm

private lemma zeroDensityCount_eq_zero_of_not_dvd_excSet {x K₁ η T₁ : ℝ} {Q n : ℕ} [NeZero n]
    (hn1 : 1 ≤ n) (hnQ : n ≤ Q) (hno : ∀ e ∈ excSet x K₁ η T₁ Q, ¬ e ∣ n)
    {χ : DirichletCharacter ℂ n} (hχ : χ ≠ 1) (hcond : (Real.log x) ^ K₁ < (χ.conductor : ℝ)) :
    primZeroCount χ (1 - η) T₁ = 0 := by
  by_contra hne
  exact hno χ.conductor (mem_excSet_iff.mpr ⟨mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero,
      (Nat.le_of_dvd hn1 χ.conductor_dvd_level).trans hnQ⟩,
    hcond, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive,
    primitiveCharacter_ne_one_of_ne_one hχ, Nat.one_le_iff_ne_zero.mpr hne⟩) χ.conductor_dvd_level

private lemma re_lt_one_sub_eta_of_zeroDensityCount_eq_zero {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} {η T₁ : ℝ}
    (hcnt : DirichletCharacter.zeroDensityCount ψ (1 - η) T₁ = 0)
    {ρ : ℂ} (hzero : ψ.LFunction ρ = 0) (hlo : 0 < ρ.re) (hhi : ρ.re < 1)
    (him : |ρ.im| ≤ T₁) : ρ.re < 1 - η := by
  by_contra hge; push Not at hge
  have hord := DirichletCharacter.zeroDensityOrder_pos_of_eq_zero ψ hlo hhi hzero
  have hle : DirichletCharacter.zeroDensityOrder ψ ρ ≤
      DirichletCharacter.zeroDensityCount ψ (1 - η) T₁ := by
    rw [DirichletCharacter.zeroDensityCount_def]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (DirichletCharacter.mem_zeroDensityFinset.mpr ⟨hzero, hlo, hhi, hge, him⟩)
  omega

private lemma eta_lt_norm_of_mem_dirichletZeroFinset_one {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hprim : ψ.IsPrimitive) (hne : ψ ≠ 1) {η T₁ : ℝ}
    (hT₁ : 1 ≤ T₁) (hcnt : DirichletCharacter.zeroDensityCount ψ (1 - η) T₁ = 0)
    {ρ : ℂ} (hρ : ρ ∈ DirichletCharacter.dirichletZeroFinset ψ (-1) 1) : η < ‖ρ‖ := by
  obtain ⟨hzero, hlo, hhi, him1, him2⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
  have hlt := re_lt_one_sub_eta_of_zeroDensityCount_eq_zero hcnt
    (DirichletCharacter.LFunction_one_sub_conj_eq_zero hprim hne hzero hlo hhi)
    (by simp; linarith) (by simp; linarith)
    (by rw [show (1 - conj ρ).im = ρ.im by simp]; exact (abs_le.mpr ⟨him1, him2⟩).trans hT₁)
  rw [show (1 - conj ρ).re = 1 - ρ.re by simp] at hlt
  exact lt_of_lt_of_le (by linarith) (Complex.re_le_norm ρ)

/-! ### Section 3: Principal and small-conductor character bounds -/

private lemma norm_psiTwist_one_sub_psi_le {n : ℕ} [NeZero n] {x : ℝ} (hx : 2 ≤ x) :
    ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ n) x - (Chebyshev.psi x : ℂ)‖ ≤
      2 * Real.log (n : ℝ) * Real.log x := by
  have h := Chebyshev.norm_psiTwist_sub_primitiveCharacter_le (1 : DirichletCharacter ℂ n) hx
  rwa [show Chebyshev.psiTwist (1 : DirichletCharacter ℂ n).primitiveCharacter x =
      (Chebyshev.psi x : ℂ) by
    rw [DirichletCharacter.primitiveCharacter_one]
    have hc : (1 : DirichletCharacter ℂ n).conductor = 1 := DirichletCharacter.conductor_one
    generalize (1 : DirichletCharacter ℂ n).conductor = d at hc ⊢
    subst hc; exact Chebyshev.psiTwist_modOne x] at h

private lemma card_small_conductor_le (n : ℕ) [NeZero n] {B : ℝ} (hB : 0 ≤ B) :
    ((univ.filter fun χ : DirichletCharacter ℂ n ↦ (χ.conductor : ℝ) ≤ B).card : ℝ) ≤ B ^ 2 := by
  classical
  set S := univ.filter fun χ : DirichletCharacter ℂ n ↦ (χ.conductor : ℝ) ≤ B
  have hmap : S ⊆ (Icc 1 ⌊B⌋₊).biUnion (fun d ↦ S.filter (fun χ ↦ χ.conductor = d)) := fun χ hχ ↦
    mem_biUnion.mpr ⟨χ.conductor, mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero,
      Nat.le_floor (mem_filter.mp hχ).2⟩, mem_filter.mpr ⟨hχ, rfl⟩⟩
  have hfiber : ∀ d ∈ Icc 1 ⌊B⌋₊, (S.filter (fun χ ↦ χ.conductor = d)).card ≤ ⌊B⌋₊ := by
    intro d hd
    by_cases hdn : d ∣ n
    · have : NeZero d := ⟨Nat.ne_of_gt (mem_Icc.mp hd).1⟩
      have hsub : S.filter (fun χ ↦ χ.conductor = d) ⊆
          (univ : Finset (DirichletCharacter ℂ d)).image (DirichletCharacter.changeLevel hdn) := by
        intro χ hχ; have hcd : χ.conductor = d := (mem_filter.mp hχ).2
        refine mem_image.mpr ⟨hcd ▸ χ.primitiveCharacter, mem_univ _, ?_⟩
        cases hcd; exact DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
      exact ((card_le_card hsub).trans card_image_le).trans <| by
        rw [card_univ, card_dirichletCharacter_eq_totient d]
        exact (Nat.totient_le d).trans (mem_Icc.mp hd).2
    · have hemp : S.filter (fun χ ↦ χ.conductor = d) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun χ hχ ↦ hdn ((mem_filter.mp hχ).2 ▸ χ.conductor_dvd_level)
      simp [hemp]
  have htot : S.card ≤ ⌊B⌋₊ * ⌊B⌋₊ := ((card_le_card hmap).trans card_biUnion_le).trans <|
    (sum_le_sum hfiber).trans (by rw [sum_const, smul_eq_mul]; simp)
  have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB
  exact (Nat.cast_le.mpr htot).trans <| by
    rw [Nat.cast_mul, sq]; exact mul_le_mul hfl hfl (Nat.cast_nonneg _) hB

private lemma sum_small_conductor_psiTwist_le {n : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} {x K₁ C_sw c_sw : ℝ}
    (hx3 : 3 ≤ x) (hnx : (n : ℝ) ≤ x) (hC_sw : 0 ≤ C_sw)
    (hS : ∀ χ ∈ S, χ ≠ 1 ∧ (χ.conductor : ℝ) ≤ (Real.log x) ^ K₁)
    (hsw : ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ K₁ →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x))) :
    (∑ χ ∈ S, ‖Chebyshev.psiTwist χ x‖) ≤
      (Real.log x) ^ (2 * K₁) *
        (C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 2 * (Real.log x) ^ 2) := by
  classical
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hterm : ∀ χ ∈ S,
      ‖Chebyshev.psiTwist χ x‖ ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 2 * (Real.log x) ^ 2 := by
    intro χ hχ; obtain ⟨hχ_ne, hcond⟩ := hS χ hχ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hdiff := Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ (x := x) (by linarith)
    have hsw_χ := hsw χ.conductor hcond χ.primitiveCharacter
      (primitiveCharacter_ne_one_of_ne_one hχ_ne)
    have hlogn := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos n)) hnx
    have htri := norm_add_le (Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ.primitiveCharacter x)
      (Chebyshev.psiTwist χ.primitiveCharacter x)
    rw [sub_add_cancel] at htri; nlinarith
  have hcard : (S.card : ℝ) ≤ (Real.log x) ^ (2 * K₁) := by
    have hsub : S ⊆ univ.filter (fun χ : DirichletCharacter ℂ n ↦
        (χ.conductor : ℝ) ≤ (Real.log x) ^ K₁) :=
      fun χ hχ ↦ mem_filter.mpr ⟨mem_univ _, (hS χ hχ).2⟩
    exact ((Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_small_conductor_le n (Real.rpow_nonneg hlog_pos.le K₁))).trans <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le, Nat.cast_ofNat, mul_comm]
  exact ((sum_le_sum hterm).trans (by rw [sum_const, nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))

/-! ### Section 4: Zero-sum abbreviations, low-real-part zeros, and explicit formula -/

private noncomputable def primZeroTerm {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (x : ℝ) (ρ : ℂ) : ℝ :=
  (primZeroOrder χ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)

private noncomputable def primZeroBoxSum {n : ℕ} [NeZero n]
    (S : Finset (DirichletCharacter ℂ n)) (x T : ℝ) (P : ℂ → Prop) : ℝ :=
  ∑ χ ∈ S, ∑ ρ ∈ @Finset.filter ℂ P (Classical.decPred P) (primZeroFinset χ (-T) T),
    primZeroTerm χ x ρ

private lemma primZeroTerm_nonneg {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    {x : ℝ} (hx0 : 0 ≤ x) (ρ : ℂ) : 0 ≤ primZeroTerm χ x ρ := by
  dsimp [primZeroTerm]; have : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx0 _; positivity

private lemma sum_inv_norm_unit_band_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hprim : ψ.IsPrimitive) (hne : ψ ≠ 1) {η T₁ C_ub : ℝ}
    (hη : 0 < η) (hT₁ : 1 ≤ T₁)
    (hcnt : DirichletCharacter.zeroDensityCount ψ (1 - η) T₁ = 0)
    (hub : ∀ t : ℝ, (DirichletCharacter.dirichletZeroCount ψ (t - 1) (t + 1) : ℝ) ≤
      C_ub * Real.log ((q : ℝ) * (|t| + 4))) :
    (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset ψ (-1) 1,
        (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) / ‖ρ‖) ≤
      C_ub * Real.log ((q : ℝ) * 4) / η := by
  calc _ ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset ψ (-1) 1,
            (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) / η :=
          sum_le_sum fun ρ hρ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
            (eta_lt_norm_of_mem_dirichletZeroFinset_one hprim hne hT₁ hcnt hρ).le
    _ = (DirichletCharacter.dirichletZeroCount ψ (0 - 1) (0 + 1) : ℝ) / η := by
          rw [← sum_div, DirichletCharacter.dirichletZeroCount_def, Nat.cast_sum]; norm_num
    _ ≤ C_ub * Real.log ((q : ℝ) * 4) / η := by
          simpa using div_le_div_of_nonneg_right (hub 0) hη.le

private lemma sum_lowRe_zeros_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hprim : ψ.IsPrimitive) (hne : ψ ≠ 1) {x T η T₁ C_ub : ℝ}
    (hx1 : 1 ≤ x) (hT1 : 1 ≤ T) (hη : 0 < η) (hT₁ : 1 ≤ T₁) (hC_ub : 0 ≤ C_ub)
    (hcnt : DirichletCharacter.zeroDensityCount ψ (1 - η) T₁ = 0)
    (hub : ∀ t : ℝ, (DirichletCharacter.dirichletZeroCount ψ (t - 1) (t + 1) : ℝ) ≤
      C_ub * Real.log ((q : ℝ) * (|t| + 4))) :
    (∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ ρ.re < 1 / 2) (Classical.decPred _)
          (DirichletCharacter.dirichletZeroFinset ψ (-T) T),
        (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)) ≤
      x ^ (1 / 2 : ℝ) * (C_ub * Real.log ((q : ℝ) * 4) / η +
        2 * C_ub * Real.log ((q : ℝ) * (T + 4)) * (1 + Real.log T)) := by
  classical
  set S_lo := @Finset.filter ℂ (fun ρ ↦ ρ.re < 1 / 2) (Classical.decPred _)
    (DirichletCharacter.dirichletZeroFinset ψ (-T) T)
  set S₁ := S_lo.filter (fun ρ ↦ |ρ.im| ≤ 1); set S₂ := S_lo.filter (fun ρ ↦ ¬ |ρ.im| ≤ 1)
  rw [← sum_filter_add_sum_filter_not S_lo (fun ρ ↦ |ρ.im| ≤ 1), mul_add]
  refine add_le_add ?_ ?_
  · have hsub : S₁ ⊆ DirichletCharacter.dirichletZeroFinset ψ (-1) 1 := fun ρ hρ ↦ by
      simp only [S₁, S_lo, mem_filter] at hρ
      have hmem := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ.1.1
      have him := abs_le.mp hρ.2
      exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr ⟨hmem.1, hmem.2.1, hmem.2.2.1,
        him.1, him.2⟩
    have hstep : (∑ ρ ∈ S₁, (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)) ≤
        x ^ (1 / 2 : ℝ) * ∑ ρ ∈ S₁, (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) / ‖ρ‖ := by
      rw [mul_sum]; refine sum_le_sum fun ρ hρ ↦ ?_; simp only [S₁, S_lo, mem_filter] at hρ
      rw [show (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖) =
        x ^ ρ.re * ((DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) / ‖ρ‖) by ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 hρ.1.2.le)
        (by positivity)
    exact hstep.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_inv_norm_unit_band_le hprim hne hη hT₁ hcnt hub)) (by positivity))
  · have hcov : S₂ ⊆ (Icc 1 ⌊T⌋₊).biUnion (fun k ↦ S₂.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k)) :=
      fun ρ hρ ↦ by
        simp only [S₂, S_lo, mem_filter, not_le] at hρ
        have hmem := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ.1.1
        refine mem_biUnion.mpr ⟨⌊|ρ.im|⌋₊, mem_Icc.mpr ⟨Nat.le_floor (by norm_cast; linarith),
          Nat.floor_mono (abs_le.mpr ⟨hmem.2.2.2.1, hmem.2.2.2.2⟩)⟩, ?_⟩
        simp only [S₂, S_lo, mem_filter, not_le]; exact ⟨hρ, trivial⟩
    have hblock : ∀ k ∈ Icc 1 ⌊T⌋₊,
        (∑ ρ ∈ S₂.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
            (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)) ≤
          x ^ (1 / 2 : ℝ) * (2 * C_ub * Real.log ((q : ℝ) * (T + 4))) * ((k : ℝ))⁻¹ := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hk).1
      have hkT : (k : ℝ) ≤ T :=
        (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
      have hsub_u : S₂.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k) ⊆
          DirichletCharacter.dirichletZeroFinset ψ ((k : ℝ) - 1) ((k : ℝ) + 1) ∪
          DirichletCharacter.dirichletZeroFinset ψ (-(k : ℝ) - 1) (-(k : ℝ) + 1) := fun ρ hρ ↦ by
        simp only [S₂, S_lo, mem_filter] at hρ
        have hlo_k : (k : ℝ) ≤ |ρ.im| := hρ.2 ▸ Nat.floor_le (abs_nonneg _)
        have hhi_k : |ρ.im| < (k : ℝ) + 1 := hρ.2 ▸ Nat.lt_floor_add_one _
        have hmem := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ.1.1.1
        rw [mem_union, DirichletCharacter.mem_dirichletZeroFinset hne,
          DirichletCharacter.mem_dirichletZeroFinset hne]
        rcases le_or_gt 0 ρ.im with h_nn | h_neg
        · rw [abs_of_nonneg h_nn] at hlo_k hhi_k
          exact Or.inl ⟨hmem.1, hmem.2.1, hmem.2.2.1, by linarith, by linarith⟩
        · rw [abs_of_neg h_neg] at hlo_k hhi_k
          exact Or.inr ⟨hmem.1, hmem.2.1, hmem.2.2.1, by linarith, by linarith⟩
      have hcnt_sum : (∑ ρ ∈ S₂.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
            (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ)) ≤
          2 * C_ub * Real.log ((q : ℝ) * (T + 4)) := by
        have h1 := (sum_le_sum_of_subset_of_nonneg hsub_u
          (f := fun ρ ↦ (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ))
          (fun _ _ _ ↦ Nat.cast_nonneg _)).trans (sum_union_le_add fun _ _ ↦ Nat.cast_nonneg _)
        have hub1 := hub (k : ℝ); have hub2 := hub (-(k : ℝ)); rw [abs_neg] at hub2
        rw [DirichletCharacter.dirichletZeroCount_def, Nat.cast_sum] at hub1 hub2
        have hlog_le : Real.log ((q : ℝ) * (|(k : ℝ)| + 4)) ≤ Real.log ((q : ℝ) * (T + 4)) := by
          rw [abs_of_nonneg hk_pos.le]
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
          exact Real.log_le_log (by positivity) (by nlinarith)
        linarith [mul_le_mul_of_nonneg_left hlog_le hC_ub]
      have hstep : (∑ ρ ∈ S₂.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
            (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)) ≤
          (x ^ (1 / 2 : ℝ) * ((k : ℝ))⁻¹) * ∑ ρ ∈ S₂.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
            (DirichletCharacter.dirichletZeroOrder ψ ρ : ℝ) := by
        rw [mul_sum]; refine sum_le_sum fun ρ hρ ↦ ?_; simp only [S₂, S_lo, mem_filter] at hρ
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by
          rw [← div_eq_mul_inv]
          exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hx1 hρ.1.1.2.le)
            hk_pos ((hρ.2 ▸ Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm ρ)))
          (Nat.cast_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hcnt_sum
        (show 0 ≤ x ^ (1 / 2 : ℝ) * ((k : ℝ))⁻¹ by positivity)]
    have hfl1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by norm_cast)
    have hharm : (∑ k ∈ Icc 1 ⌊T⌋₊, ((k : ℝ))⁻¹) ≤ 1 + Real.log T := by
      linarith [harmonic_Icc_le ⌊T⌋₊ hfl1,
        Real.log_le_log (Nat.cast_pos.mpr hfl1) (Nat.floor_le (by linarith))]
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (T + 4)) :=
      Real.log_nonneg (by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr (NeZero.pos q)])
    have hsum := ((sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans
      (sum_biUnion_le_sum fun _ ↦ by positivity)).trans (sum_le_sum hblock)
    rw [← mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hharm
      (show 0 ≤ x ^ (1 / 2 : ℝ) * (2 * C_ub * Real.log ((q : ℝ) * (T + 4))) by positivity)]

private lemma norm_psiTwist_large_le {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ ≠ 1) {x T η T₁ C_ef C_ub : ℝ}
    (hx2 : 2 ≤ x) (hT2 : 2 ≤ T) (hη : 0 < η) (hT₁ : 1 ≤ T₁) (hC_ef : 0 ≤ C_ef) (hC_ub : 0 ≤ C_ub)
    (hcnt : primZeroCount χ (1 - η) T₁ = 0)
    (hef : ‖Chebyshev.psiTwist χ.primitiveCharacter x +
      ∑ ρ ∈ primZeroFinset χ (-T) T, (primZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      C_ef * (Real.log x + Real.log (χ.conductor : ℝ) +
        ∑ ρ ∈ primZeroFinset χ (-1) 1, (primZeroOrder χ ρ : ℝ) / ‖ρ‖ +
        x / T * (Real.log ((χ.conductor : ℝ) * x)) ^ 2))
    (hub : ∀ t : ℝ, (@DirichletCharacter.dirichletZeroCount χ.conductor ⟨χ.conductor_ne_zero⟩
        χ.primitiveCharacter (t - 1) (t + 1) : ℝ) ≤
      C_ub * Real.log ((χ.conductor : ℝ) * (|t| + 4))) :
    ‖Chebyshev.psiTwist χ x‖ ≤
      2 * Real.log (n : ℝ) * Real.log x +
      C_ef * (Real.log x + Real.log (χ.conductor : ℝ) +
        C_ub * Real.log ((χ.conductor : ℝ) * 4) / η +
        x / T * (Real.log ((χ.conductor : ℝ) * x)) ^ 2) +
      x ^ (1 / 2 : ℝ) * (C_ub * Real.log ((χ.conductor : ℝ) * 4) / η +
        2 * C_ub * Real.log ((χ.conductor : ℝ) * (T + 4)) * (1 + Real.log T)) +
      ∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ 1 / 2 ≤ ρ.re) (Classical.decPred _)
          (primZeroFinset χ (-T) T), primZeroTerm χ x ρ := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set ψ := χ.primitiveCharacter; have hprim := χ.primitiveCharacter_isPrimitive
  have hne := primitiveCharacter_ne_one_of_ne_one hχ
  have hdiff := Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ (x := x) hx2
  have htri1 := norm_add_le (Chebyshev.psiTwist χ x - Chebyshev.psiTwist ψ x)
    (Chebyshev.psiTwist ψ x); rw [sub_add_cancel] at htri1
  set Z := ∑ ρ ∈ primZeroFinset χ (-T) T, (primZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  have htri2 := norm_add_le (Chebyshev.psiTwist ψ x + Z) (-Z)
  rw [add_neg_cancel_right, norm_neg] at htri2
  have hunit := sum_inv_norm_unit_band_le hprim hne hη hT₁ hcnt hub
  have hZ_norm : ‖Z‖ ≤ ∑ ρ ∈ primZeroFinset χ (-T) T, primZeroTerm χ x ρ :=
    (norm_sum_le _ _).trans (sum_le_sum fun ρ _ ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; rfl)
  have hZ_split : (∑ ρ ∈ primZeroFinset χ (-T) T, primZeroTerm χ x ρ) =
      (∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ ρ.re < 1 / 2) (Classical.decPred _)
          (primZeroFinset χ (-T) T), primZeroTerm χ x ρ) +
      (∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ 1 / 2 ≤ ρ.re) (Classical.decPred _)
          (primZeroFinset χ (-T) T), primZeroTerm χ x ρ) :=
    (sum_filter_add_sum_filter_not (primZeroFinset χ (-T) T)
      (fun ρ ↦ ρ.re < 1 / 2) (primZeroTerm χ x)).symm.trans
      (congrArg₂ (· + ·) (sum_congr (by ext; simp) fun _ _ ↦ rfl)
        (sum_congr (by ext; simp) fun _ _ ↦ rfl))
  have hlow := sum_lowRe_zeros_le hprim hne (x := x) (T := T) (by linarith) (by linarith)
    hη hT₁ hC_ub hcnt hub
  have hef' := hef.trans (mul_le_mul_of_nonneg_left (show _ ≤
    Real.log x + Real.log (χ.conductor : ℝ) +
    C_ub * Real.log ((χ.conductor : ℝ) * 4) / η + x / T * (Real.log ((χ.conductor : ℝ) * x)) ^ 2 by
    linarith) hC_ef)
  change (∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ ρ.re < 1 / 2) (Classical.decPred _)
    (primZeroFinset χ (-T) T), primZeroTerm χ x ρ) ≤ _ at hlow
  linarith

/-! ### Section 5: Box decomposition and high-real-part zero sums -/

private lemma sum_S_large_box_le {n : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x T σ₁ σ₂ U₁ U₂ : ℝ} (hx : Real.exp 2 ≤ x)
    (hσ_half : 1 / 2 ≤ σ₁) (hσ_step : σ₂ - σ₁ ≤ 1 / Real.log x)
    (hU₂_pos : 0 < U₂) (hU_half : U₂ / 2 ≤ max (1 / 2 : ℝ) U₁) :
    primZeroBoxSum S x T (fun ρ ↦ σ₁ ≤ ρ.re ∧ ρ.re < σ₂ ∧ U₁ ≤ |ρ.im| ∧ |ρ.im| ≤ U₂) ≤
      (6 * x ^ σ₁ / U₂) * DirichletCharacter.zeroDensitySum n σ₁ U₂ := by
  classical
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hx1 : 1 ≤ x := by linarith [seven_le_of_exp_two_le hx]
  have hlog_pos : 0 < Real.log x := by linarith [two_le_log_of_exp_two_le hx]
  have hxσ₂ : x ^ σ₂ ≤ 3 * x ^ σ₁ := by
    have hexp1 : x ^ (σ₂ - σ₁) ≤ 3 := (Real.rpow_le_rpow_of_exponent_le hx1 hσ_step).trans <| by
      rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (1 / Real.log x) = 1 by field_simp]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    rw [show σ₂ = σ₁ + (σ₂ - σ₁) by ring, Real.rpow_add hx_pos]
    linarith [mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hx_pos.le σ₁)]
  have hmax_pos : (0 : ℝ) < max (1 / 2 : ℝ) U₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hinv_le : (max (1 / 2 : ℝ) U₁)⁻¹ ≤ 2 / U₂ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hmax_pos hU₂_pos]; linarith
  have hper : ∀ χ ∈ S,
      (∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ σ₁ ≤ ρ.re ∧ ρ.re < σ₂ ∧ U₁ ≤ |ρ.im| ∧ |ρ.im| ≤ U₂)
          (Classical.decPred _) (primZeroFinset χ (-T) T), primZeroTerm χ x ρ) ≤
      (6 * x ^ σ₁ / U₂) * (DirichletCharacter.zeroDensityCount χ σ₁ U₂ : ℝ) := by
    intro χ hχ; have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    set ψ := χ.primitiveCharacter; have hne := primitiveCharacter_ne_one_of_ne_one (hS χ hχ)
    set B_χ := @Finset.filter ℂ (fun ρ ↦ σ₁ ≤ ρ.re ∧ ρ.re < σ₂ ∧ U₁ ≤ |ρ.im| ∧ |ρ.im| ≤ U₂)
      (Classical.decPred _) (primZeroFinset χ (-T) T)
    have hsub : B_χ ⊆ DirichletCharacter.zeroDensityFinset ψ σ₁ U₂ := by
      intro ρ hρ; simp only [B_χ, mem_filter] at hρ
      have h1 := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ.1
      exact DirichletCharacter.mem_zeroDensityFinset.mpr ⟨h1.1, h1.2.1, h1.2.2.1, hρ.2.1,
        hρ.2.2.2.2⟩
    have hstep : (∑ ρ ∈ B_χ, primZeroTerm χ x ρ) ≤
        (6 * x ^ σ₁ / U₂) * ∑ ρ ∈ B_χ, (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun ρ hρ ↦ ?_
      simp only [B_χ, mem_filter] at hρ; obtain ⟨hσ1, hσ2, hU1, _⟩ := hρ.2
      have hdiv : x ^ ρ.re / ‖ρ‖ ≤ 6 * x ^ σ₁ / U₂ := by
        have h1 : x ^ ρ.re / ‖ρ‖ ≤ (3 * x ^ σ₁) / max (1 / 2 : ℝ) U₁ :=
          div_le_div₀ (by positivity) ((Real.rpow_le_rpow_of_exponent_le hx1 hσ2.le).trans hxσ₂)
            hmax_pos (max_le ((hσ_half.trans hσ1).trans (Complex.re_le_norm ρ))
              (hU1.trans (Complex.abs_im_le_norm ρ)))
        rw [div_eq_mul_inv] at h1
        exact h1.trans <| (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans
          (by ring_nf; rfl)
      rw [DirichletCharacter.zeroDensityOrder_of_ne_one hne]; dsimp [primZeroTerm]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
    exact hstep.trans <| by
      rw [← DirichletCharacter.zeroDensityCount_primitiveCharacter,
        DirichletCharacter.zeroDensityCount_def, Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
  exact ((sum_le_sum hper).trans_eq (mul_sum _ _ _).symm).trans <| by
    rw [DirichletCharacter.zeroDensitySum_def]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)

private lemma sum_S_large_strip_cover_le {n : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x T a b B : ℝ} (hx : Real.exp 2 ≤ x) (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {J : ℕ} {Ulo Uhi : ℕ → ℝ} {P_im : ℝ → Prop}
    (hcover_im : ∀ t : ℝ, P_im t → ∃ k < J, Ulo k ≤ t ∧ t ≤ Uhi k)
    (hU_pos : ∀ k < J, 0 < Uhi k) (hU_half : ∀ k < J, Uhi k / 2 ≤ max (1 / 2 : ℝ) (Ulo k))
    (hB : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ k < J,
      (6 * x ^ σ / Uhi k) * DirichletCharacter.zeroDensitySum n σ (Uhi k) ≤ B) :
    primZeroBoxSum S x T (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ P_im |ρ.im|) ≤
      ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * (J : ℝ) * B := by
  classical
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  set M : ℕ := ⌊Real.log x⌋₊ + 1
  have hlog_pos : 0 < Real.log x := by linarith [two_le_log_of_exp_two_le hx]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set δ : ℝ := (b - a) / (M : ℝ); have hδ_pos : 0 < δ := div_pos (by linarith) hM_pos
  have hδ_le : δ ≤ 1 / Real.log x := by
    have : Real.log x < (M : ℝ) := by dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_le_div_iff₀ hM_pos hlog_pos]; nlinarith
  let σ : ℕ → ℝ := fun i ↦ a + (i : ℝ) * δ
  have hMδ : (M : ℝ) * δ = b - a := by dsimp [δ]; field_simp
  have hstep1 : primZeroBoxSum S x T (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ P_im |ρ.im|) ≤
      ∑ p ∈ range M ×ˢ range J, primZeroBoxSum S x T (fun ρ ↦ σ p.1 ≤ ρ.re ∧
        ρ.re < σ (p.1 + 1) ∧ Ulo p.2 ≤ |ρ.im| ∧ |ρ.im| ≤ Uhi p.2) := by
    dsimp [primZeroBoxSum]; rw [sum_comm]; refine sum_le_sum fun χ _ ↦ ?_
    have hcov : @Finset.filter ℂ (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ P_im |ρ.im|) (Classical.decPred _)
          (primZeroFinset χ (-T) T) ⊆
        (range M ×ˢ range J).biUnion (fun p ↦ @Finset.filter ℂ
          (fun ρ ↦ σ p.1 ≤ ρ.re ∧ ρ.re < σ (p.1 + 1) ∧ Ulo p.2 ≤ |ρ.im| ∧ |ρ.im| ≤ Uhi p.2)
          (Classical.decPred _) (primZeroFinset χ (-T) T)) := by
      intro ρ hρ; simp only [mem_filter] at hρ; obtain ⟨hmem, haρ, hbρ, hP⟩ := hρ
      obtain ⟨k, hk, hlo, hhi⟩ := hcover_im |ρ.im| hP
      let i : ℕ := ⌊(ρ.re - a) / δ⌋₊
      have hsub_nn : 0 ≤ (ρ.re - a) / δ := div_nonneg (by linarith) hδ_pos.le
      refine mem_biUnion.mpr ⟨(i, k), mem_product.mpr ⟨mem_range.mpr
        ((Nat.floor_lt hsub_nn).mpr (by rw [div_lt_iff₀ hδ_pos]; linarith)),
        mem_range.mpr hk⟩, ?_⟩
      simp only [mem_filter]
      exact ⟨hmem, by linarith [(le_div_iff₀ hδ_pos).mp (Nat.floor_le hsub_nn)],
        by dsimp [σ]; push_cast
           linarith [(div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((ρ.re - a) / δ))], hlo, hhi⟩
    exact (sum_le_sum_of_subset_of_nonneg hcov fun ρ _ _ ↦ primZeroTerm_nonneg χ hx_pos.le ρ).trans
      (sum_biUnion_le_sum fun ρ ↦ primZeroTerm_nonneg χ hx_pos.le ρ)
  have hbox : ∀ p ∈ range M ×ˢ range J, primZeroBoxSum S x T (fun ρ ↦ σ p.1 ≤ ρ.re ∧
      ρ.re < σ (p.1 + 1) ∧ Ulo p.2 ≤ |ρ.im| ∧ |ρ.im| ≤ Uhi p.2) ≤ B := by
    intro p hp; obtain ⟨hi, hk⟩ := mem_product.mp hp
    have hi_lt := mem_range.mp hi; have hk_lt := mem_range.mp hk
    have hσ_lo : a ≤ σ p.1 := by dsimp [σ]; nlinarith [Nat.cast_nonneg (α := ℝ) p.1]
    have hσ_hi : σ p.1 ≤ b := by
      dsimp [σ]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_lt.le) hδ_pos.le]
    have hσ_step : σ (p.1 + 1) - σ p.1 = δ := by dsimp [σ]; push_cast; ring
    exact (sum_S_large_box_le hS hx (ha.trans hσ_lo) (by linarith)
      (hU_pos p.2 hk_lt) (hU_half p.2 hk_lt)).trans (hB (σ p.1) hσ_lo hσ_hi p.2 hk_lt)
  exact ((hstep1.trans (sum_le_sum hbox)).trans (by rw [sum_const, nsmul_eq_mul])).trans <| by
    rw [card_product, card_range, card_range, Nat.cast_mul]

private lemma sum_S_large_strip_dyadic_zero_le {n : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x T a b H B : ℝ} (hx : Real.exp 2 ≤ x)
    (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1) (hH : 1 ≤ H)
    (hB : ∀ σ U : ℝ, a ≤ σ → σ ≤ b → 1 ≤ U → U ≤ 2 * H →
      (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U ≤ B) :
    primZeroBoxSum S x T (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ |ρ.im| ≤ H) ≤
      ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * ((Nat.log 2 ⌊H⌋₊ + 2 : ℕ) : ℝ) * B := by
  let Ulo : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (2 : ℝ) ^ (k - 1)
  let Uhi : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) ^ k
  have hcov : ∀ t : ℝ, 0 ≤ t ∧ t ≤ H → ∃ k < Nat.log 2 ⌊H⌋₊ + 2, Ulo k ≤ t ∧ t ≤ Uhi k := by
    intro t ⟨ht0, htH⟩
    by_cases ht1 : t ≤ 1
    · exact ⟨0, by omega, by simp [Ulo, ht0], by simp [Uhi, ht1]⟩
    · have ⟨hlo, hhi⟩ := dyadic_pow_bounds (by linarith : 1 ≤ t)
      have hj : Nat.log 2 ⌊t⌋₊ ≤ Nat.log 2 ⌊H⌋₊ := Nat.log_mono_right (Nat.floor_mono htH)
      exact ⟨Nat.log 2 ⌊t⌋₊ + 1, by omega, by simpa [Ulo] using hlo, by simpa [Uhi] using hhi⟩
  have hU_ge1 : ∀ k, 1 ≤ Uhi k := fun k ↦ by
    dsimp [Uhi]; split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by norm_num)
  have hU_le : ∀ k < Nat.log 2 ⌊H⌋₊ + 2, Uhi k ≤ 2 * H := by
    intro k hk; dsimp [Uhi]; split_ifs with h0
    · linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have h2j : (2 : ℝ) ^ j ≤ H := (pow_le_pow_right₀ (by norm_num)
        (by omega : j ≤ Nat.log 2 ⌊H⌋₊)).trans (dyadic_pow_bounds hH).1
      rw [pow_succ]; linarith
  have hU_half : ∀ k, Uhi k / 2 ≤ max (1 / 2 : ℝ) (Ulo k) := fun k ↦ by
    dsimp [Uhi, Ulo]; split_ifs with h0
    · norm_num
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [pow_succ]; rw [show (2 : ℝ) ^ j * 2 / 2 = (2 : ℝ) ^ j by ring]
      exact le_max_right _ _
  rw [show primZeroBoxSum S x T (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ |ρ.im| ≤ H) =
      primZeroBoxSum S x T (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ (0 ≤ |ρ.im| ∧ |ρ.im| ≤ H)) from
    sum_congr rfl fun _ _ ↦ sum_congr (by ext; simp [abs_nonneg]) fun _ _ ↦ rfl]
  exact sum_S_large_strip_cover_le hS hx ha hab hb hcov
    (fun k _ ↦ lt_of_lt_of_le zero_lt_one (hU_ge1 k)) (fun k _ ↦ hU_half k)
    (fun σ hσ1 hσ2 k hk ↦ hB σ (Uhi k) hσ1 hσ2 (hU_ge1 k) (hU_le k hk))

private lemma sum_S_large_strip_dyadic_from_le {n : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x T a b T₁ B : ℝ} (hx : Real.exp 2 ≤ x)
    (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1) (hT₁ : 1 ≤ T₁) (hT₁T : T₁ ≤ T)
    (hB : ∀ σ U : ℝ, a ≤ σ → σ ≤ b → 2 * T₁ ≤ U → U ≤ 2 * T →
      (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U ≤ B) :
    primZeroBoxSum S x T (fun ρ ↦ a ≤ ρ.re ∧ ρ.re < b ∧ T₁ < |ρ.im| ∧ |ρ.im| ≤ T) ≤
      ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * ((Nat.log 2 ⌊T / T₁⌋₊ + 1 : ℕ) : ℝ) * B := by
  have hT₁_pos : 0 < T₁ := by linarith
  let Ulo : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * T₁
  let Uhi : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j + 1) * T₁
  have hcov : ∀ t : ℝ, T₁ < t ∧ t ≤ T →
      ∃ j < Nat.log 2 ⌊T / T₁⌋₊ + 1, Ulo j ≤ t ∧ t ≤ Uhi j := by
    intro t ⟨ht1, htT⟩
    have ⟨hlo, hhi⟩ := dyadic_pow_bounds ((one_le_div hT₁_pos).mpr ht1.le)
    refine ⟨Nat.log 2 ⌊t / T₁⌋₊, Nat.lt_succ_of_le (Nat.log_mono_right
      (Nat.floor_mono (div_le_div_of_nonneg_right htT hT₁_pos.le))),
      (le_div_iff₀ hT₁_pos).mp hlo, (div_le_iff₀ hT₁_pos).mp hhi⟩
  have hU_ge : ∀ j, 2 * T₁ ≤ Uhi j := fun j ↦ by
    dsimp [Uhi]; rw [pow_succ]; nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := j) (by norm_num)]
  have hU_le : ∀ j < Nat.log 2 ⌊T / T₁⌋₊ + 1, Uhi j ≤ 2 * T := fun j hj ↦ by
    have hmul := (le_div_iff₀ hT₁_pos).mp <| (pow_le_pow_right₀ (by norm_num)
      (by omega : j ≤ Nat.log 2 ⌊T / T₁⌋₊)).trans
        (dyadic_pow_bounds ((one_le_div hT₁_pos).mpr hT₁T)).1
    dsimp [Uhi]; rw [pow_succ]; linarith
  have hU_half : ∀ j, Uhi j / 2 ≤ max (1 / 2 : ℝ) (Ulo j) := fun j ↦ by
    dsimp [Uhi, Ulo]; rw [pow_succ, show (2 : ℝ) ^ j * 2 * T₁ / 2 = (2 : ℝ) ^ j * T₁ by ring]
    exact le_max_right _ _
  exact sum_S_large_strip_cover_le hS hx ha hab hb hcov
    (fun j _ ↦ by linarith [hU_ge j]) (fun j _ ↦ hU_half j)
    (fun σ hσ1 hσ2 j hj ↦ hB σ (Uhi j) hσ1 hσ2 (hU_ge j) (hU_le j hj))

private lemma box_rpow_algebra (σ : ℝ) {x n U α R : ℝ}
    (hx_pos : 0 < x) (hn_pos : 0 < n) (hU_pos : 0 < U)
    (hnx : n ≤ x ^ (373 / 1000 : ℝ)) (hα : 0 ≤ α) (hU_bd : U ^ (α - 1) ≤ R) :
    (6 * x ^ σ / U) * (n * U) ^ α ≤ 6 * x ^ (σ + (373 / 1000 : ℝ) * α) * R := by
  have hn_pow : n ^ α ≤ x ^ ((373 / 1000 : ℝ) * α) :=
    (Real.rpow_le_rpow hn_pos.le hnx hα).trans (by rw [← Real.rpow_mul hx_pos.le])
  calc (6 * x ^ σ / U) * (n * U) ^ α
      = 6 * (x ^ σ * n ^ α * U ^ (α - 1)) := by
        rw [Real.mul_rpow hn_pos.le hU_pos.le, Real.rpow_sub hU_pos, Real.rpow_one]; ring
    _ ≤ 6 * (x ^ σ * x ^ ((373 / 1000 : ℝ) * α) * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hn_pow
          (Real.rpow_nonneg hx_pos.le _)) hU_bd (Real.rpow_nonneg hU_pos.le _) (by positivity))
          (by norm_num)
    _ = 6 * x ^ (σ + (373 / 1000 : ℝ) * α) * R := by rw [← Real.rpow_add hx_pos]; ring

private lemma single_box_ingham_le {n : ℕ} [NeZero n] {x σ U C_ing : ℝ}
    (hx1 : 1 ≤ x) (hnx : (n : ℝ) ≤ x ^ (373 / 1000 : ℝ))
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 7 / 8)
    (hU_lo : 1 ≤ U) (hU_hi : U ≤ 2 * x ^ (38 / 100 : ℝ)) (hC_ing : 0 < C_ing)
    (hing : DirichletCharacter.zeroDensitySum n σ U ≤
      C_ing * ((n : ℝ) * U) ^ ((3 - 3 * σ) / (2 - σ) + 1 / 10000)) :
    (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U ≤
      12 * C_ing * x ^ (1 - 1 / 2000 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  set A : ℝ := (3 - 3 * σ) / (2 - σ); set ε : ℝ := 1 / 10000
  have h2σ_pos : 0 < 2 - σ := by linarith
  have hA_le1 : A ≤ 1 := (div_le_one h2σ_pos).mpr (by linarith)
  have hA_nn : 0 ≤ A := div_nonneg (by linarith) h2σ_pos.le
  have hA_83 : A ≤ (8 / 3 : ℝ) * (1 - σ) := (div_le_iff₀ h2σ_pos).mpr (by nlinarith)
  have hU_pow : U ^ (A + ε - 1) ≤ 2 * x ^ ((38 / 100 : ℝ) * ε) :=
    ((Real.rpow_le_rpow_of_exponent_le hU_lo (by linarith : A + ε - 1 ≤ ε)).trans
      (Real.rpow_le_rpow (by linarith) hU_hi (by dsimp [ε]; norm_num))).trans <| by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_self_of_le_one (by norm_num) (by dsimp [ε]; norm_num))
        (Real.rpow_nonneg hx_pos.le _)
  have hcore := box_rpow_algebra σ hx_pos (Nat.cast_pos.mpr (NeZero.pos n)) (by linarith) hnx
    (by dsimp [ε]; linarith : 0 ≤ A + ε) hU_pow
  calc (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U
      ≤ C_ing * ((6 * x ^ σ / U) * ((n : ℝ) * U) ^ (A + ε)) := by
        linarith [mul_le_mul_of_nonneg_left hing (show 0 ≤ 6 * x ^ σ / U by positivity)]
    _ ≤ C_ing * (6 * x ^ (σ + (373 / 1000 : ℝ) * (A + ε)) * (2 * x ^ ((38 / 100 : ℝ) * ε))) :=
        mul_le_mul_of_nonneg_left hcore hC_ing.le
    _ = 12 * C_ing * x ^ (σ + (373 / 1000 : ℝ) * (A + ε) + (38 / 100 : ℝ) * ε) := by
        rw [show C_ing * (6 * x ^ (σ + (373 / 1000 : ℝ) * (A + ε)) *
            (2 * x ^ ((38 / 100 : ℝ) * ε))) = 12 * C_ing *
            (x ^ (σ + (373 / 1000 : ℝ) * (A + ε)) * x ^ ((38 / 100 : ℝ) * ε)) by ring,
          ← Real.rpow_add hx_pos]
    _ ≤ 12 * C_ing * x ^ (1 - 1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [ε]; nlinarith)) (by positivity)

private lemma single_box_fourthMoment_le {n : ℕ} [NeZero n] {x σ U C_fm : ℝ}
    (hx1 : 1 ≤ x) (hnx : (n : ℝ) ≤ x ^ (373 / 1000 : ℝ))
    (hσ_lo : 7 / 8 ≤ σ) (hσ_hi : σ ≤ 99 / 100) (hU_lo : 1 ≤ U) (hC_fm : 0 < C_fm)
    (hfm : DirichletCharacter.zeroDensitySum n σ U ≤
      C_fm * ((n : ℝ) * U) ^ ((8 / 3 : ℝ) * (1 - σ) + 1 / 100000)) :
    (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U ≤
      6 * C_fm * x ^ (1 - 1 / 25000 : ℝ) := by
  set α : ℝ := (8 / 3 : ℝ) * (1 - σ) + 1 / 100000
  have hU_pow : U ^ (α - 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hU_lo (by dsimp [α]; linarith : α - 1 ≤ 0)).trans
      (by rw [Real.rpow_zero])
  have hcore := box_rpow_algebra σ (by linarith) (Nat.cast_pos.mpr (NeZero.pos n)) (by linarith)
    hnx (by dsimp [α]; linarith) hU_pow
  have h1 := mul_le_mul_of_nonneg_left hfm (show 0 ≤ 6 * x ^ σ / U by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcore hC_fm.le
  have h3 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [α]; linarith :
      σ + (373 / 1000 : ℝ) * α ≤ 1 - 1 / 25000)) (show 0 ≤ 6 * C_fm by positivity)
  linarith

private lemma single_box_convexity_le {n B₀ : ℕ} [NeZero n] {x σ U R E_exp C_cvx : ℝ}
    (hx_e2 : Real.exp 2 ≤ x) (hnx : (n : ℝ) ≤ x ^ (373 / 1000 : ℝ))
    (hσ_hi : σ ≤ 1) (hU_pos : 0 < U) (hU_hi : U ≤ 2 * x ^ (38 / 100 : ℝ)) (hC_cvx : 0 < C_cvx)
    (hU_pow : U ^ ((8 / 3 : ℝ) * (1 - σ) - 1) ≤ R) (hR_nn : 0 ≤ R)
    (hexp : σ + (373 / 1000 : ℝ) * ((8 / 3 : ℝ) * (1 - σ)) ≤ E_exp)
    (hcvx : DirichletCharacter.zeroDensitySum n σ U ≤
      C_cvx * (Real.log ((n : ℝ) * U + 2)) ^ B₀ * ((n : ℝ) * U) ^ ((8 / 3 : ℝ) * (1 - σ))) :
    (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U ≤
      6 * C_cvx * (2 * Real.log x) ^ B₀ * x ^ E_exp * R := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hx1 : 1 ≤ x := by linarith [seven_le_of_exp_two_le hx_e2]
  have hlogx_pos : 0 < Real.log x := by linarith [two_le_log_of_exp_two_le hx_e2]
  have hnU : (n : ℝ) * U + 2 ≤ x ^ 2 := by
    have hprod : (n : ℝ) * U ≤ 2 * x :=
      (mul_le_mul hnx hU_hi hU_pos.le (by positivity)).trans <| by
        rw [show x ^ (373 / 1000 : ℝ) * (2 * x ^ (38 / 100 : ℝ)) =
          2 * (x ^ (373 / 1000 : ℝ) * x ^ (38 / 100 : ℝ)) by ring, ← Real.rpow_add hx_pos]
        linarith [rpow_le_self_of_le_one hx1 (by norm_num : (373 / 1000 : ℝ) + 38 / 100 ≤ 1)]
    have hx2 : 2 * x + 2 ≤ x ^ 2 := by rw [sq]; nlinarith [seven_le_of_exp_two_le hx_e2]
    linarith
  have hcore := box_rpow_algebra σ hx_pos (Nat.cast_pos.mpr (NeZero.pos n)) hU_pos hnx
    (by linarith : 0 ≤ (8 / 3 : ℝ) * (1 - σ)) hU_pow
  have h1 : (6 * x ^ σ / U) * DirichletCharacter.zeroDensitySum n σ U ≤
      (C_cvx * (Real.log ((n : ℝ) * U + 2)) ^ B₀) *
        ((6 * x ^ σ / U) * ((n : ℝ) * U) ^ ((8 / 3 : ℝ) * (1 - σ))) := by
    linarith [mul_le_mul_of_nonneg_left hcvx (show 0 ≤ 6 * x ^ σ / U by positivity)]
  have h2 := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) * U by positivity]))
    (log_le_two_log (by positivity) hnU) B₀) hC_cvx.le) hcore (by positivity) (by positivity))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx1 hexp)
    (show 0 ≤ 6 * C_cvx * (2 * Real.log x) ^ B₀ by positivity)) hR_nn
  linarith

private lemma sum_S_large_highRe_split_le {n : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x T T₁ η : ℝ} (hx0 : 0 ≤ x) (hno_zero : ∀ χ ∈ S, primZeroCount χ (1 - η) T₁ = 0) :
    primZeroBoxSum S x T (fun ρ ↦ 1 / 2 ≤ ρ.re) ≤
      primZeroBoxSum S x T (fun ρ ↦ 1 / 2 ≤ ρ.re ∧ ρ.re < 7 / 8 ∧ |ρ.im| ≤ T) +
      primZeroBoxSum S x T (fun ρ ↦ 7 / 8 ≤ ρ.re ∧ ρ.re < 99 / 100 ∧ |ρ.im| ≤ T) +
      primZeroBoxSum S x T (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 - η ∧ |ρ.im| ≤ T₁) +
      primZeroBoxSum S x T (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 ∧ T₁ < |ρ.im| ∧ |ρ.im| ≤ T) := by
  classical
  dsimp [primZeroBoxSum]; rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun χ hχ ↦ ?_; have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hne := primitiveCharacter_ne_one_of_ne_one (hS χ hχ)
  set Z := primZeroFinset χ (-T) T; let flt (P : ℂ → Prop) :=
    @Finset.filter ℂ P (Classical.decPred _) Z
  have hsub : flt (fun ρ ↦ 1 / 2 ≤ ρ.re) ⊆
      ((flt (fun ρ ↦ 1 / 2 ≤ ρ.re ∧ ρ.re < 7 / 8 ∧ |ρ.im| ≤ T) ∪
        flt (fun ρ ↦ 7 / 8 ≤ ρ.re ∧ ρ.re < 99 / 100 ∧ |ρ.im| ≤ T)) ∪
        flt (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 - η ∧ |ρ.im| ≤ T₁)) ∪
        flt (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 ∧ T₁ < |ρ.im| ∧ |ρ.im| ≤ T) := by
    intro ρ hρ; simp only [flt, mem_filter] at hρ; obtain ⟨hmem, hhalf⟩ := hρ
    obtain ⟨hzero, hlo, hhi, him1, him2⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hmem
    have himT : |ρ.im| ≤ T := abs_le.mpr ⟨him1, him2⟩
    simp only [flt, mem_union, mem_filter]
    by_cases h1 : ρ.re < 7 / 8
    · exact Or.inl (Or.inl (Or.inl ⟨hmem, hhalf, h1, himT⟩))
    · by_cases h2 : ρ.re < 99 / 100
      · exact Or.inl (Or.inl (Or.inr ⟨hmem, not_lt.mp h1, h2, himT⟩))
      · by_cases h3 : |ρ.im| ≤ T₁
        · exact Or.inl (Or.inr ⟨hmem, not_lt.mp h2,
            re_lt_one_sub_eta_of_zeroDensityCount_eq_zero (hno_zero χ hχ) hzero hlo hhi h3, h3⟩)
        · exact Or.inr ⟨hmem, not_lt.mp h2, hhi, not_le.mp h3, himT⟩
  have hnn := primZeroTerm_nonneg χ hx0
  exact (((sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦ hnn ρ).trans
    (sum_union_le_add fun ρ _ ↦ hnn ρ)).trans
    (add_le_add (sum_union_le_add fun ρ _ ↦ hnn ρ) le_rfl)).trans
    (add_le_add (add_le_add (sum_union_le_add fun ρ _ ↦ hnn ρ) le_rfl) le_rfl)

private lemma highRe_regions34_bound {n B₀ : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x C_cvx : ℝ} (hx_e2 : Real.exp 2 ≤ x)
    (hT1_rpow : 2 * T1Param B₀ x ≤ x ^ (25 / 100 : ℝ))
    (hη_pos : 0 < etaParam B₀ x) (hC_cvx : 0 < C_cvx) (hn_le : (n : ℝ) ≤ x ^ (373 / 1000 : ℝ))
    (hcvx : ∀ σ U : ℝ, 99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ U →
      DirichletCharacter.zeroDensitySum n σ U ≤
        C_cvx * (Real.log ((n : ℝ) * U + 2)) ^ B₀ * ((n : ℝ) * U) ^ ((8 / 3 : ℝ) * (1 - σ)))
    (hcvx_32 : 8 * (Real.log x) ^ 2 * (6 * C_cvx * (2 * Real.log x) ^ B₀) ≤
      (Real.log x) ^ (B₀ + 10) / 32) :
    primZeroBoxSum S x (x ^ (38 / 100 : ℝ))
      (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 - etaParam B₀ x ∧ |ρ.im| ≤ T1Param B₀ x) +
    primZeroBoxSum S x (x ^ (38 / 100 : ℝ))
      (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 ∧
        T1Param B₀ x < |ρ.im| ∧ |ρ.im| ≤ x ^ (38 / 100 : ℝ)) ≤ x / 16 := by
  set T : ℝ := x ^ (38 / 100 : ℝ); set T₁ : ℝ := T1Param B₀ x; set η : ℝ := etaParam B₀ x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hx1 : 1 ≤ x := by linarith [seven_le_of_exp_two_le hx_e2]
  have hx_e1 : Real.exp 1 < x :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)) hx_e2
  have hlog2 := two_le_log_of_exp_two_le hx_e2; have hlog_pos : 0 < Real.log x := by linarith
  have hT1_ge1 : 1 ≤ T₁ := one_le_pow₀ (by linarith)
  have hT1_le_T : T₁ ≤ T := (by linarith : T₁ ≤ 2 * T₁).trans <|
    hT1_rpow.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hR3 : primZeroBoxSum S x T
      (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 - η ∧ |ρ.im| ≤ T₁) ≤ x / 32 := by
    by_cases hη_lt : 99 / 100 < 1 - η
    · have h1 := sum_S_large_strip_dyadic_zero_le (T := T) (a := 99 / 100) (b := 1 - η)
        hS hx_e2 (by norm_num) hη_lt (by linarith) hT1_ge1
        (B := 6 * C_cvx * (2 * Real.log x) ^ B₀ * x ^ (1 - (2 / 375 : ℝ) * η) * 1)
        (fun σ U hσ1 hσ2 hU1 hU2 ↦ single_box_convexity_le hx_e2 hn_le (by linarith) (by linarith)
          ((hU2.trans hT1_rpow).trans (by
            have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (25 / 100 : ℝ) ≤ 38 / 100)
            have : 0 ≤ x ^ (38 / 100 : ℝ) := Real.rpow_nonneg hx_pos.le _; linarith)) hC_cvx
          ((Real.rpow_le_rpow_of_exponent_le hU1 (by linarith : (8 / 3 : ℝ) * (1 - σ) - 1 ≤
            0)).trans
            (by rw [Real.rpow_zero])) zero_le_one (by linarith) (hcvx σ U hσ1 (by linarith) hU1))
      have hx_neg_eta : x ^ (1 - (2 / 375 : ℝ) * η) = x * ((Real.log x) ^ (2 * B₀ + 40))⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_one,
          show -((2 / 375 : ℝ) * η) =
            (-((2 * B₀ + 40 : ℕ) : ℝ)) * Real.log (Real.log x) / Real.log x by
            dsimp [η, etaParam]; push_cast; ring,
          rpow_log_log_div_log hx_e1, Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
      have hbox := h1.trans (mul_le_mul_of_nonneg_right (strip_dyadic_box_count_le hx_e2 hT1_ge1
        (hT1_le_T.trans (rpow_le_self_of_le_one hx1 (by norm_num)))) (by positivity))
      have hdiv : 8 * (Real.log x) ^ 2 * (6 * C_cvx * (2 * Real.log x) ^ B₀) *
          ((Real.log x) ^ (2 * B₀ + 40))⁻¹ ≤ 1 / 32 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log x) (by omega : B₀ + 10 ≤
          2 * B₀ + 40)]
      rw [hx_neg_eta] at hbox; linarith [mul_le_mul_of_nonneg_right hdiv hx_pos.le]
    · dsimp [primZeroBoxSum]
      rw [sum_eq_zero fun χ _ ↦ sum_eq_zero fun ρ hρ ↦ by simp only [mem_filter] at hρ; linarith]
      positivity
  have hR4 : primZeroBoxSum S x T
      (fun ρ ↦ 99 / 100 ≤ ρ.re ∧ ρ.re < 1 ∧ T₁ < |ρ.im| ∧ |ρ.im| ≤ T) ≤ x / 32 := by
    have h1 := sum_S_large_strip_dyadic_from_le (a := 99 / 100) (b := 1)
      hS hx_e2 (by norm_num) (by norm_num) le_rfl hT1_ge1 hT1_le_T
      (B := 6 * C_cvx * (2 * Real.log x) ^ B₀ * x ^ (1 : ℝ) * T₁ ^ (-(1 / 2 : ℝ)))
      (fun σ U hσ1 hσ2 hU1 hU2 ↦ single_box_convexity_le hx_e2 hn_le hσ2 (by linarith) hU2 hC_cvx
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)))
        (Real.rpow_nonneg (by linarith) _) (by linarith) (hcvx σ U hσ1 hσ2 (by linarith)))
    have hT1_neg_half : T₁ ^ (-(1 / 2 : ℝ)) = ((Real.log x) ^ (B₀ + 10))⁻¹ := by
      dsimp [T₁, T1Param]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le,
        show ((2 * B₀ + 20 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -((B₀ + 10 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
    have hcnt : ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * ((Nat.log 2 ⌊T / T₁⌋₊ + 1 : ℕ) : ℝ) ≤
        8 * (Real.log x) ^ 2 :=
      (mul_le_mul_of_nonneg_left (by norm_cast; omega) (Nat.cast_nonneg _)).trans
        (strip_dyadic_box_count_le hx_e2 ((one_le_div (by linarith)).mpr hT1_le_T)
          ((div_le_self (by linarith) hT1_ge1).trans (rpow_le_self_of_le_one hx1 (by norm_num))))
    have hdiv : 8 * (Real.log x) ^ 2 * (6 * C_cvx * (2 * Real.log x) ^ B₀) *
        ((Real.log x) ^ (B₀ + 10))⁻¹ ≤ 1 / 32 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have hbox := h1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
    rw [Real.rpow_one, hT1_neg_half] at hbox; linarith [mul_le_mul_of_nonneg_right hdiv hx_pos.le]
  linarith

private lemma highRe_four_regions_bound {n B₀ : ℕ} [NeZero n]
    {S : Finset (DirichletCharacter ℂ n)} (hS : ∀ χ ∈ S, χ ≠ 1)
    {x C_ing C_fm C_cvx : ℝ} (hx_e2 : Real.exp 2 ≤ x)
    (hT_ge2 : 2 ≤ x ^ (38 / 100 : ℝ)) (hT1_rpow : 2 * T1Param B₀ x ≤ x ^ (25 / 100 : ℝ))
    (hη_pos : 0 < etaParam B₀ x) (hC_ing : 0 < C_ing) (hC_fm : 0 < C_fm) (hC_cvx : 0 < C_cvx)
    (hn_le : (n : ℝ) ≤ x ^ (373 / 1000 : ℝ))
    (hing : ∀ σ U : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ U →
      DirichletCharacter.zeroDensitySum n σ U ≤
        C_ing * ((n : ℝ) * U) ^ ((3 - 3 * σ) / (2 - σ) + 1 / 10000))
    (hfm : ∀ σ U : ℝ, 7 / 8 ≤ σ → σ ≤ 1 → 1 ≤ U →
      DirichletCharacter.zeroDensitySum n σ U ≤
        C_fm * ((n : ℝ) * U) ^ ((8 / 3 : ℝ) * (1 - σ) + 1 / 100000))
    (hcvx : ∀ σ U : ℝ, 99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ U →
      DirichletCharacter.zeroDensitySum n σ U ≤
        C_cvx * (Real.log ((n : ℝ) * U + 2)) ^ B₀ * ((n : ℝ) * U) ^ ((8 / 3 : ℝ) * (1 - σ)))
    (hno_zero : ∀ χ ∈ S, primZeroCount χ (1 - etaParam B₀ x) (T1Param B₀ x) = 0)
    (hing_x32 : 96 * C_ing * x ^ (1 - 1 / 2000 : ℝ) * (Real.log x) ^ 2 ≤ x / 32)
    (hfm_x32 : 48 * C_fm * x ^ (1 - 1 / 25000 : ℝ) * (Real.log x) ^ 2 ≤ x / 32)
    (hcvx_32 : 8 * (Real.log x) ^ 2 * (6 * C_cvx * (2 * Real.log x) ^ B₀) ≤
      (Real.log x) ^ (B₀ + 10) / 32) :
    primZeroBoxSum S x (x ^ (38 / 100 : ℝ)) (fun ρ ↦ 1 / 2 ≤ ρ.re) ≤ x / 8 := by
  set T : ℝ := x ^ (38 / 100 : ℝ)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hx1 : 1 ≤ x := by linarith [seven_le_of_exp_two_le hx_e2]
  have hmul := strip_dyadic_box_count_le hx_e2 (by linarith : (1 : ℝ) ≤ T)
    (rpow_le_self_of_le_one hx1 (by norm_num))
  have hsplit := sum_S_large_highRe_split_le (T := T) hS hx_pos.le hno_zero
  have hR1 : primZeroBoxSum S x T (fun ρ ↦ 1 / 2 ≤ ρ.re ∧ ρ.re < 7 / 8 ∧ |ρ.im| ≤ T) ≤ x / 32 :=
    (sum_S_large_strip_dyadic_zero_le (T := T) (a := 1 / 2) (b := 7 / 8)
      hS hx_e2 le_rfl (by norm_num) (by norm_num) (by linarith : (1 : ℝ) ≤ T)
      (B := 12 * C_ing * x ^ (1 - 1 / 2000 : ℝ))
      (fun σ U hσ1 hσ2 hU1 hU2 ↦ single_box_ingham_le hx1 hn_le hσ1 hσ2 hU1 hU2 hC_ing
        (hing σ U hσ1 (by linarith) hU1))).trans <|
      (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by linarith)
  have hR2 : primZeroBoxSum S x T (fun ρ ↦ 7 / 8 ≤ ρ.re ∧ ρ.re < 99 / 100 ∧ |ρ.im| ≤ T) ≤
      x / 32 :=
    (sum_S_large_strip_dyadic_zero_le (T := T) (a := 7 / 8) (b := 99 / 100)
      hS hx_e2 (by norm_num) (by norm_num) (by norm_num) (by linarith : (1 : ℝ) ≤ T)
      (B := 6 * C_fm * x ^ (1 - 1 / 25000 : ℝ))
      (fun σ U hσ1 hσ2 hU1 _ ↦ single_box_fourthMoment_le hx1 hn_le hσ1 hσ2 hU1 hC_fm
        (hfm σ U hσ1 (by linarith) hU1))).trans <|
      (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by linarith)
  have hR34 := highRe_regions34_bound hS hx_e2 hT1_rpow hη_pos hC_cvx hn_le hcvx hcvx_32
  dsimp only [T] at hsplit hR1 hR2 ⊢; linarith

/-! ### Section 6: Conversion to `Nat.primeCountingMod` and main theorem -/

private lemma primeCountingMod_ge_of_psiTwist_err_le {x : ℝ} {n c : ℕ} [NeZero n]
    (hx : Real.exp 2 ≤ x) (hc : c.Coprime n)
    (herr : ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ n) x - (x : ℂ)‖ +
      ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ n) (fun χ ↦ χ ≠ 1) (Classical.decPred _) univ,
        ‖Chebyshev.psiTwist χ x‖ ≤ (7 / 16 : ℝ) * x)
    (hpp : (n.totient : ℝ) * (2 * Real.sqrt x * Real.log x) ≤ (1 / 16 : ℝ) * x) :
    x / (2 * (n.totient : ℝ) * Real.log x) ≤ (Nat.primeCountingMod x n c : ℝ) := by
  classical
  have hx1 : 1 ≤ x := by linarith [seven_le_of_exp_two_le hx]
  have hlog_pos : 0 < Real.log x := by linarith [two_le_log_of_exp_two_le hx]
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))
  have ha : IsUnit ((c : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime c n).mpr hc
  have htot_ne : (n.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  set S_ne := @Finset.filter (DirichletCharacter ℂ n) (fun χ ↦ χ ≠ 1) (Classical.decPred _) univ
  have hmul_eq : (n.totient : ℂ) * (Chebyshev.psiIntMod x n (c : ℤ) : ℂ) - (x : ℂ) =
      (Chebyshev.psiTwist (1 : DirichletCharacter ℂ n) x - (x : ℂ)) +
        ∑ χ ∈ S_ne, star (χ (c : ZMod n)) * Chebyshev.psiTwist χ x := by
    rw [Chebyshev.psiIntMod_eq_psiMod, Int.cast_natCast,
      Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha x, ← mul_assoc,
      mul_inv_cancel₀ htot_ne, one_mul,
      ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ n)), MulChar.one_apply ha,
      star_one, one_mul, show univ.erase (1 : DirichletCharacter ℂ n) = S_ne by
        ext χ; simp only [S_ne, mem_erase, mem_filter, mem_univ, true_and, and_true]]
    ring
  have habs_le : |(n.totient : ℝ) * Chebyshev.psiIntMod x n (c : ℤ) - x| ≤ (7 / 16 : ℝ) * x := by
    rw [show |(n.totient : ℝ) * Chebyshev.psiIntMod x n (c : ℤ) - x| =
        ‖(n.totient : ℂ) * (Chebyshev.psiIntMod x n (c : ℤ) : ℂ) - (x : ℂ)‖ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs], hmul_eq]
    exact ((norm_add_le _ _).trans <| add_le_add le_rfl <|
      (norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (DirichletCharacter.norm_le_one χ _))).trans herr
  have htheta_le : Chebyshev.thetaIntMod x n (c : ℤ) ≤
    (Nat.primeCountingMod x n c : ℝ) * Real.log x := by
    rw [Chebyshev.thetaIntMod_def, Nat.primeCountingMod_def,
      show (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD (n : ℤ)]) =
        (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD (n : ℤ)]) by
      ext p; simp only [mem_filter, mem_Ioc, mem_Icc]; exact and_congr_left fun _ ↦ by omega]
    exact (sum_le_sum fun p hp ↦ Real.log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hp).1).1)
      ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans
        (Nat.floor_le (by linarith)))).trans (by rw [sum_const, nsmul_eq_mul])
  have hsub_le := (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta x n (c : ℤ)).trans
    (Chebyshev.psi_sub_theta_le hx1)
  have htheta_ge : (1 / 2 : ℝ) * x ≤ (n.totient : ℝ) * Chebyshev.thetaIntMod x n (c : ℤ) := by
    linarith [(abs_le.mp habs_le).1, mul_le_mul_of_nonneg_left hsub_le htot_pos.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left htheta_le htot_pos.le]

private lemma large_conductor_nonHighRe_le {n B₀ : ℕ} [NeZero n]
    {S_lg : Finset (DirichletCharacter ℂ n)} (hS_lg : ∀ χ ∈ S_lg, χ ≠ 1)
    {x C_ef C_ub : ℝ} (hx_e2 : Real.exp 2 ≤ x) (hT_ge2 : 2 ≤ x ^ (38 / 100 : ℝ))
    (hll_ge1 : 1 ≤ Real.log (Real.log x)) (hC_ef : 0 < C_ef) (hC_ub : 0 < C_ub)
    (hn_le : (n : ℝ) ≤ x ^ (373 / 1000 : ℝ))
    (hef : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T → T ≤ x →
        ‖Chebyshev.psiTwist χ x +
          ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          C_ef * (Real.log x + Real.log (q : ℝ) +
            ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
              (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
            x / T * (Real.log ((q : ℝ) * x)) ^ 2))
    (hub : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ t : ℝ, (DirichletCharacter.dirichletZeroCount χ (t - 1) (t + 1) : ℝ) ≤
        C_ub * Real.log ((q : ℝ) * (|t| + 4)))
    (hno_zero : ∀ χ ∈ S_lg, primZeroCount χ (1 - etaParam B₀ x) (T1Param B₀ x) = 0)
    (hch_diff_x16 : 2 * x ^ (373 / 1000 : ℝ) * (Real.log x) ^ 2 ≤ x / 16)
    (hef_x16 : C_ef * (6 + 2 * C_ub) * x ^ (993 / 1000 : ℝ) * (Real.log x) ^ 2 ≤ x / 16)
    (hlo_x16 : (6 * C_ub + 2) * x ^ (873 / 1000 : ℝ) * (Real.log x) ^ 2 ≤ x / 16) :
    (∑ χ ∈ S_lg, ‖Chebyshev.psiTwist χ x‖) ≤
      (3 / 16 : ℝ) * x + primZeroBoxSum S_lg x (x ^ (38 / 100 : ℝ)) (fun ρ ↦ 1 / 2 ≤ ρ.re) := by
  set T : ℝ := x ^ (38 / 100 : ℝ); set T₁ : ℝ := T1Param B₀ x; set η : ℝ := etaParam B₀ x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hx_ge7 := seven_le_of_exp_two_le hx_e2; have hx1 : 1 ≤ x := by linarith
  have hlog2 := two_le_log_of_exp_two_le hx_e2; have hlog_pos : 0 < Real.log x := by linarith
  have hT_le_x : T ≤ x := rpow_le_self_of_le_one hx1 (by norm_num)
  have hnx : (n : ℝ) ≤ x := hn_le.trans (rpow_le_self_of_le_one hx1 (by norm_num))
  have hη_pos : 0 < η := by dsimp [η, etaParam]; positivity
  have hη_ge_inv : (Real.log x)⁻¹ ≤ η := by
    dsimp [η, etaParam]; rw [inv_eq_one_div, div_le_div_iff_of_pos_right hlog_pos]
    have : (1 : ℝ) ≤ ((375 * (B₀ + 20) : ℕ) : ℝ) := by norm_cast; omega
    linarith [mul_le_mul this hll_ge1 zero_le_one (by linarith)]
  have hS_lg_card : (S_lg.card : ℝ) ≤ x ^ (373 / 1000 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card (subset_univ _))).trans <| by
      rw [card_univ, card_dirichletCharacter_eq_totient n]
      exact (Nat.cast_le.mpr (Nat.totient_le n)).trans hn_le
  have hxT_eq : x / T = x ^ (62 / 100 : ℝ) := by
    dsimp [T]
    rw [show x / x ^ (38 / 100 : ℝ) = x ^ (1 : ℝ) / x ^ (38 / 100 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hx_pos]; norm_num
  have hlogT_le : 1 + Real.log T ≤ Real.log x := by
    have : Real.log T = (38 / 100 : ℝ) * Real.log x := by dsimp [T]; rw [Real.log_rpow hx_pos]
    linarith
  have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ Real.log x) hlog_pos.le
    rw [sq]; linarith
  have hper : ∀ χ ∈ S_lg, ‖Chebyshev.psiTwist χ x‖ ≤
      2 * (Real.log x) ^ 2 +
      C_ef * (6 + 2 * C_ub) * x ^ (62 / 100 : ℝ) * (Real.log x) ^ 2 +
      (6 * C_ub + 2) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 +
      ∑ ρ ∈ @Finset.filter ℂ (fun ρ ↦ 1 / 2 ≤ ρ.re) (Classical.decPred _)
          (primZeroFinset χ (-T) T), primZeroTerm χ x ρ := by
    intro χ hχ; have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim := χ.primitiveCharacter_isPrimitive
    have hne_p := primitiveCharacter_ne_one_of_ne_one (hS_lg χ hχ)
    have hbase := norm_psiTwist_large_le (hS_lg χ hχ) (by linarith) hT_ge2 hη_pos
      (one_le_pow₀ (by linarith) : 1 ≤ T₁) hC_ef.le hC_ub.le (hno_zero χ hχ)
      (hef χ.conductor χ.primitiveCharacter hprim hne_p x T (by linarith) hT_ge2 hT_le_x)
      (fun t ↦ hub χ.primitiveCharacter hprim hne_p t)
    have hc_pos : (0 : ℝ) < (χ.conductor : ℝ) := Nat.cast_pos.mpr (NeZero.pos χ.conductor)
    have hc1 : (1 : ℝ) ≤ (χ.conductor : ℝ) :=
      (Nat.one_le_cast (α := ℝ)).mpr (NeZero.pos χ.conductor)
    have hc_le_n : (χ.conductor : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos n) χ.conductor_dvd_level)
    have hc_le_x : (χ.conductor : ℝ) ≤ x := hc_le_n.trans hnx
    have hlog4c := log_le_two_log (by positivity : (0 : ℝ) < (χ.conductor : ℝ) * 4)
      (by rw [sq]; exact mul_le_mul hc_le_x (by linarith) (by norm_num) hx_pos.le)
    have hlogcx := log_le_two_log (by positivity : (0 : ℝ) < (χ.conductor : ℝ) * x)
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hc_le_x hx_pos.le)
    have hlogcT : Real.log ((χ.conductor : ℝ) * (T + 4)) ≤ 2 * Real.log x := by
      have hprod : (χ.conductor : ℝ) * T ≤ x :=
        (mul_le_mul (hc_le_n.trans hn_le) le_rfl (by positivity) (by positivity)).trans <| by
          rw [← Real.rpow_add hx_pos]; exact rpow_le_self_of_le_one hx1 (by norm_num)
      have h5x : 5 * x ≤ x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
      exact log_le_two_log (by positivity) (by rw [mul_add]; linarith)
    have hdiv_eta : C_ub * Real.log ((χ.conductor : ℝ) * 4) / η ≤ 2 * C_ub * (Real.log x) ^ 2 :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog4c hC_ub.le)
        (inv_pos.mpr hlog_pos) hη_ge_inv).trans (by field_simp; rfl)
    have hlow_term : C_ub * Real.log ((χ.conductor : ℝ) * 4) / η +
        2 * C_ub * Real.log ((χ.conductor : ℝ) * (T + 4)) * (1 + Real.log T) ≤
        (6 * C_ub + 2) * (Real.log x) ^ 2 := by
      have hT4 : (1 : ℝ) ≤ (χ.conductor : ℝ) * (T + 4) := by
        linarith [mul_le_mul hc1 (by linarith : (1 : ℝ) ≤ T + 4) zero_le_one hc_pos.le]
      have h2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hlogcT (show 0 ≤ 2 * C_ub by positivity)) hlogT_le
        (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)])
        (by have := Real.log_nonneg hT4; positivity)
      rw [show 2 * C_ub * (2 * Real.log x) * Real.log x = 4 * C_ub * (Real.log x) ^ 2 by ring] at h2
      have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _; linarith
    have hfrac : x / T * (Real.log ((χ.conductor : ℝ) * x)) ^ 2 ≤
        4 * x ^ (62 / 100 : ℝ) * (Real.log x) ^ 2 := by
      have hcx : (1 : ℝ) ≤ (χ.conductor : ℝ) * x := by
        linarith [mul_le_mul hc1 hx1 zero_le_one hc_pos.le]
      rw [hxT_eq]
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hcx) hlogcx 2)
        (Real.rpow_nonneg hx_pos.le (62 / 100 : ℝ))
      rw [show x ^ (62 / 100 : ℝ) * (2 * Real.log x) ^ 2 =
        4 * x ^ (62 / 100 : ℝ) * (Real.log x) ^ 2 by ring] at h2; linarith
    have hef_inner : Real.log x + Real.log (χ.conductor : ℝ) +
        C_ub * Real.log ((χ.conductor : ℝ) * 4) / η +
        x / T * (Real.log ((χ.conductor : ℝ) * x)) ^ 2 ≤
        (6 + 2 * C_ub) * x ^ (62 / 100 : ℝ) * (Real.log x) ^ 2 := by
      have hlogc := Real.log_le_log hc_pos hc_le_x
      have h1 := mul_le_mul_of_nonneg_right
        (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 62 / 100))
        (show 0 ≤ (2 + 2 * C_ub) * (Real.log x) ^ 2 by positivity)
      rw [one_mul, show x ^ (62 / 100 : ℝ) * ((2 + 2 * C_ub) * (Real.log x) ^ 2) =
        (2 + 2 * C_ub) * x ^ (62 / 100 : ℝ) * (Real.log x) ^ 2 by ring] at h1
      linarith
    have hdiff_part : 2 * Real.log (n : ℝ) * Real.log x ≤ 2 * (Real.log x) ^ 2 := by
      have := mul_le_mul_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos n)) hnx) hlog_pos.le
      rw [← sq] at this; linarith
    linarith [mul_le_mul_of_nonneg_left hef_inner hC_ef.le,
      mul_le_mul_of_nonneg_left hlow_term (Real.rpow_nonneg hx_pos.le (1 / 2 : ℝ))]
  have hs := sum_le_sum hper
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  have h1 : (S_lg.card : ℝ) * (2 * (Real.log x) ^ 2) ≤ x / 16 := by
    linarith [mul_le_mul_of_nonneg_right hS_lg_card (show 0 ≤ 2 * (Real.log x) ^ 2 by positivity)]
  have h2 := mul_rpow_combine_le (c := C_ef * (6 + 2 * C_ub)) (γ := 62 / 100) hx_pos
    (by positivity) (sq_nonneg _) hS_lg_card (by norm_num; exact hef_x16)
  have h3 := mul_rpow_combine_le (c := 6 * C_ub + 2) (γ := 1 / 2) hx_pos
    (by positivity) (sq_nonneg _) hS_lg_card (by norm_num; exact hlo_x16)
  change _ ≤ _ + primZeroBoxSum S_lg x T (fun ρ ↦ 1 / 2 ≤ ρ.re) at hs; linarith

private lemma eventually_all_thresholds (B₀ : ℕ) (K₁ C_ef C_ub C_ing C_fm C_cvx
    C_pnt c_pnt C_sw c_sw : ℝ) (hc_pnt : 0 < c_pnt) (hc_sw : 0 < c_sw) :
    ∀ᶠ x : ℝ in atTop,
      (Real.exp (Real.exp 1) ≤ x ∧ Real.exp 2 ≤ x ∧ 3 ≤ x ∧
        (2 : ℝ) ≤ x ^ (38 / 100 : ℝ) ∧ (1 : ℝ) ≤ x ^ (373 / 1000 : ℝ)) ∧
      (2 * T1Param B₀ x ≤ x ^ (25 / 100 : ℝ) ∧ etaParam B₀ x ≤ 1 / 100) ∧
      (2 * (Real.log x) ^ 2 ≤ x / 32 ∧
        C_pnt * Real.exp (-c_pnt * Real.sqrt (Real.log x)) ≤ 1 / 32 ∧
        C_sw * (Real.log x) ^ (2 * K₁) * Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤ 1 / 32 ∧
        2 * (Real.log x) ^ (2 * K₁ + 2) ≤ x / 32 ∧
        2 * x ^ (373 / 1000 : ℝ) * (Real.log x) ^ 2 ≤ x / 16) ∧
      (C_ef * (6 + 2 * C_ub) * x ^ (993 / 1000 : ℝ) * (Real.log x) ^ 2 ≤ x / 16 ∧
        (6 * C_ub + 2) * x ^ (873 / 1000 : ℝ) * (Real.log x) ^ 2 ≤ x / 16 ∧
        2 * x ^ (873 / 1000 : ℝ) * Real.log x ≤ x / 16) ∧
      (96 * C_ing * x ^ (1 - 1 / 2000 : ℝ) * (Real.log x) ^ 2 ≤ x / 32 ∧
        48 * C_fm * x ^ (1 - 1 / 25000 : ℝ) * (Real.log x) ^ 2 ≤ x / 32 ∧
        8 * (Real.log x) ^ 2 * (6 * C_cvx * (2 * Real.log x) ^ B₀) ≤
          (Real.log x) ^ (B₀ + 10) / 32) := by
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
  · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)), eventually_ge_atTop (Real.exp 2),
      eventually_ge_atTop (3 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 38 / 100)).eventually (eventually_ge_atTop 2),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 373 / 1000)).eventually (eventually_ge_atTop 1)]
      with x h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
  · filter_upwards [eventually_mul_log_rpow_le_rpow 2 ((2 * B₀ + 20 : ℕ) : ℝ)
        (25 / 100) (by norm_num),
      eventually_mul_log_log_div_log_le ((375 * (B₀ + 20) : ℕ) : ℝ) (1 / 100) (by norm_num)]
      with x h1 h2; rw [Real.rpow_natCast] at h1; exact ⟨h1, h2⟩
  · filter_upwards [eventually_mul_rpow_log_rpow_le 2 0 2 (1 / 32) (by norm_num) (by norm_num),
      eventually_mul_log_rpow_exp_neg_sqrt_le C_pnt c_pnt 0 (1 / 32) hc_pnt (by norm_num),
      eventually_mul_log_rpow_exp_neg_sqrt_le C_sw c_sw (2 * K₁) (1 / 32) hc_sw (by norm_num),
      eventually_mul_rpow_log_rpow_le 2 0 (2 * K₁ + 2) (1 / 32) (by norm_num) (by norm_num),
      eventually_mul_rpow_log_rpow_le 2 (373 / 1000) 2 (1 / 16) (by norm_num) (by norm_num)]
      with x h1 h2 h3 h4 h5
    simp only [Real.rpow_zero, mul_one, Real.rpow_two] at h1 h2 h4 h5
    exact ⟨by linarith, h2, h3, by linarith, by linarith⟩
  · filter_upwards [eventually_mul_rpow_log_rpow_le (C_ef * (6 + 2 * C_ub)) (993 / 1000) 2 (1 / 16)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_log_rpow_le (6 * C_ub + 2) (873 / 1000) 2 (1 / 16)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_log_rpow_le 2 (873 / 1000) 1 (1 / 16) (by norm_num) (by norm_num)]
      with x h1 h2 h3
    simp only [Real.rpow_two, Real.rpow_one] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · filter_upwards [eventually_mul_rpow_log_rpow_le (96 * C_ing) (1 - 1 / 2000) 2 (1 / 32)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_log_rpow_le (48 * C_fm) (1 - 1 / 25000) 2 (1 / 32)
        (by norm_num) (by norm_num),
      Real.tendsto_log_atTop.eventually
        (eventually_ge_atTop (max 2 (32 * 48 * C_cvx * (2 : ℝ) ^ B₀)))] with x h1 h2 hxlog
    simp only [Real.rpow_two] at h1 h2
    have hlog2 : 2 ≤ Real.log x := (le_max_left _ _).trans hxlog
    have h2' := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hxlog)
      (show 0 ≤ (Real.log x) ^ (B₀ + 2) by positivity)
    rw [show 32 * 48 * C_cvx * (2 : ℝ) ^ B₀ * (Real.log x) ^ (B₀ + 2) =
        32 * (8 * (Real.log x) ^ 2 * (6 * C_cvx * (2 * Real.log x) ^ B₀)) by
        rw [mul_pow, pow_add]; ring,
      show Real.log x * (Real.log x) ^ (B₀ + 2) = (Real.log x) ^ (B₀ + 3) by
        rw [pow_succ]; ring] at h2'
    have hp : (Real.log x) ^ (B₀ + 3) ≤ (Real.log x) ^ (B₀ + 10) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩

section
open Nat

namespace PaperLib.Nat

/-- Unconditional exceptional-modulus lower bound for primes in arithmetic progressions
`Nat.primeCountingMod x n c` at level `n ≤ x ^ (373 / 1000)` for moduli with bounded Euler factor
`∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ E₀`. -/
theorem exists_exceptionalModuli_primeCountingMod_ge (E₀ : ℝ) (hE₀ : 1 ≤ E₀) :
    ∃ C₂ : ℕ, ∃ C_E > (0 : ℝ), ∀ K₁ : ℝ, 0 < K₁ →
      ∃ x₀ : ℝ, Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∃ calE : Finset ℕ, (calE.card : ℝ) ≤ C_E * (Real.log x) ^ C₂ ∧
          (∀ e ∈ calE, (Real.log x) ^ K₁ < (e : ℝ)) ∧
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (373 / 1000 : ℝ) →
            (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ E₀ →
            (∀ e ∈ calE, ¬ e ∣ n) →
            ∀ c : ℕ, c.Coprime n →
              x / (2 * (n.totient : ℝ) * Real.log x) ≤
                (Nat.primeCountingMod x n c : ℝ) := by
  classical
  obtain ⟨B₀, hcvx_all⟩ := DirichletCharacter.exists_zeroDensitySum_convexity_le
  obtain ⟨C_cvx, hC_cvx_pos, hcvx⟩ := hcvx_all E₀ hE₀
  obtain ⟨B₁, C_fam, hC_fam_pos, hfam⟩ :=
    DirichletCharacter.exists_familyPrimitiveZeroDensitySum_highSigma_le
  obtain ⟨C_ing, hC_ing_pos, hing⟩ :=
    DirichletCharacter.exists_zeroDensitySum_ingham_le (ε := 1 / 10000) (by norm_num)
  obtain ⟨C_fm, hC_fm_pos, hfm⟩ :=
    DirichletCharacter.exists_zeroDensitySum_fourthMoment_le (ε := 1 / 100000) (by norm_num)
  obtain ⟨C_ef, hC_ef_pos, hef⟩ := DirichletCharacter.exists_psiTwist_truncated_explicit_formula
  obtain ⟨C_ub, hC_ub_pos, hub⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  obtain ⟨C_pnt, c_pnt, hC_pnt_pos, hc_pnt_pos, hpnt⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_exp_error
  refine ⟨B₁ + 5 * (375 * (B₀ + 20)), C_fam * (2 : ℝ) ^ B₁, by positivity, fun K₁ hK₁ ↦ ?_⟩
  obtain ⟨C_sw, c_sw, hC_sw_pos, hc_sw_pos, hsw⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound K₁ hK₁
  obtain ⟨x₀', hx₀'⟩ := eventually_atTop.mp (eventually_all_thresholds B₀ K₁ C_ef C_ub C_ing C_fm
    C_cvx C_pnt c_pnt C_sw c_sw hc_pnt_pos hc_sw_pos)
  refine ⟨max (Real.exp 2) x₀', le_max_left _ _, fun x hx ↦ ?_⟩
  obtain ⟨⟨hx_ee, hx_e2, hx3, hT_ge2, hQ_ge1⟩, ⟨hT1_rpow, hη_le⟩,
    ⟨hlog2_x32, hpnt_x32, hsw_x32, hsm_log_x32, hch_diff_x16⟩,
    ⟨hef_x16, hlo_x16, hpp_x16⟩, ⟨hing_x32, hfm_x32, hcvx_32⟩⟩ :=
    hx₀' x ((le_max_right _ _).trans hx)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hx1 : 1 ≤ x := by linarith [seven_le_of_exp_two_le hx_e2]
  have hlog_pos : 0 < Real.log x := by linarith [two_le_log_of_exp_two_le hx_e2]
  have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_ee; rwa [Real.log_exp] at this
    have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
  set Q : ℕ := ⌊x ^ (373 / 1000 : ℝ)⌋₊; set T₁ : ℝ := T1Param B₀ x; set η : ℝ := etaParam B₀ x
  have hη_pos : 0 < η := by dsimp [η, etaParam]; positivity
  refine ⟨excSet x K₁ η T₁ Q, excSet_card_bound hx_e2 hQ_ge1 hT1_rpow hη_le hη_pos hC_fam_pos hfam,
    fun e he ↦ (mem_excSet_iff.mp he).2.1, ?_⟩
  intro n hn1 hn_le hEuler hno c hc
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  have hnQ : n ≤ Q := Nat.le_floor hn_le
  have hnx : (n : ℝ) ≤ x := hn_le.trans (rpow_le_self_of_le_one hx1 (by norm_num))
  have hEuler' : DirichletCharacter.eulerFactorHalf n ≤ E₀ := by
    rwa [DirichletCharacter.eulerFactorHalf_def]
  have hpp : (n.totient : ℝ) * (2 * Real.sqrt x * Real.log x) ≤ (1 / 16 : ℝ) * x := by
    rw [Real.sqrt_eq_rpow]
    exact mul_rpow_combine_le (γ := 1 / 2) hx_pos (by norm_num) hlog_pos.le
      ((Nat.cast_le.mpr (Nat.totient_le n)).trans hn_le) (by norm_num; linarith)
  refine primeCountingMod_ge_of_psiTwist_err_le hx_e2 hc ?_ hpp
  have hprin : ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ n) x - (x : ℂ)‖ ≤ x / 16 := by
    have h1 := norm_psiTwist_one_sub_psi_le (n := n) (x := x) (by linarith)
    have h2 := hpnt x hx3
    have htri := norm_add_le
      (Chebyshev.psiTwist (1 : DirichletCharacter ℂ n) x - (Chebyshev.psi x : ℂ))
      ((Chebyshev.psi x : ℂ) - (x : ℂ))
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
    have hlogn_sq := mul_le_mul_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hn1) hnx) hlog_pos.le
    have hpnt_x := mul_le_mul_of_nonneg_right hpnt_x32 hx_pos.le
    linarith [sq (Real.log x)]
  set S_ne := @Finset.filter (DirichletCharacter ℂ n) (fun χ ↦ χ ≠ 1) (Classical.decPred _) univ
  set S_sm := @Finset.filter (DirichletCharacter ℂ n)
    (fun χ ↦ χ ≠ 1 ∧ (χ.conductor : ℝ) ≤ (Real.log x) ^ K₁) (Classical.decPred _) univ
  set S_lg := @Finset.filter (DirichletCharacter ℂ n)
    (fun χ ↦ χ ≠ 1 ∧ (Real.log x) ^ K₁ < (χ.conductor : ℝ)) (Classical.decPred _) univ
  have hsplit_ne : (∑ χ ∈ S_ne, ‖Chebyshev.psiTwist χ x‖) =
      (∑ χ ∈ S_sm, ‖Chebyshev.psiTwist χ x‖) + (∑ χ ∈ S_lg, ‖Chebyshev.psiTwist χ x‖) := by
    have hdisj : Disjoint S_sm S_lg := disjoint_left.mpr fun χ h1 h2 ↦ by
      simp only [S_sm, S_lg, mem_filter] at h1 h2; linarith
    have hunion : S_sm ∪ S_lg = S_ne := by
      ext χ; simp only [S_sm, S_lg, S_ne, mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
        fun h ↦ (le_or_gt (χ.conductor : ℝ) ((Real.log x) ^ K₁)).elim
          (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩)⟩
    rw [← hunion, sum_union hdisj]
  have hsmall : (∑ χ ∈ S_sm, ‖Chebyshev.psiTwist χ x‖) ≤ x / 16 := by
    have hsm := sum_small_conductor_psiTwist_le (n := n) (S := S_sm) (C_sw := C_sw) (c_sw := c_sw)
      hx3 hnx hC_sw_pos.le (fun χ hχ ↦ by simp only [S_sm, mem_filter] at hχ; exact hχ.2)
      (fun q _ hq χ hχ ↦ hsw x hx3 q hq χ hχ)
    have hterm1 := mul_le_mul_of_nonneg_right hsw_x32 hx_pos.le
    have hpow : (Real.log x) ^ (2 * K₁) * (Real.log x) ^ 2 = (Real.log x) ^ (2 * K₁ + 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hlog_pos]
    linarith
  have hS_lg_ne : ∀ χ ∈ S_lg, χ ≠ 1 :=
    fun χ hχ ↦ by simp only [S_lg, mem_filter] at hχ; exact hχ.2.1
  have hS_lg_no : ∀ χ ∈ S_lg, primZeroCount χ (1 - η) T₁ = 0 := fun χ hχ ↦ by
    simp only [S_lg, mem_filter] at hχ
    exact zeroDensityCount_eq_zero_of_not_dvd_excSet hn1 hnQ hno hχ.2.1 hχ.2.2
  have hlg_nonHigh := large_conductor_nonHighRe_le (B₀ := B₀) hS_lg_ne hx_e2 hT_ge2 hll_ge1
    hC_ef_pos hC_ub_pos hn_le hef (fun χ hp hne t ↦ hub χ hp hne t)
    hS_lg_no hch_diff_x16 hef_x16 hlo_x16
  have hlg_high := highRe_four_regions_bound (B₀ := B₀) hS_lg_ne hx_e2 hT_ge2 hT1_rpow hη_pos
    hC_ing_pos hC_fm_pos hC_cvx_pos hn_le (hing n) (hfm n)
    (fun σ U h1 h2 h3 ↦ hcvx n σ U h1 h2 h3 hEuler') hS_lg_no hing_x32 hfm_x32 hcvx_32
  linarith

end PaperLib.Nat
end

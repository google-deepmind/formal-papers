module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
public import PaperLib.NumberTheory.MultipleZeta.Regularization
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Harmonic Regularization Asymptotics and the Repeated-Unit Generating Series

This module establishes the analytic asymptotic bridge for the Ihara--Kaneko--Zagier harmonic
regularization polynomial and the formal and analytic generating series for repeated unit indices
$\zeta^*(\{1\}^n)$:

1. **Asymptotic bridge**:
   - `MultipleZeta.tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_harmonicRegPoly`:
     for every $f \in \mathfrak{H}^1$,
     $$\zeta_{0, N}^{(\mathbb{R})}(f) - \zeta^*\bigl(f; H_{N-1}\bigr) \longrightarrow 0
       \qquad (N \to \infty).$$
   - `MultipleZeta.tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_log_add_gamma`:
     for every $f \in \mathfrak{H}^1$,
     $$\zeta_{0, N}^{(\mathbb{R})}(f) - \zeta^*\bigl(f; \log N + \gamma\bigr) \longrightarrow 0
       \qquad (N \to \infty).$$
2. **Repeated-unit generating series**:
   - `MultipleZeta.harmonicRegList_replicate_one_recurrence`: Newton--Girard recurrence
     $$(n + 1)\,\zeta^*\bigl(\{1\}^{n+1}\bigr)
       = \sum_{k=2}^{n+1} (-1)^{k-1}\,\zeta^*(k)\,\zeta^*\bigl(\{1\}^{n+1-k}\bigr).$$
   - `MultipleZeta.powerSeries_harmonicRegList_replicate_one`: formal power series identity in
     $\mathcal{Z}[[X]]$:
     $$\sum_{n=0}^\infty \zeta^*\bigl(\{1\}^n\bigr)\,X^n
       = \exp\Biggl(\sum_{k=2}^\infty (-1)^{k-1}\frac{\zeta^*(k)}{k}\,X^k\Biggr).$$
   - `MultipleZeta.hasSum_harmonicRegList_replicate_one_complex`: analytic generating series on
     $\|z\| < 1$:
     $$\sum_{n=0}^\infty \zeta^*\bigl(\{1\}^n\bigr)\,z^n
       = \frac{1}{e^{\gamma z}\,\Gamma(1 + z)}.$$

## Main declarations

- `MultipleZeta.tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_harmonicRegPoly`
- `MultipleZeta.tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_log_add_gamma`
- `MultipleZeta.harmonicRegList_replicate_one_recurrence`
- `MultipleZeta.harmonicRegZetaSeries`
- `MultipleZeta.powerSeries_harmonicRegList_replicate_one`
- `MultipleZeta.hasSum_harmonicRegList_replicate_one_complex`
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset MeasureTheory
open scoped Topology

/-! ### Section 1: Asymptotic Bridge for Harmonic Regularization -/

section Asymptotics

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalMultipleHarmonicSum_hoffmanY (N : ℕ) :
    hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) hoffmanY = (harmonic (N - 1) : ℝ) := by
  have hy : hoffmanY = MonoidAlgebra.single (hoffmanWordOfIndex [1]) 1 := by
    rw [hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, Nat.sub_self, pow_zero, mul_one, mul_one,
      hoffmanY_def]
  rw [hy, hoffmanEval_wordOfIndex _ (by simp)]
  cases N with
  | zero =>
    rw [intervalMultipleHarmonicSum_eq_zero_of_le_succ ℝ (Nat.zero_le 1) (List.cons_ne_nil _ _)]
    simp
  | succ M =>
    rw [Nat.add_sub_cancel, ← truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum ℝ M [1],
      truncatedMultipleHarmonicList_def]
    change truncatedMultipleHarmonicSum ℝ M (fun _ : Fin 1 ↦ 1) = (harmonic M : ℝ)
    rw [truncatedMultipleHarmonicSum_depth_one, harmonic, Rat.cast_sum]
    have hbij : ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 1)⁻¹ = ∑ i ∈ Finset.range M, ((i + 1 : ℝ))⁻¹ := by
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        rw [pow_one, Nat.cast_sub hm.1, Nat.cast_one, sub_add_cancel]
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; rfl

private lemma hoffmanEval_intervalMultipleHarmonicSum_powY (N j : ℕ) :
    hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (hoffmanStufflePowY j) =
      (harmonic (N - 1) : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hoffmanStufflePowY_succ,
      hoffmanEval_intervalMultipleHarmonicSum_stuffle N (hoffmanStufflePowY_mem_hoffmanOne j)
        hoffmanY_mem_hoffmanOne,
      ih, intervalMultipleHarmonicSum_hoffmanY, pow_succ]

private lemma tsum_rpow_neg_three_halves_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) ≤ 2 / Real.sqrt (M : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (x + (M : ℝ)) ^ (-(3 / 2 : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hf_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦ by
    dsimp only [f]; exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [f]
    rw [Real.rpow_neg (by linarith [Set.mem_Ici.mp hy]),
      Real.rpow_neg (by linarith [Set.mem_Ici.mp hx])]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp hx]) _)
      (Real.rpow_le_rpow (by linarith [Set.mem_Ici.mp hx]) (by linarith) (by norm_num))
  let F : ℝ → ℝ := fun x ↦ -2 * (x + (M : ℝ)) ^ (-(1 / 2 : ℝ))
  have hF_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (f x) x := fun x hx ↦ by
    have hxM : 0 < x + (M : ℝ) := by linarith [Set.mem_Ici.mp hx]
    have hd := ((hasDerivAt_id x).add_const (M : ℝ)).rpow_const (Or.inl hxM.ne') (p := -(1 / 2 : ℝ))
    refine (hd.const_mul (-2)).congr_deriv ?_
    dsimp only [f]; norm_num; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x + (M : ℝ)) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop (M : ℝ) tendsto_id)
    have h2 : Tendsto (fun x : ℝ ↦ ((x + (M : ℝ)) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    have h3 := h2.const_mul (-2 : ℝ)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [F, Function.comp_apply]
    rw [Real.rpow_neg (by linarith)]
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hF_deriv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx ↦ hF_deriv x (Set.Ioi_subset_Ici_self hx)) hf_nonneg hF_lim
  have hval : ∫ x in Set.Ioi (0 : ℝ), f x = 2 / Real.sqrt (M : ℝ) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg
      (hF_deriv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx ↦ hF_deriv x (Set.Ioi_subset_Ici_self hx)) hf_nonneg hF_lim]
    dsimp only [F]
    rw [zero_add, Real.rpow_neg hM_pos.le, ← Real.sqrt_eq_rpow]
    ring
  have hle := hf_anti.tsum_add_one_le_integral hf_int hf_nonneg
  rw [hval] at hle
  refine (le_of_eq ?_).trans hle
  refine tsum_congr fun k ↦ ?_
  dsimp only [f]
  congr 1; push_cast; ring

private lemma multipleZeta_sub_finStrictAnti_sum_le {l : List ℕ} (hl : ∀ c ∈ l, 1 ≤ c)
    (hhead : ∀ hne : l ≠ [], 2 ≤ l.head hne) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ multipleZeta l -
        (∑ u : {u : Fin l.length → Fin M // StrictAnti u},
          ∏ i : Fin l.length, 1 / (((u.val i : ℕ) + 1 : ℝ) ^ l[i])) ∧
      multipleZeta l -
        (∑ u : {u : Fin l.length → Fin M // StrictAnti u},
          ∏ i : Fin l.length, 1 / (((u.val i : ℕ) + 1 : ℝ) ^ l[i])) ≤
        (2 ^ l.length : ℝ) / Real.sqrt (M : ℝ) := by
  rcases l with _ | ⟨c, t⟩
  · rw [multipleZeta_nil]
    have hempty : (∑ u : {u : Fin ([] : List ℕ).length → Fin M // StrictAnti u},
        ∏ i : Fin ([] : List ℕ).length, 1 / (((u.val i : ℕ) + 1 : ℝ) ^ ([] : List ℕ)[i])) = 1 := by
      have huniq : Unique {u : Fin 0 → Fin M // StrictAnti u} :=
        { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
          uniq := fun u ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      dsimp only [List.length_nil]
      rw [Fintype.sum_unique, Fin.prod_univ_zero]
    rw [hempty, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · have hc2 : 2 ≤ c := by simpa using hhead (List.cons_ne_nil c t)
    have ht1 : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem c hx)
    let r := t.length
    let term : {u : Fin (c :: t).length → ℕ // StrictAnti u} → ℝ :=
      fun u ↦ ∏ i : Fin (c :: t).length, 1 / ((u.val i + 1 : ℝ) ^ (c :: t)[i])
    have hsum_term : Summable term := summable_multipleZeta hl hhead
    let U := {u : Fin (c :: t).length → ℕ // StrictAnti u}
    let emb : {u : Fin (c :: t).length → Fin M // StrictAnti u} ↪ U :=
      ⟨fun u ↦ ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩,
        fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
    let S : Finset U := Finset.univ.map emb
    have hmzv_eq : multipleZeta (c :: t) = ∑' u : U, term u := multipleZeta_def (c :: t)
    have hint_eq : (∑ u : {u : Fin (c :: t).length → Fin M // StrictAnti u},
        ∏ i : Fin (c :: t).length, 1 / (((u.val i : ℕ) + 1 : ℝ) ^ (c :: t)[i])) =
        ∑ u ∈ S, term u := by
      simp only [S, Finset.sum_map]; rfl
    rw [hmzv_eq, hint_eq]
    have hcompl : (∑' u : U, term u) = (∑ u ∈ S, term u) + ∑' u : ↥(S : Set U)ᶜ, term u.val :=
      (hsum_term.sum_add_tsum_compl (s := S)).symm
    have htail_eq : (∑' u : U, term u) - ∑ u ∈ S, term u = ∑' u : ↥(S : Set U)ᶜ, term u.val := by
      linarith
    rw [htail_eq]
    have hterm_nn : ∀ u : U, 0 ≤ term u := fun u ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    refine ⟨tsum_nonneg fun u ↦ hterm_nn u.val, ?_⟩
    let starTerm : {v : Fin (r + 1) → ℕ // Antitone v} → ℝ :=
      fun v ↦ if M ≤ v.val 0 then
        (1 / ((v.val 0 + 1 : ℝ) ^ 2)) * ∏ i : Fin r, (1 / (v.val i.succ + 1 : ℝ))
      else 0
    have hstar_sum : Summable starTerm := by
      refine Summable.of_nonneg_of_le (fun v ↦ by dsimp only [starTerm]; split_ifs <;> positivity)
        (fun v ↦ by dsimp only [starTerm]; split_ifs <;> [exact le_rfl; positivity])
        (summable_multipleZetaStar_two_cons_replicate r)
    let toAntitone : ↥(S : Set U)ᶜ → {v : Fin (r + 1) → ℕ // Antitone v} :=
      fun u ↦ ⟨u.val.val, u.val.property.antitone⟩
    have hto_inj : Function.Injective toAntitone :=
      fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have hle_star : ∀ u : ↥(S : Set U)ᶜ, term u.val ≤ starTerm (toAntitone u) := fun u ↦ by
      have hgeM : M ≤ u.val.val 0 := by
        by_contra hlt
        have hlt' : u.val.val 0 < M := not_le.mp hlt
        have hall : ∀ i : Fin (r + 1), u.val.val i < M := fun i ↦ by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · exact hlt'
          · exact (u.val.property (Fin.succ_pos j)).trans hlt'
        have hmemS : u.val ∈ S := Finset.mem_map.mpr
          ⟨⟨fun i ↦ ⟨u.val.val i, hall i⟩, fun _ _ hij ↦ u.val.property hij⟩, Finset.mem_univ _,
              rfl⟩
        exact u.property hmemS
      dsimp only [starTerm, toAntitone]
      rw [ite_eq_left hgeM]
      dsimp only [term, List.length_cons]
      rw [Fin.prod_univ_succ]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      · have h1 : (1 : ℝ) ≤ u.val.val 0 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (u.val.val 0)]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 hc2)
      · refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have h1 : (1 : ℝ) ≤ u.val.val i.succ + 1 :=
          by linarith [Nat.cast_nonneg (α := ℝ) (u.val.val i.succ)]
        have hti : 1 ≤ t[i] := ht1 t[i] (List.getElem_mem _)
        have hpow : (u.val.val i.succ + 1 : ℝ) ^ 1 ≤ (u.val.val i.succ + 1 : ℝ) ^ t[i] :=
          pow_le_pow_right₀ h1 hti
        rw [pow_one] at hpow
        exact one_div_le_one_div_of_le (by positivity) hpow
    have hcomp_sum : Summable (starTerm ∘ toAntitone) := hstar_sum.comp_injective hto_inj
    have hstep1 : (∑' u : ↥(S : Set U)ᶜ, term u.val) ≤ ∑' v, starTerm v := by
      have h1 : (∑' u : ↥(S : Set U)ᶜ, term u.val) ≤
          ∑' u : ↥(S : Set U)ᶜ, starTerm (toAntitone u) :=
        Summable.tsum_le_tsum hle_star (hcomp_sum.of_nonneg_of_le (fun u ↦ hterm_nn u.val) hle_star)
          hcomp_sum
      let T : Set {v : Fin (r + 1) → ℕ // Antitone v} := Set.range toAntitone
      have heq_range : (∑' u : ↥(S : Set U)ᶜ, starTerm (toAntitone u)) = ∑' v : T, starTerm v.val :=
        (Equiv.ofInjective toAntitone hto_inj).tsum_eq (fun v : T ↦ starTerm v.val)
      have hstar_nn : ∀ v, 0 ≤ starTerm v := fun v ↦ by
        dsimp only [starTerm]; split_ifs <;> positivity
      have hle_ind : ∀ v, T.indicator starTerm v ≤ starTerm v := fun v ↦
        Set.indicator_le_self' (fun _ _ ↦ hstar_nn _) v
      have h2 : (∑' v : T, starTerm v.val) ≤ ∑' v, starTerm v := by
        rw [_root_.tsum_subtype]
        exact Summable.tsum_le_tsum hle_ind (hstar_sum.indicator T) hstar_sum
      exact h1.trans (heq_range.trans_le h2)
    have hgroup : (∑' v, starTerm v) =
        ∑' k : ℕ, boundedAntitoneSum (k + M) r / ((k + M : ℕ) + 1 : ℝ) := by
      rw [← (antitoneSuccEquiv r).symm.tsum_eq]
      have hsig := (hstar_sum.comp_injective (antitoneSuccEquiv r).symm.injective).tsum_sigma'
        (fun x ↦ (hasSum_fintype _).summable)
      dsimp only [Function.comp_def] at hsig
      rw [hsig]
      let g : ℕ → ℝ := fun x ↦ if M ≤ x then boundedAntitoneSum x r / ((x : ℝ) + 1) else 0
      have hinner : ∀ x : ℕ,
          (∑' y : BoundedAntitone r x, starTerm ((antitoneSuccEquiv r).symm ⟨x, y⟩)) = g x :=
        fun x ↦ by
          rw [tsum_fintype]
          dsimp only [starTerm, g]
          by_cases hx : M ≤ x
          · rw [ite_eq_left hx, boundedAntitoneSum_def, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hx0 : M ≤ ((antitoneSuccEquiv r).symm ⟨x, y⟩).val 0 := by
              simpa [antitoneSuccEquiv_symm_apply_zero] using hx
            rw [ite_eq_left hx0]
            simp only [antitoneSuccEquiv_symm_apply_zero, antitoneSuccEquiv_symm_apply_succ]
            rw [sq, ← div_div, div_mul_eq_mul_div]
          · rw [ite_eq_right hx]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hx0 : ¬ M ≤ ((antitoneSuccEquiv r).symm ⟨x, y⟩).val 0 := by
              simpa [antitoneSuccEquiv_symm_apply_zero] using hx
            exact ite_eq_right hx0
      simp_rw [hinner]
      have hg_sum : Summable g := by
        refine (summable_boundedAntitoneSum_div_pow le_rfl r).of_nonneg_of_le
          (fun x ↦ by dsimp only [g]; split_ifs <;>
            [exact div_nonneg (boundedAntitoneSum_nonneg _ _) (by positivity); exact le_rfl])
          (fun x ↦ by
            dsimp only [g]; split_ifs <;>
              [exact (pow_one ((x : ℝ) + 1)).symm ▸ le_rfl;
               exact div_nonneg (boundedAntitoneSum_nonneg _ _) (by positivity)])
      rw [← hg_sum.sum_add_tsum_nat_add M]
      have hzero_init : ∑ i ∈ Finset.range M, g i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          dsimp only [g]; rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))]
      rw [hzero_init, zero_add]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]; rw [ite_eq_left (Nat.le_add_left M k)]
    rw [hgroup] at hstep1
    have hstep2 : (∑' k : ℕ, boundedAntitoneSum (k + M) r / ((k + M : ℕ) + 1 : ℝ)) ≤
        (2 ^ r : ℝ) * ∑' k : ℕ, ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have hrhs_sum : Summable (fun k : ℕ ↦ ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        have hs := ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
          (add_left_injective (M + 1))
        refine hs.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [Real.rpow_neg (by positivity)]; push_cast; ring_nf
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ (hrhs_sum.mul_left (2 ^ r : ℝ))
      · have hpos : (0 : ℝ) < ((k + M : ℕ) + 1 : ℝ) := by positivity
        have hbd := boundedAntitoneSum_le r (k + M)
        calc
          boundedAntitoneSum (k + M) r / ((k + M : ℕ) + 1 : ℝ)
            ≤ (2 ^ r / Real.sqrt ((k + M : ℕ) + 1 : ℝ)) / ((k + M : ℕ) + 1 : ℝ) :=
              div_le_div_of_nonneg_right hbd hpos.le
          _ = (2 ^ r : ℝ) * (Real.sqrt ((k + M : ℕ) + 1 : ℝ) * ((k + M : ℕ) + 1 : ℝ))⁻¹ := by
              rw [div_div, div_eq_mul_inv]
          _ = (2 ^ r : ℝ) * ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
              congr 1
              have hcast : ((k + M : ℕ) + 1 : ℝ) = (k + M + 1 : ℝ) := by push_cast; ring
              rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_add_one (by positivity),
                ← Real.rpow_neg (by positivity)]
              norm_num
      · exact ((summable_nat_add_iff M).mpr (summable_boundedAntitoneSum_div_pow le_rfl r)).congr
          fun k ↦ by rw [pow_one]
    calc
      (∑' u : ↥(S : Set U)ᶜ, term u.val)
        ≤ (2 ^ r : ℝ) * ∑' k : ℕ, ((k + M + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := hstep1.trans hstep2
      _ ≤ (2 ^ r : ℝ) * (2 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_rpow_neg_three_halves_le hM) (by positivity)
      _ = (2 ^ (c :: t).length : ℝ) / Real.sqrt (M : ℝ) := by
          dsimp only [List.length_cons, r]; rw [pow_succ]; ring

private lemma mzv_sub_intervalMultipleHarmonicSum_le {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ mzv k - intervalMultipleHarmonicSum ℝ 0 (M + 1) k ∧
      mzv k - intervalMultipleHarmonicSum ℝ 0 (M + 1) k ≤
        (2 ^ k.length : ℝ) / Real.sqrt (M : ℝ) := by
  have hkrev : ∀ c ∈ k.reverse, 1 ≤ c := fun c hc ↦ hk c (List.mem_reverse.mp hc)
  have hhead : ∀ hne : k.reverse ≠ [], 2 ≤ k.reverse.head hne := fun hne ↦ by
    have hne' : k ≠ [] := fun h0 ↦ hne (by simp [h0])
    rw [List.head_reverse]; exact hlast hne'
  have h := multipleZeta_sub_finStrictAnti_sum_le hkrev hhead hM
  rw [mzv_def, intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti]
  exact ⟨h.1, h.2.trans_eq (by rw [List.length_reverse])⟩

private lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (harmonic M : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  have h1 : Real.eulerMascheroniSeq' M ≤ Real.eulerMascheroniSeq' 1 :=
    Real.strictAnti_eulerMascheroniSeq'.antitone hM
  rw [Real.eulerMascheroniSeq'_one, Real.eulerMascheroniSeq', ite_eq_right (by omega : M ≠ 0)] at h1
  linarith

private lemma tendsto_harmonic_pow_div_sqrt (j : ℕ) :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ) ^ j / Real.sqrt (M : ℝ)) atTop (𝓝 0) := by
  have hlog_div (k : ℕ) :
      Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) ^ k / Real.sqrt (M : ℝ)) atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    have hmul := hbase.const_mul ((2 : ℝ) ^ k)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp only [Function.comp_apply]
    rw [one_mul, add_zero, Real.log_rpow hM_pos, ← Real.sqrt_eq_rpow, mul_pow, ← mul_div_assoc,
      ← mul_assoc]
    have htwo : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    rw [htwo, one_mul]
  have hbound_lim :
      Tendsto (fun M : ℕ ↦ (1 + Real.log (M : ℝ)) ^ j / Real.sqrt (M : ℝ)) atTop (𝓝 0) := by
    have hexp : ∀ M : ℕ, (1 + Real.log (M : ℝ)) ^ j / Real.sqrt (M : ℝ) =
        ∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℝ) * (Real.log (M : ℝ) ^ k / Real.sqrt (M : ℝ)) := fun M ↦ by
      rw [add_comm (1 : ℝ), add_pow, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow]; ring
    simp_rw [hexp]
    refine tendsto_finset_sum_zero (Finset.range (j + 1)) _ fun k _ ↦ ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul (hlog_div k)
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards [eventually_ge_atTop 1] with M _
    have hh0 : (0 : ℝ) ≤ (harmonic M : ℝ) := by
      rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hh0 : (0 : ℝ) ≤ (harmonic M : ℝ) := by
      rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hh0 (harmonic_le_one_add_log hM) j) (Real.sqrt_nonneg _)

private lemma tendsto_mzv_tail_mul_harmonic_pow {f : HoffmanAlgebra} (hf : f ∈ HoffmanZero)
    (j : ℕ) :
    Tendsto (fun N : ℕ ↦
      (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f - hoffmanEval mzv f) *
        (harmonic (N - 1) : ℝ) ^ j) atTop (𝓝 0) := by
  suffices hsucc : Tendsto (fun M : ℕ ↦
      (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (M + 1)) f - hoffmanEval mzv f) *
        (harmonic M : ℝ) ^ j) atTop (𝓝 0) by
    have hshift : Tendsto (fun N : ℕ ↦ (N - 1 : ℕ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    refine (hsucc.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Function.comp_apply]
    rw [Nat.sub_add_cancel hN]
  have hexpand (F : List ℕ → ℝ) :
      hoffmanEval F f =
        ∑ w ∈ f.coeff.support, (f.coeff w : ℝ) *
          (if hw : IsHoffmanOneWord w then
            F ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val)
          else 0) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hoffmanEval_single, Rat.smul_def]
  have hterm_eq : (fun M : ℕ ↦
        (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 (M + 1)) f - hoffmanEval mzv f) *
          (harmonic M : ℝ) ^ j) =
      fun M : ℕ ↦ ∑ w ∈ f.coeff.support,
        (f.coeff w : ℝ) *
          ((if hw : IsHoffmanOneWord w then
              intervalMultipleHarmonicSum ℝ 0 (M + 1)
                ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val) -
              mzv ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val)
            else 0) * (harmonic M : ℝ) ^ j) := by
    funext M
    rw [hexpand, hexpand, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  rw [hterm_eq]
  refine tendsto_finset_sum_zero f.coeff.support _ fun w hw ↦ ?_
  have hw0 := mem_hoffmanZero_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  have hw1 := isHoffmanZeroWord_imp_one hw0
  simp only [dite_eq_left hw1]
  let ks := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
  suffices hks_lim : Tendsto (fun M : ℕ ↦
      (intervalMultipleHarmonicSum ℝ 0 (M + 1) (ks.map PNat.val) - mzv (ks.map PNat.val)) *
        (harmonic M : ℝ) ^ j) atTop (𝓝 0) by
    simpa only [mul_zero] using tendsto_const_nhds.mul hks_lim
  have hpos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  have hlast : ∀ hne : ks.map PNat.val ≠ [], 2 ≤ (ks.map PNat.val).getLast hne := by
    intro hne
    have hks_ne : ks ≠ [] := fun h0 ↦ hne (by simp [h0])
    have hw_eq : hoffmanWordOfIndex (ks.map PNat.val) = w :=
      congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
    rw [← hw_eq] at hw0
    rcases hw0 with h1 | ⟨_, hlast_x⟩
    · have hks_nil : ks = [] := hoffmanPosIndexEquiv.injective
        (Subtype.ext (by simp [hoffmanPosIndexEquiv_apply, h1]))
      exact absurd hks_nil hks_ne
    · have hgetLast : (ks.map PNat.val).getLast hne = (ks.getLast hks_ne).val := by
        rw [List.getLast_map]
      rw [hgetLast]
      by_contra hlt
      have hb1 : (ks.getLast hks_ne).val = 1 := by have := (ks.getLast hks_ne).pos; omega
      have hsplit : ks = ks.dropLast ++ [ks.getLast hks_ne] :=
        (List.dropLast_append_getLast hks_ne).symm
      have hlast_y : (hoffmanWordOfIndex (ks.map PNat.val)).toList.getLast? = some .y := by
        rw [hsplit, List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
          hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one, hb1, Nat.sub_self, pow_zero,
          mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      rw [hlast_y] at hlast_x
      exact HoffmanLetter.noConfusion (Option.some.inj hlast_x)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmaj : Tendsto (fun M : ℕ ↦
      (2 ^ (ks.map PNat.val).length : ℝ) * ((harmonic M : ℝ) ^ j / Real.sqrt (M : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_harmonic_pow_div_sqrt j)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hbd := mzv_sub_intervalMultipleHarmonicSum_le hpos hlast hM
  have hh0 : (0 : ℝ) ≤ (harmonic M : ℝ) ^ j := by
    refine pow_nonneg ?_ j
    rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg hbd.1, abs_of_nonneg hh0]
  calc
    (mzv (ks.map PNat.val) - intervalMultipleHarmonicSum ℝ 0 (M + 1) (ks.map PNat.val)) *
        (harmonic M : ℝ) ^ j
      ≤ ((2 ^ (ks.map PNat.val).length : ℝ) / Real.sqrt (M : ℝ)) * (harmonic M : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right hbd.2 hh0
    _ = (2 ^ (ks.map PNat.val).length : ℝ) * ((harmonic M : ℝ) ^ j / Real.sqrt (M : ℝ)) := by
        ring

private lemma poly_eval_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (p : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- **Asymptotic bridge for `harmonicRegPoly` at `H_{N-1}`**: for every $f \in \mathfrak{H}^1$,
$$\zeta_{0, N}^{(\mathbb{R})}(f) - \zeta^*\bigl(f; H_{N-1}\bigr) \longrightarrow 0
  \qquad (N \to \infty).$$ -/
theorem tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_harmonicRegPoly
    {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    Tendsto (fun N : ℕ ↦
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f -
        ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval (harmonic (N - 1) : ℝ))
      atTop (𝓝 0) := by
  have hspec := hoffmanStuffleCoeffs_spec hf
  let cf := hoffmanStuffleCoeffs f
  have hterm_eq : ∀ N : ℕ,
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f -
        ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval (harmonic (N - 1) : ℝ) =
      ∑ j ∈ cf.support,
        (hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (cf j) - hoffmanEval mzv (cf j)) *
          (harmonic (N - 1) : ℝ) ^ j := fun N ↦ by
    have hlhs : hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f =
        ∑ j ∈ cf.support,
          hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) (cf j) *
            (harmonic (N - 1) : ℝ) ^ j := by
      conv_lhs => rw [hspec.2]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hoffmanEval_intervalMultipleHarmonicSum_stuffle N
        (hoffmanZero_le_hoffmanOne (hspec.1 j)) (hoffmanStufflePowY_mem_hoffmanOne j),
        hoffmanEval_intervalMultipleHarmonicSum_powY]
    have hrhs :
        ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval (harmonic (N - 1) : ℝ) =
        ∑ j ∈ cf.support, hoffmanEval mzv (cf j) * (harmonic (N - 1) : ℝ) ^ j := by
      rw [harmonicRegPoly_def hf, Finsupp.sum, Polynomial.map_sum, poly_eval_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        AlgHom.coe_toRingHom, Subalgebra.coe_val, coe_mzvEvalSubalg (hspec.1 j)]
    rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm_eq]
  exact tendsto_finset_sum_zero cf.support _ fun j _ ↦
    tendsto_mzv_tail_mul_harmonic_pow (hspec.1 j) j

private lemma tendsto_harmonic_pow_sub_log_add_gamma_pow (j : ℕ) :
    Tendsto (fun N : ℕ ↦
      (harmonic (N - 1) : ℝ) ^ j -
        (Real.log (N : ℝ) + Real.eulerMascheroniConstant) ^ j) atTop (𝓝 0) := by
  cases j with
  | zero => simp
  | succ j =>
    have hlog_div (k : ℕ) :
        Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) ^ k / (M : ℝ)) atTop (𝓝 0) := by
      have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) k one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      refine hbase.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M _
      dsimp only [Function.comp_apply]; ring_nf
    suffices hsucc : Tendsto (fun M : ℕ ↦
        (harmonic M : ℝ) ^ (j + 1) -
          (Real.log ((M : ℝ) + 1) + Real.eulerMascheroniConstant) ^ (j + 1)) atTop (𝓝 0) by
      have hshift : Tendsto (fun N : ℕ ↦ (N - 1 : ℕ)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
      refine (hsucc.comp hshift).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp_apply]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      rw [hcast]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun M : ℕ ↦
        ((j + 1 : ℝ) * (1 + Real.log ((M : ℝ) + 1)) ^ j) / (M : ℝ)) atTop (𝓝 0) := by
      have hexp : ∀ M : ℕ,
          ((j + 1 : ℝ) * (1 + Real.log ((M : ℝ) + 1)) ^ j) / (M : ℝ) =
          ∑ k ∈ Finset.range (j + 1),
            ((j + 1 : ℝ) * (j.choose k : ℝ)) * (Real.log ((M : ℝ) + 1) ^ k / (M : ℝ)) := fun M ↦ by
        rw [add_comm (1 : ℝ), add_pow, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow]; ring
      simp_rw [hexp]
      refine tendsto_finset_sum_zero (Finset.range (j + 1)) _ fun k _ ↦ ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul (hlog_div k)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let A : ℝ := (harmonic M : ℝ)
    let B : ℝ := Real.log ((M : ℝ) + 1) + Real.eulerMascheroniConstant
    have hA_lt_B : A < B := by
      have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
      rw [Real.eulerMascheroniSeq] at h; dsimp only [A, B]; linarith
    have hB_sub_A : B - A ≤ 1 / (M : ℝ) := by
      have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
      rw [Real.eulerMascheroniSeq', ite_eq_right (by omega : M ≠ 0)] at h
      have hlog_sub : Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) ≤ 1 / (M : ℝ) := by
        have h1 : Real.log (((M : ℝ) + 1) / (M : ℝ)) ≤ ((M : ℝ) + 1) / (M : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) hM_pos.ne'] at h1
        have h2 : ((M : ℝ) + 1) / (M : ℝ) - 1 = 1 / (M : ℝ) := by field_simp [hM_pos.ne']; ring
        linarith
      dsimp only [A, B]; linarith
    have hA_nn : 0 ≤ A := by
      dsimp only [A]; rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB_nn : 0 ≤ B := hA_nn.trans hA_lt_B.le
    have hB_le : B ≤ 1 + Real.log ((M : ℝ) + 1) := by
      dsimp only [B]; linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    have hgeom : B ^ (j + 1) - A ^ (j + 1) =
        (B - A) * ∑ i ∈ Finset.range (j + 1), B ^ i * A ^ (j - i) := by
      have hg := geom_sum₂_mul B A (j + 1)
      rw [Nat.add_sub_cancel] at hg
      linarith
    have hsum_le : ∑ i ∈ Finset.range (j + 1), B ^ i * A ^ (j - i) ≤
        (j + 1 : ℝ) * (1 + Real.log ((M : ℝ) + 1)) ^ j := by
      calc
        ∑ i ∈ Finset.range (j + 1), B ^ i * A ^ (j - i)
          ≤ ∑ _i ∈ Finset.range (j + 1), (1 + Real.log ((M : ℝ) + 1)) ^ j := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            have hBi : B ^ i ≤ (1 + Real.log ((M : ℝ) + 1)) ^ i :=
              pow_le_pow_left₀ hB_nn hB_le i
            have hAi : A ^ (j - i) ≤ (1 + Real.log ((M : ℝ) + 1)) ^ (j - i) :=
              pow_le_pow_left₀ hA_nn (hA_lt_B.le.trans hB_le) (j - i)
            calc
              B ^ i * A ^ (j - i)
                ≤ (1 + Real.log ((M : ℝ) + 1)) ^ i * (1 + Real.log ((M : ℝ) + 1)) ^ (j - i) :=
                  mul_le_mul hBi hAi (pow_nonneg hA_nn _) (pow_nonneg (hB_nn.trans hB_le) _)
              _ = (1 + Real.log ((M : ℝ) + 1)) ^ j := by
                  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
        _ = (j + 1 : ℝ) * (1 + Real.log ((M : ℝ) + 1)) ^ j := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hpow_le : A ^ (j + 1) ≤ B ^ (j + 1) := pow_le_pow_left₀ hA_nn hA_lt_B.le (j + 1)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow_le), hgeom]
    calc
      (B - A) * ∑ i ∈ Finset.range (j + 1), B ^ i * A ^ (j - i)
        ≤ (1 / (M : ℝ)) * ((j + 1 : ℝ) * (1 + Real.log ((M : ℝ) + 1)) ^ j) :=
          mul_le_mul hB_sub_A hsum_le
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hB_nn _) (pow_nonneg hA_nn _))
            (by positivity)
      _ = ((j + 1 : ℝ) * (1 + Real.log ((M : ℝ) + 1)) ^ j) / (M : ℝ) := by ring

/-- **Asymptotic bridge for `harmonicRegPoly` at `log N + γ`**: for every $f \in \mathfrak{H}^1$,
$$\zeta_{0, N}^{(\mathbb{R})}(f) - \zeta^*\bigl(f; \log N + \gamma\bigr) \longrightarrow 0
  \qquad (N \to \infty).$$ -/
theorem tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_log_add_gamma
    {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    Tendsto (fun N : ℕ ↦
      hoffmanEval (intervalMultipleHarmonicSum ℝ 0 N) f -
        ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval
          (Real.log (N : ℝ) + Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
  have h1 := tendsto_hoffmanEval_intervalMultipleHarmonicSum_sub_harmonicRegPoly hf
  let cf := hoffmanStuffleCoeffs f
  have hspec := hoffmanStuffleCoeffs_spec hf
  have h2 : Tendsto (fun N : ℕ ↦
      ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval (harmonic (N - 1) : ℝ) -
        ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval
          (Real.log (N : ℝ) + Real.eulerMascheroniConstant)) atTop (𝓝 0) := by
    have hexp : ∀ N : ℕ,
        ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval (harmonic (N - 1) : ℝ) -
          ((harmonicRegPoly f).map (Subalgebra.val mzvSubalgebra)).eval
            (Real.log (N : ℝ) + Real.eulerMascheroniConstant) =
        ∑ j ∈ cf.support,
          hoffmanEval mzv (cf j) *
            ((harmonic (N - 1) : ℝ) ^ j -
              (Real.log (N : ℝ) + Real.eulerMascheroniConstant) ^ j) := fun N ↦ by
      rw [harmonicRegPoly_def hf, Finsupp.sum, Polynomial.map_sum, poly_eval_finset_sum,
        poly_eval_finset_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        AlgHom.coe_toRingHom, Subalgebra.coe_val, coe_mzvEvalSubalg (hspec.1 j)]
      ring
    simp_rw [hexp]
    refine tendsto_finset_sum_zero cf.support _ fun j _ ↦ ?_
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_harmonic_pow_sub_log_add_gamma_pow j)
  simpa only [add_zero, sub_add_sub_cancel] using h1.add h2

end Asymptotics

/-! ### Section 2: Generating Series for $\zeta^*(\{1\}^n)$ -/

section ReplicateOneGeneratingSeries

private def mkPNatSucc (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

private lemma mkPNatSucc_val (j : ℕ) : (mkPNatSucc j).val = j + 1 := rfl

private lemma mkPNatSucc_zero : mkPNatSucc 0 = 1 := rfl

private lemma mkPNatSucc_add_one (j : ℕ) : mkPNatSucc j + 1 = mkPNatSucc (j + 1) :=
  PNat.eq (by change j + 1 + 1 = j + 1 + 1; rfl)

private lemma hoffmanPosIndexEquiv_replicate_one (m : ℕ) :
    (hoffmanPosIndexEquiv (List.replicate m (1 : ℕ+))).val =
      hoffmanWordOfIndex (List.replicate m 1) := by
  rw [hoffmanPosIndexEquiv_apply]
  congr 1
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private lemma indexStuffle_singleton_replicate_one (k : ℕ+) (m : ℕ) :
    1 ≤ m →
      ((indexStuffle [k] (List.replicate m 1)).map fun ms ↦
          MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum =
        MonoidAlgebra.single (hoffmanPosIndexEquiv (k :: List.replicate m 1)).val (1 : ℚ) +
          hoffmanY *
            ((indexStuffle [k] (List.replicate (m - 1) 1)).map fun ms ↦
              MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum +
          MonoidAlgebra.single (hoffmanPosIndexEquiv ((k + 1) :: List.replicate (m - 1) 1)).val
            (1 : ℚ) := by
  cases m with
  | zero => intro h; omega
  | succ m =>
    intro _
    rw [Nat.add_sub_cancel, List.replicate_succ, indexStuffle_cons_cons, indexStuffle_nil_left,
      indexStuffle_nil_left, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, List.map_map]
    congr 2
    have hmul : ∀ ms : List ℕ+,
        MonoidAlgebra.single (hoffmanPosIndexEquiv ((1 : ℕ+) :: ms)).val (1 : ℚ) =
          hoffmanY * MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ) := fun ms ↦ by
      rw [hoffmanPosIndexEquiv_apply, List.map_cons, PNat.one_coe, hoffmanWordOfIndex_cons,
        Nat.sub_self, pow_zero, mul_one, ← hoffmanPosIndexEquiv_apply, hoffmanY_def,
        MonoidAlgebra.single_mul_single, one_mul]
    induction (indexStuffle [k] (List.replicate m 1)) with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Function.comp_apply,
        hmul, ih, mul_add]

private lemma newton_girard_hoffman_replicate_one (n : ℕ) :
    ((n + 1 : ℚ) •
        MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate (n + 1) (1 : ℕ+))).val (1 : ℚ)) =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ j) •
          hoffmanStuffle
            (MonoidAlgebra.single (hoffmanPosIndexEquiv [mkPNatSucc j]).val 1)
            (MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate (n - j) 1)).val 1) := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, Nat.sub_self,
      List.replicate_zero, hoffmanStuffle_posIndex_single, indexStuffle_nil_right,
      List.map_singleton, List.sum_singleton, Nat.cast_zero, zero_add, one_smul]
    rfl
  | succ n ih =>
    let S (j m : ℕ) : HoffmanAlgebra :=
      ((indexStuffle [mkPNatSucc j] (List.replicate m 1)).map fun ms ↦
        MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum
    let W (j m : ℕ) : HoffmanAlgebra :=
      MonoidAlgebra.single
        (hoffmanPosIndexEquiv (mkPNatSucc j :: List.replicate m 1)).val (1 : ℚ)
    have hst : ∀ j m,
        hoffmanStuffle
          (MonoidAlgebra.single (hoffmanPosIndexEquiv [mkPNatSucc j]).val 1)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate m 1)).val 1) = S j m :=
      fun j m ↦ hoffmanStuffle_posIndex_single _ _
    simp_rw [hst] at ih ⊢
    rw [Finset.sum_range_succ]
    have hlast : S (n + 1) (n + 1 - (n + 1)) = W (n + 1) 0 := by
      dsimp only [S, W]
      rw [Nat.sub_self, List.replicate_zero, indexStuffle_nil_right, List.map_singleton,
        List.sum_singleton]
    rw [hlast]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ j) • S j (n + 1 - j) =
          ((-1 : ℚ) ^ j) • W j (n + 1 - j) +
            hoffmanY * (((-1 : ℚ) ^ j) • S j (n - j)) -
            ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hm1 : 1 ≤ n + 1 - j := by omega
      have hsub : n + 1 - j - 1 = n - j := by omega
      have hexp := indexStuffle_singleton_replicate_one (mkPNatSucc j) (n + 1 - j) hm1
      dsimp only [S, W]
      rw [hexp, hsub, mkPNatSucc_add_one, smul_add, smul_add, Algebra.mul_smul_comm, pow_succ',
        neg_one_mul, neg_smul, sub_neg_eq_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ih]
    have htel :
        (∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j) • W j (n + 1 - j)) -
          (∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j)) +
          ((-1 : ℚ) ^ (n + 1)) • W (n + 1) 0 =
        W 0 (n + 1) := by
      have hl := Finset.sum_range_succ (fun j ↦ ((-1 : ℚ) ^ j) • W j (n + 1 - j)) (n + 1)
      have hr := Finset.sum_range_succ' (fun j ↦ ((-1 : ℚ) ^ j) • W j (n + 1 - j)) (n + 1)
      have hshift :
          (∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j) • W j (n + 1 - j)) +
            ((-1 : ℚ) ^ (n + 1)) • W (n + 1) 0 =
          (∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j)) +
            W 0 (n + 1) := by
        have hl' : ∑ x ∈ Finset.range (n + 1 + 1), ((-1 : ℚ) ^ x) • W x (n + 1 - x) =
            (∑ x ∈ Finset.range (n + 1), ((-1 : ℚ) ^ x) • W x (n + 1 - x)) +
              ((-1 : ℚ) ^ (n + 1)) • W (n + 1) 0 := by
          simpa only [Nat.sub_self] using hl
        have hr' : ∑ k ∈ Finset.range (n + 1 + 1), ((-1 : ℚ) ^ k) • W k (n + 1 - k) =
            (∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (k + 1)) • W (k + 1) (n - k)) +
              W 0 (n + 1) := by
          rw [hr, Nat.sub_zero, pow_zero, one_smul]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hsub : n + 1 - (k + 1) = n - k := by omega
          rw [hsub]
        exact hl'.symm.trans hr'
      calc
        (∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j) • W j (n + 1 - j)) -
            (∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j)) +
            ((-1 : ℚ) ^ (n + 1)) • W (n + 1) 0
          = ((∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j) • W j (n + 1 - j)) +
              ((-1 : ℚ) ^ (n + 1)) • W (n + 1) 0) -
              ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j) := by abel
        _ = ((∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j)) +
              W 0 (n + 1)) -
              ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1)) • W (j + 1) (n - j) := by
              rw [hshift]
        _ = W 0 (n + 1) := add_sub_cancel_left _ _
    have hy_mul :
        hoffmanY *
          ((n + 1 : ℚ) •
            MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate (n + 1) (1 : ℕ+))).val
              (1 : ℚ)) =
        (n + 1 : ℚ) • W 0 (n + 1) := by
      rw [Algebra.mul_smul_comm]
      congr 1
      dsimp only [W]
      rw [mkPNatSucc_zero, hoffmanPosIndexEquiv_apply (1 :: _), List.map_cons, PNat.one_coe,
        hoffmanWordOfIndex_cons, Nat.sub_self, pow_zero, mul_one, ← hoffmanPosIndexEquiv_apply,
        hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
    have hW0 : W 0 (n + 1) =
        MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate (n + 2) (1 : ℕ+))).val
          (1 : ℚ) := by
      dsimp only [W]
      rw [mkPNatSucc_zero, ← List.replicate_succ]
    rw [hy_mul]
    have hgoal :
        (∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ x • W x (n + 1 - x) +
          (n + 1 : ℚ) • W 0 (n + 1) -
          ∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ (x + 1) • W (x + 1) (n - x)) +
          (-1 : ℚ) ^ (n + 1) • W (n + 1) 0 =
        ((∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ x • W x (n + 1 - x) -
            ∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ (x + 1) • W (x + 1) (n - x)) +
            (-1 : ℚ) ^ (n + 1) • W (n + 1) 0) +
          (n + 1 : ℚ) • W 0 (n + 1) := by abel
    have hcomb : W 0 (n + 1) + ((n : ℚ) + 1) • W 0 (n + 1) =
        (((n + 1 : ℕ) : ℚ) + 1) • W 0 (n + 1) := by
      have hcast : (((n + 1 : ℕ) : ℚ) + 1) = 1 + ((n : ℚ) + 1) := by push_cast; ring
      rw [hcast, add_smul ((1 : ℚ)) ((n : ℚ) + 1), one_smul]
    rw [hgoal, htel, hcomb, hW0]

/-- **Newton--Girard recurrence for $\zeta^*(\{1\}^n)$**: for every $n \in \mathbb{N}$,
$$(n + 1)\,\zeta^*\bigl(\{1\}^{n+1}\bigr)
  = \sum_{k=2}^{n+1} (-1)^{k-1}\,\zeta^*(k)\,\zeta^*\bigl(\{1\}^{n+1-k}\bigr).$$ -/
theorem harmonicRegList_replicate_one_recurrence (n : ℕ) :
    ((n + 1 : ℕ) : mzvSubalgebra) * harmonicRegList (List.replicate (n + 1) 1) =
      ∑ k ∈ Finset.Icc 2 (n + 1),
        (-1 : mzvSubalgebra) ^ (k - 1) * harmonicRegList [k] *
          harmonicRegList (List.replicate (n + 1 - k) 1) := by
  have hId := congrArg harmonicReg (newton_girard_hoffman_replicate_one n)
  have hsingle_rep (m : ℕ) :
      harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate m (1 : ℕ+))).val 1) =
        harmonicRegList (List.replicate m 1) := by
    rw [hoffmanPosIndexEquiv_replicate_one, harmonicRegList_def,
      ite_eq_left (fun c hc ↦ by rw [(List.mem_replicate.mp hc).2])]
  have hsingle_singleton (j : ℕ) :
      harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv [mkPNatSucc j]).val 1) =
        harmonicRegList [j + 1] := by
    rw [hoffmanPosIndexEquiv_apply, List.map_singleton, mkPNatSucc_val, harmonicRegList_def,
      ite_eq_left (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)]
  have hcast_lhs :
      algebraMap ℚ mzvSubalgebra ((n : ℚ) + 1) = ((n + 1 : ℕ) : mzvSubalgebra) := by
    rw [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  rw [map_smul, hsingle_rep (n + 1), Algebra.smul_def, hcast_lhs] at hId
  rw [hId, map_sum, Finset.sum_range_succ']
  have hzero_term :
      harmonicReg
        ((-1 : ℚ) ^ 0 •
          hoffmanStuffle
            (MonoidAlgebra.single (hoffmanPosIndexEquiv [mkPNatSucc 0]).val 1)
            (MonoidAlgebra.single (hoffmanPosIndexEquiv (List.replicate (n - 0) 1)).val 1)) =
                0 := by
    rw [pow_zero, one_smul,
      harmonicReg_stuffle (single_mem_hoffmanOne (hoffmanPosIndexEquiv _).property 1)
        (single_mem_hoffmanOne (hoffmanPosIndexEquiv _).property 1),
      hsingle_singleton 0, zero_add, harmonicRegList_singleton_one, zero_mul]
  rw [hzero_term, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [map_smul,
      harmonicReg_stuffle (single_mem_hoffmanOne (hoffmanPosIndexEquiv _).property 1)
        (single_mem_hoffmanOne (hoffmanPosIndexEquiv _).property 1),
      hsingle_singleton (j + 1), hsingle_rep (n - (j + 1)), Algebra.smul_def, map_pow, map_neg,
      map_one]
    have hsub1 : j + 2 - 1 = j + 1 := by omega
    have hsub2 : n + 1 - (j + 2) = n - (j + 1) := by omega
    rw [hsub1, hsub2, mul_assoc]

/-- The formal logarithmic-zeta series
$$\sum_{k=2}^\infty (-1)^{k-1} \frac{\zeta^*(k)}{k}\,X^k \in \mathcal{Z}[[X]].$$ -/
noncomputable def harmonicRegZetaSeries : PowerSeries mzvSubalgebra :=
  PowerSeries.mk fun k ↦
    if 2 ≤ k then
      algebraMap ℚ mzvSubalgebra ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * harmonicRegList [k]
    else 0

/-- Coefficient formula for `harmonicRegZetaSeries`. -/
lemma coeff_harmonicRegZetaSeries (k : ℕ) :
    PowerSeries.coeff k harmonicRegZetaSeries =
      if 2 ≤ k then
        algebraMap ℚ mzvSubalgebra ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * harmonicRegList [k]
      else 0 :=
  PowerSeries.coeff_mk k _

@[simp, grind =]
lemma constantCoeff_harmonicRegZetaSeries :
    PowerSeries.constantCoeff harmonicRegZetaSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_harmonicRegZetaSeries]
  simp

lemma hasSubst_harmonicRegZetaSeries : PowerSeries.HasSubst harmonicRegZetaSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_harmonicRegZetaSeries

/-- **Formal power series identity for $\zeta^*(\{1\}^n)$** in $\mathcal{Z}[[X]]$:
$$\sum_{n=0}^\infty \zeta^*\bigl(\{1\}^n\bigr)\,X^n
  = \exp\Biggl(\sum_{k=2}^\infty (-1)^{k-1}\frac{\zeta^*(k)}{k}\,X^k\Biggr).$$ -/
theorem powerSeries_harmonicRegList_replicate_one :
    (PowerSeries.mk fun n ↦ harmonicRegList (List.replicate n 1)) =
      (PowerSeries.exp mzvSubalgebra).subst harmonicRegZetaSeries := by
  let F : PowerSeries mzvSubalgebra :=
    PowerSeries.mk fun n ↦ harmonicRegList (List.replicate n 1)
  let G : PowerSeries mzvSubalgebra :=
    (PowerSeries.exp mzvSubalgebra).subst harmonicRegZetaSeries
  change F = G
  have hderiv_L : ∀ j : ℕ,
      PowerSeries.coeff j (PowerSeries.derivative harmonicRegZetaSeries) =
        if 1 ≤ j then (-1 : mzvSubalgebra) ^ j * harmonicRegList [j + 1] else 0 := fun j ↦ by
    rw [PowerSeries.coeff_derivative, coeff_harmonicRegZetaSeries]
    by_cases hj : 1 ≤ j
    · have hj2 : 2 ≤ j + 1 := by omega
      rw [ite_eq_left hj, ite_eq_left hj2, Nat.add_sub_cancel]
      have hcast : ((j + 1 : ℕ) : mzvSubalgebra) = algebraMap ℚ mzvSubalgebra (j + 1 : ℚ) := by
        rw [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      rw [mul_comm _ ((j : mzvSubalgebra) + 1), ← Nat.cast_add_one, hcast, ← mul_assoc,
        ← map_mul]
      have hq : ((j + 1 : ℚ) * ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ))) = (-1 : ℚ) ^ j := by
        have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        push_cast at hne ⊢
        field_simp [hne]
      rw [hq, map_pow, map_neg, map_one]
    · have hj0 : j = 0 := by omega
      subst hj0; simp
  have hF_rec : ∀ n : ℕ,
      ((n + 1 : ℕ) : mzvSubalgebra) * PowerSeries.coeff (n + 1) F =
        PowerSeries.coeff n (F * PowerSeries.derivative harmonicRegZetaSeries) := fun n ↦ by
    dsimp only [F]
    rw [PowerSeries.coeff_mk, harmonicRegList_replicate_one_recurrence n, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun m ↦ harmonicRegList (List.replicate m 1)) *
        PowerSeries.coeff j (PowerSeries.derivative harmonicRegZetaSeries)) n]
    simp_rw [PowerSeries.coeff_mk, hderiv_L]
    rw [Finset.sum_range_succ]
    have hlast0 :
        harmonicRegList (List.replicate n 1) *
          (if 1 ≤ n - n then (-1 : mzvSubalgebra) ^ (n - n) * harmonicRegList [n - n + 1] else 0) =
        0 := by simp
    rw [hlast0, add_zero]
    refine Finset.sum_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨n + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      have h1 : 1 ≤ n - (n + 1 - k) := by omega
      have h2 : n - (n + 1 - k) = k - 1 := by omega
      have h3 : k - 1 + 1 = k := by omega
      rw [ite_eq_left h1, h2, h3]
      ring
  have hG_deriv : PowerSeries.derivative G =
      G * PowerSeries.derivative harmonicRegZetaSeries := by
    dsimp only [G]
    rw [PowerSeries.derivative_subst hasSubst_harmonicRegZetaSeries, PowerSeries.derivative_exp]
  have hG_rec : ∀ n : ℕ,
      ((n + 1 : ℕ) : mzvSubalgebra) * PowerSeries.coeff (n + 1) G =
        PowerSeries.coeff n (G * PowerSeries.derivative harmonicRegZetaSeries) := fun n ↦ by
    have hc := congrArg (PowerSeries.coeff n) hG_deriv
    rw [PowerSeries.coeff_derivative] at hc
    rw [Nat.cast_add, Nat.cast_one, mul_comm, hc]
  have hcoeff_eq : ∀ n : ℕ, PowerSeries.coeff n F = PowerSeries.coeff n G := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        dsimp only [F, G]
        rw [PowerSeries.coeff_mk, List.replicate_zero, harmonicRegList_nil,
          PowerSeries.coeff_subst' hasSubst_harmonicRegZetaSeries,
          finsum_eq_single _ 0 (fun d hd ↦ by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
              constantCoeff_harmonicRegZetaSeries, zero_pow hd, smul_zero]),
          pow_zero, PowerSeries.coeff_one, ite_eq_left rfl, smul_eq_mul, mul_one,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
      | succ m =>
        have hmul_eq :
            PowerSeries.coeff m (F * PowerSeries.derivative harmonicRegZetaSeries) =
              PowerSeries.coeff m (G * PowerSeries.derivative harmonicRegZetaSeries) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [ih p.1 (by omega)]
        have heq_mul :
            ((m + 1 : ℕ) : mzvSubalgebra) * PowerSeries.coeff (m + 1) F =
              ((m + 1 : ℕ) : mzvSubalgebra) * PowerSeries.coeff (m + 1) G := by
          rw [hF_rec m, hG_rec m, hmul_eq]
        have hval := congrArg (Subalgebra.val mzvSubalgebra) heq_mul
        simp only [map_mul, map_natCast] at hval
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact Subtype.ext (mul_left_cancel₀ hne hval)
  exact PowerSeries.ext hcoeff_eq

private lemma mzv_singleton_le_two {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ mzv [k] ∧ mzv [k] ≤ 2 := by
  rw [mzv_singleton]
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n + 1 : ℝ) ^ k) := fun _ ↦ by positivity
  have hsum2 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2)) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have hle2 : ∀ n : ℕ, 1 / ((n + 1 : ℝ) ^ k) ≤ 1 / ((n + 1 : ℝ) ^ 2) := fun n ↦
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hk)
  have hsumk : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ k)) :=
    hsum2.of_nonneg_of_le hnn hle2
  refine ⟨tsum_nonneg hnn, (Summable.tsum_le_tsum hle2 hsumk hsum2).trans ?_⟩
  have htele : ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) :=
    fun m ↦ by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hm2 : 0 < (m : ℝ) + 2 := by positivity
      rw [div_sub_div _ _ hm1.ne' hm2.ne', one_mul, mul_one,
        show (m : ℝ) + 2 - ((m : ℝ) + 1) = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hm1 hm2) (by nlinarith)
  have hst : HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ sub_nonneg.mpr <|
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))]
    have hsum_eq : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htail : ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤ 1 :=
    (Summable.tsum_le_tsum htele (hst.summable.of_nonneg_of_le (fun _ ↦ by positivity) htele)
      hst.summable).trans_eq hst.tsum_eq
  rw [← hsum2.sum_add_tsum_nat_add 1, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
    show (1 : ℝ) / (0 + 1 : ℝ) ^ 2 = 1 by norm_num]
  have hshift : (∑' m : ℕ, 1 / (((m + 1 : ℕ) + 1 : ℝ) ^ 2)) =
      ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ^ 2 :=
    tsum_congr fun m ↦ by push_cast; ring_nf
  linarith

private lemma abs_harmonicRegList_replicate_one_le (n : ℕ) :
    |((harmonicRegList (List.replicate n 1) : mzvSubalgebra) : ℝ)| ≤ (n + 1 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [List.replicate_zero, harmonicRegList_nil, Subalgebra.coe_one, abs_one]
      norm_num
    | succ m =>
      have hrec := congrArg (Subalgebra.val mzvSubalgebra)
        (harmonicRegList_replicate_one_recurrence m)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one,
        Subalgebra.coe_val] at hrec
      have habs := congrArg abs hrec
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))] at habs
      have hsum_le :
          |∑ k ∈ Finset.Icc 2 (m + 1),
            (-1 : ℝ) ^ (k - 1) * (harmonicRegList [k] : ℝ) *
              (harmonicRegList (List.replicate (m + 1 - k) 1) : ℝ)| ≤
            ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) := by
        calc
          |∑ k ∈ Finset.Icc 2 (m + 1),
              (-1 : ℝ) ^ (k - 1) * (harmonicRegList [k] : ℝ) *
                (harmonicRegList (List.replicate (m + 1 - k) 1) : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 2 (m + 1),
                |(-1 : ℝ) ^ (k - 1) * (harmonicRegList [k] : ℝ) *
                  (harmonicRegList (List.replicate (m + 1 - k) 1) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 2 (m + 1), (2 : ℝ) * ((m + 1 - k : ℕ) + 1 : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                coe_harmonicRegList_of_admissible
                  (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)
                  (fun _ ↦ by simpa using hk.1)]
              have hmzv := mzv_singleton_le_two hk.1
              rw [abs_of_nonneg hmzv.1]
              exact mul_le_mul hmzv.2 (ih (m + 1 - k) (by omega)) (abs_nonneg _) zero_le_two
          _ = ∑ j ∈ Finset.range m, (2 : ℝ) * ((j : ℝ) + 1) := by
              refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
          _ = (m : ℝ) * ((m : ℝ) + 1) := by
              clear ih habs hrec
              induction m with
              | zero => simp
              | succ d ihd =>
                rw [Finset.sum_range_succ, ihd]; push_cast; ring
          _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) := by
              push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hmul_le : ((m + 1 : ℕ) : ℝ) * |((harmonicRegList (List.replicate (m + 1) 1) :
          mzvSubalgebra) : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) :=
        habs.trans_le hsum_le
      exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- **Analytic generating series for $\zeta^*(\{1\}^n)$** on the open unit disk $\|z\| < 1$:
$$\sum_{n=0}^\infty \zeta^*\bigl(\{1\}^n\bigr)\,z^n
  = \frac{1}{e^{\gamma z}\,\Gamma(1 + z)}.$$ -/
theorem hasSum_harmonicRegList_replicate_one_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (((harmonicRegList (List.replicate n 1) : mzvSubalgebra) : ℝ) : ℂ) * z ^ n)
      ((Complex.exp (Real.eulerMascheroniConstant * z) * Complex.Gamma (1 + z))⁻¹) := by
  let c : ℕ → ℂ := fun n ↦ (((harmonicRegList (List.replicate n 1) : mzvSubalgebra) : ℝ) : ℂ)
  have hc_norm : ∀ n : ℕ, ‖c n‖ ≤ (n + 1 : ℝ) := fun n ↦ by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_harmonicRegList_replicate_one_le n
  have hmajorant_sum : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) := fun r hr0 hr1 ↦ by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (r := r) (by rwa [Real.norm_of_nonneg hr0])
    have h2 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
    exact (h1.add h2).congr fun n ↦ by ring
  have hmajorant_deriv_sum : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ n) := fun r hr0 hr1 ↦ by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2) * r ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 2
        (r := r) (by rwa [Real.norm_of_nonneg hr0])
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (r := r) (by rwa [Real.norm_of_nonneg hr0])
    have h0 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
    exact (((h2.add (h1.mul_left 2)).add h0)).congr fun n ↦ by ring
  have hc_sum : ∀ w : ℂ, ‖w‖ < 1 → Summable (fun n : ℕ ↦ ‖c n * w ^ n‖) := fun w hw ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hmajorant_sum ‖w‖ (norm_nonneg w) hw)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc_norm n) (pow_nonneg (norm_nonneg w) n)
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * w ^ n
  let L : ℂ → ℂ := fun w ↦
    ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * w ^ (m + 2)
  let dL_term : ℕ → ℂ → ℂ := fun j w ↦
    if 1 ≤ j then (-1 : ℂ) ^ j * riemannZeta ((j : ℂ) + 1) * w ^ j else 0
  have hdL_norm : ∀ j : ℕ, ∀ w : ℂ, ‖dL_term j w‖ ≤ 2 * ‖w‖ ^ j := fun j w ↦ by
    dsimp only [dL_term]
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
      have hzeta_le : ‖riemannZeta (((m + 1 : ℕ) : ℂ) + 1)‖ ≤ 2 := by
        have hm2 : 2 ≤ m + 2 := by omega
        have heq : (((m + 1 : ℕ) : ℂ) + 1) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [heq, ← mzv_singleton_eq_riemannZeta hm2, Complex.norm_real,
          Real.norm_of_nonneg (mzv_singleton_le_two hm2).1]
        exact (mzv_singleton_le_two hm2).2
      exact mul_le_mul_of_nonneg_right hzeta_le (pow_nonneg (norm_nonneg w) _)
    · rw [ite_eq_right hj, norm_zero]; positivity
  have hdL_sum : ∀ w : ℂ, ‖w‖ < 1 → Summable (fun j : ℕ ↦ ‖dL_term j w‖) := fun w hw ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hdL_norm j w)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2)
  have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
  have hS_deriv : ∀ w : ℂ, ‖w‖ < 1 →
      HasDerivAt S (S w * ∑' j : ℕ, dL_term j w) w := fun w hw ↦ by
    obtain ⟨r, hwr, hr1⟩ := exists_between hw
    have hr0 : 0 < r := (norm_nonneg w).trans_lt hwr
    have hu : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / r * r ^ n) := by
      have hs := (hmajorant_deriv_sum r hr0.le hr1).mul_left (1 / r)
      exact hs.congr fun n ↦ by ring
    have hd1 : HasDerivAt S
        (∑' n : ℕ, (if 1 ≤ n then (n : ℂ) * c n * w ^ (n - 1) else 0)) w := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n u ↦ c n * u ^ n)
        (g' := fun n u ↦ if 1 ≤ n then (n : ℂ) * c n * u ^ (n - 1) else 0)
        hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (y₀ := 0)
        (fun n u _ ↦ ?_) (fun n u hu_ball ↦ ?_) (Metric.mem_ball_self hr0)
        (hc_sum 0 h0_lt).of_norm (by rwa [Metric.mem_ball, dist_zero_right])
      · cases n with
        | zero =>
          simp only [pow_zero, mul_one]
          rw [ite_eq_right (by omega)]
          exact hasDerivAt_const u (c 0)
        | succ m =>
          rw [ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel]
          refine ((hasDerivAt_pow (m + 1) u).const_mul (c (m + 1))).congr_deriv ?_
          push_cast; ring
      · rw [Metric.mem_ball, dist_zero_right] at hu_ball
        cases n with
        | zero =>
          rw [ite_eq_right (by omega), norm_zero]; positivity
        | succ m =>
          rw [ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel, norm_mul, norm_mul,
            Complex.norm_natCast, norm_pow]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
          have hcm : ‖c (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) + 1 := hc_norm (m + 1)
          have hprod1 : ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            rw [sq]; exact mul_le_mul hm1 hcm (norm_nonneg _) (by positivity)
          have hpow : ‖u‖ ^ m ≤ r ^ (m + 1) / r := by
            rw [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
            exact pow_le_pow_left₀ (norm_nonneg u) hu_ball.le m
          calc
            ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖u‖ ^ m
              ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (r ^ (m + 1) / r) :=
                mul_le_mul hprod1 hpow (pow_nonneg (norm_nonneg u) m) (by positivity)
            _ = (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / r * r ^ (m + 1) := by ring
    refine hd1.congr_deriv ?_
    have hcauchy : S w * ∑' j : ℕ, dL_term j w =
        ∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m, (c p.1 * w ^ p.1) * dL_term p.2 w := by
      dsimp only [S]
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hc_sum w hw) (hdL_sum w hw)
    have hrec_term : ∀ m : ℕ,
        ((m + 1 : ℕ) : ℂ) * c (m + 1) * w ^ m =
          ∑ p ∈ Finset.antidiagonal m, (c p.1 * w ^ p.1) * dL_term p.2 w := fun m ↦ by
      have hrec_real := congrArg (Subalgebra.val mzvSubalgebra)
        (harmonicRegList_replicate_one_recurrence m)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one,
        Subalgebra.coe_val] at hrec_real
      have hrec_c := congrArg (Complex.ofReal) hrec_real
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at hrec_c
      change ((m + 1 : ℕ) : ℂ) * c (m + 1) = _ at hrec_c
      rw [hrec_c, Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (c i * w ^ i) * dL_term j w) m,
        Finset.sum_range_succ]
      have hlast0 : (c m * w ^ m) * dL_term (m - m) w = 0 := by simp [dL_term]
      rw [hlast0, add_zero]
      refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨m + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        dsimp only [c, dL_term]
        have h1 : 1 ≤ m - (m + 1 - k) := by omega
        have h2 : m - (m + 1 - k) = k - 1 := by omega
        have h3 : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
          have : k - 1 + 1 = k := by omega
          exact_mod_cast this
        rw [ite_eq_left h1, h2, h3,
          coe_harmonicRegList_of_admissible
            (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; omega)
            (fun _ ↦ by simpa using hk.1),
          mzv_singleton_eq_riemannZeta hk.1]
        have hpow_w : w ^ (m + 1 - k) * w ^ (k - 1) = w ^ m := by
          rw [← pow_add]; congr 1; omega
        linear_combination (-1 : ℂ) ^ (k - 1) * riemannZeta (k : ℂ) *
          (((harmonicRegList (List.replicate (m + 1 - k) 1) : mzvSubalgebra) : ℝ) : ℂ) * hpow_w.symm
    have hshift_sum :
        (∑' n : ℕ, (if 1 ≤ n then (n : ℂ) * c n * w ^ (n - 1) else 0)) =
          ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * c (m + 1) * w ^ m := by
      have hs_lhs : Summable (fun n : ℕ ↦
          if 1 ≤ n then (n : ℂ) * c n * w ^ (n - 1) else 0) := by
        refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hu).of_norm
        cases n with
        | zero =>
          rw [ite_eq_right (by omega), norm_zero]; positivity
        | succ m =>
          rw [ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel, norm_mul, norm_mul,
            Complex.norm_natCast, norm_pow]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
          have hcm : ‖c (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) + 1 := hc_norm (m + 1)
          have hprod1 : ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            rw [sq]; exact mul_le_mul hm1 hcm (norm_nonneg _) (by positivity)
          have hpow : ‖w‖ ^ m ≤ r ^ (m + 1) / r := by
            rw [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
            exact pow_le_pow_left₀ (norm_nonneg w) hwr.le m
          calc
            ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖w‖ ^ m
              ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (r ^ (m + 1) / r) :=
                mul_le_mul hprod1 hpow (pow_nonneg (norm_nonneg w) m) (by positivity)
            _ = (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / r * r ^ (m + 1) := by ring
      rw [← hs_lhs.sum_add_tsum_nat_add 1, Finset.range_one, Finset.sum_singleton]
      rw [ite_eq_right (by omega), zero_add]
      refine tsum_congr fun m ↦ ?_
      rw [ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    rw [hshift_sum, hcauchy]
    exact tsum_congr hrec_term
  have hL_deriv : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt L (∑' j : ℕ, dL_term j w) w := fun w hw ↦ by
    obtain ⟨r, hwr, hr1⟩ := exists_between hw
    have hr0 : 0 < r := (norm_nonneg w).trans_lt hwr
    have huL : Summable (fun m : ℕ ↦ (2 : ℝ) * r ^ (m + 1)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)
    have hsL0 : Summable (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * (0 : ℂ) ^ (m + 2)) := by
      simp
    have hd : HasDerivAt L
        (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) * w ^ (m + 1)) w := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun (m : ℕ) u ↦ (-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) *
          u ^ (m + 2))
        (g' := fun (m : ℕ) u ↦ (-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) * u ^ (m + 1))
        huL Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (y₀ := 0)
        (fun m u _ ↦ ?_) (fun m u hu_ball ↦ ?_) (Metric.mem_ball_self hr0) hsL0
        (by rwa [Metric.mem_ball, dist_zero_right])
      · refine ((hasDerivAt_pow (m + 2) u).const_mul
          ((-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2))).congr_deriv ?_
        have hm_ne : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
        rw [show m + 2 - 1 = m + 1 by omega,
          show ((m + 2 : ℕ) : ℂ) = (m : ℂ) + 2 by push_cast; ring]
        field_simp [hm_ne]
      · rw [Metric.mem_ball, dist_zero_right] at hu_ball
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        have hm2 : 2 ≤ m + 2 := by omega
        have hzeta_le : ‖riemannZeta ((m : ℂ) + 2)‖ ≤ 2 := by
          have heq : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [heq, ← mzv_singleton_eq_riemannZeta hm2, Complex.norm_real,
            Real.norm_of_nonneg (mzv_singleton_le_two hm2).1]
          exact (mzv_singleton_le_two hm2).2
        exact mul_le_mul hzeta_le (pow_le_pow_left₀ (norm_nonneg u) hu_ball.le _)
          (pow_nonneg (norm_nonneg u) _) zero_le_two
    refine hd.congr_deriv ?_
    symm
    rw [← (hdL_sum w hw).of_norm.sum_add_tsum_nat_add 1, Finset.range_one, Finset.sum_singleton]
    have hd0 : dL_term 0 w = 0 := by simp [dL_term]
    rw [hd0, zero_add]
    refine tsum_congr fun m ↦ ?_
    dsimp only [dL_term]
    rw [ite_eq_left (Nat.le_add_left 1 m)]
    have heq_s : (((m + 1 : ℕ) : ℂ) + 1) = ((m : ℂ) + 2) := by push_cast; ring
    rw [heq_s]
  let H : ℂ → ℂ := fun w ↦ S w * Complex.exp (-L w)
  have hH_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt H 0 w := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := by simpa using hw
    have hexp : HasDerivAt (fun u ↦ Complex.exp (-L u))
        (Complex.exp (-L w) * (-(∑' j : ℕ, dL_term j w))) w :=
      ((hL_deriv w hw_lt).neg).cexp
    refine ((hS_deriv w hw_lt).mul hexp).congr_deriv ?_
    ring
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hH_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hH_deriv w hw).deriv) (by simpa using hz) (by simp : (0 : ℂ) ∈ Metric.ball 0 1)
  have hH0 : H 0 = 1 := by
    dsimp only [H, S, L]
    have hS0 : (∑' n : ℕ, c n * (0 : ℂ) ^ n) = 1 := by
      rw [← (hc_sum 0 h0_lt).of_norm.sum_add_tsum_nat_add 1, Finset.range_one,
        Finset.sum_singleton, pow_zero, mul_one]
      have htail0 : (∑' k : ℕ, c (k + 1) * (0 : ℂ) ^ (k + 1)) = 0 := by simp
      rw [htail0, add_zero]
      dsimp only [c]
      rw [List.replicate_zero, harmonicRegList_nil, Subalgebra.coe_one, Complex.ofReal_one]
    have hL0 : (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) *
        (0 : ℂ) ^ (m + 2)) = 0 := by simp
    rw [hS0, hL0, neg_zero, Complex.exp_zero, mul_one]
  rw [hH0] at hconst
  have hSz : S z = Complex.exp (L z) :=
    mul_right_cancel₀ (Complex.exp_ne_zero (-L z))
      (hconst.trans (by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]))
  have hEq_gamma : S z =
      (Complex.exp (Real.eulerMascheroniConstant * z) * Complex.Gamma (1 + z))⁻¹ := by
    rw [hSz, Complex.inv_exp_mul_Gamma_one_add_eq_exp_tsum_riemannZeta hz]
  rw [← hEq_gamma]
  exact (hc_sum z hz).of_norm.hasSum

end ReplicateOneGeneratingSeries

end MultipleZeta


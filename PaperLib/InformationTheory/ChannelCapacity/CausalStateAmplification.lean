module

public import PaperLib.InformationTheory.ChannelCapacity.CausalState

import PaperLib.InformationTheory.ChannelCapacity.CausalStateHash
import PaperLib.InformationTheory.ChannelCapacity.CausalStateMasking
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Defs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal-State Amplification Achievability

Direct coding theorem for Kim--Sutivong--Cover (2008) causal-state amplification over discrete
memoryless state-dependent channels with i.i.d.\ state observed causally at the encoder:
`exists_detCausalStateAmp_codes_of_inCausalAmpRegion`,
`exists_causalStateAmp_codes_of_inCausalAmpRegion`,
`isDetCausalStateAmpAchievable_of_inCausalAmpRegion`,
`isCausalStateAmpAchievable_of_inCausalAmpRegion`, and `exists_causalStateAmp_witness`.

## References

* Omur Ozel, Aylin Yener, Sennur Ulukus, *State Amplification and Masking While Timely
  Updating*, arXiv:2202.11682 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Elementary Entropy, Fano, Factorization, and Chebyshev Helpers -/
section Helpers
private def prodArrEquiv (n : ℕ) (α β : Type*) : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
  ⟨fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2), fun p t ↦ (p.1 t, p.2 t), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def splitArr {ι₁ ι₂ ι α : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) : (ι₁ → α) × (ι₂ → α) ≃ (ι → α) :=
  (Equiv.sumArrowEquivProdArrow ι₁ ι₂ α).symm.trans (Equiv.arrowCongr e (Equiv.refl α))

private lemma splitArr_inl {ι₁ ι₂ ι α : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (f : ι₁ → α) (g : ι₂ → α)
    (i : ι₁) : splitArr e (f, g) (e (.inl i)) = f i := by
  change Sum.elim f g (e.symm (e (.inl i))) = _; rw [e.symm_apply_apply]; rfl

private lemma splitArr_inr {ι₁ ι₂ ι α : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (f : ι₁ → α) (g : ι₂ → α)
    (j : ι₂) : splitArr e (f, g) (e (.inr j)) = g j := by
  change Sum.elim f g (e.symm (e (.inr j))) = _; rw [e.symm_apply_apply]; rfl

private lemma pmf_map_equiv {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    q.map e b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b) (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (e.eq_symm_apply.mpr h.symm) ha)]; simp

private lemma pmf_map_fiber_sum {Ω Γ Δ : Type*} [Fintype Δ] (q : PMF Ω) (e : Ω ≃ Γ × Δ) (c : Γ) :
    q.map (fun ω ↦ (e ω).1) c = ∑ d : Δ, q (e.symm (c, d)) := by
  rw [show (fun ω ↦ (e ω).1) = Prod.fst ∘ e from rfl, ← PMF.map_comp, PMF.map_fst_apply_fintype]
  exact Finset.sum_congr rfl fun d _ ↦ pmf_map_equiv q e (c, d)

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (g : α → β)
    (h : β → ℝ) : ∑ a : α, (μ a).toReal * h (g a) = ∑ b : β, ((μ.map g) b).toReal * h b := by
  classical
  simp_rw [show ∀ b : β, ((μ.map g) b).toReal = ∑ a : α, if b = g a then (μ a).toReal
    else 0 from fun b ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
        split_ifs <;> [exact μ.apply_ne_top a; exact ENNReal.zero_ne_top]]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by simp

private lemma condMutualInfo_eq_sub_cond {Ω α β : Type*} [Fintype α] [Fintype β] (P : PMF Ω)
    (A : Ω → α) (B : Ω → β) : condMutualInfoRVBits P A B (fun _ ↦ ()) =
    entropyRVBits P A - condEntropyRVBits P A B := by
  rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
    condEntropyRVBits_equiv_right P (Equiv.prodPUnit β) A _ B (fun _ ↦ rfl)]

private lemma condEntropyRVBits_swap_chain {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) : condEntropyRVBits P A C +
    condEntropyRVBits P B (fun ω ↦ (A ω, C ω)) =
    condEntropyRVBits P B C + condEntropyRVBits P A (fun ω ↦ (B ω, C ω)) := by
  linarith [condEntropyRVBits_prod_left P A B C, condEntropyRVBits_prod_left P B A C,
    condEntropyRVBits_equiv_left P (Equiv.prodComm α β) (fun ω ↦ (A ω, B ω)) (fun ω ↦ (B ω, A ω))
      (fun _ ↦ rfl) C]

private lemma condEntropyRVBits_le_one_add_error_mul_logb {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (gHat : β → α) : condEntropyRVBits P U V ≤ 1 +
    (P.toOuterMeasure {ω | gHat (V ω) ≠ U ω}).toReal *
      Real.logb 2 (max 1 (Fintype.card α) : ℕ) := by
  by_cases h2 : 2 ≤ Fintype.card α
  · let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
    have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
    have hf := condEntropyRVReal_sub_log_two_le_mul_error (P := P.toMeasure) h2 (U := U) (V := V)
      (gHat := gHat) measurable_from_top.aemeasurable measurable_from_top.aemeasurable
      measurable_from_top
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcard_le := Real.log_le_log (by have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast h2
                                         linarith)
      (by have : (Fintype.card α : ℝ) ≤ (max 1 (Fintype.card α) : ℕ) := by
            exact_mod_cast le_max_right 1 (Fintype.card α)
          linarith : (Fintype.card α : ℝ) - 1 ≤ (max 1 (Fintype.card α) : ℕ))
    rw [Measure.real_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete] at hf
    rw [condEntropyRVBits_eq_condEntropyRVReal P U V measurable_from_top measurable_from_top,
      Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2, add_mul, one_mul, div_mul_cancel₀ _ hlog2.ne']
    nlinarith [ENNReal.toReal_nonneg (a := P.toOuterMeasure {ω | gHat (V ω) ≠ U ω})]
  · have _ : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [condEntropyRVBits_of_subsingleton_left]
    nlinarith [Real.logb_nonneg (b := 2) (by norm_num)
      (by exact_mod_cast le_max_left 1 (Fintype.card α) : (1 : ℝ) ≤ (max 1 (Fintype.card α) : ℕ)),
      ENNReal.toReal_nonneg (a := P.toOuterMeasure {ω | gHat (V ω) ≠ U ω})]

private lemma condEntropyRVBits_eq_sum_of_factor {Ω α δ γ : Type*} [Fintype α] [Finite δ]
    [Fintype γ] (P : PMF Ω) (U : Ω → α) (W : Ω → γ) (pW : PMF γ) (Q : γ → PMF δ) (f : δ → α)
    (hUW : ∀ a w, (P.map fun ω ↦ (U ω, W ω)) (a, w) = pW w * (Q w).map f a) :
    condEntropyRVBits P U W = ∑ w : γ, (pW w).toReal * entropyRVBits (Q w) f := by
  have _ : Fintype δ := Fintype.ofFinite δ
  rw [condEntropyRVBits_def, pmfCondEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show (P.map fun ω ↦ (U ω, W ω)).map Prod.snd w = pW w by
        rw [PMF.map_snd_apply_fintype]
        simp_rw [hUW, ← Finset.mul_sum, (tsum_fintype _).symm.trans ((Q w).map f).tsum_coe,
          mul_one],
    entropyRVBits_def, pmfShannonEntropyReal_def, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hUW a w, ENNReal.toReal_mul]
  by_cases hw : (pW w).toReal = 0; · rw [hw]; simp
  · by_cases ha : ((Q w).map f a).toReal = 0; · rw [ha]; simp
    · rw [show (pW w).toReal / ((pW w).toReal * ((Q w).map f a).toReal) = 1 / ((Q w).map f
        a).toReal by field_simp [hw, ha], Real.log_div one_ne_zero ha, Real.log_one, zero_sub,
        Real.negMulLog_def]; ring

private lemma condEntropyRVBits_pair_right_eq_sum_of_factor {Ω α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (pW : PMF γ)
    (Q : γ → PMF (α × β))
    (hfac : ∀ a b w, (P.map fun ω ↦ ((U ω, V ω), W ω)) ((a, b), w) = pW w * Q w (a, b)) :
    condEntropyRVBits P U (fun ω ↦ (V ω, W ω)) =
      ∑ w : γ, (pW w).toReal * condEntropyRVBits (Q w) Prod.fst Prod.snd := by
  have h1 := condEntropyRVBits_eq_sum_of_factor P (fun ω ↦ (U ω, V ω)) W pW Q id
    fun ⟨a, b⟩ w ↦ by rw [PMF.map_id]; exact hfac a b w
  have h2 := condEntropyRVBits_eq_sum_of_factor P V W pW Q Prod.snd fun b w ↦ by
    let e : ((α × β) × γ) ≃ (β × γ) × α := ⟨fun z ↦ ((z.1.2, z.2), z.1.1), fun z ↦ ((z.2, z.1.1),
      z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun ω ↦ (V ω, W ω)) = (fun z ↦ (e z).1) ∘ (fun ω ↦ ((U ω, V ω), W ω)) from rfl, ←
      PMF.map_comp, pmf_map_fiber_sum _ e (b, w)]
    simp_rw [show ∀ a, (P.map fun ω ↦ ((U ω, V ω), W ω)) (e.symm ((b, w), a)) = pW w * Q w (a, b)
      from fun a ↦ hfac a b w, ← Finset.mul_sum, PMF.map_snd_apply_fintype]
  rw [show condEntropyRVBits P U (fun ω ↦ (V ω, W ω)) =
      condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W - condEntropyRVBits P V W by
    linarith [condEntropyRVBits_prod_left P U V W], h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by
    change (pW w).toReal * entropyRVBits (Q w) (fun z ↦ (z.1, z.2)) - _ = _
    rw [entropyRVBits_prod_eq_right (Q w) Prod.fst Prod.snd]; ring

private lemma condMutualInfoRVBits_eq_sum_of_factor {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (pW : PMF γ) (Q : γ → PMF (α × β))
    (hfac : ∀ a b w, (P.map fun ω ↦ ((U ω, V ω), W ω)) ((a, b), w) = pW w * Q w (a, b)) :
    condMutualInfoRVBits P U V W =
      ∑ w : γ, (pW w).toReal * condMutualInfoRVBits (Q w) Prod.fst Prod.snd (fun _ ↦ ()) := by
  rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_eq_sum_of_factor P U W pW Q Prod.fst
      fun a w ↦ by
        let e : ((α × β) × γ) ≃ (α × γ) × β := ⟨fun z ↦ ((z.1.1, z.2), z.1.2), fun z ↦ ((z.1.1,
          z.2), z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [show (fun ω ↦ (U ω, W ω)) = (fun z ↦ (e z).1) ∘ (fun ω ↦ ((U ω, V ω), W ω)) from rfl,
          ← PMF.map_comp, pmf_map_fiber_sum _ e (a, w)]
        simp_rw [show ∀ b, (P.map fun ω ↦ ((U ω, V ω), W ω)) (e.symm ((a, w), b)) = pW w *
          Q w (a, b) from fun b ↦ hfac a b w, ← Finset.mul_sum, PMF.map_fst_apply_fintype],
    condEntropyRVBits_pair_right_eq_sum_of_factor P U V W pW Q hfac, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [condMutualInfo_eq_sub_cond]; ring

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (f : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map f) U V W = condMutualInfoRVBits P (U ∘ f) (V ∘ f) (W ∘ f) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma pmf_pi_indep_sum_sub_mean_sq {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (q : Fin n → PMF α) (f : Fin n → α → ℝ),
      let μ : Fin n → ℝ := fun t ↦ ∑ a : α, (q t a).toReal * f t a
      ∑ w : Fin n → α, (PMF.pi q w).toReal * (∑ t : Fin n, f t (w t) - ∑ t : Fin n, μ t) ^ 2 =
        ∑ t : Fin n, ∑ a : α, (q t a).toReal * (f t a - μ t) ^ 2
  | 0, _, _ => by simp
  | n + 1, q, f => by
    intro μ; let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)
    let q' : Fin n → PMF α := fun t ↦ q t.succ; let f' : Fin n → α → ℝ := fun t ↦ f t.succ
    let μ' : Fin n → ℝ := fun t ↦ ∑ a : α, (q' t a).toReal * f' t a
    let d' : (Fin n → α) → ℝ := fun w ↦ ∑ t : Fin n, f' t (w t) - ∑ t : Fin n, μ' t
    have hzero0 : ∑ a : α, (q 0 a).toReal * (f 0 a - μ 0) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (q 0).sum_toReal_eq_one, one_mul]
      exact sub_self (μ 0)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ ↦ show
        ∑ w : Fin n → α, (PMF.pi q (e (a, w))).toReal * (∑ t : Fin (n + 1), f t (e (a, w) t) -
          ∑ t : Fin (n + 1), μ t) ^ 2 = (q 0 a).toReal * (f 0 a - μ 0) ^ 2 + (2 * ((q 0 a).toReal *
          (f 0 a - μ 0))) * (∑ w : Fin n → α, (PMF.pi q' w).toReal * d' w) + (q 0 a).toReal *
          (∑ t : Fin n, ∑ b : α, (q' t b).toReal * (f' t b - μ' t) ^ 2) by
      simp_rw [show ∀ w : Fin n → α, (PMF.pi q (e (a, w))).toReal * (∑ t : Fin (n + 1), f t (e (a,
          w) t) - ∑ t : Fin (n + 1), μ t) ^ 2 = ((q 0 a).toReal * (f 0 a - μ 0) ^ 2) * (PMF.pi q'
          w).toReal + (2 * ((q 0 a).toReal * (f 0 a - μ 0))) * ((PMF.pi q' w).toReal * d' w) + (q
          0 a).toReal * ((PMF.pi q' w).toReal * (d' w) ^ 2) from fun w ↦ by
        rw [show (PMF.pi q (e (a, w))).toReal = (q 0 a).toReal * (PMF.pi q' w).toReal by
              rw [PMF.pi_apply, Fin.prod_univ_succ, PMF.pi_apply, ENNReal.toReal_mul]; rfl,
          show ∑ t : Fin (n + 1), f t (e (a, w) t) - ∑ t : Fin (n + 1), μ t =
              (f 0 a - μ 0) + d' w by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [e, f', μ', q', d', Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; ring]
        ring, Finset.sum_add_distrib, ← Finset.mul_sum, (PMF.pi q').sum_toReal_eq_one, mul_one]
      rw [pmf_pi_indep_sum_sub_mean_sq q' f'], Fin.sum_univ_succ, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hzero0,
      mul_zero, zero_mul, add_zero, (q 0).sum_toReal_eq_one, one_mul]

private lemma condEntropyRVBits_pi_le_sum {Ω α β : Type*} [Fintype α] [Fintype β] (P : PMF Ω)
    (V : Ω → β) : ∀ (n : ℕ) (U : Fin n → Ω → α),
    condEntropyRVBits P (fun ω i ↦ U i ω) V ≤ ∑ i : Fin n, condEntropyRVBits P (U i) V
  | 0, _ => by rw [condEntropyRVBits_of_subsingleton_left]; simp
  | n + 1, U => by
    rw [condEntropyRVBits_equiv_left P (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).symm (fun ω i ↦ U
      i ω) (fun ω ↦ (U 0 ω, fun i : Fin n ↦ U i.succ ω)) (fun _ ↦ rfl) V,
      condEntropyRVBits_prod_left P (U 0), Fin.sum_univ_succ]
    linarith [condEntropyRVBits_prod_right_le P (U 0) (fun ω (i : Fin n) ↦ U i.succ ω) V,
      condEntropyRVBits_pi_le_sum P V n (fun i ↦ U i.succ)]

private lemma pmf_pi_chebyshev_lower {α : Type*} [Fintype α] {n : ℕ} (q : Fin n → PMF α)
    (f : Fin n → α → ℝ) (A : Set (Fin n → α)) {c : ℝ} (hc : 0 < c) (hdev : ∀ w ∈ A, (PMF.pi q
    w).toReal ≠ 0 → c ≤ |∑ t : Fin n, f t (w t) - ∑ t : Fin n, ∑ a : α, (q t a).toReal * f t a|) :
    ((PMF.pi q).toOuterMeasure A).toReal ≤
      (∑ t : Fin n, ∑ a : α, (q t a).toReal * (f t a - ∑ b : α, (q t b).toReal * f t b) ^ 2) /
      c ^ 2 := by
  rw [PMF.toReal_toOuterMeasure_apply_fintype, le_div_iff₀ (sq_pos_of_pos hc), Finset.sum_mul, ←
    pmf_pi_indep_sum_sub_mean_sq q f]
  refine Finset.sum_le_sum fun w _ ↦ ?_; by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]; by_cases h0 : (PMF.pi q w).toReal = 0
    · rw [h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← sq_abs (∑ t : Fin n, f t (w t) - ∑ t : Fin n, ∑ a : α, (q t a).toReal * f t a)]
      exact pow_le_pow_left₀ hc.le (hdev w hw h0) 2
  · rw [Set.indicator_of_notMem hw, zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

private lemma sum_logb_div_lt {n : ℕ} {a b : Fin n → ℝ} {τ : ℝ} (ha : ∀ t, 0 < a t)
    (hb : ∀ t, 0 < b t) (hlt : (∏ t, a t) / (∏ t, b t) < (2 : ℝ) ^ τ) :
    ∑ t : Fin n, Real.logb 2 (a t / b t) < τ := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (div_pos (Finset.prod_pos fun t _ ↦ ha t)
    (Finset.prod_pos fun t _ ↦ hb t)) hlt
  rw [Real.logb_rpow (by norm_num) (by norm_num), ← Finset.prod_div_distrib, Real.logb,
    Real.log_prod fun t _ ↦ ne_of_gt (div_pos (ha t) (hb t)), Finset.sum_div] at h; exact h

private lemma occCount_sum_ge_typical {U : Type*} [Fintype U] {pU : PMF U} {m : ℕ} {δ : ℝ}
    {u : Fin m → U} (hu : u ∈ stronglyTypicalSet pU m δ) (g : U → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (1 - δ) * (m : ℝ) * (∑ a : U, (pU a).toReal * g a) ≤ ∑ t : Fin m, g (u t) := by
  have hocc := (Function.sum_occCount_nsmul u (T := (Finset.univ : Finset U)) (fun _ ↦
    Finset.mem_univ _) g).symm
  simp only [nsmul_eq_mul] at hocc; rw [hocc, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ by
    linarith [mul_le_mul_of_nonneg_right (le_occCount_of_mem_stronglyTypicalSet hu a) (hg a)]
end Helpers

/-! ### 2. Conditional Self-Information Concentration and Typical Hash Extraction -/
section ConcentrationAndHash
variable {S U X Y : Type*} (pS : PMF S) (pX : U → S → PMF X) (pY : X → S → PMF Y)
private def condStateOutPMF (u : U) : PMF (S × Y) :=
  pS.bind fun s ↦ (pX u s).bind fun x ↦ (pY x s).map fun y ↦ (s, y)

private lemma condStateOutPMF_apply [Fintype X] (u : U) (s : S) (y : Y) :
    condStateOutPMF pS pX pY u (s, y) = pS s * ∑ x : X, pX u s x * pY x s y := by
  rw [condStateOutPMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_fintype]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.map_apply, tsum_eq_single y (fun y' hy' ↦ by simp [hy'.symm])]; simp
  · intro s' hs'; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero], mul_zero]

private lemma map_fst_condStateOutPMF (u : U) : (condStateOutPMF pS pX pY u).map Prod.fst = pS := by
  simp only [condStateOutPMF, PMF.map_bind, PMF.map_comp]
  simp_rw [show ∀ s x, PMF.map (Prod.fst ∘ fun y ↦ (s, y)) (pY x s) = PMF.pure s from fun s x ↦
    PMF.map_const _ _, PMF.bind_const, PMF.bind_pure]

private lemma map_snd_condStateOutPMF (u : U) :
    (condStateOutPMF pS pX pY u).map Prod.snd = causalStateEffChannel pS pX pY u := by
  rw [condStateOutPMF, PMF.map_bind, causalStateEffChannel_def]; congr 1; funext s
  rw [PMF.map_bind]; congr 1; funext x; rw [PMF.map_comp]; exact PMF.map_id _

private lemma causalStateJointPMF_factor_SYU [Finite X] (pU : PMF U) (s : S) (y : Y) (u : U) :
    ((causalStateJointPMF pS pU pX pY).map fun z ↦ ((z.1, z.2.2.2), z.2.1)) ((s, y), u) =
      pU u * condStateOutPMF pS pX pY u (s, y) := by
  have _ : Fintype X := Fintype.ofFinite X
  let e : (S × U × X × Y) ≃ ((S × Y) × U) × X := ⟨fun z ↦ (((z.1, z.2.2.2), z.2.1), z.2.2.1), fun
    z ↦ (z.1.1.1, z.1.2, z.2, z.1.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show (fun z : S × U × X × Y ↦ ((z.1, z.2.2.2), z.2.1)) = fun z ↦ (e z).1 from rfl,
    pmf_map_fiber_sum _ e ((s, y), u)]
  simp_rw [show ∀ x : X, causalStateJointPMF pS pU pX pY (e.symm (((s, y), u), x)) = pS s * pU u *
    pX u s x * pY x s y from fun x ↦ causalStateJointPMF_apply pS pU pX pY s u x y,
    condStateOutPMF_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma causalCondStateMutualInfoBits_eq_sum [Fintype S] [Fintype U] [Finite X] [Fintype Y]
    (pU : PMF U) : causalCondStateMutualInfoBits pS pU pX pY = ∑ u : U, (pU u).toReal *
      condMutualInfoRVBits (condStateOutPMF pS pX pY u) Prod.fst Prod.snd (fun _ ↦ ()) := by
  rw [causalCondStateMutualInfoBits_def]
  exact condMutualInfoRVBits_eq_sum_of_factor _ _ _ _ pU _
    (causalStateJointPMF_factor_SYU pS pX pY pU)

private def causalCondStateEntropyBits [Fintype S] [Fintype U] [Fintype Y] (pU : PMF U) : ℝ :=
  condEntropyRVBits (causalStateJointPMF pS pU pX pY) (fun z ↦ z.1) (fun z ↦ (z.2.2.2, z.2.1))

private lemma stateEntropy_eq_condStateMutualInfo_add_condStateEntropy [Fintype S] [Fintype U]
    [Finite X] [Fintype Y] (pU : PMF U) : entropyRVBits pS id =
    causalCondStateMutualInfoBits pS pU pX pY + causalCondStateEntropyBits pS pX pY pU := by
  rw [causalCondStateMutualInfoBits_eq_sum, causalCondStateEntropyBits,
    condEntropyRVBits_pair_right_eq_sum_of_factor _ _ _ _ pU _
      (causalStateJointPMF_factor_SYU pS pX pY pU), ← Finset.sum_add_distrib]
  simp_rw [show ∀ u : U, (pU u).toReal * condMutualInfoRVBits (condStateOutPMF pS pX pY u) Prod.fst
      Prod.snd (fun _ ↦ ()) + (pU u).toReal * condEntropyRVBits (condStateOutPMF pS pX pY u)
      Prod.fst Prod.snd = (pU u).toReal * entropyRVBits pS id from fun u ↦ by
    rw [condMutualInfo_eq_sub_cond,
      show entropyRVBits (condStateOutPMF pS pX pY u) Prod.fst = entropyRVBits pS id by
        rw [entropyRVBits_def, entropyRVBits_def, map_fst_condStateOutPMF, PMF.map_id]]; ring,
    ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]

private def condStateSelfInfo (u : U) (p : S × Y) : ℝ :=
  Real.logb 2 (((condStateOutPMF pS pX pY u).map Prod.snd p.2).toReal /
    (condStateOutPMF pS pX pY u p).toReal)

private def condStateSelfInfoVarBound [Fintype S] [Fintype U] [Fintype Y] : ℝ :=
  ∑ u : U, ∑ p : S × Y, (condStateOutPMF pS pX pY u p).toReal * (condStateSelfInfo pS pX pY u p -
    condEntropyRVBits (condStateOutPMF pS pX pY u) Prod.fst Prod.snd) ^ 2

private def blockCondStateOutPMF {m : ℕ} (u : Fin m → U) : PMF ((Fin m → S) × (Fin m → Y)) :=
  (PMF.pi fun t : Fin m ↦ condStateOutPMF pS pX pY (u t)).map (prodArrEquiv m S Y)

private lemma blockCondStateOutPMF_apply {m : ℕ} (u : Fin m → U) (s : Fin m → S) (y : Fin m → Y) :
    blockCondStateOutPMF pS pX pY u (s, y) = ∏ t, condStateOutPMF pS pX pY (u t) (s t, y t) := by
  rw [blockCondStateOutPMF, pmf_map_equiv _ (prodArrEquiv m S Y) (s, y), PMF.pi_apply]; rfl

private lemma map_snd_blockCondStateOutPMF [Finite S] [Finite Y] {m : ℕ} (u : Fin m → U) :
    (blockCondStateOutPMF pS pX pY u).map Prod.snd =
      pmfBlockChannel m (causalStateEffChannel pS pX pY) u := by
  have _ : Fintype S := Fintype.ofFinite S; have _ : Fintype Y := Fintype.ofFinite Y
  ext y; rw [PMF.map_snd_apply_fintype, pmfBlockChannel_apply_word]
  simp_rw [blockCondStateOutPMF_apply]
  rw [← Fintype.prod_sum fun t s_t ↦ condStateOutPMF pS pX pY (u t) (s_t, y t)]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [← PMF.map_snd_apply_fintype, map_snd_condStateOutPMF]

private lemma exists_typical_linearHash_condEntropy_ge [Fintype S] [Fintype U] [Finite X]
    [Fintype Y] (pU : PMF U) {d : ℕ} (hd : Fintype.card S ≤ 2 ^ d) {R_S η δ : ℝ} (hRS : 0 < R_S)
    (hη : 0 < η) (hgap : R_S + η ≤ causalCondStateEntropyBits pS pX pY pU)
    (hδH : δ * causalCondStateEntropyBits pS pX pY pU ≤ η / 4) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_var : 48 * condStateSelfInfoVarBound pS pX pY / (η ^ 2 * (m : ℝ)) < 1)
    (hm_rate : 2 / R_S ≤ (m : ℝ)) (hm_gap : 2 / η ≤ (m : ℝ)) {u : Fin m → U}
    (hu : u ∈ stronglyTypicalSet pU m δ) :
    let r := Nat.floor ((m : ℝ) * R_S)
    ∃ A : Matrix (Fin r) (Fin (m * d)) (ZMod 2),
      (1 - 48 * condStateSelfInfoVarBound pS pX pY / (η ^ 2 * (m : ℝ))) * ((m : ℝ) * R_S - 2) ≤
        condEntropyRVBits ((blockCondStateOutPMF pS pX pY u).map
          fun p ↦ (linearHash A (blockBitVecEmbed m d hd p.1), p.2)) Prod.fst Prod.snd := by
  intro r; set H := causalCondStateEntropyBits pS pX pY pU; set γ := H - η / 2
  set P := blockCondStateOutPMF pS pX pY u; set L : ℝ := (2 : ℝ) ^ (-((m : ℝ) * γ))
  set V := condStateSelfInfoVarBound pS pX pY
  set E : Set ((Fin m → S) × (Fin m → Y)) := {p | (P p).toReal ≤ L * (P.map Prod.snd p.2).toReal}
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hPcompl : (P.toOuterMeasure Eᶜ).toReal ≤ 16 * V / (η ^ 2 * (m : ℝ)) := by
    set q : Fin m → PMF (S × Y) := fun t ↦ condStateOutPMF pS pX pY (u t)
    set f : Fin m → S × Y → ℝ := fun t ↦ condStateSelfInfo pS pX pY (u t)
    let e := prodArrEquiv m S Y; set A : Set (Fin m → S × Y) := e ⁻¹' Eᶜ
    have hsi : ∀ a : U, ∑ p : S × Y, (condStateOutPMF pS pX pY a p).toReal * condStateSelfInfo pS
        pX pY a p = condEntropyRVBits (condStateOutPMF pS pX pY a) Prod.fst Prod.snd := fun a ↦ by
      rw [condEntropyRVBits_def, show (condStateOutPMF pS pX pY a).map (fun p ↦ (p.1, p.2)) =
        condStateOutPMF pS pX pY a from PMF.map_id _, pmfCondEntropyReal_def,
        Fintype.sum_prod_type_right, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [condStateSelfInfo, Real.logb, mul_div_assoc]
    have hmeas_eq : (P.toOuterMeasure Eᶜ).toReal = ((PMF.pi q).toOuterMeasure A).toReal := by
      rw [PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype, ←
        e.sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem (show e w ∈ Eᶜ from hw), Set.indicator_of_mem hw,
          show P (e w) = PMF.pi q w by
            rw [show P = (PMF.pi q).map e from rfl, pmf_map_equiv _ e, Equiv.symm_apply_apply]]
      · rw [Set.indicator_of_notMem (show e w ∉ Eᶜ from hw), Set.indicator_of_notMem hw]
    have hmean_ge : (1 - δ) * (m : ℝ) * H ≤ ∑ t : Fin m, ∑ a : S × Y, (q t a).toReal * f t a := by
      dsimp only [q, f]; simp_rw [hsi]
      rw [show H = ∑ a : U, (pU a).toReal * condEntropyRVBits (condStateOutPMF pS pX pY a)
        Prod.fst Prod.snd from condEntropyRVBits_pair_right_eq_sum_of_factor _ _ _ _ pU _
        (causalStateJointPMF_factor_SYU pS pX pY pU)]
      exact occCount_sum_ge_typical hu _ fun a ↦ condEntropyRVBits_nonneg _ _ _
    have hdev : ∀ w ∈ A, (PMF.pi q w).toReal ≠ 0 → (m : ℝ) * (η / 4) ≤ |∑ t, f t (w t) - ∑ t, ∑ a,
        (q t a).toReal * f t a| := fun w hw hnz ↦ by
      have hcoord : ∀ t : Fin m, 0 < (q t (w t)).toReal ∧ 0 < ((q t).map Prod.snd (w t).2).toReal
          := fun t ↦ by
        have hne : (q t (w t)).toReal ≠ 0 := fun h0 ↦ hnz (by
          rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_eq_zero (Finset.mem_univ t) h0)
        have hle : q t (w t) ≤ (q t).map Prod.snd (w t).2 := by
          rw [PMF.map_snd_apply_fintype]
          exact Finset.single_le_sum (f := fun s' ↦ q t (s', (w t).2)) (fun _ _ ↦ bot_le)
            (Finset.mem_univ (w t).1)
        exact ⟨lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm, ENNReal.toReal_pos (ne_of_gt
          ((pos_iff_ne_zero.mpr fun h0 ↦ hne (by simp [h0])).trans_le hle)) (((q t).map
          Prod.snd).apply_ne_top _)⟩
      have hP_eq : (P (e w)).toReal = ∏ t, (q t (w t)).toReal := by
        rw [blockCondStateOutPMF_apply, ENNReal.toReal_prod]; rfl
      have hPY_eq : (P.map Prod.snd (e w).2).toReal = ∏ t, ((q t).map Prod.snd (w t).2).toReal :=
          by
        rw [map_snd_blockCondStateOutPMF, toReal_pmfBlockChannel_apply]
        exact Finset.prod_congr rfl fun t _ ↦ by rw [map_snd_condStateOutPMF]; rfl
      have hlog_lt : ∑ t : Fin m, f t (w t) < (m : ℝ) * γ := sum_logb_div_lt
        (fun t ↦ (hcoord t).2) (fun t ↦ (hcoord t).1) (by
          rw [← hPY_eq, ← hP_eq, div_lt_iff₀ (hP_eq ▸ Finset.prod_pos fun t _ ↦ (hcoord t).1)]
          have hmul := mul_lt_mul_of_pos_left (not_le.mp hw : L * (P.map Prod.snd (e w).2).toReal <
            (P (e w)).toReal) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((m : ℝ) * γ))
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
            Real.rpow_zero, one_mul] at hmul; linarith)
      exact (by dsimp only [γ] at hlog_lt; nlinarith : (m : ℝ) * (η / 4) ≤
        (∑ t, ∑ a, (q t a).toReal * f t a) - ∑ t, f t (w t)).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    have hvar_le : (∑ t : Fin m, ∑ a : S × Y, (q t a).toReal * (f t a - ∑ b : S × Y, (q t
        b).toReal * f t b) ^ 2) ≤ (m : ℝ) * V := (Finset.sum_le_sum fun t _ ↦ by
      simp only [q, f, hsi]; exact Finset.single_le_sum (f := fun u' : U ↦ ∑ p : S × Y,
          (condStateOutPMF pS pX pY u' p).toReal * (condStateSelfInfo pS pX pY u' p -
            condEntropyRVBits (condStateOutPMF pS pX pY u') Prod.fst Prod.snd) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (Finset.mem_univ (u t))).trans_eq (by simp [V, condStateSelfInfoVarBound])
    rw [hmeas_eq]; exact ((pmf_pi_chebyshev_lower q f A (by positivity) hdev).trans
      (div_le_div_of_nonneg_right hvar_le (sq_nonneg _))).trans_eq
      (by field_simp [hm_pos.ne', hη.ne']; ring)
  have h48 : 3 * (16 * V / (η ^ 2 * (m : ℝ))) = 48 * V / (η ^ 2 * (m : ℝ)) := by ring
  have hE_ne : E.Nonempty ∧ ∃ p ∈ E, P p ≠ 0 := by
    have hpos : 0 < (P.toOuterMeasure E).toReal := by
      rw [PMF.toReal_toOuterMeasure_compl] at hPcompl; linarith
    by_contra h; refine hpos.ne' ?_; rw [PMF.toReal_toOuterMeasure_apply_fintype]
    exact Finset.sum_eq_zero fun p _ ↦ by
      by_cases hp : p ∈ E
      · simp [hp, show P p = 0 by by_contra hp0; exact h ⟨⟨p, hp⟩, p, hp, hp0⟩]
      · simp [hp]
  have hr_ge : (m : ℝ) * R_S - 1 ≤ (r : ℝ) := by linarith [Nat.lt_floor_add_one ((m : ℝ) * R_S)]
  have hr_le : (r : ℝ) ≤ (m : ℝ) * R_S := Nat.floor_le (by positivity)
  have hm_ge_gap : (2 : ℝ) ≤ (m : ℝ) * η := (div_le_iff₀ hη).mp hm_gap
  have hm_ge_rate : (2 : ℝ) ≤ (m : ℝ) * R_S := (div_le_iff₀ hRS).mp hm_rate
  have h2mul : ∀ x : ℝ, (2 : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) :=
    fun x ↦ by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hsum_le_pow : (2 : ℝ) ^ (-(r : ℝ)) + L / (1 - (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 - (r : ℝ)) := by
    have h2L : L / (1 - (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(r : ℝ)) := by
      rw [show L / (1 - (1 / 2 : ℝ)) = (2 : ℝ) ^ (1 - (m : ℝ) * γ) by
        rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm, h2mul,
          sub_eq_add_neg]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [γ]; nlinarith)
    linarith [show (2 : ℝ) ^ (-(r : ℝ)) + (2 : ℝ) ^ (-(r : ℝ)) = (2 : ℝ) ^ (1 - (r : ℝ)) by
      rw [← two_mul, h2mul, sub_eq_add_neg]]
  obtain ⟨A, hA⟩ := exists_linearHash_condEntropy_ge_of_le_one P (blockBitVecEmbed m d hd) E
    (Real.rpow_pos_of_pos (by norm_num) _) (fun _ hp ↦ hp) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hE_ne r (hsum_le_pow.trans <|
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - (r : ℝ) ≤ 0)).trans_eq
        (by simp))
  refine ⟨A, le_trans ?_ hA⟩
  have hlog_ge : (m : ℝ) * R_S - 2 ≤
      -Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - (1 / 2 : ℝ))) := by
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (add_pos
      (Real.rpow_pos_of_pos (by norm_num) _) (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num))) hsum_le_pow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le; linarith
  exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_left hlog_ge (by linarith))
end ConcentrationAndHash

/-! ### 3. Typical Effective-Channel Codes and Block Factor Bounds -/
section EffCodes
private def effJointPMF {X Y : Type*} (p : PMF X) (W : X → PMF Y) : PMF (X × Y) :=
  p.bind fun x ↦ (W x).map fun y ↦ (x, y)

private lemma effJointPMF_apply {X Y : Type*} (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    effJointPMF p W (x, y) = p x * W x y := by
  rw [effJointPMF, PMF.bind_apply, tsum_eq_single x (fun x' hx' ↦ by
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx'.symm], mul_zero]),
    PMF.map_apply, tsum_eq_single y (fun _ hy' ↦ by simp [hy'.symm])]; simp

private def effMutualInfoBits {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (W : X → PMF Y) :
    ℝ := condMutualInfoRVBits (effJointPMF p W) Prod.fst Prod.snd (fun _ ↦ ())

private lemma causalMessageMutualInfoBits_eq_effMutualInfoBits {S U X Y : Type*} [Fintype U]
    [Fintype Y] (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalMessageMutualInfoBits pS pU pX pY =
      effMutualInfoBits pU (causalStateEffChannel pS pX pY) := by
  have hmap : (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.2.1, z.2.2.2)) = effJointPMF pU
      (causalStateEffChannel pS pX pY) := by
    rw [causalStateJointPMF_def, PMF.bind_comm pS pU, PMF.map_bind, effJointPMF]; congr 1; funext u
    rw [PMF.map_bind, causalStateEffChannel_def, PMF.map_bind]; congr 1; funext s
    rw [PMF.map_bind, PMF.map_bind]; congr 1; funext x; rw [PMF.map_comp]; rfl
  rw [effMutualInfoBits, ← hmap, condMutualInfoRVBits_map, causalMessageMutualInfoBits_def]; rfl

private lemma condBlock_bounds_of_factor {Ω S U X Y : Type*} [Finite Ω] [Fintype S] [Fintype U]
    [Finite X] [Fintype Y] (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    {m M : ℕ} (enc_U : Fin M → (Fin m → U)) (dec_U : (Fin m → Y) → Fin M) {δ : ℝ}
    (htyp : ∀ j : Fin M, enc_U j ∈ stronglyTypicalSet pU m δ) (P : PMF Ω) (Jf : Ω → Fin M)
    (Sf : Ω → (Fin m → S)) (Yf : Ω → (Fin m → Y)) (hfac : ∀ s y j, (P.map fun z ↦ ((Sf z, Yf z),
    Jf z)) ((s, y), j) = (P.map Jf) j * blockCondStateOutPMF pS pX pY (enc_U j) (s, y)) :
    (P.toOuterMeasure {z | dec_U (Yf z) ≠ Jf z}).toReal ≤
        (⨆ j : Fin M,
          decoderErrProb (pmfBlockChannel m (causalStateEffChannel pS pX pY)) enc_U dec_U j) ∧
      (∀ s j, (P.map fun z ↦ (Sf z, Jf z)) (s, j) = (P.map Sf) s * (P.map Jf) j) ∧
      (1 - δ) * (m : ℝ) * causalCondStateMutualInfoBits pS pU pX pY ≤
        condMutualInfoRVBits P Sf Yf Jf ∧
      condEntropyRVBits P Jf Yf ≤ 1 + (⨆ j : Fin M, decoderErrProb (pmfBlockChannel m
        (causalStateEffChannel pS pX pY)) enc_U dec_U j) * Real.logb 2 (max 1 M : ℕ) ∧
      P.map Sf = PMF.pi (fun _ : Fin m ↦ pS) := by
  have _ : Fintype Ω := Fintype.ofFinite Ω; set W := causalStateEffChannel pS pX pY
  have hJY : ∀ j y, (P.map fun z ↦ (Jf z, Yf z)) (j, y) =
      (P.map Jf) j * pmfBlockChannel m W (enc_U j) y := fun j y ↦ by
    let e : (((Fin m → S) × (Fin m → Y)) × Fin M) ≃ (Fin M × (Fin m → Y)) × (Fin m → S) := ⟨fun z
      ↦ ((z.2, z.1.2), z.1.1), fun z ↦ ((z.2, z.1.2), z.1.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z ↦ (Jf z, Yf z)) = (fun w ↦ (e w).1) ∘ (fun z ↦ ((Sf z, Yf z), Jf z)) from rfl,
      ← PMF.map_comp, pmf_map_fiber_sum _ e (j, y)]
    simp_rw [show ∀ s, (P.map fun z ↦ ((Sf z, Yf z), Jf z)) (e.symm ((j, y), s)) = (P.map Jf) j *
      blockCondStateOutPMF pS pX pY (enc_U j) (s, y) from fun s ↦ hfac s y j, ←
      Finset.mul_sum, ← PMF.map_snd_apply_fintype, map_snd_blockCondStateOutPMF]; rfl
  have herr_le : (P.toOuterMeasure {z | dec_U (Yf z) ≠ Jf z}).toReal ≤
      ⨆ j : Fin M, decoderErrProb (pmfBlockChannel m W) enc_U dec_U j := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, Finset.sum_congr (g := fun z ↦ (P z).toReal * (if
      dec_U (Yf z) = Jf z then (0 : ℝ) else 1)) rfl fun z _ ↦ by
        by_cases hz : dec_U (Yf z) = Jf z <;> simp [hz],
      sum_toReal_mul_comp P (fun z ↦ (Jf z, Yf z))
        (fun p ↦ if dec_U p.2 = p.1 then (0 : ℝ) else 1), Fintype.sum_prod_type]
    simp_rw [show ∀ j : Fin M, (∑ y : Fin m → Y, ((P.map fun z ↦ (Jf z, Yf z)) (j, y)).toReal *
        (if dec_U y = j then (0 : ℝ) else 1)) = ((P.map Jf) j).toReal * decoderErrProb
        (pmfBlockChannel m W) enc_U dec_U j from fun j ↦ by
      rw [decoderErrProb_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hJY j y, ENNReal.toReal_mul]; split_ifs <;> ring]
    exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range _).bddAbove j) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, (P.map Jf).sum_toReal_eq_one, one_mul])
  have hSJ : ∀ s j, (P.map fun z ↦ (Sf z, Jf z)) (s, j) =
      (P.map Jf) j * PMF.pi (fun _ : Fin m ↦ pS) s := fun s j ↦ by
    let e : (((Fin m → S) × (Fin m → Y)) × Fin M) ≃ ((Fin m → S) × Fin M) × (Fin m → Y) := ⟨fun z
      ↦ ((z.1.1, z.2), z.1.2), fun z ↦ ((z.1.1, z.2), z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z ↦ (Sf z, Jf z)) = (fun w ↦ (e w).1) ∘ (fun z ↦ ((Sf z, Yf z), Jf z)) from rfl,
      ← PMF.map_comp, pmf_map_fiber_sum _ e (s, j)]
    simp_rw [show ∀ y, (P.map fun z ↦ ((Sf z, Yf z), Jf z)) (e.symm ((s, j), y)) = (P.map Jf) j *
      blockCondStateOutPMF pS pX pY (enc_U j) (s, y) from fun y ↦ hfac s y j, ←
      Finset.mul_sum, blockCondStateOutPMF_apply, ← Fintype.prod_sum fun t y_t ↦ condStateOutPMF
      pS pX pY (enc_U j t) (s t, y_t), show ∀ t : Fin m, (∑ y_t : Y, condStateOutPMF pS pX
      pY (enc_U j t) (s t, y_t)) = pS (s t) from fun t ↦ by rw [← PMF.map_fst_apply_fintype,
      map_fst_condStateOutPMF], PMF.pi_apply]
  have hSlaw : P.map Sf = PMF.pi (fun _ : Fin m ↦ pS) := by
    ext s; rw [show P.map Sf = (P.map fun z ↦ (Sf z, Jf z)).map Prod.fst by rw [PMF.map_comp]; rfl,
      PMF.map_fst_apply_fintype]
    simp_rw [hSJ, ← Finset.sum_mul,
      (tsum_fintype (P.map Jf)).symm.trans (P.map Jf).tsum_coe, one_mul]
  have hMI_ge : (1 - δ) * (m : ℝ) * causalCondStateMutualInfoBits pS pU pX pY ≤
      condMutualInfoRVBits P Sf Yf Jf := by
    rw [condMutualInfoRVBits_eq_sum_of_factor P Sf Yf Jf (P.map Jf) _ hfac]
    refine (by rw [← Finset.sum_mul, (P.map Jf).sum_toReal_eq_one, one_mul] :
      _ = ∑ j : Fin M, ((P.map Jf) j).toReal * _).trans_le
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    rw [blockCondStateOutPMF, condMutualInfoRVBits_map]
    change _ ≤ condMutualInfoRVBits (PMF.pi fun t ↦ condStateOutPMF pS pX pY (enc_U j t))
      (fun z t ↦ (z t).1) (fun z t ↦ (z t).2) (fun _ ↦ ())
    rw [condMutualInfoRVBits_pi_pair_eq_sum, causalCondStateMutualInfoBits_eq_sum pS pX pY pU]
    exact occCount_sum_ge_typical (htyp j) _ fun a ↦ condMutualInfoRVBits_nonneg _ _ _ _
  have hfano : condEntropyRVBits P Jf Yf ≤
      1 + (⨆ j : Fin M, decoderErrProb (pmfBlockChannel m W) enc_U dec_U j) *
        Real.logb 2 (max 1 M : ℕ) := by
    have h1 := condEntropyRVBits_le_one_add_error_mul_logb P Jf Yf dec_U
    rw [Fintype.card_fin] at h1; nlinarith [Real.logb_nonneg (b := 2) (by norm_num)
      (by exact_mod_cast le_max_left 1 M : (1 : ℝ) ≤ (max 1 M : ℕ))]
  exact ⟨herr_le, fun s j ↦ by rw [hSJ, hSlaw, mul_comm], hMI_ge, hfano, hSlaw⟩
end EffCodes

/-! ### 4. Block-Markov Hash-Forwarding Construction and Unified Achievability -/
section BlockMarkov
variable {S U X Y : Type*}
private def bmIdxEquiv (M_msg r : ℕ) : Fin M_msg × (Fin r → ZMod 2) ≃ Fin (M_msg * 2 ^ r) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp [ZMod.card]))).trans
    finProdFinEquiv

private def bmMsgEquiv (M_msg B : ℕ) : (Fin B → Fin M_msg) ≃ Fin (M_msg ^ B) :=
  Fintype.equivFinOfCardEq (by simp)

private def bmSlice {α : Type*} {B m N : ℕ} (hN : (B + 1) * m ≤ N) (b : Fin (B + 1)) (x : Fin N →
    α) : Fin m → α := fun k ↦ x ⟨b.val * m + k.val, by have := b.isLt; have := k.isLt; nlinarith⟩

private def bmIdxRec [Fintype S] {B m M_msg r d : ℕ} (hM_msg : 1 ≤ M_msg) (hd : Fintype.card S ≤ 2
    ^ d) (A_mat : Fin (M_msg * 2 ^ r) → Matrix (Fin r) (Fin (m * d)) (ZMod 2)) (w : Fin B → Fin
    M_msg) : (b : ℕ) → (Fin (b * m) → S) → Fin (M_msg * 2 ^ r)
  | 0, _ => bmIdxEquiv M_msg r (if h : 0 < B then w ⟨0, h⟩ else ⟨0, hM_msg⟩, 0)
  | b + 1, s_past =>
      let j := bmIdxRec hM_msg hd A_mat w b (fun i ↦ s_past ⟨i.val, by have := i.isLt; nlinarith⟩)
      bmIdxEquiv M_msg r (if h : b + 1 < B then w ⟨b + 1, h⟩ else ⟨0, hM_msg⟩, linearHash (A_mat j)
        (blockBitVecEmbed m d hd fun k ↦ s_past ⟨b * m + k.val, by have := k.isLt; nlinarith⟩))

private lemma bmIdxRec_congr [Fintype S] {B m M_msg r d : ℕ} (hM_msg : 1 ≤ M_msg) (hd :
    Fintype.card S ≤ 2 ^ d) (A_mat : Fin (M_msg * 2 ^ r) → Matrix (Fin r) (Fin (m * d)) (ZMod 2))
    (w : Fin B → Fin M_msg) {b₁ b₂ : ℕ} (hb : b₁ = b₂) {s₁ : Fin (b₁ * m) → S} {s₂ : Fin (b₂ * m) →
    S} (hs : ∀ i (hi : i < b₁ * m), s₁ ⟨i, hi⟩ = s₂ ⟨i, hb ▸ hi⟩) :
    bmIdxRec hM_msg hd A_mat w b₁ s₁ = bmIdxRec hM_msg hd A_mat w b₂ s₂ := by
  subst hb; congr 1; funext i; exact hs i.val i.isLt

private def bmIdxFull [Fintype S] {B m N M_msg r d : ℕ} (hN : (B + 1) * m ≤ N) (hM_msg : 1 ≤ M_msg)
    (hd : Fintype.card S ≤ 2 ^ d) (A_mat : Fin (M_msg * 2 ^ r) → Matrix (Fin r) (Fin (m * d))
    (ZMod 2)) (w : Fin B → Fin M_msg) (b : Fin (B + 1)) (s : Fin N → S) : Fin (M_msg * 2 ^ r) :=
  bmIdxRec hM_msg hd A_mat w b.val (fun i ↦ s ⟨i.val, by have := b.isLt; have := i.isLt; nlinarith⟩)

private def mkBlockMarkovCode [Fintype S] {B m N M_msg r d : ℕ} (hm : 1 ≤ m) (hN : (B + 1) * m ≤ N)
    (hM_msg : 1 ≤ M_msg) (hd : Fintype.card S ≤ 2 ^ d) (φ : U → S → X) (u₀ : U)
    (enc_U : Fin (M_msg * 2 ^ r) → (Fin m → U)) (dec_U : (Fin m → Y) → Fin (M_msg * 2 ^ r))
    (A_mat : Fin (M_msg * 2 ^ r) → Matrix (Fin r) (Fin (m * d)) (ZMod 2)) :
    CausalStateBlockCode S X Y N (M_msg ^ B) 1 where
  pK := PMF.pure 0
  encoder := fun t msg _ h ↦
    if _ : t.val < (B + 1) * m then
      let j := bmIdxRec hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm msg) (t.val / m)
          (fun i ↦ h ⟨i.val,
        by have := Nat.div_mul_le_self t.val m; omega⟩)
      φ (enc_U j ⟨t.val % m, Nat.mod_lt _ hm⟩) (h ⟨t.val, Nat.lt_succ_self _⟩)
    else φ u₀ (h ⟨t.val, Nat.lt_succ_self _⟩)
  decoder := fun y ↦ bmMsgEquiv M_msg B fun b : Fin B ↦
    ((bmIdxEquiv M_msg r).symm (dec_U (bmSlice hN ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ y))).1

private lemma blockMarkov_marginal_JSY [Fintype S] [Finite X] [Finite Y] (pS : PMF S) {pX : U → S →
    PMF X} (φ : U → S → X) (hφ : ∀ u s, pX u s = PMF.pure (φ u s)) (pY : X → S → PMF Y) {B m N
    M_msg r d : ℕ} (hm : 1 ≤ m) (hN : (B + 1) * m ≤ N) (hM_msg : 1 ≤ M_msg) (hd : Fintype.card S ≤
    2 ^ d) (u₀ : U) (enc_U : Fin (M_msg * 2 ^ r) → (Fin m → U))
    (dec_U : (Fin m → Y) → Fin (M_msg * 2 ^ r))
    (A_mat : Fin (M_msg * 2 ^ r) → Matrix (Fin r) (Fin (m * d)) (ZMod 2)) (b : Fin (B + 1)) :
    let hMB : 0 < M_msg ^ B := Nat.pos_of_ne_zero (pow_ne_zero B (by omega))
    let C := mkBlockMarkovCode hm hN hM_msg hd φ u₀ enc_U dec_U A_mat
    let P := C.blockFullPMF pS pY hMB
    let Jf : Fin (M_msg ^ B) × Fin 1 × (Fin N → S) × (Fin N → Y) → Fin (M_msg * 2 ^ r) := fun z ↦
      bmIdxFull hN hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm z.1) b z.2.2.1
    ∀ s_b y_b j, (P.map fun z ↦ ((bmSlice hN b z.2.2.1, bmSlice hN b z.2.2.2), Jf z)) ((s_b, y_b),
      j) = (P.map Jf) j * blockCondStateOutPMF pS pX pY (enc_U j) (s_b, y_b) := by
  classical
  have _ : Fintype X := Fintype.ofFinite X; have _ : Fintype Y := Fintype.ofFinite Y
  intro hMB C P Jf; let InB (t : Fin N) : Prop := b.val * m ≤ t.val ∧ t.val < (b.val + 1) * m
  let Rest := {t : Fin N // ¬ InB t}
  let eSlot : Fin m ⊕ Rest ≃ Fin N :=
    ⟨Sum.elim (fun k ↦ ⟨b.val * m + k.val, by
        have := b.isLt; have := k.isLt; nlinarith⟩) Subtype.val,
     fun t ↦ if ht : InB t then .inl ⟨t.val - b.val * m, by
        have := ht.1; have h2 := ht.2; rw [Nat.add_mul, one_mul] at h2; omega⟩ else .inr ⟨t, ht⟩,
     fun x ↦ by rcases x with k | ⟨t, ht⟩
                · simp [show InB ⟨b.val * m + k.val, by
                    have := b.isLt; have := k.isLt; nlinarith⟩ from
                    ⟨Nat.le_add_right _ _, by have := k.isLt; nlinarith⟩]
                · simp [ht],
     fun t ↦ by by_cases ht : InB t
                · simp only [ht, ↓reduceDIte]; exact Fin.ext (Nat.add_sub_of_le ht.1)
                · simp [ht]⟩
  let eS := splitArr (α := S) eSlot; let eY := splitArr (α := Y) eSlot
  let jOf (msg : Fin (M_msg ^ B)) (s_r : Rest → S) : Fin (M_msg * 2 ^ r) :=
    bmIdxRec hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm msg) b.val (fun i ↦
      s_r ⟨⟨i.val, by
          have := b.isLt; have := i.isLt; nlinarith⟩, fun h ↦ absurd i.isLt (not_lt.mpr h.1)⟩)
  have hJf_eq : ∀ msg s_b s_r, bmIdxFull hN hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm msg) b (eS
      (s_b, s_r)) = jOf msg s_r := fun msg s_b s_r ↦ by
    dsimp [bmIdxFull, jOf]; congr 1; funext i
    exact splitArr_inr eSlot s_b s_r ⟨⟨i.val, by have := b.isLt; have := i.isLt; nlinarith⟩,
      fun h ↦ absurd i.isLt (not_lt.mpr h.1)⟩
  let c : Fin (M_msg * 2 ^ r) → ℝ≥0∞ := fun j ↦ ∑ msg : Fin (M_msg ^ B), ∑ s_r : Rest → S, if j =
    jOf msg s_r then ((M_msg ^ B : ℕ) : ℝ≥0∞)⁻¹ * ∏ t : Rest, pS (s_r t) else 0
  have hstep : ∀ s_b y_b j, (P.map fun z ↦ ((bmSlice hN b z.2.2.1, bmSlice hN b z.2.2.2), Jf z))
      ((s_b, y_b), j) = c j * blockCondStateOutPMF pS pX pY (enc_U j) (s_b, y_b) := by
    intro s_b y_b j
    let eAll : (Fin (M_msg ^ B) × (Rest → S) × (Rest → Y) × (Fin m → S) × (Fin m → Y)) ≃ (Fin
        (M_msg ^ B) × Fin 1 × (Fin N → S) × (Fin N → Y)) :=
      ⟨fun w ↦ (w.1, 0, eS (w.2.2.2.1, w.2.1), eY (w.2.2.2.2, w.2.2.1)),
       fun z ↦ (z.1, (eS.symm z.2.2.1).2, (eY.symm z.2.2.2).2,
         (eS.symm z.2.2.1).1, (eY.symm z.2.2.2).1),
       fun ⟨_, _, _, _, _⟩ ↦ by simp, fun ⟨_, k, _, _⟩ ↦ by rw [Fin.eq_zero k]; simp⟩
    rw [PMF.map_apply, tsum_fintype, ← eAll.sum_comp]; simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ msg s_r, (∑ y_r : Rest → Y, ∑ s_b' : Fin m → S, ∑ y_b' : Fin m → Y, if ((s_b,
        y_b), j) = ((bmSlice hN b (eS (s_b', s_r)), bmSlice hN b (eY (y_b', y_r))), bmIdxFull hN
        hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm msg) b (eS (s_b', s_r))) then P (msg, 0, eS
        (s_b', s_r), eY (y_b', y_r)) else 0) = (if j = jOf msg s_r then ((M_msg ^ B : ℕ) : ℝ≥0∞)⁻¹
        * ∏ t : Rest, pS (s_r t) else 0) * blockCondStateOutPMF pS pX pY (enc_U j) (s_b,
        y_b) := fun msg s_r ↦ by
      simp_rw [show ∀ s_b', bmSlice hN b (eS (s_b', s_r)) = s_b' from fun _ ↦ funext (splitArr_inl
        eSlot _ _), show ∀ y_b' y_r, bmSlice hN b (eY (y_b', y_r)) = y_b' from fun _ _ ↦ funext
        (splitArr_inl eSlot _ _), hJf_eq]
      have hcoll : ∀ y_r : Rest → Y, (∑ s_b' : Fin m → S, ∑ y_b' : Fin m → Y, if ((s_b, y_b), j) =
          ((s_b', y_b'), jOf msg s_r) then P (msg, 0, eS (s_b', s_r), eY (y_b', y_r)) else 0) = if
          j = jOf msg s_r then P (msg, 0, eS (s_b, s_r), eY (y_b, y_r)) else 0 := fun y_r ↦ by
        rw [Finset.sum_eq_single s_b (fun s' _ hs' ↦ Finset.sum_eq_zero fun _ _ ↦ by
              split_ifs with h <;> [exact absurd (Prod.mk.inj (Prod.mk.inj h).1).1.symm hs'; rfl])
            (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single y_b (fun y' _ hy' ↦ by
              split_ifs with h <;> [exact absurd (Prod.mk.inj (Prod.mk.inj h).1).2.symm hy'; rfl])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hj : j = jOf msg s_r <;> simp [hj]
      simp_rw [hcoll]; by_cases hj : j = jOf msg s_r
      · simp only [hj, ↓reduceIte]
        have hPsplit : ∀ y_r : Rest → Y, P (msg, 0, eS (s_b, s_r), eY (y_b, y_r)) = (((M_msg ^ B :
            ℕ) : ℝ≥0∞)⁻¹ * ∏ t : Rest, pS (s_r t)) * blockCondStateOutPMF pS pX pY (enc_U
            (jOf msg s_r)) (s_b, y_b) * ∏ t : Rest, pY (C.encoder t.val msg 0 (statePrefix t.val (eS
            (s_b, s_r)))) (s_r t) (y_r t) := fun y_r ↦ by
          rw [CausalStateBlockCode.blockFullPMF_apply, show C.pK 0 = 1 by
              simp [C, mkBlockMarkovCode], mul_one, ← eSlot.prod_comp, Fintype.prod_sum_type,
            ← eSlot.prod_comp, Fintype.prod_sum_type, blockCondStateOutPMF_apply]
          have hY_in : ∀ k : Fin m, pY (C.encoder (eSlot (.inl k)) msg 0 (statePrefix (eSlot
              (.inl k)) (eS (s_b, s_r)))) (eS (s_b, s_r) (eSlot (.inl k))) (eY (y_b, y_r)
              (eSlot (.inl k))) = pY (φ (enc_U (jOf msg s_r) k) (s_b k)) (s_b k) (y_b k) :=
              fun k ↦ by
            rw [splitArr_inl, splitArr_inl]; congr 1
            dsimp only [C, mkBlockMarkovCode, eSlot, Equiv.coe_fn_mk, Sum.elim]
            rw [dite_eq_left (by
                have := b.isLt; have := k.isLt; nlinarith : b.val * m + k.val < (B + 1) * m),
              show (⟨(b.val * m + k.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = k from
                Fin.ext (Nat.mul_add_mod_of_lt k.isLt),
              bmIdxRec_congr hM_msg hd A_mat _ (by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm,
                Nat.div_eq_of_lt k.isLt, zero_add] : (b.val * m + k.val) / m = b.val) (s₂ := fun i ↦
                eS (s_b, s_r) ⟨i.val, by have := b.isLt; have := i.isLt; nlinarith⟩) (fun i _ ↦ by
                simp [statePrefix_def]), show bmIdxRec hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm
                msg) b.val _ = jOf msg s_r from hJf_eq msg s_b s_r]
            simp only [statePrefix_def]; congr 2; exact splitArr_inl eSlot s_b s_r k
          simp_rw [hY_in]; dsimp only [eS, eY]; simp_rw [splitArr_inl, splitArr_inr]
          rw [show (∏ k : Fin m, condStateOutPMF pS pX pY (enc_U (jOf msg s_r) k) (s_b k,
              y_b k)) = ∏ k : Fin m, (pS (s_b k) * pY (φ (enc_U (jOf msg s_r) k) (s_b k))
              (s_b k) (y_b k)) from Finset.prod_congr rfl fun k _ ↦ by
                rw [condStateOutPMF_apply, hφ, Finset.sum_eq_single (φ (enc_U (jOf msg s_r) k)
                  (s_b k)) (fun _ _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
                simp,
            Finset.prod_mul_distrib]; dsimp only [eSlot, Equiv.coe_fn_mk, Sum.elim]; ring
        simp_rw [hPsplit, ← Finset.mul_sum]
        rw [← Fintype.prod_sum fun (t : Rest) (y_t : Y) ↦ pY (C.encoder t.val msg 0
            (statePrefix t.val
          (eS (s_b, s_r)))) (s_r t) y_t, Finset.prod_eq_one fun t _ ↦ (tsum_fintype _).symm.trans
          (PMF.tsum_coe _), mul_one]
      · simp [hj]
    dsimp only [c, Jf, eAll, Equiv.coe_fn_mk]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun msg _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s_r _ ↦ by convert hinner msg s_r
  intro s_b y_b j; have hcj : (P.map Jf) j = c j := by
    rw [show P.map Jf = (P.map fun z ↦ ((bmSlice hN b z.2.2.1, bmSlice hN b z.2.2.2), Jf z)).map
        Prod.snd by rw [PMF.map_comp]; rfl, PMF.map_snd_apply_fintype]
    simp_rw [hstep, ← Finset.mul_sum, (tsum_fintype _).symm.trans (PMF.tsum_coe _), mul_one]
  rw [hstep, hcj]

private lemma blockMarkov_error_and_esu_bounds [Fintype S] [Fintype U] [Finite X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) {pX : U → S → PMF X} (φ : U → S → X)
    (hφ : ∀ u s, pX u s = PMF.pure (φ u s)) (pY : X → S → PMF Y) {B m N M_msg r d : ℕ}
    (hm : 1 ≤ m) (hN : (B + 1) * m ≤ N) (hM_msg : 1 ≤ M_msg) (hd : Fintype.card S ≤ 2 ^ d)
    (u₀ : U) (enc_U : Fin (M_msg * 2 ^ r) → (Fin m → U))
    (dec_U : (Fin m → Y) → Fin (M_msg * 2 ^ r))
    (A_mat : Fin (M_msg * 2 ^ r) → Matrix (Fin r) (Fin (m * d)) (ZMod 2)) {δ H_min : ℝ}
    (htyp : ∀ j : Fin (M_msg * 2 ^ r), enc_U j ∈ stronglyTypicalSet pU m δ)
    (hhash : ∀ j : Fin (M_msg * 2 ^ r), H_min ≤ condEntropyRVBits
      ((blockCondStateOutPMF pS pX pY (enc_U j)).map
        fun p ↦ (linearHash (A_mat j) (blockBitVecEmbed m d hd p.1), p.2)) Prod.fst Prod.snd) :
    let hMB : 0 < M_msg ^ B := Nat.pos_of_ne_zero (pow_ne_zero B (by omega))
    let C := mkBlockMarkovCode hm hN hM_msg hd φ u₀ enc_U dec_U A_mat
    let W := causalStateEffChannel pS pX pY
    C.blockAvgError pS pY hMB ≤ (B : ℝ) *
        (⨆ j : Fin (M_msg * 2 ^ r), decoderErrProb (pmfBlockChannel m W) enc_U dec_U j) ∧
      ((B : ℝ) * ((1 - δ) * (m : ℝ) * causalCondStateMutualInfoBits pS pU pX pY + H_min -
        2 * (1 + (⨆ j : Fin (M_msg * 2 ^ r),
          decoderErrProb (pmfBlockChannel m W) enc_U dec_U j) *
          Real.logb 2 (max 1 (M_msg * 2 ^ r) : ℕ)))) / (N : ℝ) ≤
      C.blockESUReduction pS pY hMB := by
  intro hMB C W; set P := C.blockFullPMF pS pY hMB
  let Ω := Fin (M_msg ^ B) × Fin 1 × (Fin N → S) × (Fin N → Y)
  let f₀ (b : Fin B) : Fin (B + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
  let f₁ (b : Fin B) : Fin (B + 1) := ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩
  let Sf (b : Fin (B + 1)) (z : Ω) : Fin m → S := bmSlice hN b z.2.2.1
  let Yf (b : Fin (B + 1)) (z : Ω) : Fin m → Y := bmSlice hN b z.2.2.2
  let Jf (b : Fin (B + 1)) (z : Ω) : Fin (M_msg * 2 ^ r) :=
    bmIdxFull hN hM_msg hd A_mat ((bmMsgEquiv M_msg B).symm z.1) b z.2.2.1
  have hfac := fun b ↦ blockMarkov_marginal_JSY pS φ hφ pY hm hN hM_msg hd u₀ enc_U dec_U A_mat b
  have hblk := fun b : Fin (B + 1) ↦
    condBlock_bounds_of_factor pS pU pX pY enc_U dec_U htyp P (Jf b) (Sf b) (Yf b) (hfac b)
  refine ⟨?_, ?_⟩
  · have hsub : {z | C.decoder z.2.2.2 ≠ z.1} ⊆
        ⋃ b : Fin B, {z | dec_U (Yf (f₀ b) z) ≠ Jf (f₀ b) z} := fun z hz ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; by_contra hall; push Not at hall
      apply hz; apply (bmMsgEquiv M_msg B).symm.injective; funext b
      change ((bmMsgEquiv M_msg B).symm (bmMsgEquiv M_msg B fun b' : Fin B ↦ ((bmIdxEquiv M_msg
        r).symm (dec_U (Yf (f₀ b') z))).1)) b = _
      rw [Equiv.symm_apply_apply, hall b]; rcases b with ⟨_ | b', hb⟩ <;>
        simp [f₀, Jf, bmIdxFull, bmIdxRec, hb]
    have hfin : ∀ b : Fin B, P.toOuterMeasure {z | dec_U (Yf (f₀ b) z) ≠ Jf (f₀ b) z} ≠ ⊤ :=
      fun b ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← PMF.toOuterMeasure_apply_univ P]; exact P.toOuterMeasure.mono (Set.subset_univ _))
    rw [CausalStateBlockCode.blockAvgError_def]
    refine ((ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun b _ ↦ hfin b)
      ((measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _)))).trans_eq
      (ENNReal.toReal_sum fun b _ ↦ hfin b)).trans <|
      (Finset.sum_le_sum fun b _ ↦ (hblk (f₀ b)).1).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl)
  · have hsub_mi : ∀ b : Fin B, (1 - δ) * (m : ℝ) * causalCondStateMutualInfoBits pS pU pX pY +
        H_min - 2 * (1 + (⨆ j : Fin (M_msg * 2 ^ r),
          decoderErrProb (pmfBlockChannel m W) enc_U dec_U j) *
          Real.logb 2 (max 1 (M_msg * 2 ^ r) : ℕ)) ≤
        entropyRVBits P (Sf (f₀ b)) - condEntropyRVBits P (Sf (f₀ b)) (fun z ↦ (Yf (f₀ b) z,
        Yf (f₁ b) z)) := fun b ↦ by
      set b₀ := f₀ b; set b₁ := f₁ b
      let Hf := fun z ↦ linearHash (A_mat (Jf b₀ z)) (blockBitVecEmbed m d hd (Sf b₀ z))
      have hHf_le_J1 : condEntropyRVBits P Hf (Yf b₁) ≤ condEntropyRVBits P (Jf b₁) (Yf b₁) := by
        have h0 : condEntropyRVBits P Hf (fun z ↦ (Jf b₁ z, Yf b₁ z)) = 0 := by
          rw [show Hf = (fun p : Fin (M_msg * 2 ^ r) × (Fin m → Y) ↦
            ((bmIdxEquiv M_msg r).symm p.1).2) ∘ (fun z ↦ (Jf b₁ z, Yf b₁ z)) from funext fun z ↦
              by dsimp only [Function.comp_apply, Hf, Jf, Sf, b₀, b₁, f₀, f₁, bmIdxFull, bmIdxRec]
                 rw [Equiv.symm_apply_apply]; rfl]
          exact condEntropyRVBits_comp_self P _ _
        linarith [condEntropyRVBits_swap_chain P Hf (Jf b₁) (Yf b₁),
          condEntropyRVBits_nonneg P (Jf b₁) (fun z ↦ (Hf z, Yf b₁ z))]
      have hH_ge : H_min ≤ condEntropyRVBits P Hf (fun z ↦ (Yf b₀ z, Jf b₀ z)) := by
        have hfacH : ∀ h y j, (P.map fun z ↦ ((Hf z, Yf b₀ z), Jf b₀ z)) ((h, y), j) = (P.map (Jf
            b₀)) j * ((blockCondStateOutPMF pS pX pY (enc_U j)).map fun p ↦ (linearHash
            (A_mat j) (blockBitVecEmbed m d hd p.1), p.2)) (h, y) := fun h y j ↦ by
          rw [show (fun z ↦ ((Hf z, Yf b₀ z), Jf b₀ z)) =
              (fun w : ((Fin m → S) × (Fin m → Y)) × Fin (M_msg * 2 ^ r) ↦
                ((linearHash (A_mat w.2) (blockBitVecEmbed m d hd w.1.1), w.1.2), w.2)) ∘
              (fun z ↦ ((Sf b₀ z, Yf b₀ z), Jf b₀ z)) from rfl, ← PMF.map_comp, PMF.map_apply,
            tsum_fintype, Fintype.sum_prod_type_right,
            Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ by
              split_ifs with h1 <;> [exact absurd (Prod.mk.inj h1).2.symm hj'; rfl])
              (fun hm' ↦ (hm' (Finset.mem_univ _)).elim),
            PMF.map_apply (p := blockCondStateOutPMF pS pX pY (enc_U j)), tsum_fintype,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hfac b₀ p.1 p.2 j]
          by_cases h1 : (h, y) = (linearHash (A_mat j) (blockBitVecEmbed m d hd p.1), p.2)
          · simp [h1, P, C, Jf]; rfl
          · simp [h1]
        rw [condEntropyRVBits_pair_right_eq_sum_of_factor P Hf (Yf b₀) (Jf b₀) (P.map (Jf b₀)) _
          hfacH]
        exact (by rw [← Finset.sum_mul, (P.map (Jf b₀)).sum_toReal_eq_one, one_mul] :
          H_min = ∑ j, ((P.map (Jf b₀)) j).toReal * H_min).trans_le
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hhash j) ENNReal.toReal_nonneg)
      have hMI_eq : condMutualInfoRVBits P (Sf b₀) (Yf b₀) (Jf b₀) = entropyRVBits P (Sf b₀) -
          condEntropyRVBits P (Sf b₀) (fun z ↦ (Yf b₀ z, Jf b₀ z)) := by
        rw [condMutualInfoRVBits_eq_cond_sub, (condEntropyRVBits_eq_entropyRVBits_iff P (Sf b₀)
          (Jf b₀)).mpr (hblk b₀).2.1]
      have hHf_det_SJ : condEntropyRVBits P Hf (fun z ↦ (Sf b₀ z, (Jf b₀ z, (Yf b₀ z, Yf b₁ z))))
        = 0 := condEntropyRVBits_comp_self P (fun p : (Fin m → S) × Fin (M_msg * 2 ^ r) × (Fin m →
        Y) × (Fin m → Y) ↦ linearHash (A_mat p.2.1) (blockBitVecEmbed m d hd p.1)) (fun z ↦ (Sf b₀
        z, (Jf b₀ z, (Yf b₀ z, Yf b₁ z))))
      have hHf_det_SJ0 : condEntropyRVBits P Hf (fun z ↦ (Sf b₀ z, (Jf b₀ z, Yf b₀ z))) = 0 :=
        condEntropyRVBits_comp_self P (fun p : (Fin m → S) × Fin (M_msg * 2 ^ r) × (Fin m → Y) ↦
        linearHash (A_mat p.2.1) (blockBitVecEmbed m d hd p.1)) (fun z ↦ (Sf b₀ z, (Jf b₀ z, Yf b₀
        z)))
      have hd1 : condEntropyRVBits P (Jf b₀) (fun z ↦ (Yf b₀ z, Yf b₁ z)) ≤ condEntropyRVBits P
        (Jf b₀) (Yf b₀) := condEntropyRVBits_le_comp_right P (Jf b₀) _ Prod.fst
      have hdropH : condEntropyRVBits P Hf (fun z ↦ (Jf b₀ z, (Yf b₀ z, Yf b₁ z))) ≤
        condEntropyRVBits P Hf (Yf b₁) := condEntropyRVBits_le_comp_right P Hf
        (fun z ↦ (Jf b₀ z, (Yf b₀ z, Yf b₁ z))) (fun p ↦ p.2.2)
      have hdropS : condEntropyRVBits P (Sf b₀) (fun z ↦ (Hf z, (Jf b₀ z, (Yf b₀ z, Yf b₁ z)))) ≤
        condEntropyRVBits P (Sf b₀) (fun z ↦ (Hf z, (Jf b₀ z, Yf b₀ z))) :=
        condEntropyRVBits_le_comp_right P (Sf b₀) (fun z ↦ (Hf z, (Jf b₀ z, (Yf b₀ z, Yf b₁ z))))
        (fun p ↦ (p.1, (p.2.1, p.2.2.1)))
      dsimp only [W]
      linarith [condEntropyRVBits_swap_chain P (Sf b₀) (Jf b₀) (fun z ↦ (Yf b₀ z, Yf b₁ z)),
        condEntropyRVBits_nonneg P (Jf b₀) (fun z ↦ (Sf b₀ z, (Yf b₀ z, Yf b₁ z))),
        condEntropyRVBits_swap_chain P Hf (Sf b₀) (fun z ↦ (Jf b₀ z, (Yf b₀ z, Yf b₁ z))),
        condEntropyRVBits_swap_chain P Hf (Sf b₀) (fun z ↦ (Jf b₀ z, Yf b₀ z)),
        condEntropyRVBits_equiv_right P (Equiv.prodComm (Fin (M_msg * 2 ^ r)) (Fin m → Y)) (Sf b₀)
        (fun z ↦ (Jf b₀ z, Yf b₀ z)) (fun z ↦ (Yf b₀ z, Jf b₀ z)) (fun _ ↦ rfl),
        condEntropyRVBits_equiv_right P (Equiv.prodComm (Fin (M_msg * 2 ^ r)) (Fin m → Y)) Hf (fun
        z ↦ (Jf b₀ z, Yf b₀ z)) (fun z ↦ (Yf b₀ z, Jf b₀ z)) (fun _ ↦ rfl), (hblk b₀).2.2.1,
        (hblk b₀).2.2.2.1, (hblk b₁).2.2.2.1]
    let S_all (z : Ω) : Fin B → (Fin m → S) := fun b ↦ Sf (f₀ b) z
    have hSall_law : P.map S_all = PMF.pi (fun _ : Fin B ↦ PMF.pi fun _ : Fin m ↦ pS) := by
      let eSub : (Fin B × Fin m) ⊕ {t : Fin N // ¬ t.val < B * m} ≃ Fin N :=
        ⟨Sum.elim (fun p ↦ ⟨p.1.val * m + p.2.val, by
            have := p.1.isLt; have := p.2.isLt; nlinarith⟩)
            Subtype.val,
         fun t ↦ if ht : t.val < B * m then .inl (⟨t.val / m, Nat.div_lt_of_lt_mul (by linarith)⟩,
            ⟨t.val % m, Nat.mod_lt _ hm⟩) else .inr ⟨t, ht⟩,
         fun x ↦ by rcases x with ⟨b, k⟩ | ⟨t, ht⟩
                    · have hlt : b.val * m + k.val < B * m := by
                        have := b.isLt; have := k.isLt; nlinarith
                      simp only [Sum.elim, hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq,
                        Fin.ext_iff]
                      exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm,
                        Nat.div_eq_of_lt k.isLt, zero_add], Nat.mul_add_mod_of_lt k.isLt⟩
                    · simp [ht],
         fun t ↦ by by_cases ht : t.val < B * m <;> simp [ht, Nat.div_add_mod']⟩
      let eV : (Fin N → S) ≃ (Fin B → Fin m → S) × ({t : Fin N // ¬ t.val < B * m} → S) := (splitArr
        (α := S) eSub).symm.trans (Equiv.prodCongr (Equiv.curry (Fin B) (Fin m) S) (Equiv.refl _))
      ext sb; rw [show S_all = (fun s ↦ (eV s).1) ∘ (fun z ↦ z.2.2.1) from rfl, ← PMF.map_comp,
        CausalStateBlockCode.map_state_blockFullPMF, pmf_map_fiber_sum _ eV sb, PMF.pi_apply]
      simp_rw [show ∀ sr, PMF.pi (fun _ : Fin N ↦ pS) (eV.symm (sb, sr)) = (∏ b : Fin B, ∏ k : Fin
          m, pS (sb b k)) * ∏ t : {t : Fin N // ¬ t.val < B * m}, pS (sr t) from fun sr ↦ by
        rw [PMF.pi_apply, ← eSub.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun k _ ↦
            congrArg pS (splitArr_inl eSub (Function.uncurry sb) sr (b, k))) (Finset.prod_congr
          rfl fun t _ ↦ congrArg pS (splitArr_inr eSub (Function.uncurry sb) sr t)),
        ← Finset.mul_sum, ← Fintype.prod_sum fun (_ : {t : Fin N // ¬ t.val < B * m})
            (s : S) ↦ pS s,
        Finset.prod_eq_one fun _ _ ↦ (tsum_fintype pS).symm.trans pS.tsum_coe, mul_one]
      exact Finset.prod_congr rfl fun b _ ↦ (PMF.pi_apply _ _).symm
    have hH_Sall : entropyRVBits P S_all = ∑ b : Fin B, entropyRVBits P (Sf (f₀ b)) := by
      rw [entropyRVBits_def, hSall_law, show pmfShannonEntropyReal (PMF.pi fun _ : Fin B ↦ PMF.pi
        fun _ : Fin m ↦ pS) / Real.log 2 = pmfEntropyBase 2 (PMF.pi fun _ : Fin B ↦ PMF.pi fun _ :
        Fin m ↦ pS) by rw [pmfEntropyBase_def, Nat.cast_ofNat, pmfShannonEntropyReal_def],
        pmfEntropyBase_pi]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [entropyRVBits_def, (hblk (f₀ b)).2.2.2.2, pmfEntropyBase_def, Nat.cast_ofNat,
          pmfShannonEntropyReal_def]
    have hdpi : condMutualInfoRVBits P S_all (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤ condMutualInfoRVBits
        (C.blockStateOutputPMF pS pY hMB) Prod.fst Prod.snd (fun _ ↦ ()) := by
      rw [CausalStateBlockCode.blockStateOutputPMF_def, condMutualInfoRVBits_map,
        condMutualInfoRVBits_comm P S_all, condMutualInfoRVBits_comm P (Prod.fst ∘ _),
        condMutualInfo_eq_sub_cond, condMutualInfo_eq_sub_cond]
      have hle : condEntropyRVBits P (fun z ↦ z.2.2.2) (fun z ↦ z.2.2.1) ≤ condEntropyRVBits P
        (fun z ↦ z.2.2.2) S_all := condEntropyRVBits_le_comp_right P (fun z ↦ z.2.2.2)
        (fun z ↦ z.2.2.1) (fun s b ↦ bmSlice hN (f₀ b) s)
      change entropyRVBits P (fun z ↦ z.2.2.2) - condEntropyRVBits P (fun z ↦ z.2.2.2) S_all ≤
        entropyRVBits P (fun z ↦ z.2.2.2) - condEntropyRVBits P (fun z ↦ z.2.2.2) (fun z ↦ z.2.2.1)
      linarith
    have hcond_sub : condEntropyRVBits P S_all (fun z ↦ z.2.2.2) ≤ ∑ b : Fin B, condEntropyRVBits
      P (Sf (f₀ b)) (fun z ↦ (Yf (f₀ b) z, Yf (f₁ b) z)) := (condEntropyRVBits_pi_le_sum P (fun z ↦
      z.2.2.2) B (fun b ↦ Sf (f₀ b))).trans (Finset.sum_le_sum fun b _ ↦
      condEntropyRVBits_le_comp_right P _ (fun z ↦ z.2.2.2)
      (fun y ↦ (bmSlice hN (f₀ b) y, bmSlice hN (f₁ b) y)))
    have hsum_b := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun b _ ↦ hsub_mi b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib] at hsum_b
    rw [CausalStateBlockCode.blockESUReduction_def]
    exact div_le_div_of_nonneg_right (by linarith [condMutualInfo_eq_sub_cond P S_all (fun z ↦
      z.2.2.2)]) (Nat.cast_nonneg N)

private lemma exists_eps_detCausalAmp [Fintype S] [Fintype U] [Fintype X] [Fintype Y] (pS : PMF S)
    (pU : PMF U) {pX : U → S → PMF X} (φ : U → S → X) (hφ : ∀ u s, pX u s = PMF.pure (φ u s))
    (pY : X → S → PMF Y) {R Δ_a ε : ℝ} (hreg : InCausalAmpRegion pS pU pX pY R Δ_a) (hε : 0 < ε) :
    ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) 1),
      (∀ n t m k h, ∃ u : U, (C n).encoder t m k h = φ u (h ⟨t.val, Nat.lt_succ_self _⟩)) ∧
      Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧ ∀ᶠ n in atTop,
        R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧ Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n) := by
  classical
  rcases (inCausalAmpRegion_iff pS pU pX pY R Δ_a).mp hreg with ⟨hR0, hΔ0, hRI, hΔH, hRΔI⟩
  have hIXS := causalJointInputStateMutualInfoBits_eq_add_of_isDetCausalEncoder pS pU pX pY
    ((isDetCausalEncoder_iff pX).mpr fun u s ↦ ⟨φ u s, hφ u s⟩)
  have hHS := stateEntropy_eq_condStateMutualInfo_add_condStateEntropy pS pX pY pU
  set W := causalStateEffChannel pS pX pY; set I_S := causalCondStateMutualInfoBits pS pU pX pY
  set H_S := causalCondStateEntropyBits pS pX pY pU
  have hIS_nn : 0 ≤ I_S := causalCondStateMutualInfoBits_nonneg pS pU pX pY
  have hHS_nn : 0 ≤ H_S := condEntropyRVBits_nonneg _ _ _
  have hfrac : ∀ {a b c : ℝ}, 0 < a → 0 ≤ b → 0 < c → a / (c * (b + 1)) * b ≤ a / c :=
    fun {a b c} ha hb hc ↦ by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]; nlinarith
  have hdiv_tend : ∀ c : ℝ, Tendsto (fun m : ℕ ↦ c * (1 / (m : ℝ))) atTop (nhds 0) :=
    fun c ↦ by simpa using (tendsto_const_nhds (x := c)).mul tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨u₀, _⟩ := pU.support_nonempty; let d := Fintype.card S
  have hd : Fintype.card S ≤ 2 ^ d := Nat.lt_two_pow_self.le
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (8 * (R + Δ_a + I_S + 1) / ε); let B := max 1 B₀
  have hB_gap : (R + Δ_a + I_S + 1) / ((B : ℝ) + 1) < ε / 8 := by
    have h1 := (div_lt_iff₀ hε).mp (hB₀.trans_le
      (by exact_mod_cast (le_max_right 1 B₀).trans (Nat.le_succ _) : (B₀ : ℝ) ≤ (B : ℝ) + 1))
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) + 1)]; linarith
  set R_msg : ℝ := max 0 (R - ε / 4); have hR_msg_nn : 0 ≤ R_msg := le_max_left 0 _
  have hR_msg_le : R_msg ≤ R := max_le hR0 (by linarith)
  let M_msg : ℕ → ℕ :=
    if R_msg = 0 then fun _ ↦ 1 else fun m ↦ max 1 ⌈(2 : ℝ) ^ ((m : ℝ) * R_msg)⌉₊
  have hM1 : ∀ m, 1 ≤ M_msg m :=
    fun m ↦ by dsimp [M_msg]; split_ifs <;> [exact le_rfl; exact le_max_left 1 _]
  have hM_le : ∀ m, (M_msg m : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) * R_msg) := fun m ↦ by
    have hpow : 1 ≤ (2 : ℝ) ^ ((m : ℝ) * R_msg) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg m) hR_msg_nn)
    dsimp [M_msg]; split_ifs
    · simp only [Nat.cast_one]; linarith
    · rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (by linarith :
        0 ≤ (2 : ℝ) ^ ((m : ℝ) * R_msg))])
  have hlog_msg : ∀ m : ℕ, (m : ℝ) * R_msg ≤ Real.logb 2 (M_msg m : ℝ) := fun m ↦ by
    by_cases h0 : R_msg = 0; · simp [M_msg, h0]
    · exact (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le (Real.logb_le_logb_of_le
        (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) (by
          simp only [M_msg, h0, ↓reduceIte]
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))))
  have hprod_pow : ∀ {R_S : ℝ} {r : ℕ → ℕ}, (∀ m, (r m : ℝ) ≤ (m : ℝ) * R_S) → ∀ m, ((M_msg m * 2
      ^ r m : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) * (R_msg + R_S)) := fun {R_S r} hr m ↦ by
    have h2r : ((2 ^ r m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R_S) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hr m)
    rw [Nat.cast_mul, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hM_le m, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) * R_msg)]
  have hex_sub : ∃ (R_S δ : ℝ) (r : ℕ → ℕ)
      (enc_U : ∀ m, Fin (M_msg m * 2 ^ r m) → (Fin m → U))
      (dec_U : ∀ m, (Fin m → Y) → Fin (M_msg m * 2 ^ r m))
      (A_mat : ∀ m, Fin (M_msg m * 2 ^ r m) → Matrix (Fin (r m)) (Fin (m * d)) (ZMod 2))
      (H_min : ℕ → ℝ), R_S ≤ Δ_a ∧ 0 < δ ∧ Δ_a - ε / 2 ≤ (1 - δ) * I_S + R_S ∧
      (∀ m : ℕ, (r m : ℝ) ≤ (m : ℝ) * R_S) ∧
      Tendsto (fun m ↦ ⨆ j : Fin (M_msg m * 2 ^ r m),
        decoderErrProb (pmfBlockChannel m W) (enc_U m) (dec_U m) j) atTop (nhds 0) ∧
      (∀ᶠ m in atTop, (∀ j, enc_U m j ∈ stronglyTypicalSet pU m δ) ∧ (∀ j, H_min m ≤
        condEntropyRVBits ((blockCondStateOutPMF pS pX pY (enc_U m j)).map fun p ↦
          (linearHash (A_mat m j) (blockBitVecEmbed m d hd p.1), p.2)) Prod.fst Prod.snd) ∧
        (R_S - ε / 16) * (m : ℝ) ≤ H_min m) := by
    by_cases hcase : Δ_a ≤ I_S + ε / 4
    · set δ : ℝ := ε / (8 * (I_S + 1)); have hδ : 0 < δ := div_pos hε (by linarith)
      have hδI : δ * I_S ≤ ε / 8 := hfrac hε hIS_nn (by norm_num)
      have hex_CU : ∃ (enc_U : ∀ m, Fin (M_msg m * 2 ^ 0) → (Fin m → U))
          (dec_U : ∀ m, (Fin m → Y) → Fin (M_msg m * 2 ^ 0)),
          Tendsto (fun m ↦ ⨆ j : Fin (M_msg m * 2 ^ 0),
            decoderErrProb (pmfBlockChannel m W) (enc_U m) (dec_U m) j) atTop (nhds 0) ∧
          ∀ᶠ m in atTop, ∀ j, enc_U m j ∈ stronglyTypicalSet pU m δ := by
        by_cases hR0' : R_msg = 0
        · have htyp_ne : ∀ᶠ m in atTop, (stronglyTypicalSet pU m δ).Nonempty := by
            filter_upwards [(tendsto_toOuterMeasure_stronglyTypicalSet_pi_const pU hδ).eventually
              (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm
            by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he; simp [he] at hm
          let uC : ∀ m, Fin m → U := fun m ↦ if h : (stronglyTypicalSet pU m δ).Nonempty then
            Classical.choose h else fun _ ↦ u₀
          have hM1' : ∀ m, 0 < M_msg m * 2 ^ 0 := fun m ↦ Nat.mul_pos (hM1 m) (by positivity)
          refine ⟨fun m _ ↦ uC m, fun m _ ↦ ⟨0, hM1' m⟩, ?_,
            htyp_ne.mono fun m hm _ ↦ by dsimp [uC]; split_ifs; exact Classical.choose_spec hm⟩
          have herr0 : ∀ m, (⨆ j : Fin (M_msg m * 2 ^ 0), decoderErrProb (pmfBlockChannel m W)
              (fun _ ↦ uC m) (fun _ ↦ ⟨0, hM1' m⟩) j) = 0 := fun m ↦ by
            have _ : Nonempty (Fin (M_msg m * 2 ^ 0)) := ⟨⟨0, hM1' m⟩⟩
            refine le_antisymm (ciSup_le fun j ↦ ?_)
              ((decoderErrProb_nonneg _ _ _ ⟨0, hM1' m⟩).trans
                (le_ciSup (Set.finite_range _).bddAbove
                  (⟨0, hM1' m⟩ : Fin (M_msg m * 2 ^ 0))))
            have hj : (⟨0, hM1' m⟩ : Fin (M_msg m * 2 ^ 0)) = j := Fin.ext (by
              have hlt := j.isLt; simp only [M_msg, hR0', ↓reduceIte, pow_zero, mul_one] at hlt
              exact (Nat.lt_one_iff.mp hlt).symm)
            rw [decoderErrProb_def, hj]; simp
          simp_rw [herr0]
          exact tendsto_const_nhds
        · have hR_lt : R_msg + 0 <
              condMutualInfoRVBits (pU.bind fun x ↦ (W x).map fun y ↦ (x, y))
                Prod.fst Prod.snd (fun _ ↦ ()) := by
            change R_msg + 0 < effMutualInfoBits pU W
            have hRpos : 0 < R := by_contra fun hle ↦
              hR0' (max_eq_left (by linarith [le_antisymm (not_lt.mp hle) hR0]))
            rw [add_zero, ← causalMessageMutualInfoBits_eq_effMutualInfoBits]
            exact max_lt (hRpos.trans_le hRI) (by linarith)
          exact exists_stronglyTypical_dmc_codes pU W hR_lt hδ (fun m ↦ M_msg m * 2 ^ 0)
            (fun m ↦ Nat.mul_pos (hM1 m) (by positivity)) (fun m ↦ by simpa using hM_le m)
      obtain ⟨enc_U, dec_U, herr_U, htyp_U⟩ := hex_CU
      exact ⟨0, δ, fun _ ↦ 0, enc_U, dec_U, fun _ _ ↦ 0, fun _ ↦ 0, hΔ0, hδ, by linarith,
        fun _ ↦ by simp, herr_U, htyp_U.mono fun m hm ↦ ⟨hm, fun _ ↦ condEntropyRVBits_nonneg _ _ _,
          by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩⟩
    · push Not at hcase; set η : ℝ := min (ε / 16) ((Δ_a - I_S) / 4)
      have hη : 0 < η := lt_min (by positivity) (by linarith)
      have hη_le1 : η ≤ ε / 16 := min_le_left _ _
      have hη_le2 : η ≤ (Δ_a - I_S) / 4 := min_le_right _ _
      set R_S : ℝ := Δ_a - I_S - η; have hRS_pos : 0 < R_S := by dsimp [R_S]; linarith
      set δ : ℝ := min (ε / (8 * (I_S + 1))) (η / (4 * (H_S + 1)))
      have hδ : 0 < δ := lt_min (div_pos hε (by linarith)) (div_pos hη (by linarith))
      have hδI : δ * I_S ≤ ε / 8 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hIS_nn).trans (hfrac hε hIS_nn (by norm_num))
      have hδH : δ * H_S ≤ η / 4 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hHS_nn).trans (hfrac hη hHS_nn (by norm_num))
      let r : ℕ → ℕ := fun m ↦ Nat.floor ((m : ℝ) * R_S)
      have hr_le : ∀ m : ℕ, (r m : ℝ) ≤ (m : ℝ) * R_S := fun _ ↦ Nat.floor_le (by positivity)
      have hR_lt : R_msg + R_S <
          condMutualInfoRVBits (pU.bind fun x ↦ (W x).map fun y ↦ (x, y))
            Prod.fst Prod.snd (fun _ ↦ ()) := by
        change R_msg + R_S < effMutualInfoBits pU W
        rw [← causalMessageMutualInfoBits_eq_effMutualInfoBits]; dsimp [R_S]; linarith
      obtain ⟨enc_U, dec_U, herr_U, htyp_U⟩ := exists_stronglyTypical_dmc_codes pU W hR_lt hδ
        (fun m ↦ M_msg m * 2 ^ r m) (fun m ↦ Nat.mul_pos (hM1 m) (by positivity)) (hprod_pow hr_le)
      set V := condStateSelfInfoVarBound pS pX pY
      let H_min : ℕ → ℝ := fun m ↦ (1 - 48 * V / (η ^ 2 * (m : ℝ))) * ((m : ℝ) * R_S - 2)
      have hex_A : ∀ m j, ∃ A : Matrix (Fin (r m)) (Fin (m * d)) (ZMod 2), (1 ≤ m ∧ 48 * V / (η ^
          2 * (m : ℝ)) < 1 ∧ 2 / R_S ≤ (m : ℝ) ∧ 2 / η ≤ (m : ℝ) ∧ enc_U m j ∈
          stronglyTypicalSet pU m δ) → H_min m ≤ condEntropyRVBits ((blockCondStateOutPMF pS pX pY
          (enc_U m j)).map fun p ↦ (linearHash A (blockBitVecEmbed m d hd p.1), p.2))
          Prod.fst Prod.snd := fun m j ↦ by
        by_cases hg : 1 ≤ m ∧ 48 * V / (η ^ 2 * (m : ℝ)) < 1 ∧ 2 / R_S ≤ (m : ℝ) ∧ 2 / η ≤ (m : ℝ)
            ∧ enc_U m j ∈ stronglyTypicalSet pU m δ
        · obtain ⟨A, hA⟩ := exists_typical_linearHash_condEntropy_ge pS pX pY pU hd hRS_pos hη
            (by dsimp [R_S]; linarith) hδH hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
          exact ⟨A, fun _ ↦ hA⟩
        · exact ⟨0, fun h ↦ absurd h hg⟩
      choose A_mat hA_mat using hex_A
      have hH_tend : Tendsto (fun m : ℕ ↦ H_min m / (m : ℝ)) atTop (nhds R_S) := by
        refine Tendsto.congr' ?_ (by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_tend (48 * V / η ^ 2))).mul
            ((tendsto_const_nhds (x := R_S)).sub (hdiv_tend 2)))
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        dsimp [H_min]; field_simp [hm_pos.ne', hη.ne']
      have hvar_t : Tendsto (fun m : ℕ ↦ 48 * V / (η ^ 2 * (m : ℝ))) atTop (nhds 0) :=
        (hdiv_tend (48 * V / η ^ 2)).congr' <| by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          field_simp [hm_pos.ne', hη.ne']
      refine ⟨R_S, δ, r, enc_U, dec_U, A_mat, H_min, by dsimp [R_S]; linarith, hδ,
        by dsimp [R_S]; linarith, hr_le, herr_U, ?_⟩
      obtain ⟨m1, hm1⟩ := exists_nat_gt (max (2 / R_S) (2 / η))
      filter_upwards [eventually_ge_atTop (max 1 m1), htyp_U,
        hvar_t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hH_tend.eventually (lt_mem_nhds (by linarith : R_S - ε / 16 < R_S))] with m hm htyp hvar hH
      have hm1' : 1 ≤ m := (le_max_left 1 m1).trans hm
      have hm_gt : max (2 / R_S) (2 / η) < (m : ℝ) :=
        hm1.trans_le (by exact_mod_cast (le_max_right 1 m1).trans hm)
      exact ⟨htyp, fun j ↦ hA_mat m j ⟨hm1', hvar, (le_max_left _ _).trans hm_gt.le,
        (le_max_right _ _).trans hm_gt.le, htyp j⟩, (le_div_iff₀ (by exact_mod_cast hm1')).mp hH.le⟩
  obtain ⟨R_S, δ, r, enc_U, dec_U, A_mat, H_min,
    hRS_le, hδ, hΔ_good, hr_le, herr_U, hev_m⟩ := hex_sub
  have hlog_tot : ∀ m : ℕ, Real.logb 2 (max 1 (M_msg m * 2 ^ r m) : ℕ) ≤ (m : ℝ) * (R_msg + R_S) +
      1 := fun m ↦ by
    have hpos : 1 ≤ M_msg m * 2 ^ r m := Nat.mul_pos (hM1 m) (by positivity)
    rw [max_eq_right hpos]
    exact (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) <|
      (hprod_pow hr_le m).trans_eq (by rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]))
        |>.trans_eq (Real.logb_rpow (by norm_num) (by norm_num))
  let M : ℕ → ℕ := fun N ↦ (M_msg (N / (B + 1))) ^ B
  have hM_pos : ∀ N, 0 < M N := fun N ↦
    Nat.pos_of_ne_zero (pow_ne_zero B (by have := hM1 (N / (B + 1)); omega))
  let C : ∀ N, CausalStateBlockCode S X Y N (M N) 1 := fun N ↦
    if hm : 1 ≤ N / (B + 1) then
      mkBlockMarkovCode hm (Nat.mul_div_le N (B + 1)) (hM1 _) hd φ u₀ (enc_U _) (dec_U _)
        (A_mat _)
    else
      ⟨PMF.pure 0, fun t _ _ h ↦ φ u₀ (h ⟨t.val, Nat.lt_succ_self _⟩), fun _ ↦ ⟨0, hM_pos N⟩⟩
  have hdiv_top : Tendsto (fun N : ℕ ↦ N / (B + 1)) atTop atTop := tendsto_atTop_atTop.mpr fun K ↦
    ⟨K * (B + 1), fun N hN ↦ (Nat.le_div_iff_mul_le (by omega)).mpr hN⟩
  refine ⟨M, hM_pos, C, fun N t m k h ↦ by
      dsimp only [C]; split_ifs with hm
      · dsimp only [mkBlockMarkovCode]; split_ifs <;> exact ⟨_, rfl⟩
      · exact ⟨u₀, rfl⟩, ?_, ?_⟩
  · refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦
      CausalStateBlockCode.blockAvgError_nonneg _ _ _ _) ?_ (by
        simpa using (tendsto_const_nhds (x := (B : ℝ))).mul (herr_U.comp hdiv_top))
    filter_upwards [hdiv_top.eventually ((eventually_ge_atTop 1).and hev_m)] with N ⟨hm1, htyp,
      hhash, _⟩
    dsimp only [C]; rw [dite_eq_left hm1]
    exact (blockMarkov_error_and_esu_bounds pS pU φ hφ pY hm1 (Nat.mul_div_le N (B + 1)) (hM1 _)
      hd u₀ (enc_U _) (dec_U _) (A_mat _) htyp hhash).1
  · have hvan : Tendsto (fun m : ℕ ↦ (2 * (1 + (⨆ j : Fin (M_msg m * 2 ^ r m),
        decoderErrProb (pmfBlockChannel m W) (enc_U m) (dec_U m) j) *
        ((m : ℝ) * (R_msg + R_S) + 1))) / (m : ℝ)) atTop (nhds 0) := by
      refine Tendsto.congr' ?_ (by
        simpa using (hdiv_tend 2).add (((tendsto_const_nhds (x := (2 : ℝ))).mul herr_U).mul
          ((tendsto_const_nhds (x := R_msg + R_S)).add tendsto_one_div_atTop_nhds_zero_nat)))
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      field_simp [hm_pos.ne']
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16 * (B : ℝ) * (R + Δ_a + I_S + 1) / ε)
    filter_upwards [eventually_ge_atTop (max (B + 1) N₀),
      hdiv_top.eventually ((eventually_ge_atTop 1).and (hev_m.and
        (hvan.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 16)))))] with
      N hN ⟨hm1, ⟨htyp, hhash, hH_ge⟩, hvan_m⟩
    set m := N / (B + 1); have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hratio_ge : 1 - 1 / ((B : ℝ) + 1) - (B : ℝ) / (N : ℝ) ≤ (B : ℝ) * (m : ℝ) / (N : ℝ) := by
      have hlt : (N : ℝ) < ((B : ℝ) + 1) * ((m : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N (by omega : 0 < B + 1)
      have hB1p : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      have hsub : (N : ℝ) / ((B : ℝ) + 1) - 1 < (m : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hB1p]; linarith only [hlt]
      rw [le_div_iff₀ hN_pos, show (1 - 1 / ((B : ℝ) + 1) - (B : ℝ) / (N : ℝ)) * (N : ℝ) =
        (B : ℝ) * ((N : ℝ) / ((B : ℝ) + 1) - 1) by field_simp [hN_pos.ne', hB1p.ne']; ring]
      nlinarith only [hsub, hBnn]
    have hBN_small : (B : ℝ) * (R + Δ_a + I_S + 1) / (N : ℝ) < ε / 16 := by
      rw [div_lt_iff₀ hN_pos]
      have h2 := (div_lt_iff₀ hε).mp (hN₀.trans_le
        (Nat.cast_le.mpr ((le_max_right (B + 1) N₀).trans hN)))
      linarith only [h2]
    have hloss : ∀ x : ℝ, 0 ≤ x → x ≤ R + Δ_a + I_S + 1 → x - 3 * ε / 16 ≤ ((B : ℝ) * (m : ℝ) / (N
        : ℝ)) * x := fun x hx0 hxle ↦ by
      have h1 := mul_le_mul_of_nonneg_right hratio_ge hx0
      have h2 := div_le_div_of_nonneg_right hxle (by positivity : (0 : ℝ) ≤ (B : ℝ) + 1)
      have h3 := div_le_div_of_nonneg_right (by nlinarith only [hxle, hBnn] :
        (B : ℝ) * x ≤ (B : ℝ) * (R + Δ_a + I_S + 1)) hN_pos.le
      linarith only [h1, h2, h3, hB_gap, hBN_small,
        show (1 - 1 / ((B : ℝ) + 1) - (B : ℝ) / (N : ℝ)) * x =
          x - x / ((B : ℝ) + 1) - (B : ℝ) * x / (N : ℝ) by ring]
    refine ⟨?_, ?_⟩
    · have hrate_ge : ((B : ℝ) * (m : ℝ) / (N : ℝ)) * R_msg ≤ Real.logb 2 (M N : ℝ) / (N : ℝ) := by
        rw [div_mul_eq_mul_div, mul_assoc]; refine div_le_div_of_nonneg_right ?_ hN_pos.le
        dsimp only [M]; rw [Nat.cast_pow, Real.logb_pow]
        exact mul_le_mul_of_nonneg_left (hlog_msg m) hBnn
      linarith only [hrate_ge, hloss R_msg hR_msg_nn (by linarith only [hR_msg_le, hΔ0, hIS_nn]),
        le_max_right 0 (R - ε / 4), hε]
    · dsimp only [C]; rw [dite_eq_left hm1]
      have hes := (blockMarkov_error_and_esu_bounds pS pU φ hφ pY hm1 (Nat.mul_div_le N (B + 1))
        (hM1 m) hd u₀ (enc_U m) (dec_U m) (A_mat m) htyp hhash).2
      have hMtot_pos : 0 < M_msg m * 2 ^ r m := Nat.mul_pos (hM1 m) (by positivity)
      have herr_nn : 0 ≤ ⨆ j : Fin (M_msg m * 2 ^ r m),
          decoderErrProb (pmfBlockChannel m W) (enc_U m) (dec_U m) j :=
        (decoderErrProb_nonneg _ _ _ ⟨0, hMtot_pos⟩).trans
          (le_ciSup (Set.finite_range _).bddAbove
            (⟨0, hMtot_pos⟩ : Fin (M_msg m * 2 ^ r m)))
      have hvan' : 2 * (1 + (⨆ j : Fin (M_msg m * 2 ^ r m),
            decoderErrProb (pmfBlockChannel m W) (enc_U m) (dec_U m) j) *
          Real.logb 2 (max 1 (M_msg m * 2 ^ r m) : ℕ)) ≤ (ε / 16) * (m : ℝ) := by
        nlinarith only [(div_lt_iff₀ hm_pos).mp hvan_m, hlog_tot m, herr_nn]
      set α := (1 - δ) * I_S + R_S - ε / 8
      have hblk_ge : (B : ℝ) * (m : ℝ) * α ≤ (B : ℝ) * ((1 - δ) * (m : ℝ) * I_S + H_min m -
          2 * (1 + (⨆ j : Fin (M_msg m * 2 ^ r m),
            decoderErrProb (pmfBlockChannel m W) (enc_U m) (dec_U m) j) *
          Real.logb 2 (max 1 (M_msg m * 2 ^ r m) : ℕ))) := by
        dsimp only [α]; nlinarith only [hH_ge, hvan', hBnn]
      have hα_ge : Δ_a - 5 * ε / 8 ≤ α := by dsimp [α]; linarith only [hΔ_good]
      have hα_le : α ≤ R + Δ_a + I_S + 1 := by
        dsimp [α]; linarith only [mul_nonneg hδ.le hIS_nn, hRS_le, hR0, hε]
      by_cases hα_nn : 0 ≤ α
      · have h1 : ((B : ℝ) * (m : ℝ) / (N : ℝ)) * α ≤ (mkBlockMarkovCode hm1 (Nat.mul_div_le N (B
          + 1)) (hM1 m) hd φ u₀ (enc_U m) (dec_U m) (A_mat m)).blockESUReduction pS pY (hM_pos N)
            := ((div_le_div_of_nonneg_right hblk_ge hN_pos.le).trans hes).trans_eq' (by ring)
        linarith only [h1, hloss α hα_nn hα_le, hα_ge, hε]
      · exact (by linarith only [hα_ge, hα_nn, hε] : Δ_a - ε ≤ 0).trans
          (CausalStateBlockCode.blockESUReduction_nonneg _ _ _ _)
end BlockMarkov

/-! ### 5. Diagonalization, Constraint-Preserving Purification, Main Theorems, and Witness -/
section MainTheorems
private lemma diagonalize_det_constrained_codes {S X Y : Type*} [Fintype S] [Fintype Y]
    (pS : PMF S) (pY : X → S → PMF Y) (P_in : S → X → Prop) (R Δ_a : ℝ)
    (h : ∀ ε > 0, ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) 1),
      (∀ n t m k h, P_in (h ⟨t.val, Nat.lt_succ_self _⟩) ((C n).encoder t m k h)) ∧
      Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧ ∀ᶠ n in atTop,
        R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧ Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n)) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
      (∀ n, (C n).IsDeterministic) ∧
      (∀ n t m k h, P_in (h ⟨t.val, Nat.lt_succ_self _⟩) ((C n).encoder t m k h)) ∧
      Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧ Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n) := by
  choose Mf hMf Cf hPf herrf hlimf using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  choose N₀ hN₀ using fun k : ℕ ↦ show ∃ N : ℕ, ∀ n ≥ N, (Cf k n).blockAvgError pS pY (hMf k n) ≤
      1 / ((k : ℝ) + 1) ∧ R - 1 / ((k : ℝ) + 1) ≤ Real.logb 2 (Mf k n) / (n : ℝ) ∧ Δ_a - 1 /
      ((k : ℝ) + 1) ≤ (Cf k n).blockESUReduction pS pY (hMf k n) by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlimf k).and
      ((herrf k).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))))
    exact ⟨N, fun n hn ↦ ⟨(hN n hn).2.le, (hN n hn).1.1, (hN n hn).1.2⟩⟩
  let N : ℕ → ℕ := Nat.rec 0 fun k acc ↦ max (acc + 1) (N₀ k)
  have hN_mono : StrictMono N :=
    strictMono_nat_of_lt_succ fun _ ↦ (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  let hex_n : ∀ n : ℕ, ∃ k : ℕ, n < N (k + 1) :=
    fun n ↦ ⟨n, (Nat.lt_succ_self n).trans_le (hN_mono.id_le (n + 1))⟩
  let κ : ℕ → ℕ := fun n ↦ Nat.find (hex_n n)
  have hκ_good : ∀ᶠ n in atTop, (Cf (κ n - 1) n).blockAvgError pS pY (hMf (κ n - 1) n) ≤ 1 / (κ n
      : ℝ) ∧ R - 1 / (κ n : ℝ) ≤ Real.logb 2 (Mf (κ n - 1) n) / (n : ℝ) ∧ Δ_a - 1 / (κ n : ℝ) ≤
      (Cf (κ n - 1) n).blockESUReduction pS pY (hMf (κ n - 1) n) := by
    filter_upwards [eventually_ge_atTop (N 1)] with n hn
    have hk_pos : 1 ≤ κ n := by
      by_contra h0; have hsp : n < N (κ n + 1) := Nat.find_spec (hex_n n)
      rw [show κ n = 0 by omega] at hsp; exact not_lt.mpr hn hsp
    have hge := not_lt.mp (Nat.find_min (hex_n n) (show κ n - 1 < κ n by omega))
    simpa [show (((κ n - 1 : ℕ) : ℝ) + 1) = (κ n : ℝ) by exact_mod_cast (by omega : κ n - 1 + 1 =
      κ n)] using hN₀ (κ n - 1) n ((le_max_right _ _).trans hge)
  have hκ_top : Tendsto κ atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨N (B + 1), fun n hn ↦ by
      by_contra hlt; push Not at hlt; have hsp : n < N (κ n + 1) := Nat.find_spec (hex_n n)
      have := hN_mono.monotone (show κ n + 1 ≤ B + 1 by omega); omega⟩
  refine ⟨fun n ↦ Mf (κ n - 1) n, fun _ ↦ 1, fun n ↦ hMf (κ n - 1) n, fun n ↦ Cf (κ n - 1) n,
    fun n ↦ (Cf (κ n - 1) n).isDeterministic_of_one, fun n ↦ hPf (κ n - 1) n, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mp ?_
    filter_upwards [hκ_good, hκ_top.eventually_ge_atTop (K₀ + 1)] with n hn hbig
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (CausalStateBlockCode.blockAvgError_nonneg _ _ _ _)]
    exact hn.1.trans_lt ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hbig)).trans_lt hK₀)
  · intro ε hε; obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ_good, hκ_top.eventually_ge_atTop (K₀ + 1)] with n hn hbig
    have hle : (1 : ℝ) / (κ n : ℝ) ≤ ε :=
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbig)).trans_lt hK₀).le
    exact ⟨by linarith [hn.2.1], by linarith [hn.2.2]⟩

section MainAPI
variable {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
variable (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)

private lemma exists_detCausalEncoder_of_causalState_constraint [DecidableEq S]
    (P_in : S → X → Prop) (hP : ∀ u s x, pX u s x ≠ 0 → P_in s x) :
    ∃ (pU' : PMF (U × (S → X))) (pX' : U × (S → X) → S → PMF X), IsDetCausalEncoder pX' ∧
      (∀ u' s x, pX' u' s x ≠ 0 → P_in s x) ∧
      causalMessageMutualInfoBits pS pU pX pY ≤ causalMessageMutualInfoBits pS pU' pX' pY ∧
      causalJointInputStateMutualInfoBits pS pU' pX' pY =
        causalJointInputStateMutualInfoBits pS pU pX pY := by
  classical
  obtain ⟨u₀, _⟩ := pU.support_nonempty; choose x₀ hx₀ using fun s : S ↦ (pX u₀ s).support_nonempty
  let pU' : PMF (U × (S → X)) := pU.bind fun u ↦ (PMF.pi fun s : S ↦ pX u s).map fun f ↦ (u, f)
  let φ' : U × (S → X) → S → X := fun u' s ↦ if P_in s (u'.2 s) then u'.2 s else x₀ s
  let pX' : U × (S → X) → S → PMF X := fun u' s ↦ PMF.pure (φ' u' s)
  have hpU'_apply : ∀ u f, pU' (u, f) = pU u * ∏ s : S, pX u s (f s) := fun u f ↦ by
    rw [PMF.bind_apply, tsum_eq_single u (fun u' hu' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hu'.symm], mul_zero]),
      PMF.map_apply, tsum_eq_single f (fun _ hf' ↦ by simp [hf'.symm])]; simp [PMF.pi_apply]
  have hmap_joint : (causalStateJointPMF pS pU' pX' pY).map (fun z ↦ (z.1, z.2.1.1, z.2.2.1,
      z.2.2.2)) = causalStateJointPMF pS pU pX pY := by
    ext ⟨s, u, x, y⟩
    let e : (S × (U × (S → X)) × X × Y) ≃ (S × U × X × Y) × (S → X) := ⟨fun z ↦ ((z.1, z.2.1.1,
      z.2.2.1, z.2.2.2), z.2.1.2), fun w ↦ (w.1.1, (w.1.2.1, w.2), w.1.2.2.1, w.1.2.2.2), fun ⟨_,
      ⟨_, _⟩, _, _⟩ ↦ rfl, fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl⟩
    let eqv := (Equiv.piSplitAt s (fun _ : S ↦ X)).symm
    rw [causalStateJointPMF_apply, show (fun z : S × (U × (S → X)) × X × Y ↦ (z.1, z.2.1.1,
      z.2.2.1, z.2.2.2)) = fun z ↦ (e z).1 from rfl, pmf_map_fiber_sum _ e (s, u, x, y),
      Finset.sum_congr rfl fun f _ ↦ show causalStateJointPMF pS pU' pX' pY (e.symm ((s, u, x, y),
          f)) = if f s = x then pS s * (pU u * ∏ s' : S, pX u s' (f s')) * pY x s y else 0 by
        simp only [e, Equiv.coe_fn_symm_mk, causalStateJointPMF_apply, hpU'_apply]
        by_cases hprod0 : ∏ s' : S, pX u s' (f s') = 0
        · rw [hprod0, mul_zero, mul_zero, zero_mul, zero_mul]; split_ifs <;> rfl
        · have hφ_eq : φ' (u, f) s = f s := ite_eq_left_iff.mpr fun h ↦ absurd (hP u s (f s) (fun
            h0 ↦ hprod0 (Finset.prod_eq_zero (Finset.mem_univ s) h0))) h
          by_cases hfs : f s = x <;> simp [pX', hφ_eq, hfs, Ne.symm],
      ← eqv.sum_comp, Fintype.sum_prod_type]
    simp_rw [show ∀ x' g, (if eqv (x', g) s = x then pS s * (pU u * ∏ s' : S, pX u s' (eqv (x', g)
        s')) * pY x s y else 0) = if x' = x then (pS s * pU u * pX u s x * pY x s y) * ∏ s' : {s'
        : S // s' ≠ s}, pX u s'.val (g s') else 0 from fun x' g ↦ by
      have hs0 : eqv (x', g) s = x' := by simp [eqv]
      rw [hs0]; split_ifs with hx'
      · subst hx'
        rw [← Finset.mul_prod_erase Finset.univ (fun s' ↦ pX u s' (eqv (x', g) s'))
          (Finset.mem_univ s), hs0, Finset.prod_subtype (Finset.univ.erase s)
            (p := fun s' ↦ s' ≠ s) (by simp) (fun s' ↦ pX u s' (eqv (x', g) s')),
          Finset.prod_congr rfl (g := fun s' : {s' : S // s' ≠ s} ↦ pX u s'.val (g s'))
            fun s' _ ↦ by simp [eqv, s'.property]]; ring
      · rfl]
    rw [Finset.sum_eq_single x (fun _ _ hx' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx'])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun (s' : {s' : S // s' ≠ s}) (x' : X) ↦ pX u s'.val x',
      Finset.prod_eq_one fun s' _ ↦ (tsum_fintype _).symm.trans (pX u s'.val).tsum_coe, mul_one]
  set J := causalStateJointPMF pS pU' pX' pY
  refine ⟨pU', pX', (isDetCausalEncoder_iff pX').mpr fun u' s ↦ ⟨φ' u' s, rfl⟩, fun u' s x hx ↦
    ?_, ?_, ?_⟩
  · rw [show x = φ' u' s by by_contra hne; exact hx (by simp [pX', hne])]
    dsimp only [φ']; split_ifs with h
    · exact h
    · exact hP u₀ s (x₀ s) ((pX u₀ s).mem_support_iff _ |>.mp (hx₀ s))
  · rw [causalMessageMutualInfoBits_def, causalMessageMutualInfoBits_def, ← hmap_joint,
      condMutualInfoRVBits_map]
    change condMutualInfoRVBits J (fun z ↦ z.2.1.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
      condMutualInfoRVBits J (fun z ↦ z.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ())
    rw [condMutualInfoRVBits_comm J (fun z ↦ z.2.1.1), condMutualInfoRVBits_comm J (fun z ↦
      z.2.1), condMutualInfo_eq_sub_cond, condMutualInfo_eq_sub_cond]
    have hle : condEntropyRVBits J (fun z ↦ z.2.2.2) (fun z ↦ z.2.1) ≤
        condEntropyRVBits J (fun z ↦ z.2.2.2) (fun z ↦ z.2.1.1) :=
      condEntropyRVBits_le_comp_right J (fun z ↦ z.2.2.2) (fun z ↦ z.2.1) Prod.fst
    linarith
  · rw [causalJointInputStateMutualInfoBits_def, causalJointInputStateMutualInfoBits_def, ←
      hmap_joint, condMutualInfoRVBits_map]; rfl

/-- **Kim--Sutivong--Cover (2008) deterministic causal-state amplification achievability with
slotwise input constraints**: deterministic causal block codes achieving `InCausalAmpRegion` while
satisfying `P_in` at every time slot. -/
theorem exists_detCausalStateAmp_codes_of_inCausalAmpRegion (P_in : S → X → Prop)
    (hdet : IsDetCausalEncoder pX) (hP : ∀ u s x, pX u s x ≠ 0 → P_in s x) {R Δ_a : ℝ}
    (hreg : InCausalAmpRegion pS pU pX pY R Δ_a) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
      (∀ n, (C n).IsDeterministic) ∧
      (∀ n t m k h, P_in (h ⟨t.val, Nat.lt_succ_self _⟩) ((C n).encoder t m k h)) ∧
      Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧ Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n) := by
  choose φ hφ using (isDetCausalEncoder_iff pX).mp hdet
  refine diagonalize_det_constrained_codes pS pY P_in R Δ_a fun ε hε ↦ ?_
  obtain ⟨M, hM, C, hC_enc, herr, hlim⟩ := exists_eps_detCausalAmp pS pU φ hφ pY hreg hε
  exact ⟨M, hM, C, fun n t m k h ↦ by
    obtain ⟨u, hu⟩ := hC_enc n t m k h; rw [hu]
    exact hP u _ (φ u _) (by simp [hφ u _]), herr, hlim⟩

/-- **Kim--Sutivong--Cover (2008) causal-state amplification achievability with slotwise input
constraints**: causal block codes for any single-letter causal encoder `pX` supported on `P_in`
achieving `InCausalAmpRegion` while satisfying `P_in` at every time slot. -/
theorem exists_causalStateAmp_codes_of_inCausalAmpRegion (P_in : S → X → Prop)
    (hP : ∀ u s x, pX u s x ≠ 0 → P_in s x) {R Δ_a : ℝ}
    (hreg : InCausalAmpRegion pS pU pX pY R Δ_a) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
      (∀ n t m k h, P_in (h ⟨t.val, Nat.lt_succ_self _⟩) ((C n).encoder t m k h)) ∧
      Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧ Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n) := by
  classical
  obtain ⟨pU', pX', hdet', hP', hIU, hIXS⟩ :=
    exists_detCausalEncoder_of_causalState_constraint pS pU pX pY P_in hP
  rcases (inCausalAmpRegion_iff pS pU pX pY R Δ_a).mp hreg with ⟨hR0, hΔ0, hRI, hΔH, hRΔI⟩
  obtain ⟨M, K, hM, C, _, hC_P, herr, hlim⟩ := exists_detCausalStateAmp_codes_of_inCausalAmpRegion
    pS pU' pX' pY P_in hdet' hP' ((inCausalAmpRegion_iff pS pU' pX' pY R Δ_a).mpr ⟨hR0, hΔ0,
      hRI.trans hIU, hΔH, hIXS ▸ hRΔI⟩)
  exact ⟨M, K, hM, C, hC_P, herr, hlim⟩

/-- **Kim--Sutivong--Cover (2008) deterministic causal-state amplification achievability**: when
`IsDetCausalEncoder pX`, every `(R, Δ_a)` in `InCausalAmpRegion` is deterministically achievable. -/
theorem isDetCausalStateAmpAchievable_of_inCausalAmpRegion {R Δ_a : ℝ}
    (hdet : IsDetCausalEncoder pX) (hreg : InCausalAmpRegion pS pU pX pY R Δ_a) :
    IsDetCausalStateAmpAchievable pS pY R Δ_a := by
  rcases (inCausalAmpRegion_iff pS pU pX pY R Δ_a).mp hreg with ⟨hR0, hΔ0, _, _, _⟩
  obtain ⟨M, K, hM, C, hC_det, _, herr, hlim⟩ :=
    exists_detCausalStateAmp_codes_of_inCausalAmpRegion pS pU pX pY (fun _ _ ↦ True) hdet
      (fun _ _ _ _ ↦ trivial) hreg
  exact isDetCausalStateAmpAchievable_of_eps hR0 hΔ0 fun ε hε ↦ ⟨M, K, hM, C, hC_det, herr, hlim ε
    hε⟩

/-- **Kim--Sutivong--Cover (2008) causal-state amplification achievability**: every `(R, Δ_a)` in
`InCausalAmpRegion` satisfies `IsCausalStateAmpAchievable`. -/
theorem isCausalStateAmpAchievable_of_inCausalAmpRegion {R Δ_a : ℝ}
    (hreg : InCausalAmpRegion pS pU pX pY R Δ_a) : IsCausalStateAmpAchievable pS pY R Δ_a := by
  rcases (inCausalAmpRegion_iff pS pU pX pY R Δ_a).mp hreg with ⟨hR0, hΔ0, _, _, _⟩
  obtain ⟨M, K, hM, C, _, herr, hlim⟩ := exists_causalStateAmp_codes_of_inCausalAmpRegion pS pU pX
    pY (fun _ _ ↦ True) (fun _ _ _ _ ↦ trivial) hreg
  exact isCausalStateAmpAchievable_of_eps hR0 hΔ0 fun ε hε ↦ ⟨M, K, hM, C, herr, hlim ε hε⟩
end MainAPI

/-- Concrete non-vacuity and sharpness witness on `Bool`: noiseless pipe $X = Y = U$ with uniform
binary state achieves $(1/2, 1/2)$ with $I_2(S; Y \mid U) = 0 < \Delta_a \le H_2(S) = 1$ and
$R + \Delta_a = I_2(X, S; Y) = 1$. -/
theorem exists_causalStateAmp_witness : ∃ (pS : PMF Bool) (pU : PMF Bool) (pX : Bool → Bool → PMF
    Bool) (pY : Bool → Bool → PMF Bool) (R Δ_a : ℝ), 0 < R ∧ 0 < Δ_a ∧
    causalCondStateMutualInfoBits pS pU pX pY < Δ_a ∧ Δ_a ≤ entropyRVBits pS id ∧ R + Δ_a =
    causalJointInputStateMutualInfoBits pS pU pX pY ∧ IsDetCausalEncoder pX ∧ InCausalAmpRegion pS
    pU pX pY R Δ_a ∧ IsDetCausalStateAmpAchievable pS pY R Δ_a := by
  let pS : PMF Bool := PMF.uniformFintype Bool; let pU : PMF Bool := PMF.uniformFintype Bool
  let pX : Bool → Bool → PMF Bool := fun u _ ↦ PMF.pure u
  let pY : Bool → Bool → PMF Bool := fun x _ ↦ PMF.pure x
  have hdet : IsDetCausalEncoder pX := (isDetCausalEncoder_iff pX).mpr fun u _ ↦ ⟨u, rfl⟩
  have hHS : entropyRVBits pS id = 1 := entropyRVBits_uniformFintype_bool
  have hIU : causalMessageMutualInfoBits pS pU pX pY = 1 := by
    rw [causalMessageMutualInfoBits_eq_effMutualInfoBits,
      show causalStateEffChannel pS pX pY = PMF.pure from funext fun u ↦ by
        rw [causalStateEffChannel_def]; simp [pX, pY],
      effMutualInfoBits, show effJointPMF pU PMF.pure = pU.map fun u ↦ (u, u) by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [effJointPMF_apply, PMF.map_apply, tsum_fintype],
      condMutualInfoRVBits_map, condMutualInfo_eq_sub_cond]
    change entropyRVBits pU id - condEntropyRVBits pU id id = 1
    rw [entropyRVBits_uniformFintype_bool, show condEntropyRVBits pU id id = 0 from
      condEntropyRVBits_comp_self pU id id, sub_zero]
  have hIS : causalCondStateMutualInfoBits pS pU pX pY = 0 := by
    rw [causalCondStateMutualInfoBits_eq_sum]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [show condStateOutPMF pS pX pY u = pS.map fun s ↦ (s, u) by
          ext ⟨a, b⟩; cases a <;> cases b <;> cases u <;>
            simp [condStateOutPMF_apply, PMF.map_apply, tsum_fintype, pX, pY],
      condMutualInfoRVBits_map, condMutualInfoRVBits_comm, condMutualInfo_eq_sub_cond]
    have h0 : entropyRVBits pS (fun _ : Bool ↦ u) = 0 := by
      rw [entropyRVBits_def, show (fun _ : Bool ↦ u) = Function.const Bool u from rfl,
        PMF.map_const, pmfShannonEntropyReal_pure, zero_div]
    rw [show entropyRVBits pS (Prod.snd ∘ fun s : Bool ↦ (s, u)) - condEntropyRVBits pS
        (Prod.snd ∘ fun s : Bool ↦ (s, u)) (Prod.fst ∘ fun s : Bool ↦ (s, u)) = 0 from by
      change entropyRVBits pS (fun _ : Bool ↦ u) - condEntropyRVBits pS (fun _ : Bool ↦ u) id = 0
      linarith [condEntropyRVBits_nonneg pS (fun _ : Bool ↦ u) id,
        (condEntropyRVBits_unit_right pS (fun _ : Bool ↦ u)).symm ▸
          condEntropyRVBits_le_comp_right pS (fun _ : Bool ↦ u) id (fun _ ↦ ())], mul_zero]
  have hIXS : causalJointInputStateMutualInfoBits pS pU pX pY = 1 := by
    rw [causalJointInputStateMutualInfoBits_eq_add_of_isDetCausalEncoder pS pU pX pY hdet, hIU,
      hIS, add_zero]
  have hreg : InCausalAmpRegion pS pU pX pY (1 / 2) (1 / 2) := (inCausalAmpRegion_iff pS pU pX pY
    (1 / 2) (1 / 2)).mpr ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith⟩
  exact ⟨pS, pU, pX, pY, 1 / 2, 1 / 2, by norm_num, by norm_num, by linarith, by linarith,
    by linarith, hdet, hreg, isDetCausalStateAmpAchievable_of_inCausalAmpRegion pS pU pX pY hdet
      hreg⟩
end MainTheorems

end InformationTheory

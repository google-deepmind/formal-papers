module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Typicality, Fano's Estimation Bound, and Slepian–Wolf Random Binning

Product additivity of real-valued discrete Shannon entropy, conditional entropy fiber decomposition,
Fano's estimation bound on discrete probability mass functions, conditional self-information
(`condSurprisal`), conditionally $\delta$-typical block sets (`condTypicalFinset`), Chebyshev weak
law concentration and exponential fiber cardinality bounds, and Slepian–Wolf random binning with
conditional entropy compression (Slepian and Wolf, 1973).

## Main declarations

- `InformationTheory.pmfShannonEntropyReal_pi`, `InformationTheory.pmfShannonEntropyReal_pi_const`,
  `InformationTheory.pmfShannonEntropyReal_pair_sub_snd`.
- `InformationTheory.pmfShannonEntropyReal_le_log_two_add_one_sub_mul_log_card`,
  `InformationTheory.pmfShannonEntropyReal_sub_snd_le_fano`.
- `InformationTheory.condSurprisal`, `InformationTheory.condSurprisal_def`,
  `InformationTheory.sum_condSurprisal_eq`, `InformationTheory.condTypicalFinset`,
  `InformationTheory.sum_notMem_condTypicalFinset_le`,
  `InformationTheory.card_fiber_condTypicalFinset_le`.
- `InformationTheory.exists_slepianWolf_binning`,
  `InformationTheory.exists_slepianWolf_binning_condEntropy_le`.

## References

* Laszlo Csirmaz, *Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free
  Approach*, arXiv:2607.16773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Product additivity, fiber decomposition, and Fano's discrete estimation bound -/

section FanoAndProduct

private lemma pmf_map_apply_fintype' {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    p.map f y = ∑ x : α, if f x = y then p x else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases h : f x = y <;> [simp [h]; simp [h, Ne.symm h]]

private lemma pmfShannonEntropyReal_eq_base_two {Y : Type*} [Fintype Y] (q : PMF Y) :
    pmfShannonEntropyReal q = pmfEntropyBase 2 q * Real.log (2 : ℝ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfEntropyBase_def, Nat.cast_ofNat, div_mul_cancel₀ _ hlog2, ← pmfShannonEntropyReal_def]

/-- Product additivity of real-valued discrete Shannon entropy across a finite indexed product
`PMF.pi p`. -/
theorem pmfShannonEntropyReal_pi {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) :
    pmfShannonEntropyReal (PMF.pi p) = ∑ i : ι, pmfShannonEntropyReal (p i) := by
  rw [pmfShannonEntropyReal_eq_base_two, pmfEntropyBase_pi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (pmfShannonEntropyReal_eq_base_two (p i)).symm

/-- Real-valued discrete Shannon entropy of the $n$-fold i.i.d. product `PMF.pi (fun _ : Fin n ↦ p)`
equals `n * pmfShannonEntropyReal p`. -/
@[simp] theorem pmfShannonEntropyReal_pi_const {X : Type*} [Fintype X] (n : ℕ) (p : PMF X) :
    pmfShannonEntropyReal (PMF.pi fun _ : Fin n ↦ p) = (n : ℝ) * pmfShannonEntropyReal p := by
  classical
  rw [pmfShannonEntropyReal_pi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma fiberCond_map_pair {Ω β γ : Type*} [Finite Ω]
    (p : PMF Ω) (π : Ω → β) (Z : Ω → γ) (c : γ) (hc : p.map Z c ≠ 0)
    (hc' : (p.map fun ω ↦ (π ω, Z ω)).map Prod.snd c ≠ 0) :
    ((p.fiberCond Z c hc).map π).map (fun b ↦ (b, c)) =
      (p.map fun ω ↦ (π ω, Z ω)).fiberCond Prod.snd c hc' := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  classical
  have hmap_snd : (p.map fun ω ↦ (π ω, Z ω)).map Prod.snd c = p.map Z c := by
    rw [PMF.map_comp]; rfl
  ext ⟨b, c'⟩
  rw [PMF.map_comp, pmf_map_apply_fintype', PMF.fiberCond_apply, hmap_snd]
  simp only [Function.comp_apply, Prod.mk.injEq]
  by_cases hcc : c' = c
  · subst hcc
    have hmem : (b, c') ∈ Prod.snd ⁻¹' ({c'} : Set γ) := rfl
    rw [Set.indicator_of_mem hmem, pmf_map_apply_fintype', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [PMF.fiberCond_apply]
    by_cases hZ : Z ω = c' <;> by_cases hπ : π ω = b <;> simp [hZ, hπ]
  · have hlhs : (∑ x : Ω, if π x = b ∧ c = c' then p.fiberCond Z c hc x else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hcc]
    have hnmem : (b, c') ∉ Prod.snd ⁻¹' ({c} : Set γ) := hcc
    rw [hlhs, Set.indicator_of_notMem hnmem, zero_mul]

/-- Fiber decomposition of conditional discrete Shannon entropy: for any finite sample space `Ω`,
`p : PMF Ω`, and projections `π : Ω → β` and `Z : Ω → γ`, the entropy difference
`H(π(ω), Z(ω)) - H(Z(ω))` equals the `p.map Z`-weighted average of the fiber entropies
`H((p.fiberCond Z c hc).map π)`. -/
theorem pmfShannonEntropyReal_pair_sub_snd {Ω β γ : Type*} [Finite Ω] [Fintype β] [Fintype γ]
    (p : PMF Ω) (π : Ω → β) (Z : Ω → γ) :
    pmfShannonEntropyReal (p.map fun ω ↦ (π ω, Z ω)) - pmfShannonEntropyReal (p.map Z) =
      ∑ c : γ, if hc : p.map Z c ≠ 0 then
        (p.map Z c).toReal * pmfShannonEntropyReal ((p.fiberCond Z c hc).map π)
      else 0 := by
  classical
  have hmap_snd : (p.map fun ω ↦ (π ω, Z ω)).map Prod.snd = p.map Z := by
    rw [PMF.map_comp]; rfl
  have hgrp := pmfShannonEntropyReal_grouping (p.map fun ω ↦ (π ω, Z ω)) Prod.snd
  have hsum_eq :
      (∑ c : γ, if hc' : (p.map fun ω ↦ (π ω, Z ω)).map Prod.snd c ≠ 0 then
        ((p.map fun ω ↦ (π ω, Z ω)).map Prod.snd c).toReal *
          pmfShannonEntropyReal ((p.map fun ω ↦ (π ω, Z ω)).fiberCond Prod.snd c hc')
      else 0) =
      ∑ c : γ, if hc : p.map Z c ≠ 0 then
        (p.map Z c).toReal * pmfShannonEntropyReal ((p.fiberCond Z c hc).map π)
      else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : p.map Z c = 0
    · have hc' : (p.map fun ω ↦ (π ω, Z ω)).map Prod.snd c = 0 := hmap_snd ▸ hc
      simp [hc, hc']
    · have hc' : (p.map fun ω ↦ (π ω, Z ω)).map Prod.snd c ≠ 0 := hmap_snd ▸ hc
      rw [dite_eq_left hc', dite_eq_left hc, hmap_snd, ← fiberCond_map_pair p π Z c hc hc',
        pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
  rw [hsum_eq, hmap_snd] at hgrp
  linarith

/-- Pointwise Fano entropy bound on a finite alphabet `α`: for any `q : PMF α` and reference symbol
`a₀ : α`, `H(q) ≤ log 2 + (1 - q(a₀)) log |α|`. -/
theorem pmfShannonEntropyReal_le_log_two_add_one_sub_mul_log_card {α : Type*} [Fintype α]
    (q : PMF α) (a₀ : α) :
    pmfShannonEntropyReal q ≤
      Real.log 2 + (1 - (q a₀).toReal) * Real.log (Fintype.card α) := by
  classical
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  by_cases hq1 : q a₀ = 1
  · have hq_pure : q = PMF.pure a₀ := by
      have hsupp := (q.apply_eq_one_iff a₀).mp hq1
      ext x
      by_cases hx : x = a₀
      · subst hx; simp [hq1]
      · simp [(q.apply_eq_zero_iff x).mpr (by simp [hsupp, hx]), PMF.pure_apply, hx]
    rw [hq_pure, pmfShannonEntropyReal_pure, PMF.pure_apply_self, ENNReal.toReal_one, sub_self,
      zero_mul, add_zero]
    exact hlog2
  · have hqa_le : q a₀ ≤ 1 := q.coe_le_one a₀
    have hqa_lt : q a₀ < 1 := lt_of_le_of_ne hqa_le hq1
    have hrem_ne_zero : 1 - q a₀ ≠ 0 := (tsub_pos_iff_lt.mpr hqa_lt).ne'
    have hrem_ne_top : 1 - q a₀ ≠ ⊤ := by simp
    have hsum_erase : (∑ x ∈ Finset.univ.erase a₀, q x) = 1 - q a₀ := by
      have htot : q a₀ + ∑ x ∈ Finset.univ.erase a₀, q x = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        exact q.tsum_coe.symm ▸ (tsum_fintype q).symm
      exact ENNReal.eq_sub_of_add_eq (q.apply_ne_top a₀) (add_comm (q a₀) _ ▸ htot)
    let w : α → ℝ≥0∞ := fun x ↦ if x = a₀ then 0 else q x * (1 - q a₀)⁻¹
    have hw_sum : ∑ x : α, w x = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hw0 : w a₀ = 0 := ite_eq_left rfl
      have hw_er : (∑ x ∈ Finset.univ.erase a₀, w x) =
          (∑ x ∈ Finset.univ.erase a₀, q x) * (1 - q a₀)⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
      rw [hw0, zero_add, hw_er, hsum_erase, ENNReal.mul_inv_cancel hrem_ne_zero hrem_ne_top]
    let q' : PMF α := PMF.ofFintype w hw_sum
    have hqa_r_le : (q a₀).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hqa_le
    let e : ℝ≥0 := (1 - q a₀).toNNReal
    let e' : ℝ≥0 := (q a₀).toNNReal
    have hcoe_e : (e : ℝ≥0∞) = 1 - q a₀ := ENNReal.coe_toNNReal hrem_ne_top
    have hcoe_e' : (e' : ℝ≥0∞) = q a₀ := ENNReal.coe_toNNReal (q.apply_ne_top a₀)
    have he_r : (e : ℝ) = 1 - (q a₀).toReal := by
      change (1 - q a₀).toReal = 1 - (q a₀).toReal
      rw [ENNReal.toReal_sub_of_le hqa_le ENNReal.one_ne_top, ENNReal.toReal_one]
    have he'_r : (e' : ℝ) = (q a₀).toReal := rfl
    have he : e + e' = 1 := by ext; simp only [NNReal.coe_add, NNReal.coe_one, he_r, he'_r]; ring
    have hq_mix : q = q'.mix he (PMF.pure a₀) := by
      ext x
      rw [PMF.mix_apply, hcoe_e, hcoe_e']
      change q x = (1 - q a₀) * w x + q a₀ * PMF.pure a₀ x
      by_cases hx : x = a₀
      · subst hx; simp [w]
      · simp only [w, hx, ↓reduceIte, PMF.pure_apply, mul_zero, add_zero]
        rw [mul_comm (1 - q a₀), mul_assoc, ENNReal.inv_mul_cancel hrem_ne_zero hrem_ne_top,
          mul_one]
    have hmix := pmfShannonEntropyReal_mix_le_add_binEntropy he q' (PMF.pure a₀)
    rw [← hq_mix, pmfShannonEntropyReal_pure, mul_zero, add_zero] at hmix
    have hcard := pmfShannonEntropyReal_le_log_card q'
    have hbin : Real.binEntropy (e : ℝ) ≤ Real.log 2 := Real.binEntropy_le_log_two
    have hmul := mul_le_mul_of_nonneg_left hcard (sub_nonneg.mpr hqa_r_le)
    rw [he_r] at hmix hbin
    linarith

/-- **Fano's inequality on discrete probability mass functions**: for any joint distribution
`r : PMF (α × β)` on finite alphabets (with `Nonempty α`) and any estimator `d : β → α`,
`H(U, V) - H(V) ≤ log 2 + P(U ≠ d(V)) log |α|`. -/
theorem pmfShannonEntropyReal_sub_snd_le_fano {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] (r : PMF (α × β)) (d : β → α) :
    pmfShannonEntropyReal r - pmfShannonEntropyReal (r.map Prod.snd) ≤
      Real.log 2 +
        (∑ z : α × β, if z.1 ≠ d z.2 then (r z).toReal else 0) * Real.log (Fintype.card α) := by
  classical
  have hmap_id : r.map (fun z : α × β ↦ (z.1, z.2)) = r := PMF.map_id r
  have hgrp := pmfShannonEntropyReal_pair_sub_snd r Prod.fst Prod.snd
  rw [hmap_id] at hgrp
  rw [hgrp]
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hcard_nn : 0 ≤ Real.log (Fintype.card α : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hterm : ∀ b : β,
      (if hb : r.map Prod.snd b ≠ 0 then
        (r.map Prod.snd b).toReal *
          pmfShannonEntropyReal ((r.fiberCond Prod.snd b hb).map Prod.fst)
      else 0) ≤
        (r.map Prod.snd b).toReal * Real.log 2 +
          (∑ a : α, if a ≠ d b then (r (a, b)).toReal else 0) * Real.log (Fintype.card α) :=
    fun b ↦ by
      have hb_sum : (r.map Prod.snd b).toReal = ∑ a : α, (r (a, b)).toReal := by
        have heq : r.map Prod.snd b = ∑ a : α, r (a, b) := by
          rw [pmf_map_apply_fintype', Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single b] <;> simp +contextual
        rw [heq, ENNReal.toReal_sum fun a _ ↦ r.apply_ne_top (a, b)]
      by_cases hb : r.map Prod.snd b = 0
      · rw [dite_eq_right (not_not.mpr hb)]
        refine add_nonneg (mul_nonneg ENNReal.toReal_nonneg hlog2_nn)
          (mul_nonneg (Finset.sum_nonneg fun a _ ↦ ?_) hcard_nn)
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · rw [dite_eq_left hb]
        have hfano := pmfShannonEntropyReal_le_log_two_add_one_sub_mul_log_card
          ((r.fiberCond Prod.snd b hb).map Prod.fst) (d b)
        have hval : (((r.fiberCond Prod.snd b hb).map Prod.fst) (d b)).toReal =
            (r (d b, b)).toReal * ((r.map Prod.snd b).toReal)⁻¹ := by
          have heq : ((r.fiberCond Prod.snd b hb).map Prod.fst) (d b) =
              r (d b, b) * (r.map Prod.snd b)⁻¹ := by
            rw [pmf_map_apply_fintype', Fintype.sum_prod_type, Finset.sum_eq_single (d b)]
            · simp only [↓reduceIte]; rw [Finset.sum_eq_single b]
              · simp [PMF.fiberCond_apply]
              · intro b' _ hb'; simp [PMF.fiberCond_apply, hb']
              · simp
            · intro a _ ha; simp [ha]
            · simp
          rw [heq, ENNReal.toReal_mul, ENNReal.toReal_inv]
        have hb_pos : 0 < (r.map Prod.snd b).toReal :=
          ENNReal.toReal_pos hb ((r.map Prod.snd).apply_ne_top b)
        have herr_b : (r.map Prod.snd b).toReal *
            (1 - (((r.fiberCond Prod.snd b hb).map Prod.fst) (d b)).toReal) =
            ∑ a : α, if a ≠ d b then (r (a, b)).toReal else 0 := by
          rw [hval, mul_sub, mul_one, mul_comm (r (d b, b)).toReal, ← mul_assoc,
            mul_inv_cancel₀ hb_pos.ne', one_mul, hb_sum,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (d b)), add_sub_cancel_left]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (d b)), ite_eq_right (not_not.mpr rfl),
            add_zero]
          exact Finset.sum_congr rfl fun a ha ↦ (ite_eq_left (Finset.ne_of_mem_erase ha)).symm
        have hmul := mul_le_mul_of_nonneg_left hfano hb_pos.le
        have hmul_eq : (r.map Prod.snd b).toReal *
            (Real.log 2 +
              (1 - (((r.fiberCond Prod.snd b hb).map Prod.fst) (d b)).toReal) *
                Real.log (Fintype.card α)) =
            (r.map Prod.snd b).toReal * Real.log 2 +
              ((r.map Prod.snd b).toReal *
                (1 - (((r.fiberCond Prod.snd b hb).map Prod.fst) (d b)).toReal)) *
                Real.log (Fintype.card α) := by ring
        rw [hmul_eq, herr_b] at hmul
        exact hmul
  calc
    (∑ b : β, if hb : r.map Prod.snd b ≠ 0 then
        (r.map Prod.snd b).toReal *
          pmfShannonEntropyReal ((r.fiberCond Prod.snd b hb).map Prod.fst)
      else 0)
      ≤ ∑ b : β, ((r.map Prod.snd b).toReal * Real.log 2 +
          (∑ a : α, if a ≠ d b then (r (a, b)).toReal else 0) * Real.log (Fintype.card α)) :=
        Finset.sum_le_sum fun b _ ↦ hterm b
    _ = Real.log 2 +
          (∑ z : α × β, if z.1 ≠ d z.2 then (r z).toReal else 0) * Real.log (Fintype.card α) := by
        have hsum_err :
            (∑ b : β, ∑ a : α, if a ≠ d b then (r (a, b)).toReal else 0) =
              ∑ z : α × β, if z.1 ≠ d z.2 then (r z).toReal else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, (r.map Prod.snd).sum_toReal_eq_one, one_mul,
          ← Finset.sum_mul, hsum_err]

end FanoAndProduct

/-! ### Conditional self-information, typicality, and Slepian–Wolf random binning -/

section SlepianWolfBinning

/-- Conditional self-information $-\log(q(u, v) / q_V(v))$ of a pair `z = (u, v)` under a joint
distribution `q : PMF (U × V)` (vanishing when `(q z).toReal = 0`). -/
def condSurprisal {U V : Type*} (q : PMF (U × V)) (z : U × V) : ℝ :=
  if (q z).toReal = 0 then 0 else -Real.log ((q z).toReal / (q.map Prod.snd z.2).toReal)

/-- Definitional unfolding of `condSurprisal`. -/
lemma condSurprisal_def {U V : Type*} (q : PMF (U × V)) (z : U × V) :
    condSurprisal q z =
      if (q z).toReal = 0 then 0 else -Real.log ((q z).toReal / (q.map Prod.snd z.2).toReal) :=
  rfl

private lemma snd_toReal_eq_sum {U V : Type*} [Fintype U] [Finite V] (q : PMF (U × V)) (v : V) :
    (q.map Prod.snd v).toReal = ∑ u : U, (q (u, v)).toReal := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have heq : q.map Prod.snd v = ∑ u : U, q (u, v) := by
    rw [pmf_map_apply_fintype', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single v] <;> simp +contextual
  rw [heq, ENNReal.toReal_sum fun u _ ↦ q.apply_ne_top (u, v)]

/-- The expectation of `condSurprisal q` under `q : PMF (U × V)` equals the conditional Shannon
entropy `H(U, V) - H(V)`. -/
theorem sum_condSurprisal_eq {U V : Type*} [Fintype U] [Fintype V] (q : PMF (U × V)) :
    (∑ z : U × V, (q z).toReal * condSurprisal q z) =
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) := by
  have hsnd_ent : pmfShannonEntropyReal (q.map Prod.snd) =
      ∑ z : U × V, -(q z).toReal * Real.log (q.map Prod.snd z.2).toReal := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    set L : ℝ := Real.log (q.map Prod.snd v).toReal
    calc
      Real.negMulLog (q.map Prod.snd v).toReal = -(q.map Prod.snd v).toReal * L := rfl
      _ = -(∑ u : U, (q (u, v)).toReal) * L := by rw [snd_toReal_eq_sum q v]
      _ = ∑ u : U, -(q (u, v)).toReal * L := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [pmfShannonEntropyReal_def, hsnd_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
  dsimp only [condSurprisal]
  by_cases hqz : (q (u, v)).toReal = 0
  · simp [hqz]
  · have hqz_pos : 0 < (q (u, v)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqz)
    have hv_ge : (q (u, v)).toReal ≤ (q.map Prod.snd v).toReal := by
      rw [snd_toReal_eq_sum q v]
      exact Finset.single_le_sum (f := fun u' : U ↦ (q (u', v)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u)
    have hv_ne : (q.map Prod.snd v).toReal ≠ 0 := (hqz_pos.trans_le hv_ge).ne'
    rw [ite_eq_right hqz, Real.log_div hqz hv_ne, Real.negMulLog]; ring

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι) (a : α)
    (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.val = rest k := by simp [eqv, k.property]
  change (μ (eqv (a, rest) k.val)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ) (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {n : ℕ} (μ : PMF α) {m m' : Fin n}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin n ↦ α)).symm
  let j₀ : {j : Fin n // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin n // j ≠ m} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin n // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin n // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal * G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal μ j₀ b rest2]; ring
    simp_rw [hs2, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The upper conditionally $\delta$-typical block set of `n` i.i.d. draws from `q : PMF (U × V)`:
blocks `w : Fin n → U × V` of positive probability whose empirical conditional surprisal satisfies
`∑ t, condSurprisal q (w t) ≤ n * (H(U, V) - H(V) + δ)`. -/
def condTypicalFinset {U V : Type*} [Fintype U] [Fintype V] (n : ℕ) (q : PMF (U × V))
    (δ : ℝ) : Finset (Fin n → U × V) :=
  Finset.univ.filter fun w ↦
    0 < (PMF.pi (fun _ : Fin n ↦ q) w).toReal ∧
      (∑ t : Fin n, condSurprisal q (w t)) ≤
        (n : ℝ) * (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)

/-- Chebyshev bound on the probability mass of blocks outside `condTypicalFinset n q δ`:
`P(w ∉ condTypicalFinset n q δ) ≤ Var_q(condSurprisal q) / (n * δ^2)`. -/
theorem sum_notMem_condTypicalFinset_le {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (q : PMF (U × V)) {δ : ℝ} (hδ : 0 < δ) :
    (∑ w : Fin n → U × V,
      if w ∉ condTypicalFinset n q δ then (PMF.pi (fun _ : Fin n ↦ q) w).toReal else 0) ≤
      (∑ z : U × V,
        (q z).toReal *
          (condSurprisal q z -
            (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd))) ^ 2) /
        ((n : ℝ) * δ ^ 2) := by
  set α : ℝ := pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)
  let g : U × V → ℝ := fun z ↦ condSurprisal q z - α
  have hg_mean : ∑ z : U × V, (q z).toReal * g z = 0 := by
    simp only [g, mul_sub]
    rw [Finset.sum_sub_distrib, sum_condSurprisal_eq q, ← Finset.sum_mul, q.sum_toReal_eq_one,
      one_mul, sub_self]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnd_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  let S_bad : Finset (Fin n → U × V) := Finset.univ.filter (· ∉ condTypicalFinset n q δ)
  have hterm : ∀ w ∈ S_bad,
      ((n : ℝ) * δ) ^ 2 * (PMF.pi (fun _ : Fin n ↦ q) w).toReal ≤
        (PMF.pi (fun _ : Fin n ↦ q) w).toReal * (∑ t : Fin n, g (w t)) ^ 2 := fun w hw ↦ by
    by_cases hw0 : (PMF.pi (fun _ : Fin n ↦ q) w).toReal = 0
    · rw [hw0, mul_zero, zero_mul]
    · have hw_pos : 0 < (PMF.pi (fun _ : Fin n ↦ q) w).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw0)
      have hnot : ¬ ((∑ t : Fin n, condSurprisal q (w t)) ≤ (n : ℝ) * (α + δ)) := fun hle ↦ by
        have hmem : w ∈ condTypicalFinset n q δ := by
          simp only [condTypicalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hw_pos, hle⟩
        exact (Finset.mem_filter.mp hw).2 hmem
      have hsum_g :
          (∑ t : Fin n, g (w t)) = (∑ t : Fin n, condSurprisal q (w t)) - (n : ℝ) * α := by
        dsimp only [g]
        simp [Finset.sum_sub_distrib]
      have hlt : (n : ℝ) * δ < ∑ t : Fin n, g (w t) := by linarith [lt_of_not_ge hnot]
      have hsq : ((n : ℝ) * δ) ^ 2 ≤ (∑ t : Fin n, g (w t)) ^ 2 :=
        pow_le_pow_left₀ hnd_pos.le hlt.le 2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq hw_pos.le
  have hsum_eq :
      (∑ w : Fin n → U × V,
        if w ∉ condTypicalFinset n q δ then (PMF.pi (fun _ : Fin n ↦ q) w).toReal else 0) =
        ∑ w ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ q) w).toReal := by
    dsimp only [S_bad]
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have hsum_le :
      ((n : ℝ) * δ) ^ 2 *
          (∑ w ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ q) w).toReal) ≤
        (n : ℝ) * ∑ z : U × V, (q z).toReal * (g z) ^ 2 := by
    rw [Finset.mul_sum, ← sum_pi_centered_sq n q hg_mean]
    exact (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_univ_sum_of_nonneg fun w ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
  have hrew : ((n : ℝ) * δ) ^ 2 * (∑ w ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ q) w).toReal) =
      (n : ℝ) * ((∑ w ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ q) w).toReal) * ((n : ℝ) * δ ^ 2)) := by
    ring
  rw [hrew] at hsum_le
  exact (mul_le_mul_iff_of_pos_left hn_pos).mp hsum_le

/-- Exponential upper bound on every conditional fiber of `condTypicalFinset n q δ`: for each
`v : Fin n → V`, the number of `u : Fin n → U` with `(fun t ↦ (u t, v t)) ∈ condTypicalFinset n q δ`
is at most `exp(n * (H(U, V) - H(V) + δ))`. -/
theorem card_fiber_condTypicalFinset_le {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (n : ℕ) (q : PMF (U × V)) (δ : ℝ) (v : Fin n → V) :
    (((Finset.univ.filter fun u : Fin n → U ↦
        (fun t ↦ (u t, v t)) ∈ condTypicalFinset n q δ)).card : ℝ) ≤
      Real.exp
        ((n : ℝ) * (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)) := by
  set α : ℝ := pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)
  set F : Finset (Fin n → U) :=
    Finset.univ.filter fun u : Fin n → U ↦ (fun t ↦ (u t, v t)) ∈ condTypicalFinset n q δ
  by_cases hF : F.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hF
    have hw₀ : (fun t ↦ (u₀ t, v t)) ∈ condTypicalFinset n q δ := (Finset.mem_filter.mp hu₀).2
    have hprod₀_pos : 0 < ∏ t : Fin n, (q (u₀ t, v t)).toReal := by
      dsimp only [condTypicalFinset] at hw₀
      have hp := (Finset.mem_filter.mp hw₀).2.1
      rwa [PMF.pi_apply, ENNReal.toReal_prod] at hp
    have hv_t_pos : ∀ t : Fin n, 0 < (q.map Prod.snd (v t)).toReal := fun t ↦ by
      have hut_pos : 0 < (q (u₀ t, v t)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg
          (Ne.symm fun h0 ↦ hprod₀_pos.ne' (Finset.prod_eq_zero (Finset.mem_univ t) h0))
      refine hut_pos.trans_le ?_
      rw [snd_toReal_eq_sum q (v t)]
      exact Finset.single_le_sum (f := fun u' : U ↦ (q (u', v t)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (u₀ t))
    have hv_prod_pos : 0 < ∏ t : Fin n, (q.map Prod.snd (v t)).toReal :=
      Finset.prod_pos fun t _ ↦ hv_t_pos t
    have hlower : ∀ u ∈ F,
        Real.exp (-((n : ℝ) * (α + δ))) * (∏ t : Fin n, (q.map Prod.snd (v t)).toReal) ≤
          ∏ t : Fin n, (q (u t, v t)).toReal := fun u hu ↦ by
      have hwu : (fun t ↦ (u t, v t)) ∈ condTypicalFinset n q δ := (Finset.mem_filter.mp hu).2
      dsimp only [condTypicalFinset] at hwu
      obtain ⟨hu_pos_pi, hu_sum⟩ := (Finset.mem_filter.mp hwu).2
      change (∑ t : Fin n, condSurprisal q (u t, v t)) ≤ (n : ℝ) * (α + δ) at hu_sum
      have hu_prod_pos : 0 < ∏ t : Fin n, (q (u t, v t)).toReal := by
        rwa [PMF.pi_apply, ENNReal.toReal_prod] at hu_pos_pi
      have hut_pos : ∀ t : Fin n, 0 < (q (u t, v t)).toReal := fun t ↦
        lt_of_le_of_ne ENNReal.toReal_nonneg
          (Ne.symm fun h0 ↦ hu_prod_pos.ne' (Finset.prod_eq_zero (Finset.mem_univ t) h0))
      have hsurp_sum :
          (∑ t : Fin n, condSurprisal q (u t, v t)) =
            -Real.log ((∏ t : Fin n, (q (u t, v t)).toReal) /
              (∏ t : Fin n, (q.map Prod.snd (v t)).toReal)) := by
        have hterm : ∀ t : Fin n,
            condSurprisal q (u t, v t) =
              -(Real.log (q (u t, v t)).toReal - Real.log (q.map Prod.snd (v t)).toReal) :=
          fun t ↦ by
            dsimp only [condSurprisal]
            rw [ite_eq_right (hut_pos t).ne', Real.log_div (hut_pos t).ne' (hv_t_pos t).ne']
        simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
          ← Real.log_prod (fun t _ ↦ (hut_pos t).ne'), ← Real.log_prod (fun t _ ↦ (hv_t_pos t).ne'),
          Real.log_div hu_prod_pos.ne' hv_prod_pos.ne']
      rw [hsurp_sum] at hu_sum
      have hexp := Real.exp_le_exp.mpr (neg_le.mp hu_sum)
      rw [Real.exp_log (div_pos hu_prod_pos hv_prod_pos), le_div_iff₀ hv_prod_pos] at hexp
      exact hexp
    have hsum_F :
        (F.card : ℝ) * (Real.exp (-((n : ℝ) * (α + δ))) *
            (∏ t : Fin n, (q.map Prod.snd (v t)).toReal)) ≤
          ∏ t : Fin n, (q.map Prod.snd (v t)).toReal := by
      calc
        (F.card : ℝ) * (Real.exp (-((n : ℝ) * (α + δ))) *
            (∏ t : Fin n, (q.map Prod.snd (v t)).toReal))
          = ∑ _ ∈ F, Real.exp (-((n : ℝ) * (α + δ))) *
              (∏ t : Fin n, (q.map Prod.snd (v t)).toReal) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ F, ∏ t : Fin n, (q (u t, v t)).toReal := Finset.sum_le_sum hlower
        _ ≤ ∑ u : Fin n → U, ∏ t : Fin n, (q (u t, v t)).toReal :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        _ = ∏ t : Fin n, ∑ u_t : U, (q (u_t, v t)).toReal :=
              (Fintype.prod_sum fun (t : Fin n) (u_t : U) ↦ (q (u_t, v t)).toReal).symm
        _ = ∏ t : Fin n, (q.map Prod.snd (v t)).toReal :=
              Finset.prod_congr rfl fun t _ ↦ (snd_toReal_eq_sum q (v t)).symm
    have hle1 : (F.card : ℝ) * Real.exp (-((n : ℝ) * (α + δ))) ≤ 1 := by
      nlinarith [hv_prod_pos]
    have hmul := mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg ((n : ℝ) * (α + δ)))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
    exact Real.exp_nonneg _

private lemma card_filter_apply_eq {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    {u u' : α} (hne : u' ≠ u) :
    ((Finset.univ.filter fun φ : α → Fin M ↦ φ u' = φ u).card : ℝ) * (M : ℝ) =
      (Fintype.card (α → Fin M) : ℝ) := by
  let eqv : (α → Fin M) ≃ (Fin M × ({x : α // x ≠ u'} → Fin M)) :=
    Equiv.piSplitAt u' (fun _ ↦ Fin M)
  have hcard_tot : Fintype.card (α → Fin M) = M * Fintype.card ({x : α // x ≠ u'} → Fin M) := by
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin]
  let ι : ({x : α // x ≠ u'} → Fin M) → (α → Fin M) :=
    fun rest ↦ eqv.symm (rest ⟨u, hne.symm⟩, rest)
  have hbij : Finset.univ.image ι = Finset.univ.filter fun φ : α → Fin M ↦ φ u' = φ u := by
    ext φ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun hφ ↦ ⟨(eqv φ).2, ?_⟩⟩
    · rintro ⟨rest, rfl⟩
      simp [ι, eqv, hne.symm]
    · apply eqv.injective
      ext1
      · dsimp only [ι]
        simp [eqv, hφ.symm]
      · simp [ι]
  have hinj : Function.Injective ι := fun r₁ r₂ h ↦
    (Prod.mk.inj (eqv.symm.injective h)).2
  have hcard_filt : (Finset.univ.filter fun φ : α → Fin M ↦ φ u' = φ u).card =
      Fintype.card ({x : α // x ≠ u'} → Fin M) := by
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hcard_filt, hcard_tot, Nat.cast_mul, mul_comm]

/-- **Slepian–Wolf non-asymptotic random binning theorem** (Slepian and Wolf, 1973):
for any joint distribution `q : PMF (U × V)` on finite alphabets (with `Nonempty U`), block length
`n ≥ 1`, bin count `M ≥ 1`, and typicality slack `δ > 0`, there exist a deterministic bin encoder
`φ : (Fin n → U) → Fin M` and side-information decoder `d : ((Fin n → V) × Fin M) → (Fin n → U)`
whose block decoding error probability under `q^{\otimes n}` is at most
`Var_q(condSurprisal q) / (n * δ^2) + exp(n * (H(U, V) - H(V) + δ)) / M`. -/
theorem exists_slepianWolf_binning {U V : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype V] {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (q : PMF (U × V)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : (Fin n → U) → Fin M) (d : ((Fin n → V) × Fin M) → (Fin n → U)),
      (∑ w : Fin n → U × V,
        if (fun t ↦ (w t).1) ≠ d (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0) ≤
        (∑ z : U × V,
          (q z).toReal *
            (condSurprisal q z -
              (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd))) ^ 2) /
          ((n : ℝ) * δ ^ 2) +
          Real.exp ((n : ℝ) *
            (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)) /
            (M : ℝ) := by
  classical
  set α : ℝ := pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)
  let F : (Fin n → V) → Finset (Fin n → U) := fun v ↦
    Finset.univ.filter fun u : Fin n → U ↦ (fun t ↦ (u t, v t)) ∈ condTypicalFinset n q δ
  let u_def : Fin n → U := fun _ ↦ Classical.arbitrary U
  let dec : ((Fin n → U) → Fin M) → ((Fin n → V) × Fin M) → (Fin n → U) :=
    fun φ vb ↦ if h : ∃ u ∈ F vb.1, φ u = vb.2 then h.choose else u_def
  let err : ((Fin n → U) → Fin M) → ℝ := fun φ ↦
    ∑ w : Fin n → U × V,
      if (fun t ↦ (w t).1) ≠ dec φ (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) then
        (PMF.pi (fun _ : Fin n ↦ q) w).toReal
      else 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let NΦ : ℝ := (Fintype.card ((Fin n → U) → Fin M) : ℝ)
  have hNΦ_pos : 0 < NΦ := Nat.cast_pos.mpr Fintype.card_pos
  have hdec_err : ∀ (φ : (Fin n → U) → Fin M) (w : Fin n → U × V),
      w ∈ condTypicalFinset n q δ →
      (fun t ↦ (w t).1) ≠ dec φ (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) →
      ∃ u' ∈ (F (fun t ↦ (w t).2)).erase (fun t ↦ (w t).1),
        φ u' = φ (fun t ↦ (w t).1) := fun φ w hw hne_dec ↦ by
    let u₀ : Fin n → U := fun t ↦ (w t).1
    let v₀ : Fin n → V := fun t ↦ (w t).2
    have hu₀F : u₀ ∈ F v₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hw⟩
    have hex : ∃ u ∈ F v₀, φ u = φ u₀ := ⟨u₀, hu₀F, rfl⟩
    have hdec_eq : dec φ (v₀, φ u₀) = hex.choose := dite_eq_left hex
    rw [hdec_eq] at hne_dec
    obtain ⟨hch_mem, hch_φ⟩ := hex.choose_spec
    exact ⟨hex.choose, Finset.mem_erase.mpr ⟨hne_dec.symm, hch_mem⟩, hch_φ⟩
  have hcount_typ : ∀ w ∈ condTypicalFinset n q δ,
      ((Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦
          (fun t ↦ (w t).1) ≠ dec φ (fun t ↦ (w t).2, φ (fun t ↦ (w t).1))).card : ℝ) ≤
        NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)) := fun w hw ↦ by
    let u₀ : Fin n → U := fun t ↦ (w t).1
    let v₀ : Fin n → V := fun t ↦ (w t).2
    have hsub :
        (Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦ u₀ ≠ dec φ (v₀, φ u₀)) ⊆
          ((F v₀).erase u₀).biUnion fun u' ↦
            Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦ φ u' = φ u₀ := fun φ hφ ↦ by
      obtain ⟨u', hu', hφu'⟩ := hdec_err φ w hw (Finset.mem_filter.mp hφ).2
      exact Finset.mem_biUnion.mpr ⟨u', hu', Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφu'⟩⟩
    have hcard_nat :
        ((Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦ u₀ ≠ dec φ (v₀, φ u₀)).card : ℝ) ≤
          ∑ u' ∈ (F v₀).erase u₀,
            ((Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦ φ u' = φ u₀).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hpair_eq : ∀ u' ∈ (F v₀).erase u₀,
        ((Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦ φ u' = φ u₀).card : ℝ) =
          NΦ / (M : ℝ) := fun u' hu' ↦ by
      rw [eq_div_iff hM_pos.ne']
      exact card_filter_apply_eq (Finset.ne_of_mem_erase hu')
    have herase_le : (((F v₀).erase u₀).card : ℝ) ≤ ((F v₀).card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hfib : ((F v₀).card : ℝ) ≤ Real.exp ((n : ℝ) * (α + δ)) := by
      convert card_fiber_condTypicalFinset_le n q δ v₀
    calc
      ((Finset.univ.filter fun φ : (Fin n → U) → Fin M ↦ u₀ ≠ dec φ (v₀, φ u₀)).card : ℝ)
        ≤ ∑ u' ∈ (F v₀).erase u₀, NΦ / (M : ℝ) :=
            hcard_nat.trans (Finset.sum_congr rfl hpair_eq).le
      _ = (((F v₀).erase u₀).card : ℝ) * (NΦ / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((F v₀).card : ℝ) * (NΦ / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right herase_le (div_nonneg hNΦ_pos.le hM_pos.le)
      _ ≤ Real.exp ((n : ℝ) * (α + δ)) * (NΦ / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hfib (div_nonneg hNΦ_pos.le hM_pos.le)
      _ = NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)) := by ring
  let p_nt : ℝ :=
    ∑ w : Fin n → U × V,
      if w ∉ condTypicalFinset n q δ then (PMF.pi (fun _ : Fin n ↦ q) w).toReal else 0
  have hsum_err :
      (∑ φ : (Fin n → U) → Fin M, err φ) ≤
        NΦ * (p_nt + Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)) := by
    dsimp only [err]
    rw [Finset.sum_comm]
    have hinner : ∀ w : Fin n → U × V,
        (∑ φ : (Fin n → U) → Fin M,
          if (fun t ↦ (w t).1) ≠ dec φ (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) then
            (PMF.pi (fun _ : Fin n ↦ q) w).toReal
          else 0) ≤
          if w ∈ condTypicalFinset n q δ then
            (PMF.pi (fun _ : Fin n ↦ q) w).toReal *
              (NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)))
          else (PMF.pi (fun _ : Fin n ↦ q) w).toReal * NΦ := fun w ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      by_cases hw : w ∈ condTypicalFinset n q δ
      · rw [ite_eq_left hw]
        exact mul_le_mul_of_nonneg_left (hcount_typ w hw) ENNReal.toReal_nonneg
      · rw [ite_eq_right hw]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        dsimp only [NΦ]
        exact_mod_cast Finset.card_le_univ _
    calc
      (∑ w : Fin n → U × V, ∑ φ : (Fin n → U) → Fin M,
          if (fun t ↦ (w t).1) ≠ dec φ (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) then
            (PMF.pi (fun _ : Fin n ↦ q) w).toReal
          else 0)
        ≤ ∑ w : Fin n → U × V,
            if w ∈ condTypicalFinset n q δ then
              (PMF.pi (fun _ : Fin n ↦ q) w).toReal *
                (NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)))
            else (PMF.pi (fun _ : Fin n ↦ q) w).toReal * NΦ :=
            Finset.sum_le_sum fun w _ ↦ hinner w
      _ = (∑ w : Fin n → U × V,
            if w ∈ condTypicalFinset n q δ then
              (PMF.pi (fun _ : Fin n ↦ q) w).toReal *
                (NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)))
            else 0) +
          (∑ w : Fin n → U × V,
            if w ∉ condTypicalFinset n q δ then
              (PMF.pi (fun _ : Fin n ↦ q) w).toReal * NΦ
            else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hw : w ∈ condTypicalFinset n q δ <;> simp [hw]
      _ ≤ 1 * (NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ))) + p_nt * NΦ := by
            have h1 :
                (∑ w : Fin n → U × V,
                  if w ∈ condTypicalFinset n q δ then
                    (PMF.pi (fun _ : Fin n ↦ q) w).toReal *
                      (NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)))
                  else 0) ≤
                  (∑ w : Fin n → U × V, (PMF.pi (fun _ : Fin n ↦ q) w).toReal) *
                    (NΦ * (Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun w _ ↦ ?_
              by_cases hw : w ∈ condTypicalFinset n q δ
              · rw [ite_eq_left hw]
              · rw [ite_eq_right hw]
                exact mul_nonneg ENNReal.toReal_nonneg
                  (mul_nonneg hNΦ_pos.le (div_nonneg (Real.exp_nonneg _) hM_pos.le))
            have h2 :
                (∑ w : Fin n → U × V,
                  if w ∉ condTypicalFinset n q δ then
                    (PMF.pi (fun _ : Fin n ↦ q) w).toReal * NΦ
                  else 0) = p_nt * NΦ := by
              dsimp only [p_nt]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
            rw [(PMF.pi (fun _ : Fin n ↦ q)).sum_toReal_eq_one] at h1
            linarith
      _ = NΦ * (p_nt + Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)) := by ring
  let B : ℝ :=
    (∑ z : U × V, (q z).toReal * (condSurprisal q z - α) ^ 2) / ((n : ℝ) * δ ^ 2) +
      Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ)
  have hnt_le : p_nt ≤
      (∑ z : U × V, (q z).toReal * (condSurprisal q z - α) ^ 2) / ((n : ℝ) * δ ^ 2) := by
    convert sum_notMem_condTypicalFinset_le hn q hδ
  have hsum_cheb :
      (∑ φ ∈ (Finset.univ : Finset ((Fin n → U) → Fin M)), err φ) ≤
        ∑ _ ∈ (Finset.univ : Finset ((Fin n → U) → Fin M)), B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hB : p_nt + Real.exp ((n : ℝ) * (α + δ)) / (M : ℝ) ≤ B := by dsimp only [B]; linarith
    exact hsum_err.trans (mul_le_mul_of_nonneg_left hB hNΦ_pos.le)
  obtain ⟨φ, _, hφ_le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_cheb
  exact ⟨φ, dec φ, hφ_le⟩

private lemma sum_ite_map_toReal {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    (q₀ : PMF Ω) (ψ : Ω → γ) (P : γ → Prop) [DecidablePred P] :
    (∑ z : γ, if P z then (q₀.map ψ z).toReal else 0) =
      ∑ ω : Ω, if P (ψ ω) then (q₀ ω).toReal else 0 := by
  classical
  have hz : ∀ z : γ, (if P z then (q₀.map ψ z).toReal else 0) =
      ∑ ω : Ω, if ψ ω = z ∧ P z then (q₀ ω).toReal else 0 := fun z ↦ by
    by_cases hP : P z
    · rw [ite_eq_left hP, pmf_map_apply_fintype',
        ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> [exact q₀.apply_ne_top ω; simp]]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hω : ψ ω = z <;> simp [hω, hP]
    · simp [hP]
  simp_rw [hz]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (ψ ω)] <;> [simp; (intro z _ hne; simp [Ne.symm hne]); simp]

/-- **Slepian–Wolf conditional entropy compression bound**:
combining `exists_slepianWolf_binning` with Fano's inequality
(`pmfShannonEntropyReal_sub_snd_le_fano`), there exists a deterministic bin encoder
`φ : (Fin n → U) → Fin M` such that the residual conditional entropy
`H(U^n | V^n, φ(U^n)) = n H(U, V) - H(V^n, φ(U^n))` is bounded above by
`log 2 + p_err_bound * (n * log |U|)`. -/
theorem exists_slepianWolf_binning_condEntropy_le {U V : Type*} [Fintype U] [Nonempty U]
    [Fintype V] {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (q : PMF (U × V)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : (Fin n → U) → Fin M,
      (n : ℝ) * pmfShannonEntropyReal q -
          pmfShannonEntropyReal
            ((PMF.pi fun _ : Fin n ↦ q).map fun w ↦
              (fun t ↦ (w t).2, φ (fun t ↦ (w t).1))) ≤
        Real.log 2 +
          ((∑ z : U × V,
            (q z).toReal *
              (condSurprisal q z -
                (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd))) ^ 2) /
            ((n : ℝ) * δ ^ 2) +
            Real.exp ((n : ℝ) *
              (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)) /
              (M : ℝ)) *
            ((n : ℝ) * Real.log (Fintype.card U)) := by
  classical
  obtain ⟨φ, d, herr⟩ := exists_slepianWolf_binning hn hM q hδ
  refine ⟨φ, ?_⟩
  let q_n : PMF (Fin n → U × V) := PMF.pi fun _ : Fin n ↦ q
  let ψ : (Fin n → U × V) → (Fin n → U) × ((Fin n → V) × Fin M) :=
    fun w ↦ (fun t ↦ (w t).1, (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)))
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' := (Prod.mk.inj h2).1
    ext t
    · exact congrFun h1 t
    · exact congrFun h2' t
  let r : PMF ((Fin n → U) × ((Fin n → V) × Fin M)) := q_n.map ψ
  have hr_ent : pmfShannonEntropyReal r = (n : ℝ) * pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_map_of_injective q_n hψ_inj, pmfShannonEntropyReal_pi_const]
  have hr_snd : r.map Prod.snd =
      q_n.map (fun w ↦ (fun t ↦ (w t).2, φ (fun t ↦ (w t).1))) := by
    dsimp only [r, ψ]; rw [PMF.map_comp]; rfl
  have hfano := pmfShannonEntropyReal_sub_snd_le_fano r d
  have herr_eq :
      (∑ z : (Fin n → U) × ((Fin n → V) × Fin M), if z.1 ≠ d z.2 then (r z).toReal else 0) =
        ∑ w : Fin n → U × V,
          if (fun t ↦ (w t).1) ≠ d (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) then
            (q_n w).toReal
          else 0 :=
    sum_ite_map_toReal q_n ψ (fun z ↦ z.1 ≠ d z.2)
  have hcard : Real.log (Fintype.card (Fin n → U) : ℝ) =
      (n : ℝ) * Real.log (Fintype.card U : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog_nn : 0 ≤ (n : ℝ) * Real.log (Fintype.card U : ℝ) :=
    mul_nonneg hn_nn (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
  rw [hr_ent, hr_snd, herr_eq, hcard] at hfano
  have hmul := mul_le_mul_of_nonneg_right herr hlog_nn
  dsimp only [q_n] at hfano
  linarith

end SlepianWolfBinning

end InformationTheory

end

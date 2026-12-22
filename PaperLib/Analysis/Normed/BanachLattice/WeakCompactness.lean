module

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Bidual Order-Ideal Property and Weak Compactness of Order Intervals

This module establishes the weak compactness of order intervals in real Banach lattices with
order-continuous norm (Meyer-Nieberg Theorem 2.4.2 / Wnuk Theorem 1.12), proved via principal band
projections (`PaperLib.Analysis.Normed.BanachLattice.BandProjection`) and a direct proof that
`E` embeds as an order ideal in its continuous bidual:

1. **Bidual order-ideal property**:
   - `exists_eq_inclusionInDoubleDual_of_nonneg_le_of_hasOrderContinuousNorm`: if `E` is a real
     Banach lattice with `HasOrderContinuousNorm E`, `0 ≤ u`, and
     `Φ : StrongDual ℝ (StrongDual ℝ E)` satisfies `0 ≤ Φ f ≤ f u` for all positive
     `f : StrongDual ℝ E`, then `Φ = J x` for some `x ∈ Set.Icc 0 u`.
2. **Weak compactness and weak sequential compactness of order intervals**:
   - `isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm`
   - `isSeqCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm`
   - `exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm`
3. **Dominated weak sequential compactness**:
   - `exists_subseq_weakTendsto_of_nonneg_le_tendsto_of_hasOrderContinuousNorm`: if
     `0 ≤ x_n ≤ y_n` and `y_n → y₀` in norm in a real Banach lattice with order-continuous norm,
     then `(x_n)` has a subsequence converging weakly to some `x₀ ∈ Set.Icc 0 y₀`.

## Main declarations

- `exists_eq_inclusionInDoubleDual_of_nonneg_le_of_hasOrderContinuousNorm`
- `isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm`
- `isSeqCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm`
- `exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm`
- `exists_subseq_weakTendsto_of_nonneg_le_tendsto_of_hasOrderContinuousNorm`
-/

public section

open BanachLattice Bornology Filter Metric Set Topology

section WeakCompactnessOfOrderIntervals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-! ### Internal Bidual Positivity and Hahn Decomposition on Principal Bands -/

section BidualHahnHelpers

/-- If `f₀` is strictly positive on `(0, v]`, `|Ψ f| ≤ f v` for all positive `f`, and
`Ψ (f₀ ∘ P_e) ≥ 0` for all components `e` of `v`, then `Ψ (f₁ ∘ P_v) ≥ 0` for ALL positive `f₁`. -/
private lemma bidual_nonneg_of_strictPos_carrier [HasOrderContinuousNorm E]
    {v : E} (hv : 0 ≤ v) {f₀ : StrongDual ℝ E}
    (hf₀ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f₀ x)
    (hf₀_strict : ∀ ⦃w : E⦄, 0 ≤ w → w ≤ v → f₀ w = 0 → w = 0)
    {Ψ : StrongDual ℝ (StrongDual ℝ E)}
    (hΨ_bound : ∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) → |Ψ f| ≤ f v)
    (hΨ_comp : ∀ ⦃e : E⦄ (he : IsComponent v e), 0 ≤ Ψ (f₀.comp (principalBandProj he.1)))
    {f₁ : StrongDual ℝ E} (hf₁ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f₁ x) :
    0 ≤ Ψ (f₁.comp (principalBandProj hv)) := by
  have hdom : ∀ g : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ g x) →
      (∀ ⦃x : E⦄, 0 ≤ x → g x ≤ f₀ x) → 0 ≤ Ψ (g.comp (principalBandProj hv)) :=
    fun g hg hgf₀ ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (f₀ v / ε)
      let m : ℕ := N + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      choose c hc hge_c hle_c using fun k : ℕ ↦
        exists_carrier_spectral_split (g := g) (f₀ := f₀) hv ((k : ℝ) / (m : ℝ))
      obtain ⟨q, hq, _, hq_le_c, hq_le_vc, hP_total⟩ :=
        exists_slice_partition hv (Nat.succ_pos N) hc
      have hq_bounds : ∀ k < m, ∀ ⦃x : E⦄, 0 ≤ x → x ≤ q k →
          ((k : ℝ) / (m : ℝ)) * f₀ x ≤ g x ∧
            g x ≤ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * f₀ x := by
        intro k hkm x hx0 hxq
        refine ⟨?_, ?_⟩
        · rcases eq_or_ne k 0 with rfl | hk0
          · simp [hg hx0]
          · exact hge_c k hx0 (hxq.trans (hq_le_c k hkm hk0))
        · by_cases hkm1 : k + 1 < m
          · exact hle_c (k + 1) hx0 (hxq.trans (hq_le_vc k hkm1))
          · have hkeq : k + 1 = m := by omega
            rw [hkeq, div_self hm_pos.ne', one_mul]; exact hgf₀ hx0
      have hP_bounds : ∀ k < m, ∀ ⦃x : E⦄, 0 ≤ x →
          ((k : ℝ) / (m : ℝ)) * f₀ (principalBandProj (hq k).1 x) ≤
            g (principalBandProj (hq k).1 x) ∧
          g (principalBandProj (hq k).1 x) ≤
            (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * f₀ (principalBandProj (hq k).1 x) := by
        intro k hkm x hx0
        have hlim := tendsto_principalBandProj_of_nonneg (hq k).1 hx0
        have hstep : ∀ n : ℕ, ((k : ℝ) / (m : ℝ)) * f₀ (x ⊓ n • q k) ≤ g (x ⊓ n • q k) ∧
            g (x ⊓ n • q k) ≤ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * f₀ (x ⊓ n • q k) := fun n ↦ by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [inf_eq_right.mpr hx0]
          · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            let y : E := (n : ℝ)⁻¹ • (x ⊓ n • q k)
            have hy0 : 0 ≤ y := smul_nonneg (inv_nonneg.mpr hn_pos.le)
              (le_inf hx0 (nsmul_nonneg (hq k).1 n))
            have hyq : y ≤ q k := by
              have h1 : x ⊓ n • q k ≤ (n : ℝ) • q k := by
                rw [Nat.cast_smul_eq_nsmul]; exact inf_le_right
              simpa [y, hn_pos.ne'] using smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
            have hby := hq_bounds k hkm hy0 hyq
            have hf_sc : f₀ (x ⊓ n • q k) = (n : ℝ) * f₀ y := by
              dsimp [y]; rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hn_pos.ne']
            have hg_sc : g (x ⊓ n • q k) = (n : ℝ) * g y := by
              dsimp [y]; rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hn_pos.ne']
            rw [hf_sc, hg_sc]
            exact ⟨by nlinarith [hby.1], by nlinarith [hby.2]⟩
        exact ⟨le_of_tendsto_of_tendsto (((f₀.continuous.tendsto _).comp hlim).const_mul _)
            ((g.continuous.tendsto _).comp hlim) (Filter.Eventually.of_forall fun n ↦ (hstep n).1),
          le_of_tendsto_of_tendsto ((g.continuous.tendsto _).comp hlim)
            (((f₀.continuous.tendsto _).comp hlim).const_mul _)
            (Filter.Eventually.of_forall fun n ↦ (hstep n).2)⟩
      have hPtot := hP_total (fun k ↦ (hq k).1)
      let s : StrongDual ℝ E :=
        ∑ k ∈ Finset.range m, ((k : ℝ) / (m : ℝ)) • (f₀.comp (principalBandProj (hq k).1))
      let diff : StrongDual ℝ E := g.comp (principalBandProj hv) - s
      have hdiff_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ diff x := fun x hx ↦ by
        change 0 ≤ g (principalBandProj hv x) - s x
        rw [hPtot, FunLike.coe_sum, Finset.sum_apply, map_sum]
        simp only [s, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          smul_eq_mul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg fun k hk ↦
          sub_nonneg.mpr (hP_bounds k (Finset.mem_range.mp hk) hx).1
      have hdiff_le : diff v ≤ (1 / (m : ℝ)) * f₀ v := by
        change g (principalBandProj hv v) - s v ≤ _
        rw [hPtot, FunLike.coe_sum, Finset.sum_apply, map_sum]
        simp only [s, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          smul_eq_mul]
        rw [← Finset.sum_sub_distrib]
        calc ∑ k ∈ Finset.range m,
                (g (principalBandProj (hq k).1 v) -
                  (k : ℝ) / (m : ℝ) * f₀ (principalBandProj (hq k).1 v))
            ≤ ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * f₀ (principalBandProj (hq k).1 v) :=
              Finset.sum_le_sum fun k hk ↦ by
                have h2 := (hP_bounds k (Finset.mem_range.mp hk) hv).2
                push_cast at h2
                have h3 : (((k : ℝ) + 1) / (m : ℝ)) * f₀ (principalBandProj (hq k).1 v) -
                    ((k : ℝ) / (m : ℝ)) * f₀ (principalBandProj (hq k).1 v) =
                    (1 / (m : ℝ)) * f₀ (principalBandProj (hq k).1 v) := by ring
                linarith
          _ = (1 / (m : ℝ)) * f₀ (∑ k ∈ Finset.range m, principalBandProj (hq k).1 v) := by
              rw [← Finset.mul_sum, map_sum]
          _ = (1 / (m : ℝ)) * f₀ v := by
              rw [← Finset.sum_apply v (Finset.range m)
                  (fun k ↦ (principalBandProj (hq k).1 : E → E)),
                ← FunLike.coe_sum, ← hPtot, principalBandProj_self hv]
      have hΨs : 0 ≤ Ψ s := by
        dsimp [s]; rw [map_sum]
        exact Finset.sum_nonneg fun k _ ↦ by
          rw [map_smul, smul_eq_mul]; exact mul_nonneg (by positivity) (hΨ_comp (hq k))
      have hΨdiff : |Ψ diff| ≤ (1 / (m : ℝ)) * f₀ v :=
        (hΨ_bound diff hdiff_nonneg).trans hdiff_le
      have hΨ_eq : Ψ (g.comp (principalBandProj hv)) = Ψ s + Ψ diff := by
        dsimp [diff]; rw [map_sub]; ring
      have heps : (1 / (m : ℝ)) * f₀ v ≤ ε := by
        rw [one_div, inv_mul_le_iff₀ hm_pos]
        have h1 : f₀ v < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have h2 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ N
        nlinarith [hf₀ hv]
      linarith [(abs_le.mp hΨdiff).1]
  let trunc : ℕ → StrongDual ℝ E := fun n ↦ f₁ - dualPosPart (f₁ - (n : ℝ) • f₀)
  have htrunc_le_f₁ : ∀ n ⦃x : E⦄, 0 ≤ x → trunc n x ≤ f₁ x := fun n x hx ↦ by
    change f₁ x - dualPosPart (f₁ - (n : ℝ) • f₀) x ≤ f₁ x
    linarith [dualPosPart_nonneg (f₁ - (n : ℝ) • f₀) hx]
  have htrunc_le_nf₀ : ∀ n ⦃x : E⦄, 0 ≤ x → trunc n x ≤ (n : ℝ) * f₀ x := fun n x hx ↦ by
    have h1 := apply_le_dualPosPart (f₁ - (n : ℝ) • f₀) hx
    change f₁ x - (n : ℝ) * f₀ x ≤ dualPosPart (f₁ - (n : ℝ) • f₀) x at h1
    change f₁ x - dualPosPart (f₁ - (n : ℝ) • f₀) x ≤ (n : ℝ) * f₀ x; linarith
  have htrunc_nonneg : ∀ n ⦃x : E⦄, 0 ≤ x → 0 ≤ trunc n x := fun n x hx ↦ by
    change 0 ≤ f₁ x - dualPosPart (f₁ - (n : ℝ) • f₀) x
    have hle := dualPosPart_mono (f := f₁ - (n : ℝ) • f₀) (g := f₁)
      (fun y hy ↦ by
        change f₁ y - (n : ℝ) * f₀ y ≤ f₁ y
        nlinarith [hf₀ hy, Nat.cast_nonneg (α := ℝ) n]) hx
    rw [dualPosPart_eq_self_of_nonneg hf₁ hx] at hle; linarith
  have htrunc_mono : ∀ m n, m ≤ n → ∀ ⦃x : E⦄, 0 ≤ x → trunc m x ≤ trunc n x :=
    fun m n hmn x hx ↦ by
      have hle := dualPosPart_mono (f := f₁ - (n : ℝ) • f₀) (g := f₁ - (m : ℝ) • f₀)
        (fun y hy ↦ by
          change f₁ y - (n : ℝ) * f₀ y ≤ f₁ y - (m : ℝ) * f₀ y
          have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
          nlinarith [hf₀ hy]) hx
      change f₁ x - dualPosPart (f₁ - (m : ℝ) • f₀) x ≤
        f₁ x - dualPosPart (f₁ - (n : ℝ) • f₀) x; linarith
  have hΨ_trunc : ∀ n : ℕ, 0 ≤ Ψ ((trunc n).comp (principalBandProj hv)) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : trunc 0 = 0 := by
        ext x
        have hpos : ∀ ⦃y : E⦄, 0 ≤ y → trunc 0 y = 0 := fun y hy ↦
          le_antisymm (by simpa using htrunc_le_nf₀ 0 hy) (htrunc_nonneg 0 hy)
        rw [← posPart_sub_negPart x, map_sub, hpos (posPart_nonneg x), hpos (negPart_nonneg x),
          sub_self, zero_apply]
      rw [h0, ContinuousLinearMap.zero_comp, map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hscaled := hdom ((n : ℝ)⁻¹ • trunc n)
        (fun x hx ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (htrunc_nonneg n hx))
        (fun x hx ↦ by
          change (n : ℝ)⁻¹ * trunc n x ≤ f₀ x
          rw [inv_mul_le_iff₀ hn_pos]; exact htrunc_le_nf₀ n hx)
      have hcomp : ((n : ℝ)⁻¹ • trunc n).comp (principalBandProj hv) =
          (n : ℝ)⁻¹ • ((trunc n).comp (principalBandProj hv)) := by ext x; simp
      rw [hcomp, map_smul, smul_eq_mul] at hscaled
      exact nonneg_of_mul_nonneg_right hscaled (inv_pos.mpr hn_pos)
  let S : Set (StrongDual ℝ E) := range trunc
  have hSne : S.Nonempty := range_nonempty trunc
  have hSnonneg : ∀ φ ∈ S, ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x := by
    rintro _ ⟨n, rfl⟩ x hx; exact htrunc_nonneg n hx
  have hSdir : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, (∀ ⦃x : E⦄, 0 ≤ x → φ x ≤ χ x) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → ψ x ≤ χ x := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨trunc (max m n), ⟨max m n, rfl⟩,
      htrunc_mono m (max m n) (le_max_left m n), htrunc_mono n (max m n) (le_max_right m n)⟩
  have hSbdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖f₁‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f₁) fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hp0 := htrunc_nonneg n (posPart_nonneg x)
    have hn0 := htrunc_nonneg n (negPart_nonneg x)
    have htx : trunc n x = trunc n x⁺ - trunc n x⁻ := by rw [← map_sub, posPart_sub_negPart]
    calc |trunc n x| ≤ trunc n x⁺ + trunc n x⁻ := by rw [htx, abs_le]; constructor <;> linarith
      _ = trunc n |x| := by rw [← map_add, posPart_add_negPart]
      _ ≤ f₁ |x| := htrunc_le_f₁ n (abs_nonneg x)
      _ ≤ ‖f₁ |x|‖ := Real.le_norm_self _
      _ ≤ ‖f₁‖ * ‖|x|‖ := f₁.le_opNorm |x|
      _ = ‖f₁‖ * ‖x‖ := by rw [norm_abs_eq_norm]
  have hbdd_eval : ∀ u : E, BddAbove ((fun φ : StrongDual ℝ E ↦ φ u) '' S) := fun u ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSbdd
    refine ⟨max C 0 * ‖u‖, ?_⟩
    rintro _ ⟨φ, hφS, rfl⟩
    exact (Real.le_norm_self (φ u)).trans ((φ.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hC φ hφS).trans (le_max_left C 0)) (norm_nonneg u)))
  let h : StrongDual ℝ E := StrongDual.directedSup hSne hSnonneg hSdir hSbdd
  let d : StrongDual ℝ E := f₁ - h
  have hd_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ d x := fun x hx ↦ by
    change 0 ≤ f₁ x - h x
    rw [StrongDual.directedSup_apply_of_nonneg hSne hSnonneg hSdir hSbdd hx]
    have hle : sSup ((fun φ : StrongDual ℝ E ↦ φ x) '' S) ≤ f₁ x :=
      csSup_le (hSne.image _) fun _ ⟨_, ⟨n, rfl⟩, hr⟩ ↦ hr ▸ htrunc_le_f₁ n hx
    linarith
  let r : StrongDual ℝ E := d - dualPosPart (d - f₀)
  have hr_le_d : ∀ ⦃x : E⦄, 0 ≤ x → r x ≤ d x := fun x hx ↦ by
    change d x - dualPosPart (d - f₀) x ≤ d x; linarith [dualPosPart_nonneg (d - f₀) hx]
  have hr_le_f₀ : ∀ ⦃x : E⦄, 0 ≤ x → r x ≤ f₀ x := fun x hx ↦ by
    have h1 := apply_le_dualPosPart (d - f₀) hx
    change d x - f₀ x ≤ dualPosPart (d - f₀) x at h1
    change d x - dualPosPart (d - f₀) x ≤ f₀ x; linarith
  have hr_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ r x := fun x hx ↦ by
    change 0 ≤ d x - dualPosPart (d - f₀) x
    have hle := dualPosPart_mono (f := d - f₀) (g := d)
      (fun y hy ↦ by change d y - f₀ y ≤ d y; linarith [hf₀ hy]) hx
    rw [dualPosPart_eq_self_of_nonneg hd_nonneg hx] at hle; linarith
  have htrunc_step : ∀ n : ℕ, trunc n v + r v ≤ trunc (n + 1) v := fun n ↦ by
    have hle_pos : dualPosPart (f₁ - ((n + 1 : ℕ) : ℝ) • f₀) v ≤ f₁ v - trunc n v - r v := by
      rw [dualPosPart_apply_of_nonneg _ hv]
      refine csSup_le ⟨0, 0, le_rfl, hv, by simp⟩ ?_
      rintro _ ⟨y, hy0, hyv, rfl⟩
      have h1 : f₁ y - ((n + 1 : ℕ) : ℝ) * f₀ y ≤ f₁ y - trunc n y - r y := by
        have h2 := htrunc_le_nf₀ n hy0; have h3 := hr_le_f₀ hy0; push_cast; linarith
      have hrem_nonneg : 0 ≤ (f₁ - trunc n - r) (v - y) := by
        change 0 ≤ f₁ (v - y) - trunc n (v - y) - r (v - y)
        have hvy := sub_nonneg.mpr hyv
        have htn' : trunc n (v - y) ≤ h (v - y) := by
          rw [StrongDual.directedSup_apply_of_nonneg hSne hSnonneg hSdir hSbdd hvy]
          exact le_csSup (hbdd_eval (v - y)) ⟨trunc n, ⟨n, rfl⟩, rfl⟩
        have hdh : h (v - y) + d (v - y) = f₁ (v - y) := by
          change h (v - y) + (f₁ (v - y) - h (v - y)) = _; ring
        linarith [hr_le_d hvy]
      have hsplit_rem : (f₁ - trunc n - r) (v - y) =
          (f₁ v - trunc n v - r v) - (f₁ y - trunc n y - r y) := by simp [map_sub]
      change f₁ y - ((n + 1 : ℕ) : ℝ) * f₀ y ≤ _; linarith
    change trunc n v + r v ≤ f₁ v - dualPosPart (f₁ - ((n + 1 : ℕ) : ℝ) • f₀) v; linarith
  have hrv : r v = 0 := by
    refine le_antisymm ?_ (hr_nonneg hv)
    have h1 : sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) ≤
        sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) - r v := by
      refine csSup_le (hSne.image _) ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have h2 : trunc (n + 1) v ≤ sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) :=
        le_csSup (hbdd_eval v) ⟨trunc (n + 1), ⟨n + 1, rfl⟩, rfl⟩
      linarith [htrunc_step n]
    linarith
  have hdv_eq : d v = 0 := by
    refine dual_eq_zero_on_carrier_of_inf_eq_zero hv hf₀ hd_nonneg hf₀_strict fun ε hε ↦ ?_
    have hdp_eq : dualPosPart (d - f₀) v = d v := by
      have : r v = d v - dualPosPart (d - f₀) v := rfl; linarith
    have hlt : d v - ε < sSup {t : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ v ∧ t = (d - f₀) y} := by
      rw [← dualPosPart_apply_of_nonneg (d - f₀) hv, hdp_eq]; linarith
    have hne : ({t : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ v ∧ t = (d - f₀) y}).Nonempty :=
      ⟨0, 0, le_rfl, hv, by simp⟩
    obtain ⟨_, ⟨y, hy0, hyv, rfl⟩, hygt⟩ := exists_lt_of_lt_csSup hne hlt
    refine ⟨y, hy0, hyv, ?_⟩
    change d v - ε < d y - f₀ y at hygt; rw [map_sub]; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hhv : h v = f₁ v := by have : d v = f₁ v - h v := rfl; linarith
  have hlt : f₁ v - ε < sSup ((fun φ : StrongDual ℝ E ↦ φ v) '' S) := by
    rw [← StrongDual.directedSup_apply_of_nonneg hSne hSnonneg hSdir hSbdd hv, hhv]; linarith
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hngt⟩ := exists_lt_of_lt_csSup (hSne.image _) hlt
  let rem : StrongDual ℝ E := (f₁ - trunc n).comp (principalBandProj hv)
  have hrem_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ rem x := fun x hx ↦ by
    change 0 ≤ f₁ (principalBandProj hv x) - trunc n (principalBandProj hv x)
    linarith [htrunc_le_f₁ n (principalBandProj_nonneg hv hx)]
  have hΨ_rem : |Ψ rem| ≤ f₁ v - trunc n v := by
    have hrem_v : rem v = f₁ v - trunc n v := by
      change f₁ (principalBandProj hv v) - trunc n (principalBandProj hv v) = _
      rw [principalBandProj_self hv]
    rw [← hrem_v]; exact hΨ_bound rem hrem_nonneg
  have hΨ_split : Ψ (f₁.comp (principalBandProj hv)) =
      Ψ ((trunc n).comp (principalBandProj hv)) + Ψ rem := by
    have hcomp : f₁.comp (principalBandProj hv) = (trunc n).comp (principalBandProj hv) + rem := by
      ext x; simp [rem]
    rw [hcomp, map_add]
  linarith [hΨ_trunc n, (abs_le.mp hΨ_rem).1]

/-- Hahn decomposition of `Ψ` on components of `u`: for `|Ψ f| ≤ M * f u` on positive `f`, there
exists a component `e₀` of `u` such that `Ψ (f ∘ P_{e₀}) ≥ 0` and `Ψ (f ∘ P_{u - e₀}) ≤ 0` for all
positive `f`. -/
private lemma exists_hahn_component_bidual [hOC : HasOrderContinuousNorm E]
    {u : E} (hu : 0 ≤ u) {Ψ : StrongDual ℝ (StrongDual ℝ E)} {M : ℝ} (hM : 0 ≤ M)
    (hΨ_bound : ∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) → |Ψ f| ≤ M * f u) :
    ∃ e₀ : E, ∃ he₀ : IsComponent u e₀,
      (∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) →
        0 ≤ Ψ (f.comp (principalBandProj he₀.1))) ∧
      (∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) →
        Ψ (f.comp (principalBandProj (sub_nonneg.mpr he₀.2.1))) ≤ 0) := by
  let PosComp (e : E) : Prop :=
    ∃ he : IsComponent u e,
      ∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) →
        0 ≤ Ψ (f.comp (principalBandProj he.1))
  let C : Set E := {e : E | PosComp e}
  have hCne : C.Nonempty := ⟨0, isComponent_zero hu, fun f _ ↦ by
    rw [principalBandProj_eq_zero_of_eq_zero le_rfl rfl, ContinuousLinearMap.comp_zero, map_zero]⟩
  have hCnonneg : ∀ e ∈ C, 0 ≤ e := fun _ ⟨he, _⟩ ↦ he.1
  have hCdir : DirectedOn (· ≤ ·) C := by
    intro e₁ ⟨he₁, hΨ₁⟩ e₂ ⟨he₂, hΨ₂⟩
    let d₂ : E := e₂ - e₁ ⊓ e₂
    have hd₂ : IsComponent u d₂ := (he₁.inf_comp he₂).sub_of_le he₂ inf_le_right
    have hd₂_le_e₂ : d₂ ≤ e₂ := sub_le_self e₂ (le_inf he₁.1 he₂.1)
    have hdisj : e₁ ⊓ d₂ = 0 := by
      refine le_antisymm ?_ (le_inf he₁.1 hd₂.1)
      calc e₁ ⊓ (e₂ - e₁ ⊓ e₂) ≤ e₁ ⊓ (u - e₁) := by
            refine inf_le_inf_left e₁ ?_
            rw [sub_inf, sub_self]
            exact sup_le (sub_le_sub_right he₂.2.1 e₁) (sub_nonneg.mpr he₁.2.1)
        _ = 0 := he₁.2.2
    have hsum : e₁ + d₂ = e₁ ⊔ e₂ := by
      dsimp [d₂]
      rw [← add_sub_assoc, ← inf_add_sup e₁ e₂, add_sub_cancel_left]
    have hsup := he₁.sup_comp he₂
    refine ⟨e₁ ⊔ e₂, ⟨hsup, fun f hf ↦ ?_⟩, le_sup_left, le_sup_right⟩
    have hPadd : principalBandProj hsup.1 = principalBandProj he₁.1 + principalBandProj hd₂.1 := by
      have h1 := principalBandProj_add_of_inf_eq_zero he₁.1 hd₂.1 hdisj
      have hcast : principalBandProj (add_nonneg he₁.1 hd₂.1) = principalBandProj hsup.1 := by
        congr 1
      exact hcast ▸ h1
    rw [hPadd, ContinuousLinearMap.comp_add, map_add]
    have hcomp2 : f.comp (principalBandProj hd₂.1) =
        (f.comp (principalBandProj hd₂.1)).comp (principalBandProj he₂.1) := by
      rw [ContinuousLinearMap.comp_assoc, principalBandProj_comp_of_le hd₂.1 he₂.1 hd₂_le_e₂]
    exact add_nonneg (hΨ₁ f hf)
      (hcomp2 ▸ hΨ₂ (f.comp (principalBandProj hd₂.1))
        (fun x hx ↦ hf (principalBandProj_nonneg hd₂.1 hx)))
  obtain ⟨e₀, he₀lim⟩ := hOC.exists_tendsto hCne hCnonneg hCdir ⟨u, fun _ ⟨he, _⟩ ↦ he.2.1⟩
  have : Nonempty C := hCne.to_subtype
  have : IsDirectedOrder C := ⟨fun a b ↦ by
    obtain ⟨c, hc, hac, hbc⟩ := hCdir a.val a.property b.val b.property; exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have he₀lub : IsLUB C e₀ := by
    have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : C → E)) (fun _ _ h ↦ h) he₀lim
    rwa [Subtype.range_coe] at h1
  have he₀ : IsComponent u e₀ := by
    refine ⟨ge_of_tendsto' he₀lim fun a ↦ a.property.1.1, le_of_tendsto' he₀lim fun a ↦
        a.property.1.2.1, ?_⟩
    have hlim_inf : Tendsto (fun a : C ↦ (a : E) ⊓ (u - (a : E))) atTop (𝓝 (e₀ ⊓ (u - e₀))) :=
      Tendsto.inf_nhds he₀lim (tendsto_const_nhds.sub he₀lim)
    exact tendsto_nhds_unique hlim_inf (tendsto_const_nhds.congr fun a ↦ a.property.1.2.2.symm)
  have he₀pos : ∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) →
      0 ≤ Ψ (f.comp (principalBandProj he₀.1)) := fun f hf ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim_norm : Tendsto (fun a : C ↦ ‖e₀ - (a : E)‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := e₀)).sub he₀lim).norm
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hlim_norm) (ε / (M * ‖f‖ + 1)) (div_pos hε (by positivity)))
    have hdist : ‖e₀ - (a : E)‖ < ε / (M * ‖f‖ + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using ha a le_rfl
    have hrem : IsComponent u (e₀ - (a : E)) := a.property.1.sub_of_le he₀ (he₀lub.1 a.property)
    have hPadd : principalBandProj he₀.1 =
        principalBandProj a.property.1.1 + principalBandProj hrem.1 := by
      have h1 := principalBandProj_add_of_inf_eq_zero a.property.1.1 hrem.1
        (a.property.1.disj_sub he₀.2.1 (he₀lub.1 a.property))
      have hcast : principalBandProj (add_nonneg a.property.1.1 hrem.1) =
          principalBandProj he₀.1 := by
        congr 1; exact add_sub_cancel (a : E) e₀
      exact hcast ▸ h1
    rw [hPadd, ContinuousLinearMap.comp_add, map_add]
    have h2 : |Ψ (f.comp (principalBandProj hrem.1))| ≤ M * f (e₀ - (a : E)) := by
      have hb := hΨ_bound (f.comp (principalBandProj hrem.1))
        (fun x hx ↦ hf (principalBandProj_nonneg hrem.1 hx))
      rwa [ContinuousLinearMap.comp_apply, principalBandProj_apply_of_isComponent hrem] at hb
    have h3 : M * f (e₀ - (a : E)) ≤ ε := by
      have hf_le : f (e₀ - (a : E)) ≤ ‖f‖ * ‖e₀ - (a : E)‖ :=
        (Real.le_norm_self _).trans (f.le_opNorm _)
      have hmul : M * f (e₀ - (a : E)) ≤ (M * ‖f‖ + 1) * ‖e₀ - (a : E)‖ := by
        have := mul_le_mul_of_nonneg_left hf_le hM
        nlinarith [norm_nonneg (e₀ - (a : E))]
      exact hmul.trans (((lt_div_iff₀' (by positivity : (0 : ℝ) < M * ‖f‖ + 1)).mp hdist).le)
    linarith [a.property.2 f hf, (abs_le.mp h2).1]
  refine ⟨e₀, he₀, he₀pos, fun f₀ hf₀ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  let v₀ : E := u - e₀
  have hv₀ : IsComponent u v₀ := he₀.sub_self_comp hu
  obtain ⟨c₀, hc₀, hf₀rem, hf₀strict⟩ := exists_carrier_component hv₀.1 f₀ hf₀
  have hc₀_u : IsComponent u c₀ := hv₀.trans hc₀
  have hΨc₀_pos : 0 < Ψ (f₀.comp (principalBandProj hc₀.1)) := by
    have hsplit := principalBandProj_split_of_isComponent hv₀.1 hc₀
    have hzero : f₀.comp (principalBandProj (sub_nonneg.mpr hc₀.2.1)) = 0 :=
      dual_comp_principalBandProj_eq_zero_of_apply_eq_zero (sub_nonneg.mpr hc₀.2.1) hf₀ hf₀rem
    have hgt' : 0 < Ψ (f₀.comp (principalBandProj hv₀.1)) := hgt
    rw [hsplit, ContinuousLinearMap.comp_add, hzero, add_zero] at hgt'
    exact hgt'
  let ν : ∀ (e : E), 0 ≤ e → ℝ := fun e he ↦ Ψ (f₀.comp (principalBandProj he))
  have hν_abs : ∀ ⦃e : E⦄ (he : IsComponent c₀ e), |ν e he.1| ≤ M * f₀ e := fun e he ↦ by
    dsimp [ν]
    have hb := hΨ_bound (f₀.comp (principalBandProj he.1))
      (fun x hx ↦ hf₀ (principalBandProj_nonneg he.1 hx))
    rwa [ContinuousLinearMap.comp_apply,
      principalBandProj_apply_of_isComponent (hc₀_u.trans he)] at hb
  let sInfNeg (w : E) : ℝ := sInf {r : ℝ | ∃ e : E, ∃ he : IsComponent w e, r = ν e he.1}
  have hstep_neg : ∀ w : E, IsComponent c₀ w →
      ∃ w' : E, IsComponent c₀ w' ∧ ∃ hle : w' ≤ w,
        (sInfNeg w < 0 → ν (w - w') (sub_nonneg.mpr hle) ≤ sInfNeg w / 2) ∧
        (0 ≤ sInfNeg w → w' = w) := fun w hw ↦ by
    by_cases hneg : sInfNeg w < 0
    · have hne_s : ({r : ℝ | ∃ e : E, ∃ he : IsComponent w e, r = ν e he.1}).Nonempty :=
        ⟨0, 0, isComponent_zero hw.1, by
          dsimp [ν]; rw [principalBandProj_eq_zero_of_eq_zero le_rfl rfl,
            ContinuousLinearMap.comp_zero, map_zero]⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, halt⟩ :=
        exists_lt_of_csInf_lt hne_s (show sInfNeg w < sInfNeg w / 2 by linarith)
      have hw' : IsComponent c₀ (w - a) := (hw.trans ha).sub_of_le hw ha.2.1
      refine ⟨w - a, hw', sub_le_self w ha.1, fun _ ↦ ?_, fun h ↦ absurd h hneg.not_ge⟩
      have hww' : w - (w - a) = a := sub_sub_cancel w a
      have hν_eq : ν (w - (w - a)) (sub_nonneg.mpr (sub_le_self w ha.1)) = ν a ha.1 := by
        dsimp [ν]; congr 2; exact principalBandProj_congr hww'
      exact hν_eq.trans_le halt.le
    · exact ⟨w, hw, le_rfl, fun h ↦ absurd h hneg, fun _ ↦ rfl⟩
  choose nxt hnxt_comp hnxt_le hnxt_neg hnxt_nonneg using hstep_neg
  let W : ℕ → {w : E // IsComponent c₀ w} :=
    Nat.rec ⟨c₀, isComponent_self hc₀.1⟩ fun _ prev ↦ ⟨nxt prev.val prev.property, hnxt_comp
        prev.val prev.property⟩
  let w : ℕ → E := fun n ↦ (W n).val
  have hw_comp : ∀ n, IsComponent c₀ (w n) := fun n ↦ (W n).property
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n ↦ hnxt_le (W n).val (W n).property
  obtain ⟨u_lim, hu_lim⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm
    (fun m n hmn ↦ sub_le_sub_left (hw_anti hmn) c₀)
    ⟨c₀, by rintro _ ⟨n, rfl⟩; exact sub_le_self c₀ (hw_comp n).1⟩
  let w_inf : E := c₀ - u_lim
  have hw_lim : Tendsto w atTop (𝓝 w_inf) := by
    simpa [w_inf, sub_sub_cancel] using (tendsto_const_nhds (x := c₀)).sub hu_lim
  have hw_inf : IsComponent c₀ w_inf := by
    refine ⟨ge_of_tendsto' hw_lim fun n ↦ (hw_comp n).1,
      le_of_tendsto' hw_lim fun n ↦ (hw_comp n).2.1, ?_⟩
    have hlim_inf : Tendsto (fun n ↦ w n ⊓ (c₀ - w n)) atTop (𝓝 (w_inf ⊓ (c₀ - w_inf))) :=
      Tendsto.inf_nhds hw_lim (tendsto_const_nhds.sub hw_lim)
    exact tendsto_nhds_unique hlim_inf (tendsto_const_nhds.congr fun n ↦ (hw_comp n).2.2.symm)
  have hw_inf_le_w : ∀ n, w_inf ≤ w n := fun n ↦
    le_of_tendsto hw_lim (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hw_anti hm⟩)
  have hν_step : ∀ n, ν (w n) (hw_comp n).1 =
      ν (w (n + 1)) (hw_comp (n + 1)).1 +
        ν (w n - w (n + 1)) (sub_nonneg.mpr (hw_anti (Nat.le_succ n))) := fun n ↦ by
    have hsplit := principalBandProj_split_of_isComponent (hw_comp n).1
      ((hw_comp (n + 1)).comp_of_le (hw_comp n).2.1 (hw_anti (Nat.le_succ n)))
    dsimp [ν]; rw [hsplit, ContinuousLinearMap.comp_add, map_add]
  have hν_diff_nonpos : ∀ n,
      ν (w n - w (n + 1)) (sub_nonneg.mpr (hw_anti (Nat.le_succ n))) ≤ 0 := fun n ↦ by
    by_cases hneg : sInfNeg (w n) < 0
    · exact (hnxt_neg (W n).val (W n).property hneg).trans (by linarith)
    · have hsucc : w (n + 1) = w n := hnxt_nonneg (W n).val (W n).property (not_lt.mp hneg)
      have hsub0 : w n - w (n + 1) = 0 := by rw [hsucc, sub_self]
      dsimp [ν]
      rw [principalBandProj_eq_zero_of_eq_zero _ hsub0, ContinuousLinearMap.comp_zero, map_zero]
  have hν_ge : ∀ n, ν c₀ hc₀.1 ≤ ν (w n) (hw_comp n).1 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [hν_step n, hν_diff_nonpos n]
  have hν_inf_pos : 0 < ν w_inf hw_inf.1 := by
    have hlim_diff : Tendsto (fun n ↦ f₀ (w n - w_inf)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ w n - w_inf) atTop (𝓝 0) := by
        simpa [sub_self] using hw_lim.sub (tendsto_const_nhds (x := w_inf))
      have hcomp : Tendsto (fun n ↦ f₀ (w n - w_inf)) atTop (𝓝 (f₀ 0)) :=
        (f₀.continuous.tendsto 0).comp hsub
      simpa [map_zero] using hcomp
    have hdiff_bound : ∀ n, |ν (w n) (hw_comp n).1 - ν w_inf hw_inf.1| ≤ M * f₀ (w n - w_inf) :=
      fun n ↦ by
        have hsplit := principalBandProj_split_of_isComponent (hw_comp n).1
          (hw_inf.comp_of_le (hw_comp n).2.1 (hw_inf_le_w n))
        have hsub_eq : ν (w n) (hw_comp n).1 - ν w_inf hw_inf.1 =
            ν (w n - w_inf) (sub_nonneg.mpr (hw_inf_le_w n)) := by
          dsimp [ν]; rw [hsplit, ContinuousLinearMap.comp_add, map_add]; ring
        rw [hsub_eq]
        exact hν_abs (hw_inf.sub_of_le (hw_comp n) (hw_inf_le_w n))
    have hlim_ν : Tendsto (fun n ↦ ν (w n) (hw_comp n).1) atTop (𝓝 (ν w_inf hw_inf.1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using hdiff_bound n)
        (by simpa using hlim_diff.const_mul M)
    exact hΨc₀_pos.trans_le (ge_of_tendsto' hlim_ν hν_ge)
  have hν_inf_comp_nonneg : ∀ ⦃e : E⦄ (he : IsComponent w_inf e), 0 ≤ ν e he.1 := by
    intro e he
    have hle_sInf : ∀ n, sInfNeg (w n) ≤ ν e he.1 := fun n ↦ by
      refine csInf_le ⟨-(M * f₀ c₀), ?_⟩
        ⟨e, (hw_inf.trans he).comp_of_le (hw_comp n).2.1 (he.2.1.trans (hw_inf_le_w n)), rfl⟩
      rintro _ ⟨a, ha, rfl⟩
      have habs := hν_abs ((hw_comp n).trans ha)
      have hf_le : f₀ a ≤ f₀ c₀ := by
        have := hf₀ (sub_nonneg.mpr (ha.2.1.trans (hw_comp n).2.1)); rw [map_sub] at this; linarith
      have : M * f₀ a ≤ M * f₀ c₀ := mul_le_mul_of_nonneg_left hf_le hM
      linarith [(abs_le.mp habs).1]
    have hdiff_lim : Tendsto (fun n ↦ M * f₀ (w n - w (n + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ w n - w (n + 1)) atTop (𝓝 0) := by
        simpa [sub_self] using hw_lim.sub (hw_lim.comp (tendsto_add_atTop_nat 1))
      have h2 : Tendsto (fun n ↦ f₀ (w n - w (n + 1))) atTop (𝓝 (f₀ 0)) :=
        (f₀.continuous.tendsto 0).comp h1
      simpa [map_zero] using h2.const_mul M
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hdiff_lim) (ε / 2) (half_pos hε))
    have hsmall : M * f₀ (w n - w (n + 1)) < ε / 2 := by
      have h1 := hn n le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hM (hf₀ (sub_nonneg.mpr (hw_anti (Nat.le_succ n)))))] at h1
    by_cases hneg : sInfNeg (w n) < 0
    · have h1 := hnxt_neg (W n).val (W n).property hneg
      have h2 := hν_abs ((hw_comp (n + 1)).sub_of_le (hw_comp n) (hw_anti (Nat.le_succ n)))
      linarith [(abs_le.mp h2).1, hle_sInf n]
    · linarith [hle_sInf n]
  let Ψ' : StrongDual ℝ (StrongDual ℝ E) := (M + 1)⁻¹ • Ψ
  have hM1 : 0 < M + 1 := by linarith
  have hw_inf_u : IsComponent u w_inf := hc₀_u.trans hw_inf
  have hΨ'_comp : ∀ ⦃e : E⦄ (he : IsComponent w_inf e), 0 ≤ Ψ' (f₀.comp (principalBandProj he.1)) :=
    fun e he ↦ mul_nonneg (inv_nonneg.mpr hM1.le) (hν_inf_comp_nonneg he)
  let compProj : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip (principalBandProj hw_inf.1)
  let Ψ_loc : StrongDual ℝ (StrongDual ℝ E) := Ψ'.comp compProj
  have hΨ_loc_bound : ∀ f : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) → |Ψ_loc f| ≤ f w_inf :=
    fun f hf ↦ by
      change |(M + 1)⁻¹ * Ψ (f.comp (principalBandProj hw_inf.1))| ≤ f w_inf
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM1)]
      have hb := hΨ_bound (f.comp (principalBandProj hw_inf.1))
        (fun x hx ↦ hf (principalBandProj_nonneg hw_inf.1 hx))
      rw [ContinuousLinearMap.comp_apply, principalBandProj_apply_of_isComponent hw_inf_u] at hb
      have hle : (M + 1)⁻¹ * (M * f w_inf) ≤ f w_inf := by
        rw [inv_mul_le_iff₀ hM1]; nlinarith [hf hw_inf.1]
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM1.le)).trans hle
  have hΨ_loc_comp : ∀ ⦃e : E⦄ (he : IsComponent w_inf e),
      0 ≤ Ψ_loc (f₀.comp (principalBandProj he.1)) := fun e he ↦ by
    change 0 ≤ Ψ' ((f₀.comp (principalBandProj he.1)).comp (principalBandProj hw_inf.1))
    rw [ContinuousLinearMap.comp_assoc, principalBandProj_comp_of_le he.1 hw_inf.1 he.2.1]
    exact hΨ'_comp he
  have hw_inf_all : ∀ f₁ : StrongDual ℝ E, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f₁ x) →
      0 ≤ Ψ (f₁.comp (principalBandProj hw_inf.1)) := fun f₁ hf₁ ↦ by
    have h1 := bidual_nonneg_of_strictPos_carrier hw_inf.1 hf₀
      (fun w hw0 hww ↦ hf₀strict hw0 (hww.trans hw_inf.2.1))
      hΨ_loc_bound hΨ_loc_comp hf₁
    change 0 ≤ (M + 1)⁻¹ *
      Ψ ((f₁.comp (principalBandProj hw_inf.1)).comp (principalBandProj hw_inf.1)) at h1
    rw [ContinuousLinearMap.comp_assoc, principalBandProj_comp_of_le hw_inf.1 hw_inf.1 le_rfl] at h1
    exact nonneg_of_mul_nonneg_right h1 (inv_pos.mpr hM1)
  have hmem : e₀ + w_inf ∈ C := by
    have hdisj : e₀ ⊓ w_inf = 0 := by
      refine le_antisymm ?_ (le_inf he₀.1 hw_inf.1)
      calc e₀ ⊓ w_inf ≤ e₀ ⊓ (u - e₀) := inf_le_inf_left e₀ (hw_inf.2.1.trans hc₀.2.1)
        _ = 0 := he₀.2.2
    have hcomp_add : IsComponent u (e₀ + w_inf) := by
      have heq : e₀ + w_inf = e₀ ⊔ w_inf := by
        rw [← inf_add_sup e₀ w_inf, hdisj, zero_add]
      exact heq ▸ he₀.sup_comp hw_inf_u
    refine ⟨hcomp_add, fun f hf ↦ ?_⟩
    rw [principalBandProj_add_of_inf_eq_zero he₀.1 hw_inf.1 hdisj,
      ContinuousLinearMap.comp_add, map_add]
    exact add_nonneg (he₀pos f hf) (hw_inf_all f hf)
  have hw_inf_zero : w_inf = 0 :=
    le_antisymm (by simpa using sub_le_sub_right (he₀lub.1 hmem) e₀) hw_inf.1
  have hν0 : ν w_inf hw_inf.1 = 0 := by
    dsimp [ν]; rw [principalBandProj_eq_zero_of_eq_zero hw_inf.1 hw_inf_zero,
      ContinuousLinearMap.comp_zero, map_zero]
  linarith
where
  principalBandProj_congr {a b : E} {ha : 0 ≤ a} {hb : 0 ≤ b} (h : a = b) :
      principalBandProj ha = principalBandProj hb := by
    subst h; rfl

end BidualHahnHelpers

/-! ### Bidual Order-Ideal Property and Weak Compactness of Order Intervals -/

/-- **Bidual order-ideal property for order-continuous Banach lattices** (Meyer-Nieberg Theorem
2.4.2): if `E` is a real Banach lattice with `HasOrderContinuousNorm E`, `0 ≤ u`, and
`Φ : StrongDual ℝ (StrongDual ℝ E)` satisfies `0 ≤ Φ f ≤ f u` for all positive `f : StrongDual ℝ E`,
then `Φ = NormedSpace.inclusionInDoubleDual ℝ E x` for some `x ∈ Set.Icc 0 u`. -/
theorem exists_eq_inclusionInDoubleDual_of_nonneg_le_of_hasOrderContinuousNorm
    [CompleteSpace E] [HasOrderContinuousNorm E]
    {u : E} (hu : 0 ≤ u) {Φ : StrongDual ℝ (StrongDual ℝ E)}
    (hΦ0 : ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) → 0 ≤ Φ f)
    (hΦu : ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) → Φ f ≤ f u) :
    ∃ x ∈ Icc 0 u, NormedSpace.inclusionInDoubleDual ℝ E x = Φ := by
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  have happrox : ∀ n : ℕ, 0 < n → ∃ x ∈ Icc 0 u,
      ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
        f x ≤ Φ f ∧ Φ f ≤ f x + (1 / (n : ℝ)) * f u := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcomp : ∀ k : ℕ, ∃ c : E, ∃ hc : IsComponent u c,
        (∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
          ((k : ℝ) / (n : ℝ)) * f (principalBandProj hc.1 u) ≤
            Φ (f.comp (principalBandProj hc.1))) ∧
        (∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
          Φ (f.comp (principalBandProj (sub_nonneg.mpr hc.2.1))) ≤
            ((k : ℝ) / (n : ℝ)) * f (principalBandProj (sub_nonneg.mpr hc.2.1) u)) := fun k ↦ by
      let Ψ : StrongDual ℝ (StrongDual ℝ E) := Φ - ((k : ℝ) / (n : ℝ)) • J u
      have hΨb : ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
          |Ψ f| ≤ (1 + (k : ℝ) / (n : ℝ)) * f u := fun f hf ↦ by
        change |Φ f - (k : ℝ) / (n : ℝ) * f u| ≤ _
        have h3 : 0 ≤ (k : ℝ) / (n : ℝ) * f u := mul_nonneg (by positivity) (hf hu)
        rw [abs_le]; constructor <;> linarith [hΦ0 f hf, hΦu f hf]
      obtain ⟨c, hc, hpos, hneg⟩ :=
        exists_hahn_component_bidual hu (M := 1 + (k : ℝ) / (n : ℝ)) (by positivity) hΨb
      refine ⟨c, hc, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
      · have h1 := hpos f hf
        change 0 ≤ Φ (f.comp (principalBandProj hc.1)) -
          (k : ℝ) / (n : ℝ) * f (principalBandProj hc.1 u) at h1
        linarith
      · have h1 := hneg f hf
        change Φ (f.comp (principalBandProj (sub_nonneg.mpr hc.2.1))) -
          (k : ℝ) / (n : ℝ) * f (principalBandProj (sub_nonneg.mpr hc.2.1) u) ≤ 0 at h1
        linarith
    choose c hc hge_c hle_c using hcomp
    obtain ⟨q, hq, hq_sum, hq_le_c, hq_le_uc, hP_total⟩ := exists_slice_partition hu hn hc
    have hPtot := hP_total (fun k ↦ (hq k).1)
    have hΦ_q : ∀ k < n, ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
        ((k : ℝ) / (n : ℝ)) * f (q k) ≤ Φ (f.comp (principalBandProj (hq k).1)) ∧
        Φ (f.comp (principalBandProj (hq k).1)) ≤
          (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * f (q k) := by
      intro k hkn f hf
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp [hΦ0 (f.comp (principalBandProj (hq 0).1))
            (fun z hz ↦ hf (principalBandProj_nonneg (hq 0).1 hz))]
        · have hqc := hq_le_c k hkn hk0
          have h1 := hge_c k (f.comp (principalBandProj (hq k).1))
            (fun z hz ↦ hf (principalBandProj_nonneg (hq k).1 hz))
          have hcomp_eq : (f.comp (principalBandProj (hq k).1)).comp (principalBandProj (hc k).1) =
              f.comp (principalBandProj (hq k).1) := by
            rw [ContinuousLinearMap.comp_assoc,
              principalBandProj_comp_of_le (hq k).1 (hc k).1 hqc]
          have hPu : (f.comp (principalBandProj (hq k).1)) (principalBandProj (hc k).1 u) =
              f (q k) := by
            rw [ContinuousLinearMap.comp_apply,
              ← ContinuousLinearMap.comp_apply (principalBandProj (hq k).1)
                (principalBandProj (hc k).1),
              principalBandProj_comp_of_le (hq k).1 (hc k).1 hqc,
              principalBandProj_apply_of_isComponent (hq k)]
          rwa [hcomp_eq, hPu] at h1
      · by_cases hkn1 : k + 1 < n
        · have hquc := hq_le_uc k hkn1
          have h1 := hle_c (k + 1) (f.comp (principalBandProj (hq k).1))
            (fun z hz ↦ hf (principalBandProj_nonneg (hq k).1 hz))
          have hcomp_eq : (f.comp (principalBandProj (hq k).1)).comp
              (principalBandProj (sub_nonneg.mpr (hc (k + 1)).2.1)) =
              f.comp (principalBandProj (hq k).1) := by
            rw [ContinuousLinearMap.comp_assoc,
              principalBandProj_comp_of_le (hq k).1 (sub_nonneg.mpr (hc (k + 1)).2.1) hquc]
          have hPu : (f.comp (principalBandProj (hq k).1))
              (principalBandProj (sub_nonneg.mpr (hc (k + 1)).2.1) u) = f (q k) := by
            rw [ContinuousLinearMap.comp_apply,
              ← ContinuousLinearMap.comp_apply (principalBandProj (hq k).1)
                (principalBandProj (sub_nonneg.mpr (hc (k + 1)).2.1)),
              principalBandProj_comp_of_le (hq k).1 (sub_nonneg.mpr (hc (k + 1)).2.1) hquc,
              principalBandProj_apply_of_isComponent (hq k)]
          rwa [hcomp_eq, hPu] at h1
        · have hkeq : k + 1 = n := by omega
          rw [hkeq, div_self hn_pos.ne', one_mul]
          have h1 := hΦu (f.comp (principalBandProj (hq k).1))
            (fun z hz ↦ hf (principalBandProj_nonneg (hq k).1 hz))
          rwa [ContinuousLinearMap.comp_apply,
            principalBandProj_apply_of_isComponent (hq k)] at h1
    have hΦ_Pu : ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
        Φ f = Φ (f.comp (principalBandProj hu)) := fun f hf ↦ by
      let rem : StrongDual ℝ E := f - f.comp (principalBandProj hu)
      have hrem0 : ∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ rem z := fun z hz ↦ by
        change 0 ≤ f z - f (principalBandProj hu z)
        have := hf (sub_nonneg.mpr (principalBandProj_le hu hz)); rw [map_sub] at this; linarith
      have hremu : rem u = 0 := by
        change f u - f (principalBandProj hu u) = 0; rw [principalBandProj_self hu, sub_self]
      have hΦrem : Φ rem = 0 := le_antisymm ((hΦu rem hrem0).trans_eq hremu) (hΦ0 rem hrem0)
      have hsplit : Φ rem = Φ f - Φ (f.comp (principalBandProj hu)) := map_sub Φ f _
      linarith
    let x : E := ∑ k ∈ Finset.range n, ((k : ℝ) / (n : ℝ)) • q k
    have hx0 : 0 ≤ x := Finset.sum_nonneg fun k _ ↦ smul_nonneg (by positivity) (hq k).1
    have hxu : x ≤ u := calc
      x ≤ ∑ k ∈ Finset.range n, (1 : ℝ) • q k :=
        Finset.sum_le_sum fun k hk ↦ smul_le_smul_of_nonneg_right
          ((div_le_one hn_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hk).le)) (hq k).1
      _ = u := by simpa only [one_smul] using hq_sum
    refine ⟨x, ⟨hx0, hxu⟩, fun f hf ↦ ?_⟩
    have hfx : f x = ∑ k ∈ Finset.range n, ((k : ℝ) / (n : ℝ)) * f (q k) := by
      dsimp [x]; simp only [map_sum, map_smul, smul_eq_mul]
    have hΦf : Φ f = ∑ k ∈ Finset.range n, Φ (f.comp (principalBandProj (hq k).1)) := by
      have hcomp_sum : f.comp (principalBandProj hu) =
          ∑ k ∈ Finset.range n, f.comp (principalBandProj (hq k).1) := by
        ext z
        rw [ContinuousLinearMap.comp_apply, hPtot, FunLike.coe_sum,
          Finset.sum_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
        rfl
      rw [hΦ_Pu f hf, hcomp_sum, map_sum]
    rw [hfx, hΦf]
    refine ⟨Finset.sum_le_sum fun k hk ↦ (hΦ_q k (Finset.mem_range.mp hk) f hf).1, ?_⟩
    calc ∑ k ∈ Finset.range n, Φ (f.comp (principalBandProj (hq k).1))
        ≤ ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * f (q k) :=
          Finset.sum_le_sum fun k hk ↦ (hΦ_q k (Finset.mem_range.mp hk) f hf).2
      _ = ∑ k ∈ Finset.range n, ((k : ℝ) / (n : ℝ)) * f (q k) +
            (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (q k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      _ = ∑ k ∈ Finset.range n, ((k : ℝ) / (n : ℝ)) * f (q k) + (1 / (n : ℝ)) * f u := by
          rw [← map_sum, hq_sum]
  choose x hxIcc hxest using fun n : ℕ ↦ happrox (n + 1) (Nat.succ_pos n)
  have hnorm_diff : ∀ n : ℕ, ‖J (x n) - Φ‖ ≤ (3 / ((n : ℝ) + 1)) * ‖u‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    let fp : StrongDual ℝ E := dualPosPart f
    let fn : StrongDual ℝ E := fp - f
    have hfp : ∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ fp z := fun _ hz ↦ dualPosPart_nonneg f hz
    have hfn : ∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ fn z := fun z hz ↦ by
      change 0 ≤ fp z - f z; linarith [apply_le_dualPosPart f hz]
    have h1 := hxest n fp hfp
    have h2 := hxest n fn hfn
    have hfp_u : fp u ≤ ‖f‖ * ‖u‖ :=
      (Real.le_norm_self _).trans ((fp.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (norm_dualPosPart_le f) (norm_nonneg u)))
    have hfn_u : fn u ≤ 2 * ‖f‖ * ‖u‖ := by
      have hfn_norm : ‖fn‖ ≤ 2 * ‖f‖ := calc
        ‖fp - f‖ ≤ ‖fp‖ + ‖f‖ := norm_sub_le fp f
        _ ≤ ‖f‖ + ‖f‖ := add_le_add_left (norm_dualPosPart_le f) ‖f‖
        _ = 2 * ‖f‖ := by ring
      exact (Real.le_norm_self _).trans ((fn.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hfn_norm (norm_nonneg u)))
    have hsplit : f (x n) - Φ f = (fp (x n) - Φ fp) - (fn (x n) - Φ fn) := by
      have hf_eq : f = fp - fn := by ext z; change f z = fp z - (fp z - f z); ring
      have hfx : f (x n) = fp (x n) - fn (x n) := by
        calc f (x n) = (fp - fn) (x n) := by rw [hf_eq]
          _ = fp (x n) - fn (x n) := rfl
      have hΦf : Φ f = Φ fp - Φ fn := by
        calc Φ f = Φ (fp - fn) := by rw [hf_eq]
          _ = Φ fp - Φ fn := map_sub Φ fp fn
      linarith
    have hpos_div : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have habs_p : |fp (x n) - Φ fp| ≤ (1 / ((n : ℝ) + 1)) * (‖f‖ * ‖u‖) := by
      rw [abs_le]; push_cast at h1
      have hnonneg : (0 : ℝ) ≤ (1 / ((n : ℝ) + 1)) * (‖f‖ * ‖u‖) := by positivity
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hfp_u hpos_div], by linarith⟩
    have habs_n : |fn (x n) - Φ fn| ≤ (1 / ((n : ℝ) + 1)) * (2 * ‖f‖ * ‖u‖) := by
      rw [abs_le]; push_cast at h2
      have hnonneg : (0 : ℝ) ≤ (1 / ((n : ℝ) + 1)) * (2 * ‖f‖ * ‖u‖) := by positivity
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hfn_u hpos_div], by linarith⟩
    change ‖f (x n) - Φ f‖ ≤ _
    rw [Real.norm_eq_abs, hsplit]
    calc |(fp (x n) - Φ fp) - (fn (x n) - Φ fn)|
        ≤ |fp (x n) - Φ fp| + |fn (x n) - Φ fn| := abs_sub _ _
      _ ≤ (1 / ((n : ℝ) + 1)) * (‖f‖ * ‖u‖) + (1 / ((n : ℝ) + 1)) * (2 * ‖f‖ * ‖u‖) :=
          add_le_add habs_p habs_n
      _ = 3 / ((n : ℝ) + 1) * ‖u‖ * ‖f‖ := by ring
  have hJlim : Tendsto (fun n ↦ J (x n)) atTop (𝓝 Φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_diff ?_
    have h0 : Tendsto (fun n : ℕ ↦ (3 : ℝ) * (1 / ((n : ℝ) + 1)) * ‖u‖) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ)).mul_const
        ‖u‖
    exact h0.congr fun n ↦ by ring
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hJlim.cauchySeq ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hdist : dist (x m) (x k) = dist (J (x m)) (J (x k)) :=
      ((NormedSpace.inclusionInDoubleDualLi ℝ).isometry.dist_eq (x m) (x k)).symm
    exact hdist.trans_lt (hN m hm k hk)
  obtain ⟨x₀, hx₀lim⟩ := CompleteSpace.complete hx_cauchy
  have hx₀Icc : x₀ ∈ Icc 0 u :=
    isClosed_Icc.mem_of_tendsto hx₀lim (Filter.Eventually.of_forall hxIcc)
  exact ⟨x₀, hx₀Icc, tendsto_nhds_unique ((J.continuous.tendsto x₀).comp hx₀lim) hJlim⟩

/-- **Weak compactness of order intervals** (Meyer-Nieberg Theorem 2.4.2 / Wnuk Theorem 1.12): in
a real Banach lattice with order-continuous norm, every order interval `Set.Icc a b` is weakly
compact. -/
theorem isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm [CompleteSpace E]
    [HasOrderContinuousNorm E] (a b : E) :
    IsCompact (toWeakSpace ℝ E '' Icc a b) := by
  by_cases hab : a ≤ b
  · suffices h0 : ∀ u : E, 0 ≤ u → IsCompact (toWeakSpace ℝ E '' Icc 0 u) by
      have htrans : toWeakSpace ℝ E '' Icc a b =
          (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E a + w) ''
            (toWeakSpace ℝ E '' Icc 0 (b - a)) := by
        ext w; simp only [mem_image]; constructor
        · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
          refine ⟨toWeakSpace ℝ E (x - a),
            ⟨x - a, ⟨sub_nonneg.mpr hax, sub_le_sub_right hxb a⟩, rfl⟩, ?_⟩
          rw [← map_add, add_sub_cancel]
        · rintro ⟨_, ⟨y, ⟨hy0, hyba⟩, rfl⟩, rfl⟩
          exact ⟨a + y, ⟨le_add_of_nonneg_right hy0, add_le_of_le_sub_left hyba⟩, map_add _ a y⟩
      rw [htrans]
      exact (h0 (b - a) (sub_nonneg.mpr hab)).image (continuous_const_add _)
    intro u hu
    have hclosed : IsClosed (toWeakSpace ℝ E '' Icc 0 u) := by
      rw [← isClosed_Icc.closure_eq, (convex_Icc (0 : E) u).toWeakSpace_closure ℝ]
      exact isClosed_closure
    rw [← hclosed.closure_eq]
    refine NormedSpace.isCompact_closure_of_isBounded ℝ E (toWeakSpace ℝ E '' Icc 0 u) ?_ ?_
    · rw [preimage_image_eq _ (toWeakSpace ℝ E).injective]
      exact isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun x hx ↦
        norm_le_norm_of_nonneg_of_le hx.1 hx.2⟩
    · intro Φ hΦ
      let Φs := WeakDual.toStrongDual Φ
      have hΦ_bounds : ∀ f : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ f z) →
          0 ≤ Φs f ∧ Φs f ≤ f u := fun f hf ↦ by
        have hcl : IsClosed {ψ : WeakDual ℝ (StrongDual ℝ E) | 0 ≤ ψ f ∧ ψ f ≤ f u} :=
          (isClosed_le continuous_const (WeakDual.continuous_eval continuous_id f)).inter
            (isClosed_le (WeakDual.continuous_eval continuous_id f) continuous_const)
        have hsub : NormedSpace.inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' Icc 0 u) ⊆
            {ψ : WeakDual ℝ (StrongDual ℝ E) | 0 ≤ ψ f ∧ ψ f ≤ f u} := by
          rintro _ ⟨_, ⟨y, ⟨hy0, hyu⟩, rfl⟩, rfl⟩
          have heval : NormedSpace.inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E y) f = f y := rfl
          rw [mem_ofPred_eq, heval]
          refine ⟨hf hy0, ?_⟩
          have hle := hf (sub_nonneg.mpr hyu); rw [map_sub] at hle; linarith
        exact closure_minimal hsub hcl hΦ
      obtain ⟨x, _, hx⟩ := exists_eq_inclusionInDoubleDual_of_nonneg_le_of_hasOrderContinuousNorm
        hu (fun f hf ↦ (hΦ_bounds f hf).1) (fun f hf ↦ (hΦ_bounds f hf).2)
      refine ⟨toWeakSpace ℝ E x, WeakDual.toStrongDual.injective ?_⟩
      simpa only [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
        StrongDual.toStrongDual_toWeakDual] using hx
  · rw [Icc_eq_empty hab, image_empty]; exact isCompact_empty

/-- **Weak sequential compactness of order intervals**: in a real Banach lattice with
order-continuous norm, every order interval `Set.Icc a b` is weakly sequentially compact. -/
theorem isSeqCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm [CompleteSpace E]
    [HasOrderContinuousNorm E] (a b : E) :
    IsSeqCompact (toWeakSpace ℝ E '' Icc a b) :=
  TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm a b)

/-- Every sequence `(x_n)` in an order interval `Set.Icc a b` of a real Banach lattice with
order-continuous norm admits a subsequence converging weakly to some element `x ∈ Set.Icc a b`. -/
theorem exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm [CompleteSpace E]
    [HasOrderContinuousNorm E] {a b : E} {x : ℕ → E} (hx : ∀ n, x n ∈ Icc a b) :
    ∃ (x₀ : E), x₀ ∈ Icc a b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, φ, hφ, hlim⟩ :=
    isSeqCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm a b
      (fun n ↦ mem_image_of_mem (toWeakSpace ℝ E) (hx n))
  exact ⟨x₀, hx₀, φ, hφ, hlim⟩

/-- **Dominated weak sequential compactness**: in a real Banach lattice with order-continuous norm,
if `0 ≤ x_n ≤ y_n` for all `n` and `y_n → y₀` in norm, then `(x_n)` admits a subsequence converging
weakly to an element `x₀ ∈ Set.Icc 0 y₀`. -/
theorem exists_subseq_weakTendsto_of_nonneg_le_tendsto_of_hasOrderContinuousNorm [CompleteSpace E]
    [HasOrderContinuousNorm E] {x y : ℕ → E} {y₀ : E}
    (hx0 : ∀ n, 0 ≤ x n) (hxy : ∀ n, x n ≤ y n) (hy : Tendsto y atTop (𝓝 y₀)) :
    ∃ (x₀ : E), x₀ ∈ Icc 0 y₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
  have hy₀_nonneg : 0 ≤ y₀ := ge_of_tendsto' hy fun n ↦ (hx0 n).trans (hxy n)
  let x' : ℕ → E := fun n ↦ x n ⊓ y₀
  have hx'Icc : ∀ n, x' n ∈ Icc 0 y₀ := fun n ↦ ⟨le_inf (hx0 n) hy₀_nonneg, inf_le_right⟩
  obtain ⟨x₀, hx₀Icc, φ, hφ, hlim'⟩ :=
    exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm hx'Icc
  have hdiff_norm : Tendsto (fun n ↦ ‖x n - x' n‖) atTop (𝓝 0) := by
    have hle : ∀ n, ‖x n - x' n‖ ≤ ‖y n - y₀‖ := fun n ↦ by
      have h1 : 0 ≤ x n - x' n := sub_nonneg.mpr inf_le_left
      have h2 : x n - x' n ≤ (y n - y₀)⁺ := by
        dsimp [x']
        rw [sub_inf, sub_self]
        exact sup_le (posPart_nonneg _) ((sub_le_sub_right (hxy n) y₀).trans (le_posPart _))
      have h3 : (y n - y₀)⁺ ≤ |y n - y₀| := sup_le (le_abs_self _) (abs_nonneg _)
      exact (norm_le_norm_of_nonneg_of_le h1 (h2.trans h3)).trans_eq (norm_abs_eq_norm _)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (tendsto_iff_norm_sub_tendsto_zero.mp hy)
  have hdiff_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n) - x' (φ n))) atTop
      (𝓝 (toWeakSpace ℝ E 0)) := by
    have hnorm0 : Tendsto (fun n ↦ x (φ n) - x' (φ n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_norm.comp hφ.tendsto_atTop)
    exact ((toWeakSpaceCLM ℝ E).continuous.tendsto 0).comp hnorm0
  refine ⟨x₀, hx₀Icc, φ, hφ, ?_⟩
  have hsum := hlim'.add hdiff_weak
  refine (hsum.congr' (Filter.Eventually.of_forall fun n ↦ ?_)) |> fun h ↦ by
    simpa only [map_zero, add_zero] using h
  rw [← map_add, add_sub_cancel]

end WeakCompactnessOfOrderIntervals

end

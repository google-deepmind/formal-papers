module

public import PaperLib.Dynamics.ReactionNetwork.OneSpecies

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Meshkat–Shiu–Torres Necessity and Separation Witnesses for Rank-One MAK Systems

Full necessity proof and separation witnesses completing the **Meshkat–Shiu–Torres theorem**
(`Dynamics.ReactionNetwork.exists_hasStableACR_iff_of_rank_one`) on top of
`PaperLib.Dynamics.ReactionNetwork.OneSpecies`:

1. **Multivariable polynomial vanishing and local root continuation**:
   Perturbing rate constants `k` near `k₀` forces reactant agreement outside the ACR species `i*`
   (`ReactionNetwork.ReactantsAgreeOutside i*`).
2. **Arrow diagram monotonicity and non-degeneracy**:
   Violating the MST arrow pattern produces either no positive steady states or an unstable
   steady state (`0 ≤ μ`), establishing `ArrowDiagram.HasMstPattern (N.arrowDiagramAt i*)`.
3. **Meshkat–Shiu–Torres equivalence (`ReactionNetwork.exists_hasStableACR_iff_of_rank_one`)**.

## Main declarations

- `Dynamics.ReactionNetwork.exists_hasStableACR_iff_of_rank_one`

## References

* Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil, *Absolute
  Concentration Robustness in Rank-One Kinetic Systems*, arXiv:2304.03611 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Dynamics

namespace ReactionNetwork

/-! ### 4. Necessity and the Meshkat–Shiu–Torres Theorem -/

section NecessityAndTheorem

private lemma mvPoly_eq_zero_on_box {ι : Type*} (s : Finset ι)
    (B : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hinj : ∀ β₁ ∈ B, ∀ β₂ ∈ B, (∀ i ∈ s, β₁ i = β₂ i) → β₁ = β₂)
    (hzero : ∀ z : ι → ℝ, (∀ i ∈ s, z i ∈ Set.Ioo (a i) (b i)) →
      ∑ β ∈ B, c β * ∏ i ∈ s, (z i) ^ (β i) = 0) :
    ∀ β ∈ B, c β = 0 := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    intro β hβ
    have hsing : B = {β} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hβ, fun γ hγ ↦ hinj γ hγ β hβ fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    have hz := hzero (fun _ ↦ 1) fun _ h ↦ False.elim (Finset.notMem_empty _ h)
    simpa [hsing] using hz
  | @insert i₀ s hi₀ ih =>
    intro β hβ
    let d := β i₀
    let Bd := B.filter fun γ ↦ γ i₀ = d
    refine ih Bd (fun γ₁ hγ₁ γ₂ hγ₂ h_eq ↦ ?_) (fun z hz ↦ ?_) β
      (Finset.mem_filter.mpr ⟨hβ, rfl⟩)
    · refine hinj γ₁ (Finset.mem_filter.mp hγ₁).1 γ₂ (Finset.mem_filter.mp hγ₂).1 fun i hi ↦ ?_
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact (Finset.mem_filter.mp hγ₁).2.trans (Finset.mem_filter.mp hγ₂).2.symm
      · exact h_eq i his
    · let D := B.image fun γ ↦ γ i₀
      let P : Polynomial ℝ := ∑ e ∈ D,
        Polynomial.C (∑ γ ∈ B.filter (fun γ ↦ γ i₀ = e),
          c γ * ∏ i ∈ s, (z i) ^ (γ i)) * Polynomial.X ^ e
      have hinf : Set.Infinite {t : ℝ | P.IsRoot t} := by
        refine (Set.Ioo_infinite (hab i₀)).mono fun t ht ↦ ?_
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
        let z' := Function.update z i₀ t
        have hz' : ∀ i ∈ insert i₀ s, z' i ∈ Set.Ioo (a i) (b i) := fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with hi_eq | his
          · rw [hi_eq]; simpa [z'] using ht
          · have hine : i ≠ i₀ := fun h ↦ hi₀ (h ▸ his)
            simpa [z', hine] using hz i his
        have hrewrite : (∑ e ∈ D, Polynomial.eval t
            (Polynomial.C (∑ γ ∈ B.filter (fun γ ↦ γ i₀ = e),
              c γ * ∏ i ∈ s, (z i) ^ (γ i)) * Polynomial.X ^ e)) =
            ∑ γ ∈ B, c γ * ∏ i ∈ insert i₀ s, (z' i) ^ (γ i) := by
          simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Finset.sum_mul]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : ι → ℕ ↦ γ i₀)
            (fun γ hγ ↦ Finset.mem_image.mpr ⟨γ, hγ, rfl⟩)]
          refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun γ hγ ↦ ?_
          have hγe : γ i₀ = e := (Finset.mem_filter.mp hγ).2
          rw [Finset.prod_insert hi₀]
          have hprod_eq : (∏ i ∈ s, (z i) ^ (γ i)) = ∏ i ∈ s, (z' i) ^ (γ i) :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hine : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
              simp [z', hine]
          have hzi : z' i₀ = t := Function.update_self i₀ t z
          rw [hprod_eq, hγe, hzi]; ring
        rw [hrewrite]; exact hzero z' hz'
      have hP0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
      have hcoeff := congrArg (fun q ↦ q.coeff d) hP0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
      have hd_mem : d ∈ D := Finset.mem_image.mpr ⟨β, hβ, rfl⟩
      rw [Finset.sum_eq_single d] at hcoeff
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true] at hcoeff
        exact hcoeff
      · intro e _ hed
        simp only [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right hed.symm
      · intro h; exact absurd hd_mem h

private noncomputable def scalarRateOf {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (α : ↥N.reactions → ℝ) (k : ↥N.reactions → ℝ) (x : S → ℝ) : ℝ :=
  ∑ r : ↥N.reactions, α r * k r * ∏ s : S, (x s) ^ (r.val.1 s)

private lemma speciesRate_eq_scalarRateOf {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {v : S → ℝ} {α : ↥N.reactions → ℝ}
    (hα : ∀ r : ↥N.reactions, ReactionNetwork.reactionVector r.val = α r • v)
    (K : MassActionKinetics N) (x : S → ℝ) :
    N.speciesRate K.toPowerLawKinetics.rate x = scalarRateOf N α K.rateConst x • v := by
  ext s
  rw [ReactionNetwork.speciesRate_apply, Pi.smul_apply, smul_eq_mul, scalarRateOf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MassActionKinetics.rate_eq_prod_pow]
  have hs := congrFun (hα r) s
  rw [Pi.smul_apply, smul_eq_mul] at hs
  rw [hs]; ring

private lemma scalarRateOf_differentiable {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (α k : ↥N.reactions → ℝ) : Differentiable ℝ (scalarRateOf N α k) := fun x ↦ by
  classical
  have hterm : ∀ r : ↥N.reactions,
      DifferentiableAt ℝ (fun y : S → ℝ ↦ α r * k r * ∏ s : S, (y s) ^ (r.val.1 s)) x := fun r ↦ by
    refine (differentiableAt_const _).mul ?_
    have hgen : ∀ u : Finset S,
        DifferentiableAt ℝ (fun y : S → ℝ ↦ ∏ s ∈ u, (y s) ^ (r.val.1 s)) x := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
          a).differentiableAt).pow _).mul ih
    exact hgen Finset.univ
  convert DifferentiableAt.sum (u := Finset.univ) fun r _ ↦ hterm r using 1
  ext y; simp [scalarRateOf]

private lemma scalarRateOf_diff_bound {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (α k k₀ : ↥N.reactions → ℝ) {η R : ℝ} (hη : 0 ≤ η)
    (hk : ∀ r, |k r - k₀ r| ≤ η) {x : S → ℝ} (hx : ∀ s, |x s| ≤ R) :
    |scalarRateOf N α k x - scalarRateOf N α k₀ x| ≤
      η * ∑ r : ↥N.reactions, |α r| * ∏ s : S, R ^ (r.val.1 s) := by
  rw [scalarRateOf, scalarRateOf, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hsub : α r * k r * (∏ s : S, (x s) ^ (r.val.1 s)) -
      α r * k₀ r * (∏ s : S, (x s) ^ (r.val.1 s)) =
      (k r - k₀ r) * (α r * ∏ s : S, (x s) ^ (r.val.1 s)) := by ring
  rw [hsub, abs_mul, abs_mul, abs_prod]
  have hprod : (∏ s : S, |(x s) ^ (r.val.1 s)|) ≤ ∏ s : S, R ^ (r.val.1 s) :=
    Finset.prod_le_prod₀ (fun s _ ↦ abs_nonneg _) fun s _ ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx s) _
  exact mul_le_mul (hk r) (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) (by positivity) hη

private lemma solve_shift_root {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {v : S → ℝ} {α : ↥N.reactions → ℝ}
    (hα : ∀ r : ↥N.reactions, ReactionNetwork.reactionVector r.val = α r • v)
    (K : MassActionKinetics N) {base : S → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hpos_all : ∀ t ∈ Set.Icc a b, ∀ s, 0 < (base + t • v) s)
    (hneg_prod : scalarRateOf N α K.rateConst (base + a • v) *
      scalarRateOf N α K.rateConst (base + b • v) < 0) :
    ∃ t ∈ Set.Icc a b, base + t • v ∈ N.posEquilibria K.toPowerLawKinetics.rate := by
  have hcont : ContinuousOn (fun t : ℝ ↦ scalarRateOf N α K.rateConst (base + t • v))
      (Set.Icc a b) :=
    ((scalarRateOf_differentiable N α K.rateConst).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hzero : ∃ t ∈ Set.Icc a b, scalarRateOf N α K.rateConst (base + t • v) = 0 := by
    rcases lt_trichotomy (scalarRateOf N α K.rateConst (base + a • v)) 0 with ha | ha | ha
    · have hb : 0 < scalarRateOf N α K.rateConst (base + b • v) := by nlinarith
      exact intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
    · exact ⟨a, Set.left_mem_Icc.mpr hab, ha⟩
    · have hb : scalarRateOf N α K.rateConst (base + b • v) < 0 := by nlinarith
      exact intermediate_value_Icc' hab hcont ⟨hb.le, ha.le⟩
  obtain ⟨t, ht, ht0⟩ := hzero
  refine ⟨t, ht, (ReactionNetwork.mem_posEquilibria_iff _ _).mpr ⟨hpos_all t ht, ?_⟩⟩
  rw [speciesRate_eq_scalarRateOf N hα K, ht0, zero_smul]

private lemma exists_nbhd_root_along_dir {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {v : S → ℝ} {α : ↥N.reactions → ℝ}
    (hα : ∀ r : ↥N.reactions, ReactionNetwork.reactionVector r.val = α r • v)
    (K₀ : MassActionKinetics N) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    (hx₀_rate : scalarRateOf N α K₀.rateConst x₀ = 0)
    (hd_neg : fderiv ℝ (scalarRateOf N α K₀.rateConst) x₀ v < 0)
    {δ_cap : ℝ} (hδ_cap : 0 < δ_cap) :
    ∃ δ ∈ Set.Ioo 0 δ_cap, ∃ εw > 0, ∃ η > 0,
      ∀ (K : MassActionKinetics N), (∀ r, |K.rateConst r - K₀.rateConst r| ≤ η) →
        ∀ w : S → ℝ, (∀ s, |w s| < εw) →
          ∃ t ∈ Set.Icc (-δ) δ, x₀ + w + t • v ∈ N.posEquilibria K.toPowerLawKinetics.rate := by
  classical
  have hneS : Nonempty S := N.nonempty_species
  let g₀ := scalarRateOf N α K₀.rateConst
  have hg₀_diff : Differentiable ℝ g₀ := scalarRateOf_differentiable N α K₀.rateConst
  let ym : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hneS) x₀
  have hym : 0 < ym := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hx₀ s
  let rpos : ℝ := ym / 2
  have hrpos : 0 < rpos := half_pos hym
  have hball_pos : ∀ w : S → ℝ, (∀ s, |w s| ≤ rpos) → ∀ s, 0 < (x₀ + w) s := fun w hw s ↦ by
    have h1 := neg_abs_le (w s)
    have h2 : |w s| ≤ ym / 2 := hw s
    have h3 : ym ≤ x₀ s := Finset.inf'_le x₀ (Finset.mem_univ s)
    rw [Pi.add_apply]
    linarith
  let vnorm : ℝ := (∑ s : S, |v s|) + 1
  have hvnorm_pos : 0 < vnorm := by positivity
  let δ₀ : ℝ := min (rpos / (2 * vnorm)) δ_cap
  have hδ₀ : 0 < δ₀ := lt_min (div_pos hrpos (by positivity)) hδ_cap
  have hdir : HasDerivAt (fun t : ℝ ↦ g₀ (x₀ + t • v)) (fderiv ℝ g₀ x₀ v) 0 := by
    let γ : ℝ → (S → ℝ) := fun t ↦ x₀ + t • v
    have hγ : HasDerivAt γ v 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have hγ0 : γ 0 = x₀ := by simp [γ]
    exact (by rw [hγ0]; exact (hg₀_diff x₀).hasFDerivAt :
      HasFDerivAt g₀ _ (γ 0)).comp_hasDerivAt 0 hγ
  obtain ⟨δ, hδ, hm_g0, hp_g0⟩ : ∃ δ ∈ Set.Ioo 0 δ₀, 0 < g₀ (x₀ - δ • v) ∧ g₀ (x₀ + δ • v) < 0 := by
    have hlim := hdir.tendsto_slope_zero
    simp only [zero_smul, zero_add, add_zero, show g₀ x₀ = 0 from hx₀_rate, sub_zero,
      smul_eq_mul] at hlim
    obtain ⟨ηs, hηs, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim
      (-fderiv ℝ g₀ x₀ v / 2) (by linarith)
    let δ : ℝ := min (ηs / 2) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hηs) (half_pos hδ₀)
    have hδ_lt' : δ < ηs := (min_le_left _ _).trans_lt (half_lt_self hηs)
    have hδ_dist_neg : dist (-δ) 0 < ηs := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt'
    have hδ_dist_pos : dist δ 0 < ηs := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt'
    refine ⟨δ, ⟨hδ_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)⟩, ?_, ?_⟩
    · have hlt := hball (by simp [hδ_pos.ne'] : -δ ∈ ({0}ᶜ : Set ℝ)) hδ_dist_neg
      rw [Real.dist_eq, abs_lt] at hlt
      have hneg : (-δ)⁻¹ * g₀ (x₀ + (-δ) • v) < 0 := by linarith
      have hpos : 0 < g₀ (x₀ + (-δ) • v) := by
        nlinarith [inv_lt_zero.mpr (neg_lt_zero.mpr hδ_pos)]
      simpa [sub_eq_add_neg, neg_smul] using hpos
    · have hlt := hball hδ_pos.ne' hδ_dist_pos
      rw [Real.dist_eq, abs_lt] at hlt
      have : δ⁻¹ * g₀ (x₀ + δ • v) < 0 := by linarith
      nlinarith [inv_pos.mpr hδ_pos]
  have hcont_m : Continuous (fun w : S → ℝ ↦ g₀ (x₀ + w - δ • v)) :=
    hg₀_diff.continuous.comp ((continuous_const.add continuous_id).sub continuous_const)
  have hcont_p : Continuous (fun w : S → ℝ ↦ g₀ (x₀ + w + δ • v)) :=
    hg₀_diff.continuous.comp ((continuous_const.add continuous_id).add continuous_const)
  obtain ⟨ρ₁, hρ₁, hb1⟩ := Metric.continuousAt_iff.mp
    (hcont_m.continuousAt (x := (0 : S → ℝ))) (g₀ (x₀ - δ • v) / 2) (half_pos hm_g0)
  obtain ⟨ρ₂, hρ₂, hb2⟩ := Metric.continuousAt_iff.mp
    (hcont_p.continuousAt (x := (0 : S → ℝ))) (-g₀ (x₀ + δ • v) / 2) (half_pos (neg_pos.mpr hp_g0))
  let εw : ℝ := min (rpos / 2) (min (ρ₁ / 2) (ρ₂ / 2))
  have hεw : 0 < εw := lt_min (half_pos hrpos) (lt_min (half_pos hρ₁) (half_pos hρ₂))
  let Rbound : ℝ := (∑ s : S, |x₀ s|) + rpos + 1
  have hRbound : 0 ≤ Rbound := by positivity
  let C_R : ℝ := (∑ r : ↥N.reactions, |α r| * ∏ s : S, Rbound ^ (r.val.1 s)) + 1
  have hCR_pos : 0 < C_R := by positivity
  let m₁ : ℝ := min (g₀ (x₀ - δ • v) / 2) (-g₀ (x₀ + δ • v) / 2)
  have hm₁ : 0 < m₁ := lt_min (half_pos hm_g0) (half_pos (neg_pos.mpr hp_g0))
  let η : ℝ := m₁ / (2 * C_R)
  refine ⟨δ, ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩, εw, hεw, η, div_pos hm₁ (by positivity), ?_⟩
  intro K hK w hw
  have hwt_le : ∀ t ∈ Set.Icc (-δ) δ, ∀ u, |(w + t • v) u| ≤ rpos := fun t ht u ↦ by
    have h1 : |w u| ≤ rpos / 2 := (hw u).le.trans (min_le_left _ _)
    have hsingle : |v u| ≤ ∑ s : S, |v s| :=
      Finset.single_le_sum (f := fun s : S ↦ |v s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
    have huv : |v u| ≤ vnorm := hsingle.trans (le_add_of_nonneg_right zero_le_one)
    have h2 : |t * v u| ≤ rpos / 2 := by
      rw [abs_mul]
      calc |t| * |v u| ≤ δ * vnorm := mul_le_mul (abs_le.mpr ht) huv (abs_nonneg _) hδ.1.le
        _ ≤ (rpos / (2 * vnorm)) * vnorm := mul_le_mul_of_nonneg_right
            (hδ.2.le.trans (min_le_left _ _)) hvnorm_pos.le
        _ = rpos / 2 := by field_simp [hvnorm_pos.ne']
    change |w u + t * v u| ≤ rpos
    exact (abs_add_le _ _).trans (by linarith)
  have hpos_t : ∀ t ∈ Set.Icc (-δ) δ, ∀ s, 0 < (x₀ + w + t • v) s := fun t ht s ↦ by
    simpa [add_assoc] using hball_pos (w + t • v) (hwt_le t ht) s
  have hwt_bound : ∀ t ∈ Set.Icc (-δ) δ, ∀ s, |(x₀ + w + t • v) s| ≤ Rbound := fun t ht s ↦ by
    have hx_le : |x₀ s| ≤ ∑ s : S, |x₀ s| :=
      Finset.single_le_sum (f := fun u : S ↦ |x₀ u|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
    have h1 := hwt_le t ht s
    calc |(x₀ + w + t • v) s| = |x₀ s + (w + t • v) s| := by simp [add_assoc]
      _ ≤ |x₀ s| + |(w + t • v) s| := abs_add_le _ _
      _ ≤ Rbound := by linarith
  have hw_dist : dist w 0 < min ρ₁ ρ₂ := by
    rw [dist_pi_lt_iff (lt_min hρ₁ hρ₂)]
    intro s
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    exact (hw s).trans_le (le_trans (min_le_right _ _)
      (min_le_min (half_le_self hρ₁.le) (half_le_self hρ₂.le)))
  have hdiff_lt : ∀ y : S → ℝ, (∀ s, |y s| ≤ Rbound) →
      |scalarRateOf N α K.rateConst y - g₀ y| < m₁ := fun y hy ↦ by
    have hb := scalarRateOf_diff_bound N α K.rateConst K₀.rateConst
      (div_pos hm₁ (by positivity)).le hK hy
    have hlt : ∑ r : ↥N.reactions, |α r| * ∏ s : S, Rbound ^ (r.val.1 s) < C_R := lt_add_one _
    calc |scalarRateOf N α K.rateConst y - g₀ y|
        ≤ η * ∑ r : ↥N.reactions, |α r| * ∏ s : S, Rbound ^ (r.val.1 s) := hb
      _ ≤ η * C_R := mul_le_mul_of_nonneg_left hlt.le (div_pos hm₁ (by positivity)).le
      _ = m₁ / 2 := by dsimp [η]; field_simp [hCR_pos.ne']
      _ < m₁ := half_lt_self hm₁
  have hm_g : g₀ (x₀ - δ • v) / 2 < g₀ (x₀ + w + (-δ) • v) := by
    have h1 := hb1 (lt_of_lt_of_le hw_dist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1
    simp only [add_zero, sub_eq_add_neg, neg_smul] at h1 ⊢
    linarith [h1.1]
  have hp_g : g₀ (x₀ + w + δ • v) < g₀ (x₀ + δ • v) / 2 := by
    have h2 := hb2 (lt_of_lt_of_le hw_dist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h2
    rw [add_zero] at h2
    linarith [h2.2]
  have hd1 := abs_lt.mp (hdiff_lt _ (hwt_bound (-δ) (Set.left_mem_Icc.mpr (neg_le_self hδ.1.le))))
  have hd2 := abs_lt.mp (hdiff_lt _ (hwt_bound δ (Set.right_mem_Icc.mpr (neg_le_self hδ.1.le))))
  have hm_k : 0 < scalarRateOf N α K.rateConst (x₀ + w + (-δ) • v) := by
    linarith [show m₁ ≤ g₀ (x₀ - δ • v) / 2 from min_le_left _ _]
  have hp_k : scalarRateOf N α K.rateConst (x₀ + w + δ • v) < 0 := by
    linarith [show m₁ ≤ -g₀ (x₀ + δ • v) / 2 from min_le_right _ _]
  exact solve_shift_root N hα K (neg_le_self hδ.1.le) hpos_t (mul_neg_of_pos_of_neg hm_k hp_k)

private lemma exists_k_ball_two_point_root {S : Type*} [Fintype S] (N : ReactionNetwork S)
    {v : S → ℝ} {α : ↥N.reactions → ℝ}
    (hα : ∀ r : ↥N.reactions, ReactionNetwork.reactionVector r.val = α r • v)
    (K₀ : MassActionKinetics N) {base : S → ℝ} {lo hi : ℝ} (hlo_hi : lo ≤ hi)
    (hpos_all : ∀ t ∈ Set.Icc lo hi, ∀ s, 0 < (base + t • v) s)
    (hsign : scalarRateOf N α K₀.rateConst (base + lo • v) *
      scalarRateOf N α K₀.rateConst (base + hi • v) < 0) :
    ∃ η > 0, ∀ K : MassActionKinetics N, (∀ r, |K.rateConst r - K₀.rateConst r| ≤ η) →
      ∃ t ∈ Set.Icc lo hi, base + t • v ∈ N.posEquilibria K.toPowerLawKinetics.rate := by
  let a := scalarRateOf N α K₀.rateConst (base + lo • v)
  let b := scalarRateOf N α K₀.rateConst (base + hi • v)
  have hab : a ≠ 0 ∧ b ≠ 0 := ⟨fun h ↦ by simp [a, h] at hsign, fun h ↦ by simp [b, h] at hsign⟩
  let R : ℝ := (∑ s : S, |(base + lo • v) s|) + (∑ s : S, |(base + hi • v) s|) + 1
  have hR_pos : 0 ≤ R := by positivity
  let C_R : ℝ := (∑ r : ↥N.reactions, |α r| * ∏ s : S, R ^ (r.val.1 s)) + 1
  have hCR_pos : 0 < C_R := by positivity
  let m : ℝ := min (|a| / 2) (|b| / 2)
  have hm : 0 < m := lt_min (half_pos (abs_pos.mpr hab.1)) (half_pos (abs_pos.mpr hab.2))
  let η : ℝ := m / (2 * C_R)
  refine ⟨η, div_pos hm (by positivity), fun K hK ↦ ?_⟩
  have hbound : ∀ t ∈ ({lo, hi} : Finset ℝ),
      |scalarRateOf N α K.rateConst (base + t • v) -
        scalarRateOf N α K₀.rateConst (base + t • v)| < m := by
    intro t ht
    have hsum_lo : 0 ≤ ∑ u : S, |(base + lo • v) u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsum_hi : 0 ≤ ∑ u : S, |(base + hi • v) u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx : ∀ s, |(base + t • v) s| ≤ R := fun s ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · have hle := Finset.single_le_sum (fun u _ ↦ abs_nonneg ((base + t • v) u))
          (Finset.mem_univ s)
        linarith
      · rw [Finset.mem_singleton.mp ht']
        have hle := Finset.single_le_sum (fun u _ ↦ abs_nonneg ((base + hi • v) u))
          (Finset.mem_univ s)
        linarith
    have hb := scalarRateOf_diff_bound N α K.rateConst K₀.rateConst
      (div_pos hm (by positivity)).le hK hx
    have hlt : ∑ r : ↥N.reactions, |α r| * ∏ s : S, R ^ (r.val.1 s) < C_R := lt_add_one _
    calc |scalarRateOf N α K.rateConst (base + t • v) -
            scalarRateOf N α K₀.rateConst (base + t • v)|
        ≤ η * ∑ r : ↥N.reactions, |α r| * ∏ s : S, R ^ (r.val.1 s) := hb
      _ ≤ η * C_R := mul_le_mul_of_nonneg_left hlt.le (div_pos hm (by positivity)).le
      _ = m / 2 := by dsimp [η]; field_simp [hCR_pos.ne']
      _ < m := half_lt_self hm
  have hda := abs_lt.mp ((hbound lo (Finset.mem_insert_self _ _)).trans_le (min_le_left _ _))
  have hdb := abs_lt.mp ((hbound hi
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans_le (min_le_right _ _))
  have hneg : scalarRateOf N α K.rateConst (base + lo • v) *
      scalarRateOf N α K.rateConst (base + hi • v) < 0 := by
    rcases lt_or_gt_of_ne hab.1 with ha | ha <;> rcases lt_or_gt_of_ne hab.2 with hb | hb
    · exact False.elim (by nlinarith [hsign])
    · exact mul_neg_of_neg_of_pos (by linarith [abs_of_neg ha]) (by linarith [abs_of_pos hb])
    · exact mul_neg_of_pos_of_neg (by linarith [abs_of_pos ha]) (by linarith [abs_of_neg hb])
    · exact False.elim (by nlinarith [hsign])
  exact solve_shift_root N hα K hlo_hi hpos_all hneg

private lemma mst_necessity_ext_agree {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (hrank : N.rank = 1) (K₀ : MassActionKinetics N) {x₀ : S → ℝ} {i₀ : S}
    (hx₀ : x₀ ∈ N.posEquilibria K₀.toPowerLawKinetics.rate)
    (hacr₀ : N.HasStableACR K₀.toPowerLawKinetics.rate i₀)
    (hAll : ∀ K : MassActionKinetics N,
      (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty →
        ∃ X : S, N.HasStableACR K.toPowerLawKinetics.rate X) :
    (N.projOneSpeciesReactions i₀).Nonempty ∧ N.ReactantsAgreeOutside i₀ := by
  classical
  obtain ⟨v, hv_mem, hv_ne, α, hα⟩ := N.rank_one_basis_vec hrank
  have hα_vec : ∀ r : ↥N.reactions, ReactionNetwork.reactionVector r.val = α r • v :=
    fun r ↦ (hα r).2
  let g₀ := scalarRateOf N α K₀.rateConst
  have hg₀_diff : Differentiable ℝ g₀ := scalarRateOf_differentiable N α K₀.rateConst
  have hx₀_rate : g₀ x₀ = 0 := by
    have h0 := ((ReactionNetwork.mem_posEquilibria_iff _ _).mp hx₀).2
    rw [speciesRate_eq_scalarRateOf N hα_vec K₀ x₀, smul_eq_zero] at h0
    exact h0.resolve_right hv_ne
  let d := fderiv ℝ g₀ x₀ v
  have hd_neg : d < 0 := by
    have hstab := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hacr₀).2 x₀ hx₀
    have hfd : fderiv ℝ (N.speciesRate K₀.toPowerLawKinetics.rate) x₀ v = d • v := by
      have h1 : HasFDerivAt (N.speciesRate K₀.toPowerLawKinetics.rate)
          ((fderiv ℝ g₀ x₀).smulRight v) x₀ :=
        ((hg₀_diff x₀).hasFDerivAt.smul_const v).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ speciesRate_eq_scalarRateOf N hα_vec K₀ y)
      rw [h1.fderiv]; rfl
    exact ((N.isLinearlyStableOnStoich_iff_of_rank_one hrank _ x₀ hv_mem hv_ne hfd).mp hstab).2
  obtain ⟨δ', hδ', εw', hεw', η', hη', hsolve₀⟩ :=
    exists_nbhd_root_along_dir N hα_vec K₀ hx₀.1 hx₀_rate hd_neg one_pos
  have hK₀_close : ∀ r, |K₀.rateConst r - K₀.rateConst r| ≤ η' := fun r ↦ by simp [hη'.le]
  have hvi₀_ne : v i₀ ≠ 0 := by
    intro hvi0
    obtain ⟨t, _, ht_mem⟩ := hsolve₀ K₀ hK₀_close ((εw' / 2) • Pi.single i₀ 1) fun s ↦ by
      by_cases hs : s = i₀ <;> simp [hs, abs_of_pos (half_pos hεw'), half_lt_self hεw', hεw']
    have heq := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hacr₀).1.2 _ ht_mem _ hx₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hvi0, mul_zero,
      mul_one, add_zero] at heq
    linarith
  have hproj : (N.projOneSpeciesReactions i₀).Nonempty := by
    obtain ⟨r, hr⟩ := N.reactions_nonempty
    have hrv := congrFun (hα ⟨r, hr⟩).2 i₀
    rw [ReactionNetwork.reactionVector_apply, Pi.smul_apply, smul_eq_mul] at hrv
    have hne_i0 : r.1 i₀ ≠ r.2 i₀ := fun heq ↦
      (mul_ne_zero (hα ⟨r, hr⟩).1 hvi₀_ne) (by rw [← hrv, heq, sub_self])
    exact ⟨(r.1 i₀, r.2 i₀), (N.mem_projOneSpeciesReactions_iff i₀).mpr ⟨r, hr, hne_i0, rfl, rfl⟩⟩
  refine ⟨hproj, ?_⟩
  let S' := {s : S // s ≠ i₀}
  let B : Finset (S' → ℕ) := Finset.univ.image fun r : ↥N.reactions ↦ fun s : S' ↦ r.val.1 s.val
  let extPoly : (↥N.reactions → ℝ) → (S' → ℕ) → ℝ → ℝ := fun k β u ↦
    ∑ r : ↥N.reactions, if (fun s : S' ↦ r.val.1 s.val) = β then α r * k r * u ^ (r.val.1 i₀) else 0
  have hg_expand : ∀ k : ↥N.reactions → ℝ, ∀ x : S → ℝ,
      scalarRateOf N α k x = ∑ β ∈ B, extPoly k β (x i₀) * ∏ s : S', (x s.val) ^ (β s) := by
    intro k x
    rw [scalarRateOf, ← Finset.sum_fiberwise_of_maps_to
      (g := fun r : ↥N.reactions ↦ fun s : S' ↦ r.val.1 s.val)
      (fun r _ ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [extPoly, Finset.sum_mul, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrβ : (fun s : S' ↦ r.val.1 s.val) = β := (Finset.mem_filter.mp hr).2
    have hprod : (∏ s : S, (x s) ^ (r.val.1 s)) =
        (x i₀) ^ (r.val.1 i₀) * ∏ s : S', (x s.val) ^ (β s) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ (x s) ^ (r.val.1 s)) (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_bij (s := Finset.univ.erase i₀) (t := (Finset.univ : Finset S'))
        (fun s hs ↦ ⟨s, (Finset.mem_erase.mp hs).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun s _ ↦ ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
        (fun s hs ↦ by rw [← hrβ])
    rw [hprod]; ring
  have hvanish_box : ∀ (K : MassActionKinetics N)
      (hacr : N.HasStableACR K.toPowerLawKinetics.rate i₀)
      (u₀ : ℝ) (base : S → ℝ) (hb_eq : base ∈ N.posEquilibria K.toPowerLawKinetics.rate)
      (hbu : base i₀ = u₀) (εw : ℝ) (hεw : 0 < εw)
      (hsolve : ∀ w : S → ℝ, (∀ s, |w s| < εw) →
        ∃ t : ℝ, base + w + t • v ∈ N.posEquilibria K.toPowerLawKinetics.rate),
      ∀ β ∈ B, extPoly K.rateConst β u₀ = 0 := by
    intro K hacr u₀ base hb_eq hbu εw hεw hsolve
    refine mvPoly_eq_zero_on_box Finset.univ B (fun β ↦ extPoly K.rateConst β u₀)
      (fun s : S' ↦ base s.val - εw) (fun s : S' ↦ base s.val + εw) (fun _ ↦ by linarith)
      (fun β₁ _ β₂ _ h ↦ funext fun s ↦ h s (Finset.mem_univ s)) (fun z hz ↦ ?_)
    let w : S → ℝ := fun s ↦ if hs : s = i₀ then 0 else z ⟨s, hs⟩ - base s
    have hw_bound : ∀ s, |w s| < εw := fun s ↦ by
      by_cases hs : s = i₀
      · simp [w, hs, hεw]
      · have hzs := hz ⟨s, hs⟩ (Finset.mem_univ _)
        have hws : w s = z ⟨s, hs⟩ - base s := dite_eq_right fun h ↦ absurd h hs
        rw [hws, abs_lt]
        constructor <;> linarith [hzs.1, hzs.2]
    obtain ⟨t, ht_mem⟩ := hsolve w hw_bound
    have heq := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hacr).1.2 _ ht_mem _ hb_eq
    have hwi0 : w i₀ = 0 := by simp [w]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwi0, add_zero] at heq
    have ht0 : t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hvi₀_ne
    subst ht0
    have hrate0 : scalarRateOf N α K.rateConst (base + w) = 0 := by
      have h0 := ((ReactionNetwork.mem_posEquilibria_iff _ _).mp ht_mem).2
      rw [speciesRate_eq_scalarRateOf N hα_vec K, smul_eq_zero] at h0
      simpa using h0.resolve_right hv_ne
    have hbw_i0 : (base + w) i₀ = u₀ := by simp [w, hbu]
    have hbw_ne : ∀ s : S', (base + w) s.val = z s := fun s ↦ by simp [w, s.property]
    rw [hg_expand] at hrate0
    simp only [hbw_i0, hbw_ne] at hrate0
    exact hrate0
  have hβ_zero_at_x0 : ∀ β ∈ B, extPoly K₀.rateConst β (x₀ i₀) = 0 :=
    hvanish_box K₀ hacr₀ (x₀ i₀) x₀ hx₀ rfl εw' hεw' fun w hw ↦
      let ⟨t, _, ht⟩ := hsolve₀ K₀ hK₀_close w hw; ⟨t, ht⟩
  have hdir_deriv : ∀ w : S → ℝ,
      HasDerivAt (fun t : ℝ ↦ g₀ (x₀ + t • w)) (fderiv ℝ g₀ x₀ w) 0 := fun w ↦ by
    let γ : ℝ → (S → ℝ) := fun t ↦ x₀ + t • w
    have hγ : HasDerivAt γ w 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have hγ0 : γ 0 = x₀ := by simp [γ]
    exact (by rw [hγ0]; exact (hg₀_diff x₀).hasFDerivAt :
      HasFDerivAt g₀ _ (γ 0)).comp_hasDerivAt 0 hγ
  have hc1_ne : fderiv ℝ g₀ x₀ (Pi.single i₀ 1) ≠ 0 := by
    have hother : ∀ j : S, j ≠ i₀ → fderiv ℝ g₀ x₀ (Pi.single j 1) = 0 := fun j hj ↦ by
      have hvan : ∀ ε ∈ Set.Ioo (-εw') εw', g₀ (x₀ + ε • Pi.single j 1) = 0 := fun ε hε ↦ by
        obtain ⟨t, _, ht_mem⟩ := hsolve₀ K₀ hK₀_close (ε • Pi.single j 1) fun s ↦ by
          by_cases hs : s = j <;> simp [hs, abs_lt.mpr hε, hεw']
        have heq := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hacr₀).1.2 _ ht_mem _ hx₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj.symm,
          mul_zero, add_zero] at heq
        have ht0 : t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hvi₀_ne
        subst ht0
        have h0 := ((ReactionNetwork.mem_posEquilibria_iff _ _).mp ht_mem).2
        rw [speciesRate_eq_scalarRateOf N hα_vec K₀, smul_eq_zero] at h0
        simpa [g₀] using h0.resolve_right hv_ne
      exact (hdir_deriv (Pi.single j 1)).unique
        ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hεw') hεw') hvan))
    have hv_sum : v = ∑ s : S, v s • Pi.single (M := fun _ : S ↦ ℝ) s 1 := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    have hd_eq : d = v i₀ * fderiv ℝ g₀ x₀ (Pi.single i₀ 1) := by
      change fderiv ℝ g₀ x₀ v = _
      conv_lhs => rw [hv_sum, map_sum]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hother j hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    intro h0; rw [h0, mul_zero] at hd_eq; linarith
  have hderiv_poly : ∀ β : S' → ℕ, DifferentiableAt ℝ (extPoly K₀.rateConst β) (x₀ i₀) :=
    fun β ↦ by
      have hterm : ∀ r : ↥N.reactions, DifferentiableAt ℝ
          (fun u : ℝ ↦ if (fun s : S' ↦ r.val.1 s.val) = β
            then α r * K₀.rateConst r * u ^ (r.val.1 i₀) else 0) (x₀ i₀) := fun r ↦ by
        by_cases hr : (fun s : S' ↦ r.val.1 s.val) = β
        · simp only [hr, ite_true]
          exact (differentiableAt_id.pow _).const_mul _
        · simp only [hr, ite_false]
          exact differentiableAt_const _
      convert DifferentiableAt.sum (u := Finset.univ) fun r _ ↦ hterm r using 1
      ext u; simp [extPoly]
  have hc1_expand : ∃ β₂ ∈ B, deriv (extPoly K₀.rateConst β₂) (x₀ i₀) ≠ 0 := by
    have hderiv2 : HasDerivAt (fun t : ℝ ↦ g₀ (x₀ + t • Pi.single (M := fun _ : S ↦ ℝ) i₀ 1))
        (∑ β ∈ B, (∏ s : S', (x₀ s.val) ^ (β s)) * deriv (extPoly K₀.rateConst β) (x₀ i₀)) 0 := by
      have hsum := HasDerivAt.sum (u := B) fun β _ ↦ by
        have hcomp : HasDerivAt (fun t : ℝ ↦ extPoly K₀.rateConst β (x₀ i₀ + t))
            (deriv (extPoly K₀.rateConst β) (x₀ i₀) * 1) 0 :=
          (hderiv_poly β).hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add (x₀ i₀))
            (add_zero (x₀ i₀)).symm
        rw [mul_one] at hcomp
        exact hcomp.const_mul (∏ s : S', (x₀ s.val) ^ (β s))
      have hfun : (fun t : ℝ ↦ g₀ (x₀ + t • Pi.single (M := fun _ : S ↦ ℝ) i₀ 1)) =
          ∑ β ∈ B, fun t : ℝ ↦
            (∏ s : S', (x₀ s.val) ^ (β s)) * extPoly K₀.rateConst β (x₀ i₀ + t) := by
        ext t; dsimp [g₀]; rw [hg_expand, Finset.sum_apply]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hprod :
            (∏ s : S', ((x₀ + t • Pi.single (M := fun _ : S ↦ ℝ) i₀ 1) s.val) ^ (β s)) =
              ∏ s : S', (x₀ s.val) ^ (β s) :=
          Finset.prod_congr rfl fun s _ ↦ by
            simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne s.property]
        have hi0 : (x₀ + t • Pi.single (M := fun _ : S ↦ ℝ) i₀ 1) i₀ = x₀ i₀ + t := by
          simp
        rw [hprod, hi0, mul_comm]
      rw [hfun]
      exact hsum
    have heq_sum := (hdir_deriv (Pi.single i₀ 1)).unique hderiv2
    by_contra hno; push Not at hno
    apply hc1_ne; rw [heq_sum]
    exact Finset.sum_eq_zero fun β hβ ↦ by simp [hno β hβ]
  obtain ⟨β₂, hβ₂_mem, hβ₂_deriv⟩ := hc1_expand
  obtain ⟨δ₀, hδ₀_pos, hδ₀_iso⟩ :
      ∃ δ₀ > 0, ∀ u : ℝ, |u - x₀ i₀| ≤ δ₀ → extPoly K₀.rateConst β₂ u = 0 → u = x₀ i₀ := by
    have hdiff_β₂ : HasDerivAt (extPoly K₀.rateConst β₂)
        (deriv (extPoly K₀.rateConst β₂) (x₀ i₀)) (x₀ i₀) :=
      (hderiv_poly β₂).hasDerivAt
    have hlim := hdiff_β₂.tendsto_slope_zero
    rw [hβ_zero_at_x0 β₂ hβ₂_mem] at hlim; simp only [sub_zero, smul_eq_mul] at hlim
    obtain ⟨η, hη, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim
      (|deriv (extPoly K₀.rateConst β₂) (x₀ i₀)| / 2) (half_pos (abs_pos.mpr hβ₂_deriv))
    refine ⟨η / 2, half_pos hη, fun u hu hu0 ↦ ?_⟩
    by_contra hne
    have hu_dist : dist (u - x₀ i₀) 0 < η := by
      rw [Real.dist_eq, sub_zero]; exact hu.trans_lt (half_lt_self hη)
    have hlt := hball (sub_ne_zero.mpr hne) hu_dist
    rw [add_sub_cancel, hu0, mul_zero, dist_zero_left, Real.norm_eq_abs] at hlt
    linarith [abs_pos.mpr hβ₂_deriv]
  let c₁ := fderiv ℝ g₀ x₀ (Pi.single i₀ 1)
  let r_ratio := -c₁ / d
  have hr_ratio_ne : r_ratio ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc1_ne) hd_neg.ne
  let ym : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr N.nonempty_species) x₀
  have hym : 0 < ym := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hx₀.1 s
  let vnorm : ℝ := (∑ s : S, |v s|) + 1
  have hvnorm_pos : 0 < vnorm := by positivity
  let e_i0 : S → ℝ := Pi.single (M := fun _ : S ↦ ℝ) i₀ 1
  obtain ⟨ε₀, hε₀_pos, hε₀_pos_all, hψ_neg⟩ : ∃ ε₀ > 0,
      (∀ t ∈ Set.Icc (min (r_ratio / 2 * ε₀) (3 * r_ratio / 2 * ε₀))
        (max (r_ratio / 2 * ε₀) (3 * r_ratio / 2 * ε₀)),
        ∀ s : S, 0 < (x₀ + ε₀ • e_i0 + t • v) s) ∧
      g₀ (x₀ + ε₀ • e_i0 + (r_ratio / 2 * ε₀) • v) *
        g₀ (x₀ + ε₀ • e_i0 + (3 * r_ratio / 2 * ε₀) • v) < 0 := by
    have hψ₁ : HasDerivAt (fun ε : ℝ ↦ g₀ (x₀ + ε • (e_i0 + (r_ratio / 2) • v)))
        (c₁ / 2) 0 := by
      have h := hdir_deriv (e_i0 + (r_ratio / 2) • v)
      have heq : fderiv ℝ g₀ x₀ (e_i0 + (r_ratio / 2) • v) = c₁ / 2 := by
        rw [map_add, map_smul, smul_eq_mul]
        change c₁ + (r_ratio / 2) * d = c₁ / 2
        simp only [r_ratio]; field_simp [hd_neg.ne]; ring
      rwa [heq] at h
    have hψ₂ : HasDerivAt (fun ε : ℝ ↦ g₀ (x₀ + ε • (e_i0 + (3 * r_ratio / 2) • v)))
        (-c₁ / 2) 0 := by
      have h := hdir_deriv (e_i0 + (3 * r_ratio / 2) • v)
      have heq : fderiv ℝ g₀ x₀ (e_i0 + (3 * r_ratio / 2) • v) = -c₁ / 2 := by
        rw [map_add, map_smul, smul_eq_mul]
        change c₁ + (3 * r_ratio / 2) * d = -c₁ / 2
        simp only [r_ratio]; field_simp [hd_neg.ne]; ring
      rwa [heq] at h
    have h1 := hψ₁.tendsto_slope_zero; have h2 := hψ₂.tendsto_slope_zero
    simp only [zero_smul, zero_add, add_zero, show g₀ x₀ = 0 from hx₀_rate, sub_zero,
      smul_eq_mul] at h1 h2
    obtain ⟨η, hη, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h1.mul h2)
      ((c₁ / 2) ^ 2 / 2) (by positivity)
    let ε₀ : ℝ := min (η / 2) (ym / (4 * (|r_ratio| * vnorm + 1)))
    have hε₀ : 0 < ε₀ := lt_min (half_pos hη) (div_pos hym (by positivity))
    have hε₀_dist : dist ε₀ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε₀]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)
    have hlt := hball hε₀.ne' hε₀_dist
    rw [Real.dist_eq, abs_lt] at hlt
    have hprod_neg : (ε₀⁻¹ * g₀ (x₀ + ε₀ • (e_i0 + (r_ratio / 2) • v))) *
        (ε₀⁻¹ * g₀ (x₀ + ε₀ • (e_i0 + (3 * r_ratio / 2) • v))) < 0 := by
      have : (c₁ / 2) * (-c₁ / 2) = -((c₁ / 2) ^ 2) := by ring
      linarith
    refine ⟨ε₀, hε₀, fun t ht s ↦ ?_, ?_⟩
    · have h1b : |ε₀ * e_i0 s| ≤ ym / 4 := by
        have hden : (4 : ℝ) ≤ 4 * (|r_ratio| * vnorm + 1) := by
          linarith [mul_nonneg (abs_nonneg r_ratio) hvnorm_pos.le]
        have hε_le : ε₀ ≤ ym / 4 := (min_le_right _ _).trans
          (div_le_div_of_nonneg_left hym.le four_pos hden)
        by_cases hs : s = i₀ <;> simp [e_i0, hs, abs_of_pos hε₀, hε_le, (div_pos hym four_pos).le]
      have hscale : ∀ c : ℝ, |c| ≤ 2 * |r_ratio| → |c * ε₀| ≤ 2 * |r_ratio| * ε₀ := fun c hc ↦ by
        rw [abs_mul, abs_of_pos hε₀]; exact mul_le_mul_of_nonneg_right hc hε₀.le
      have hc1 : |r_ratio / 2 * ε₀| ≤ 2 * |r_ratio| * ε₀ := hscale (r_ratio / 2) (by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [abs_nonneg r_ratio])
      have hc2 : |3 * r_ratio / 2 * ε₀| ≤ 2 * |r_ratio| * ε₀ := hscale (3 * r_ratio / 2) (by
        rw [abs_div, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3),
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_nonneg r_ratio])
      have ht_abs : |t| ≤ 2 * |r_ratio| * ε₀ := abs_le.mpr
        ⟨(le_min (neg_le_of_abs_le hc1) (neg_le_of_abs_le hc2)).trans ht.1,
         ht.2.trans (max_le (le_of_abs_le hc1) (le_of_abs_le hc2))⟩
      have htv : |v s| ≤ vnorm := (Finset.single_le_sum (f := fun u : S ↦ |v u|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans (le_add_of_nonneg_right zero_le_one)
      have h2b : |t * v s| ≤ ym / 2 := by
        rw [abs_mul]
        calc |t| * |v s| ≤ (2 * |r_ratio| * ε₀) * vnorm :=
              mul_le_mul ht_abs htv (abs_nonneg _) (by positivity)
          _ = 2 * (|r_ratio| * vnorm) * ε₀ := by ring
          _ ≤ 2 * (|r_ratio| * vnorm + 1) * (ym / (4 * (|r_ratio| * vnorm + 1))) := by
              gcongr
              · linarith
              · exact min_le_right _ _
          _ = ym / 2 := by
              field_simp [show |r_ratio| * vnorm + 1 ≠ 0 by positivity]; ring
      have hxs : ym ≤ x₀ s := Finset.inf'_le x₀ (Finset.mem_univ s)
      have hsum_le : |ε₀ * e_i0 s + t * v s| ≤ 3 * ym / 4 :=
        (abs_add_le (ε₀ * e_i0 s) (t * v s)).trans (by linarith)
      have hneg := neg_abs_le (ε₀ * e_i0 s + t * v s)
      change 0 < x₀ s + ε₀ * e_i0 s + t * v s
      linarith
    · have hrew1 : x₀ + ε₀ • (e_i0 + (r_ratio / 2) • v) =
          x₀ + ε₀ • e_i0 + (r_ratio / 2 * ε₀) • v := by
        rw [smul_add, smul_smul, mul_comm ε₀, add_assoc]
      have hrew2 : x₀ + ε₀ • (e_i0 + (3 * r_ratio / 2) • v) =
          x₀ + ε₀ • e_i0 + (3 * r_ratio / 2 * ε₀) • v := by
        rw [smul_add, smul_smul, mul_comm ε₀, add_assoc]
      rw [← hrew1, ← hrew2]
      have hmul_eq : (ε₀⁻¹ * g₀ (x₀ + ε₀ • (e_i0 + (r_ratio / 2) • v))) *
          (ε₀⁻¹ * g₀ (x₀ + ε₀ • (e_i0 + (3 * r_ratio / 2) • v))) * (ε₀ * ε₀) =
          g₀ (x₀ + ε₀ • (e_i0 + (r_ratio / 2) • v)) *
          g₀ (x₀ + ε₀ • (e_i0 + (3 * r_ratio / 2) • v)) := by
        field_simp [hε₀.ne']
      nlinarith [mul_pos hε₀ hε₀]
  let lo := min (r_ratio / 2 * ε₀) (3 * r_ratio / 2 * ε₀)
  let hi := max (r_ratio / 2 * ε₀) (3 * r_ratio / 2 * ε₀)
  have hsign_lohi : g₀ (x₀ + ε₀ • e_i0 + lo • v) *
      g₀ (x₀ + ε₀ • e_i0 + hi • v) < 0 := by
    rcases le_total (r_ratio / 2 * ε₀) (3 * r_ratio / 2 * ε₀) with hord | hord
    · simp only [lo, hi, min_eq_left hord, max_eq_right hord]
      exact hψ_neg
    · simp only [lo, hi, min_eq_right hord, max_eq_left hord]
      rw [mul_comm]
      exact hψ_neg
  obtain ⟨η₂, hη₂, hsolve₂⟩ := exists_k_ball_two_point_root N hα_vec K₀ (min_le_max : lo ≤ hi)
    hε₀_pos_all hsign_lohi
  have hcap1 : 0 < δ₀ / (|v i₀| + 1) := div_pos hδ₀_pos (by positivity)
  have hcap2 : 0 < |r_ratio| * ε₀ / 4 :=
    div_pos (mul_pos (abs_pos.mpr hr_ratio_ne) hε₀_pos) four_pos
  obtain ⟨δ, hδ, εw, hεw, η₁, hη₁, hsolve₁⟩ :=
    exists_nbhd_root_along_dir N hα_vec K₀ hx₀.1 hx₀_rate hd_neg (lt_min hcap1 hcap2)
  let η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁ hη₂
  have hU_prop : ∀ K : MassActionKinetics N, (∀ r, |K.rateConst r - K₀.rateConst r| ≤ η) →
      ∃ u_k : ℝ, |u_k - x₀ i₀| ≤ δ₀ ∧ ∀ β ∈ B, extPoly K.rateConst β u_k = 0 := by
    intro K hK
    have hK₁ : ∀ r, |K.rateConst r - K₀.rateConst r| ≤ η₁ := fun r ↦ (hK r).trans (min_le_left _ _)
    have hK₂ : ∀ r, |K.rateConst r - K₀.rateConst r| ≤ η₂ := fun r ↦ (hK r).trans (min_le_right _ _)
    obtain ⟨t₁, ht₁, hx₁⟩ := hsolve₁ K hK₁ 0 fun _ ↦ by simpa using hεw
    have hacr_k : N.HasStableACR K.toPowerLawKinetics.rate i₀ := by
      obtain ⟨X, hX⟩ := hAll K ⟨_, hx₁⟩
      by_cases hXi : X = i₀
      · rwa [← hXi]
      · exfalso
        by_cases hvX : v X = 0
        · obtain ⟨t₃, _, hx₃⟩ := hsolve₁ K hK₁ ((εw / 2) • Pi.single X 1) fun s ↦ by
            by_cases hs : s = X <;> simp [hs, abs_of_pos (half_pos hεw), half_lt_self hεw, hεw]
          have heq := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hX).1.2 _ hx₃ _ hx₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvX, mul_zero, add_zero,
            Pi.single_eq_same] at heq
          linarith
        · obtain ⟨t₂, ht₂, hx₂⟩ := hsolve₂ K hK₂
          have ht₂_ne : t₂ ≠ t₁ := by
            have ht₁_abs : |t₁| ≤ |r_ratio| * ε₀ / 4 :=
              (abs_le.mpr ht₁).trans (hδ.2.le.trans (min_le_right _ _))
            have ht₂_abs : |r_ratio| * ε₀ / 2 ≤ |t₂| := by
              rcases le_total 0 r_ratio with hr | hr
              · have h1 : r_ratio / 2 * ε₀ ≤ t₂ :=
                  le_trans (le_min le_rfl (by nlinarith)) ht₂.1
                calc |r_ratio| * ε₀ / 2 = r_ratio / 2 * ε₀ := by rw [abs_of_nonneg hr]; ring
                  _ ≤ t₂ := h1
                  _ ≤ |t₂| := le_abs_self _
              · have h1 : t₂ ≤ r_ratio / 2 * ε₀ :=
                  le_trans ht₂.2 (max_le le_rfl (by nlinarith))
                calc |r_ratio| * ε₀ / 2 = -(r_ratio / 2 * ε₀) := by rw [abs_of_nonpos hr]; ring
                  _ ≤ -t₂ := by linarith
                  _ ≤ |t₂| := neg_le_abs _
            intro heq; subst heq; linarith [mul_pos (abs_pos.mpr hr_ratio_ne) hε₀_pos]
          have heq := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hX).1.2 _ hx₂ _ hx₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero,
            e_i0, Pi.single_eq_of_ne hXi] at heq
          exact hvX ((mul_eq_zero.mp (by linarith : (t₂ - t₁) * v X = 0)).resolve_left
            (sub_ne_zero.mpr ht₂_ne))
    refine ⟨(x₀ + t₁ • v) i₀, ?_, hvanish_box K hacr_k _ (x₀ + t₁ • v)
      (by simpa only [add_zero] using hx₁) rfl εw hεw fun w hw ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul]
      calc |t₁| * |v i₀| ≤ δ * |v i₀| := mul_le_mul_of_nonneg_right (abs_le.mpr ht₁) (abs_nonneg _)
        _ ≤ (δ₀ / (|v i₀| + 1)) * |v i₀| := mul_le_mul_of_nonneg_right
            (hδ.2.le.trans (min_le_left _ _)) (abs_nonneg _)
        _ ≤ (δ₀ / (|v i₀| + 1)) * (|v i₀| + 1) := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) (div_nonneg hδ₀_pos.le (by positivity))
        _ = δ₀ := div_mul_cancel₀ _ (by positivity)
    · obtain ⟨tw, _, hxw⟩ := hsolve₁ K hK₁ w hw
      refine ⟨tw - t₁, ?_⟩
      have hvec : x₀ + t₁ • v + w + (tw - t₁) • v = x₀ + w + tw • v := by
        ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rwa [hvec]
  intro y₁ hy₁ y₂ hy₂ j hj
  by_contra hne
  let r₁_sub : ↥N.reactions := ⟨(y₁, (N.mem_reactantComplexes_iff.mp hy₁).choose),
    (N.mem_reactantComplexes_iff.mp hy₁).choose_spec⟩
  let r₂_sub : ↥N.reactions := ⟨(y₂, (N.mem_reactantComplexes_iff.mp hy₂).choose),
    (N.mem_reactantComplexes_iff.mp hy₂).choose_spec⟩
  let β₁ : S' → ℕ := fun s ↦ r₁_sub.val.1 s.val
  let β₂' : S' → ℕ := fun s ↦ r₂_sub.val.1 s.val
  have hβ₁_ne_β₂' : β₁ ≠ β₂' := fun heq ↦ hne (congrFun heq ⟨j, hj⟩)
  obtain ⟨β_diff, hβ_diff_ne, r_pick, hr_eq⟩ :
      ∃ β' : S' → ℕ, β' ≠ β₂ ∧ ∃ r : ↥N.reactions, (fun s : S' ↦ r.val.1 s.val) = β' := by
    by_cases h1 : β₁ = β₂
    · exact ⟨β₂', fun h2 ↦ hβ₁_ne_β₂' (h1.trans h2.symm), r₂_sub, rfl⟩
    · exact ⟨β₁, h1, r₁_sub, rfl⟩
  let K' : MassActionKinetics N :=
    { rateConst := fun r ↦ if r = r_pick then K₀.rateConst r_pick + η else K₀.rateConst r
      rateConst_pos := fun r ↦ by
        split_ifs <;> linarith [K₀.rateConst_pos r, K₀.rateConst_pos r_pick, hη_pos] }
  obtain ⟨u', hu'_iso, hu'_zero⟩ := hU_prop K' fun r ↦ by
    by_cases h : r = r_pick <;> simp [K', h, abs_of_pos hη_pos, hη_pos.le]
  have hext_eq : extPoly K'.rateConst β₂ u' = extPoly K₀.rateConst β₂ u' := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : (fun s : S' ↦ r.val.1 s.val) = β₂
    · have hrne : r ≠ r_pick := fun heq ↦ by subst heq; exact hβ_diff_ne (hr_eq.symm.trans hr)
      simp [hr, K', hrne]
    · simp [hr]
  have hu'_eq : u' = x₀ i₀ := hδ₀_iso u' hu'_iso (hext_eq ▸ hu'_zero β₂ hβ₂_mem)
  have hβ_mem : β_diff ∈ B := hr_eq ▸ Finset.mem_image.mpr ⟨r_pick, Finset.mem_univ _, rfl⟩
  have h1 := hu'_zero β_diff hβ_mem
  rw [hu'_eq] at h1
  have hdiff : extPoly K'.rateConst β_diff (x₀ i₀) - extPoly K₀.rateConst β_diff (x₀ i₀) =
      α r_pick * η * (x₀ i₀) ^ (r_pick.val.1 i₀) := by
    simp only [extPoly, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single r_pick]
    · simp only [hr_eq, ite_true, K']; ring
    · intro r _ hrne; split_ifs <;> simp [K', hrne]
    · intro h; exact absurd (Finset.mem_univ r_pick) h
  rw [h1, hβ_zero_at_x0 β_diff hβ_mem, sub_self] at hdiff
  exact (mul_ne_zero (mul_ne_zero (hα r_pick).1 hη_pos.ne') (pow_ne_zero _ (hx₀.1 i₀).ne'))
    hdiff.symm

private lemma mstLaurent_nonneg_deriv_at_sInf {S : Type*} {N : ReactionNetwork S}
    {i₀ : S} (K : MassActionKinetics N)
    (s : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card)
    {u_star : ℝ} (hu_gt : (1 / 2 : ℝ) < u_star)
    (hu_zero : N.mstLaurent i₀ K s u_star = 0)
    (hu_neg_left : ∀ u ∈ Set.Ico (1 / 2 : ℝ) u_star, N.mstLaurent i₀ K s u < 0)
    {dL : ℝ} (hderiv_L : HasDerivAt (N.mstLaurent i₀ K s) dL u_star) :
    0 ≤ dL := by
  refine ge_of_tendsto hderiv_L.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) - u_star < 0 by linarith)] with t ht
  have hlt : N.mstLaurent i₀ K s (u_star + t) < 0 :=
    hu_neg_left (u_star + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hu_zero, sub_zero, smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) hlt.le

private lemma mst_necessity_hasMstPattern {S : Type*} [Fintype S] (N : ReactionNetwork S)
    (hrank : N.rank = 1) {i₀ : S} (hne : (N.projOneSpeciesReactions i₀).Nonempty)
    (hagree : N.ReactantsAgreeOutside i₀)
    (hK₀ : ∃ K : MassActionKinetics N, (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty)
    (hAll : ∀ K : MassActionKinetics N,
      (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty →
        ∃ X : S, N.HasStableACR K.toPowerLawKinetics.rate X) :
    ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀) := by
  classical
  obtain ⟨v, hv_mem, hv_ne, hv_i0, β, hβ_i0, hfac⟩ :=
    N.speciesRate_factor_of_rank_one hrank hne hagree
  obtain ⟨_, _, _, _, hrv⟩ := N.rank_one_basis_at hrank hne
  have hrall : ∀ r ∈ N.reactions, r.1 i₀ ≠ r.2 i₀ := fun r hr ↦ (hrv r hr).2
  have hloop : ∀ p ∈ N.projOneSpeciesReactions i₀, p.1 ≠ p.2 :=
    fun _ hp ↦ N.ne_of_mem_projOneSpeciesReactions hp
  let R := N.projOneSpeciesReactions i₀
  let a := oneSpeciesOrderEmb R
  let ρ := N.arrowDiagramAt i₀
  have hp_pos : 1 ≤ (oneSpeciesReactants R).card := by
    obtain ⟨p, hp⟩ := hne
    exact Finset.card_pos.mpr ⟨p.1, mem_oneSpeciesReactants_iff.mpr ⟨p.2, hp⟩⟩
  have hnr : ∃ j, ρ j ≠ .right := by
    by_contra h; push Not at h
    obtain ⟨K, x, hx⟩ := hK₀
    have hrate0 := ((ReactionNetwork.mem_posEquilibria_iff _ _).mp hx).2
    rw [hfac K x, smul_eq_zero, smul_eq_zero] at hrate0
    have hext_pos : 0 < ∏ s : S, (x s) ^ (β s) := Finset.prod_pos fun s _ ↦ pow_pos (hx.1 s) _
    have hP0 : 0 < ∑ j, N.oneSpeciesCoeff i₀ K (a j) * (x i₀) ^ (a j) :=
      Finset.sum_pos (fun j _ ↦ mul_pos (N.oneSpeciesCoeff_pos_of_arrowSign_right K hrall
        (oneSpeciesOrderEmb_mem R j) (h j)) (pow_pos (hx.1 i₀) _))
        ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
    rcases hrate0 with h1 | h2 | h3 <;> [exact hext_pos.ne' h1; exact hP0.ne' h2; exact hv_ne h3]
  have hnl : ∃ j, ρ j ≠ .left := by
    by_contra h; push Not at h
    obtain ⟨K, x, hx⟩ := hK₀
    have hrate0 := ((ReactionNetwork.mem_posEquilibria_iff _ _).mp hx).2
    rw [hfac K x, smul_eq_zero, smul_eq_zero] at hrate0
    have hext_pos : 0 < ∏ s : S, (x s) ^ (β s) := Finset.prod_pos fun s _ ↦ pow_pos (hx.1 s) _
    have hPneg : ∑ j, N.oneSpeciesCoeff i₀ K (a j) * (x i₀) ^ (a j) < 0 := by
      rw [← neg_pos, ← Finset.sum_neg_distrib]
      exact Finset.sum_pos (fun j _ ↦ by
        rw [← neg_mul]; exact mul_pos (neg_pos.mpr (N.oneSpeciesCoeff_neg_of_arrowSign_left K hrall
          (oneSpeciesOrderEmb_mem R j) (h j))) (pow_pos (hx.1 i₀) _))
        ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
    rcases hrate0 with h1 | h2 | h3 <;> [exact hext_pos.ne' h1; exact hPneg.ne h2; exact hv_ne h3]
  have hmono : ∀ s t : Fin (oneSpeciesReactants R).card, s < t →
      ¬ ((ρ s = .left ∨ ρ s = .both) ∧ (ρ t = .right ∨ ρ t = .both)) := by
    rintro s t hst ⟨hs, ht⟩
    obtain ⟨p_s, hp_s, hp_s1, hp_s_lt⟩ : ∃ p ∈ R, p.1 = a s ∧ p.2 < a s := by
      rcases hs with h | h
      · exact exists_left_of_arrowSignAt_eq_left hloop (oneSpeciesOrderEmb_mem R s) h
      · exact ((arrowSignAt_eq_both_iff hloop (a s)).mp h).2
    obtain ⟨p_t, hp_t, hp_t1, hp_t_lt⟩ : ∃ p ∈ R, p.1 = a t ∧ a t < p.2 := by
      rcases ht with h | h
      · exact exists_right_of_arrowSignAt_eq_right (oneSpeciesOrderEmb_mem R t) h
      · exact ((arrowSignAt_eq_both_iff hloop (a t)).mp h).1
    obtain ⟨r_s, hr_s, _, hr_s1, hr_s2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp_s
    obtain ⟨r_t, hr_t, _, hr_t1, hr_t2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp_t
    let rs : ↥N.reactions := ⟨r_s, hr_s⟩
    let rt : ↥N.reactions := ⟨r_t, hr_t⟩
    have hrs_ne_rt : rs ≠ rt := fun h ↦
      hst.ne (a.injective (by have h1 : rs.val.1 i₀ = rt.val.1 i₀ := by rw [h]
                              rwa [hr_s1, hp_s1, hr_t1, hp_t1] at h1))
    let M : ℝ := ∑ r : ↥N.reactions, |(r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ)|
    let A : ℕ := a ⟨(oneSpeciesReactants R).card - 1, Nat.sub_lt hp_pos zero_lt_one⟩
    let ε : ℝ := 1 / (4 * ((oneSpeciesReactants R).card : ℝ) * (M + 1) * ((2 : ℝ) ^ A + 1))
    have hε : 0 < ε := by positivity
    let ks : ℝ := 1 / ((r_s.1 i₀ : ℝ) - (r_s.2 i₀ : ℝ))
    let kt : ℝ := 1 / ((r_t.2 i₀ : ℝ) - (r_t.1 i₀ : ℝ))
    have hks : 0 < ks := div_pos one_pos (sub_pos.mpr (by exact_mod_cast
      (by rw [hr_s1, hr_s2, hp_s1]; exact hp_s_lt : r_s.2 i₀ < r_s.1 i₀)))
    have hkt : 0 < kt := div_pos one_pos (sub_pos.mpr (by exact_mod_cast
      (by rw [hr_t1, hr_t2, hp_t1]; exact hp_t_lt : r_t.1 i₀ < r_t.2 i₀)))
    let K : MassActionKinetics N :=
      { rateConst := fun r ↦ if r = rs then ks else if r = rt then kt else ε
        rateConst_pos := fun r ↦ by split_ifs <;> assumption }
    have hcoeff_err : ∀ q : Fin (oneSpeciesReactants R).card,
        |N.oneSpeciesCoeff i₀ K (a q) - (if q = s then -1 else if q = t then 1 else 0)| ≤
          ε * M := by
      intro q
      have hsub : N.oneSpeciesCoeff i₀ K (a q) -
          (if q = s then -1 else if q = t then 1 else 0) =
          ∑ r : ↥N.reactions, if r.val.1 i₀ = a q ∧ r ≠ rs ∧ r ≠ rt
            then ε * ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ)) else 0 := by
        rw [oneSpeciesCoeff_def]
        have hne_s : (r_s.1 i₀ : ℝ) - (r_s.2 i₀ : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast
            (by rw [hr_s1, hr_s2, hp_s1]; exact hp_s_lt : r_s.2 i₀ < r_s.1 i₀)))
        have hne_t : (r_t.2 i₀ : ℝ) - (r_t.1 i₀ : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast
            (by rw [hr_t1, hr_t2, hp_t1]; exact hp_t_lt : r_t.1 i₀ < r_t.2 i₀)))
        have h1 : ∀ r : ↥N.reactions,
            @ite _ (r.val.1 i₀ = a q) (Classical.dec _)
              (K.rateConst r * ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ))) 0 =
              (if r = rs ∧ q = s then -1 else 0) + (if r = rt ∧ q = t then 1 else 0) +
                (if r.val.1 i₀ = a q ∧ r ≠ rs ∧ r ≠ rt
                  then ε * ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ)) else 0) := by
          intro r
          by_cases hrrs : r = rs
          · subst hrrs
            have hrs1 : rs.val.1 i₀ = a s := hr_s1.trans hp_s1
            have hq_eq : (rs.val.1 i₀ = a q) ↔ q = s :=
              ⟨fun h ↦ a.injective (hrs1 ▸ h.symm), fun h ↦ h ▸ hrs1⟩
            by_cases hqs : q = s
            · simp only [hq_eq.mpr hqs, hqs, ite_true, hrs_ne_rt, false_and, ite_false,
                ne_eq, not_true_eq_false, and_false, add_zero, K, ks]
              have hval : (1 / ((r_s.1 i₀ : ℝ) - (r_s.2 i₀ : ℝ))) *
                  ((r_s.2 i₀ : ℝ) - (r_s.1 i₀ : ℝ)) = -1 := by
                field_simp [hne_s]; ring
              simpa [rs, ← hrs1] using hval
            · simp [hqs, (not_congr hq_eq).mpr hqs, hrs_ne_rt]
          · by_cases hrrt : r = rt
            · subst hrrt
              have hrt1 : rt.val.1 i₀ = a t := hr_t1.trans hp_t1
              have hq_eq : (rt.val.1 i₀ = a q) ↔ q = t :=
                ⟨fun h ↦ a.injective (hrt1 ▸ h.symm), fun h ↦ h ▸ hrt1⟩
              by_cases hqt : q = t
              · simp only [hq_eq.mpr hqt, hqt, hrrs, ite_true, ite_false, false_and, zero_add,
                  ne_eq, not_true_eq_false, and_false, add_zero, K, kt]
                have hval : (1 / ((r_t.2 i₀ : ℝ) - (r_t.1 i₀ : ℝ))) *
                    ((r_t.2 i₀ : ℝ) - (r_t.1 i₀ : ℝ)) = 1 := by
                  field_simp [hne_t]
                simpa [rt, ← hrt1] using hval
              · simp [hqt, (not_congr hq_eq).mpr hqt, hrrs]
            · by_cases hq : r.val.1 i₀ = a q <;> simp [hq, hrrs, hrrt, K]
        simp_rw [h1, Finset.sum_add_distrib]
        have hs1 : (∑ r : ↥N.reactions, if r = rs ∧ q = s then (-1 : ℝ) else 0) =
            if q = s then -1 else 0 := by by_cases hqs : q = s <;> simp [hqs]
        have ht1 : (∑ r : ↥N.reactions, if r = rt ∧ q = t then (1 : ℝ) else 0) =
            if q = t then 1 else 0 := by by_cases hqt : q = t <;> simp [hqt]
        rw [hs1, ht1]
        by_cases hqs : q = s <;> by_cases hqt : q = t <;>
          simp [hqs, hqt, hst.ne, hst.ne']
      rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      split_ifs
      · rw [abs_mul, abs_of_pos hε]
      · rw [abs_zero]; exact mul_nonneg hε.le (abs_nonneg _)
    have hpow_bound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ q : Fin (oneSpeciesReactants R).card,
        u ^ ((a q : ℤ) - (a s : ℤ)) ≤ (2 : ℝ) ^ A := fun u hu q ↦ by
      have ha_le : a q ≤ A := a.monotone (by simp [Fin.le_def]; omega)
      have hu_nonneg : 0 ≤ u := by linarith [hu.1]
      have hu_ge1 : (1 : ℝ) ≤ 2 := by norm_num
      by_cases hle : (a s : ℤ) ≤ a q
      · calc u ^ ((a q : ℤ) - (a s : ℤ)) ≤ (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) :=
              zpow_le_zpow_left₀ (by omega) hu_nonneg hu.2
          _ ≤ (2 : ℝ) ^ (A : ℤ) := zpow_le_zpow_right₀ hu_ge1 (by omega)
          _ = (2 : ℝ) ^ A := zpow_natCast 2 A
      · by_cases hu1 : u ≤ 1
        · have hz : 0 ≤ (a s : ℤ) - (a q : ℤ) := by omega
          have hinv_le : u⁻¹ ≤ (2 : ℝ) := by
            rw [inv_le_comm₀ (by linarith [hu.1]) two_pos]; linarith [hu.1]
          have has_le : a s ≤ A := a.monotone (by simp [Fin.le_def]; omega)
          calc u ^ ((a q : ℤ) - (a s : ℤ))
              = (u⁻¹) ^ ((a s : ℤ) - (a q : ℤ)) := by
                rw [← neg_sub (a s : ℤ) (a q : ℤ), zpow_neg, inv_zpow]
            _ ≤ (2 : ℝ) ^ ((a s : ℤ) - (a q : ℤ)) :=
                zpow_le_zpow_left₀ hz (inv_nonneg.mpr hu_nonneg) hinv_le
            _ ≤ (2 : ℝ) ^ (A : ℤ) := zpow_le_zpow_right₀ hu_ge1 (by omega)
            _ = (2 : ℝ) ^ A := zpow_natCast 2 A
        · have hu1' : 1 ≤ u := le_of_not_ge hu1
          calc u ^ ((a q : ℤ) - (a s : ℤ)) ≤ u ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ hu1' (by omega)
            _ = 1 := zpow_zero u
            _ ≤ (2 : ℝ) ^ A := one_le_pow₀ hu_ge1
    have herr_lt : ((oneSpeciesReactants R).card : ℝ) * (ε * M * (2 : ℝ) ^ A) < 1 / 2 := by
      have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hcard_pos : (0 : ℝ) < ((oneSpeciesReactants R).card : ℝ) := by
        exact_mod_cast hp_pos
      have hposM : 0 < M + 1 := by positivity
      have hposA : (0 : ℝ) < (2 : ℝ) ^ A + 1 := by positivity
      have h1 : M ≤ M + 1 := by linarith
      have h2 : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ A + 1 := by linarith
      calc ((oneSpeciesReactants R).card : ℝ) * (ε * M * (2 : ℝ) ^ A)
          ≤ ((oneSpeciesReactants R).card : ℝ) * (ε * (M + 1) * ((2 : ℝ) ^ A + 1)) := by
              gcongr
        _ = 1 / 4 := by
              dsimp only [ε]
              field_simp [hcard_pos.ne', hposM.ne', hposA.ne']
        _ < 1 / 2 := by norm_num
    have htwoA_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ A := one_le_pow₀ (by norm_num)
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hεM_nonneg : 0 ≤ ε * M := mul_nonneg hε.le hM_nonneg
    have hεM_lt : ε * M < 1 / 2 := by
      have hcard1 : (1 : ℝ) ≤ ((oneSpeciesReactants R).card : ℝ) := by exact_mod_cast hp_pos
      calc ε * M ≤ 1 * (ε * M * 1) := by ring_nf; rfl
        _ ≤ ((oneSpeciesReactants R).card : ℝ) * (ε * M * (2 : ℝ) ^ A) := by gcongr
        _ < 1 / 2 := herr_lt
    have h_low : N.mstLaurent i₀ K s (1 / 2) < 0 := by
      have hterm : ∀ q, N.oneSpeciesCoeff i₀ K (a q) *
          (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) ≤
          (if q = s then -1 else if q = t then (1 / 2 : ℝ) else 0) +
            ε * M * (2 : ℝ) ^ A := fun q ↦ by
        have herr := (abs_le.mp (hcoeff_err q)).2
        have hpb := hpow_bound (1 / 2) ⟨le_rfl, by norm_num⟩ q
        have h0 : 0 ≤ (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := zpow_nonneg (by norm_num) _
        by_cases hqs : q = s
        · subst hqs
          simp only [ite_true, sub_self, zpow_zero, mul_one] at herr ⊢
          have hpos_err : 0 ≤ ε * M * (2 : ℝ) ^ A := mul_nonneg hεM_nonneg (by positivity)
          have h1 : N.oneSpeciesCoeff i₀ K (a q) ≤ -1 + ε * M := by linarith
          have h2 : ε * M ≤ ε * M * (2 : ℝ) ^ A := le_mul_of_one_le_right hεM_nonneg htwoA_ge1
          linarith
        · by_cases hqt : q = t
          · subst hqt
            simp only [hqs, ite_false, ite_true] at herr ⊢
            have halt : a s < a q := oneSpeciesOrderEmb_strictMono R hst
            have hp_le : (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) ≤ 1 / 2 := by
              rw [show (a q : ℤ) - (a s : ℤ) = ((a q - a s : ℕ) : ℤ) by omega, zpow_natCast]
              exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_eq
                (pow_one _)
            have hc_le : N.oneSpeciesCoeff i₀ K (a q) ≤ 1 + ε * M := by linarith
            calc N.oneSpeciesCoeff i₀ K (a q) * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ))
                ≤ (1 + ε * M) * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) :=
                    mul_le_mul_of_nonneg_right hc_le h0
              _ = 1 * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) +
                    ε * M * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := by ring
              _ ≤ 1 / 2 + ε * M * (2 : ℝ) ^ A := by
                  rw [one_mul]; exact add_le_add hp_le (mul_le_mul_of_nonneg_left hpb hεM_nonneg)
          · simp only [hqs, hqt, ite_false, sub_zero] at herr ⊢
            calc N.oneSpeciesCoeff i₀ K (a q) * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ))
                ≤ (ε * M) * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) :=
                    mul_le_mul_of_nonneg_right herr h0
              _ ≤ ε * M * (2 : ℝ) ^ A := mul_le_mul_of_nonneg_left hpb hεM_nonneg
              _ = 0 + ε * M * (2 : ℝ) ^ A := (zero_add _).symm
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun q _ ↦ hterm q
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hmain : (∑ q : Fin (oneSpeciesReactants R).card,
          if q = s then (-1 : ℝ) else if q = t then 1 / 2 else 0) = -1 / 2 := by
        calc (∑ q : Fin (oneSpeciesReactants R).card,
              if q = s then (-1 : ℝ) else if q = t then (1 / 2 : ℝ) else 0)
            = (∑ q : Fin (oneSpeciesReactants R).card, if q = s then (-1 : ℝ) else 0) +
              (∑ q : Fin (oneSpeciesReactants R).card, if q = t then (1 / 2 : ℝ) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hqs : q = s
              · simp [hqs, hst.ne]
              · by_cases hqt : q = t
                · simp [hqt, hst.ne']
                · simp [hqs, hqt]
          _ = -1 + 1 / 2 := by simp
          _ = -1 / 2 := by norm_num
      change (∑ q : Fin (oneSpeciesReactants R).card,
        N.oneSpeciesCoeff i₀ K (a q) * (1 / 2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ))) < 0
      linarith
    have h_high : 0 < N.mstLaurent i₀ K s 2 := by
      have hterm : ∀ q,
          (if q = s then -1 else if q = t then (2 : ℝ) else 0) - ε * M * (2 : ℝ) ^ A ≤
          N.oneSpeciesCoeff i₀ K (a q) * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := fun q ↦ by
        have herr := (abs_le.mp (hcoeff_err q)).1
        have hpb := hpow_bound 2 ⟨by norm_num, le_rfl⟩ q
        have h0 : 0 ≤ (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := zpow_nonneg (by norm_num) _
        by_cases hqs : q = s
        · subst hqs
          simp only [ite_true, sub_self, zpow_zero, mul_one] at herr ⊢
          have h1 : -1 - ε * M ≤ N.oneSpeciesCoeff i₀ K (a q) := by linarith
          have h2 : ε * M ≤ ε * M * (2 : ℝ) ^ A := le_mul_of_one_le_right hεM_nonneg htwoA_ge1
          linarith
        · by_cases hqt : q = t
          · subst hqt
            simp only [hqs, ite_false, ite_true] at herr ⊢
            have halt : a s < a q := oneSpeciesOrderEmb_strictMono R hst
            have hp_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := by
              rw [show (a q : ℤ) - (a s : ℤ) = ((a q - a s : ℕ) : ℤ) by omega, zpow_natCast]
              exact (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
            have hc_ge : 1 - ε * M ≤ N.oneSpeciesCoeff i₀ K (a q) := by linarith
            calc (2 : ℝ) - ε * M * (2 : ℝ) ^ A
                ≤ 1 * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) -
                    ε * M * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := by
                  rw [one_mul]
                  exact sub_le_sub hp_ge (mul_le_mul_of_nonneg_left hpb hεM_nonneg)
              _ = (1 - ε * M) * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := by ring
              _ ≤ N.oneSpeciesCoeff i₀ K (a q) * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) :=
                  mul_le_mul_of_nonneg_right hc_ge h0
          · simp only [hqs, hqt, ite_false, sub_zero] at herr ⊢
            calc 0 - ε * M * (2 : ℝ) ^ A = -(ε * M * (2 : ℝ) ^ A) := zero_sub _
              _ ≤ -(ε * M * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ))) :=
                  neg_le_neg (mul_le_mul_of_nonneg_left hpb hεM_nonneg)
              _ = (-(ε * M)) * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) := by ring
              _ ≤ N.oneSpeciesCoeff i₀ K (a q) * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ)) :=
                  mul_le_mul_of_nonneg_right (by linarith) h0
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun q _ ↦ hterm q
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hmain : (∑ q : Fin (oneSpeciesReactants R).card,
          if q = s then (-1 : ℝ) else if q = t then (2 : ℝ) else 0) = 1 := by
        calc (∑ q : Fin (oneSpeciesReactants R).card,
              if q = s then (-1 : ℝ) else if q = t then (2 : ℝ) else 0)
            = (∑ q : Fin (oneSpeciesReactants R).card, if q = s then (-1 : ℝ) else 0) +
              (∑ q : Fin (oneSpeciesReactants R).card, if q = t then (2 : ℝ) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hqs : q = s
              · simp [hqs, hst.ne]
              · by_cases hqt : q = t
                · simp [hqt, hst.ne']
                · simp [hqs, hqt]
          _ = -1 + 2 := by simp
          _ = 1 := by norm_num
      change 0 < ∑ q : Fin (oneSpeciesReactants R).card,
        N.oneSpeciesCoeff i₀ K (a q) * (2 : ℝ) ^ ((a q : ℤ) - (a s : ℤ))
      linarith
    let Spos : Set ℝ := Set.Icc (1 / 2 : ℝ) 2 ∩ (N.mstLaurent i₀ K s) ⁻¹' Set.Ici 0
    have hcont : ContinuousOn (N.mstLaurent i₀ K s) (Set.Icc (1 / 2) 2) :=
      continuousOn_finsetSum _ fun j _ u hu ↦
        (continuousAt_const.mul
          (continuousAt_zpow₀ u _ (Or.inl (by linarith [hu.1])))).continuousWithinAt
    have hS_comp : IsCompact Spos :=
      isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
    let u_star : ℝ := sInf Spos
    have hu_mem : u_star ∈ Spos :=
      hS_comp.sInf_mem ⟨2, ⟨by norm_num, le_rfl⟩, h_high.le⟩
    have hu_gt : (1 / 2 : ℝ) < u_star := lt_of_le_of_ne hu_mem.1.1 fun heq ↦ by
      have : 0 ≤ N.mstLaurent i₀ K s (1 / 2) := heq ▸ hu_mem.2
      linarith
    have hu_neg_left : ∀ u ∈ Set.Ico (1 / 2 : ℝ) u_star, N.mstLaurent i₀ K s u < 0 := by
      intro u hu
      by_contra hle; push Not at hle
      have h1 : u_star ≤ u := csInf_le ⟨1 / 2, fun _ hw ↦ hw.1.1⟩
        ⟨⟨hu.1, hu.2.le.trans hu_mem.1.2⟩, hle⟩
      linarith [hu.2]
    have hu_zero : N.mstLaurent i₀ K s u_star = 0 := by
      refine le_antisymm ?_ hu_mem.2
      by_contra hpos; push Not at hpos
      have hcont_Ioi : ContinuousOn (N.mstLaurent i₀ K s) (Set.Ioi 0) :=
        continuousOn_finsetSum _ fun j _ u (hu : 0 < u) ↦
          (continuousAt_const.mul (continuousAt_zpow₀ u _ (Or.inl hu.ne'))).continuousWithinAt
      have hca : ContinuousAt (N.mstLaurent i₀ K s) u_star :=
        hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds (by change (0 : ℝ) < u_star; linarith))
      obtain ⟨δu, hδu, hball⟩ := Metric.continuousAt_iff.mp hca
        (N.mstLaurent i₀ K s u_star / 2) (half_pos hpos)
      let u' := max (1 / 2 : ℝ) (u_star - δu / 2)
      have hu'_lt : u' < u_star := max_lt hu_gt (by linarith)
      have h1 : N.mstLaurent i₀ K s u' < 0 := hu_neg_left u' ⟨le_max_left _ _, hu'_lt⟩
      have hdist : dist u' u_star < δu := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right (1 / 2 : ℝ) (u_star - δu / 2), hu'_lt]
      have h2 := abs_lt.mp (hball hdist)
      linarith [h2.1]
    have hderiv_L : HasDerivAt (N.mstLaurent i₀ K s)
        (∑ j, N.oneSpeciesCoeff i₀ K (a j) *
          ((((a j : ℤ) - (a s : ℤ) : ℤ) : ℝ) *
            u_star ^ (((a j : ℤ) - (a s : ℤ)) - 1))) u_star := by
      convert HasDerivAt.sum (u := Finset.univ)
        (fun j _ ↦ (hasDerivAt_zpow ((a j : ℤ) - (a s : ℤ)) u_star
          (Or.inl (by linarith))).const_mul (N.oneSpeciesCoeff i₀ K (a j))) using 1
      ext t; simp [N.mstLaurent_apply, a, R]
    have hdL_nonneg : 0 ≤ ∑ j, N.oneSpeciesCoeff i₀ K (a j) *
        ((((a j : ℤ) - (a s : ℤ) : ℤ) : ℝ) * u_star ^ (((a j : ℤ) - (a s : ℤ)) - 1)) :=
      mstLaurent_nonneg_deriv_at_sInf K s hu_gt hu_zero hu_neg_left hderiv_L
    let x_star : S → ℝ := fun j ↦ if j = i₀ then u_star else 1
    have hx_pos : ∀ j, 0 < x_star j := fun j ↦ by
      by_cases hj : j = i₀ <;> simp [x_star, hj]; linarith
    have hx_star_i0 : x_star i₀ = u_star := by simp [x_star]
    have hP0 : N.oneSpeciesPoly i₀ K (x_star i₀) = 0 := by
      rw [hx_star_i0, N.mstLaurent_eq_poly K s (by linarith), hu_zero, mul_zero]
    have hx_eq : x_star ∈ N.posEquilibria K.toPowerLawKinetics.rate := by
      refine (ReactionNetwork.mem_posEquilibria_iff _ _).mpr ⟨hx_pos, ?_⟩
      rw [hfac K x_star]
      change _ • (N.oneSpeciesPoly i₀ K (x_star i₀) • v) = 0
      rw [hP0, zero_smul, smul_zero]
    have hP_has : HasDerivAt (N.oneSpeciesPoly i₀ K) (u_star ^ (a s) *
        (∑ j, N.oneSpeciesCoeff i₀ K (a j) *
          ((((a j : ℤ) - (a s : ℤ) : ℤ) : ℝ) *
            u_star ^ (((a j : ℤ) - (a s : ℤ)) - 1)))) (x_star i₀) := by
      rw [hx_star_i0]
      have hmul := (hasDerivAt_pow (a s) u_star).mul hderiv_L
      rw [hu_zero, mul_zero, zero_add] at hmul
      exact hmul.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 0 < u_star)] with u (hu : 0 < u)
        exact N.mstLaurent_eq_poly K s hu.ne')
    have hμ := N.fderiv_speciesRate_at_root hv_i0 β K (hfac K) hP0 hP_has
    obtain ⟨X, hX⟩ := hAll K ⟨x_star, hx_eq⟩
    have hstab := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hX).2 x_star hx_eq
    have hμ_neg :=
      ((N.isLinearlyStableOnStoich_iff_of_rank_one hrank _ x_star hv_mem hv_ne hμ).mp hstab).2
    have h1prod : ∏ j : S, (x_star j) ^ (β j) = 1 := Finset.prod_eq_one fun j _ ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hβ_i0]
      · simp [x_star, hj]
    rw [h1prod, one_mul] at hμ_neg
    have hnonneg : 0 ≤ u_star ^ (a s) *
        (∑ j, N.oneSpeciesCoeff i₀ K (a j) *
          ((((a j : ℤ) - (a s : ℤ) : ℤ) : ℝ) * u_star ^ (((a j : ℤ) - (a s : ℤ)) - 1))) :=
      mul_nonneg (pow_nonneg (by linarith) _) hdL_nonneg
    exact absurd hμ_neg (not_lt.mpr hnonneg)
  have hp_ge2 : 2 ≤ (oneSpeciesReactants R).card := by
    by_contra hp_lt
    have hp1 : (oneSpeciesReactants R).card = 1 := by
      have hcard1 : 1 ≤ (oneSpeciesReactants R).card := hp_pos
      omega
    let k₀ : Fin (oneSpeciesReactants R).card := ⟨0, hp_pos⟩
    have hsub : ∀ j : Fin (oneSpeciesReactants R).card, j = k₀ := fun j ↦
      Fin.ext (by change j.val = 0; have hj := j.isLt; omega)
    have hboth : ρ k₀ = .both := by
      obtain ⟨j₁, hj₁⟩ := hnr; obtain ⟨j₂, hj₂⟩ := hnl
      rw [hsub j₁] at hj₁; rw [hsub j₂] at hj₂
      cases hk : ρ k₀
      · exact False.elim (hj₁ hk)
      · exact False.elim (hj₂ hk)
      · rfl
    obtain ⟨⟨p_pos, hp_pos_m, hp_pos1, hp_pos_lt⟩, ⟨p_neg, hp_neg_m, hp_neg1, hp_neg_lt⟩⟩ :=
      (arrowSignAt_eq_both_iff hloop (a k₀)).mp hboth
    obtain ⟨r_p, hr_p, _, hrp1, hrp2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp_pos_m
    obtain ⟨r_n, hr_n, _, hrn1, hrn2⟩ := (N.mem_projOneSpeciesReactions_iff i₀).mp hp_neg_m
    let rp : ↥N.reactions := ⟨r_p, hr_p⟩
    let rn : ↥N.reactions := ⟨r_n, hr_n⟩
    have hrp_ne_rn : rp ≠ rn := fun h ↦ by
      have h2 : rp.val.2 i₀ = rn.val.2 i₀ := by rw [h]
      rw [hrp2, hrn2] at h2; omega
    let dp : ℝ := (r_p.2 i₀ : ℝ) - (r_p.1 i₀ : ℝ)
    let dn : ℝ := (r_n.1 i₀ : ℝ) - (r_n.2 i₀ : ℝ)
    have hdp_nat : r_p.1 i₀ < r_p.2 i₀ := by rw [hrp1, hrp2, hp_pos1]; exact hp_pos_lt
    have hdn_nat : r_n.2 i₀ < r_n.1 i₀ := by rw [hrn1, hrn2, hp_neg1]; exact hp_neg_lt
    have hdp : 0 < dp := sub_pos.mpr (by exact_mod_cast hdp_nat)
    have hdn : 0 < dn := sub_pos.mpr (by exact_mod_cast hdn_nat)
    let rest : ℝ := ∑ r ∈ (Finset.univ.erase rp).erase rn, ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ))
    let kn : ℝ := (1 + |rest|) / dn
    let kp : ℝ := (1 + |rest| - rest) / dp
    have hkn : 0 < kn := div_pos (by positivity) hdn
    have hkp : 0 < kp := div_pos (by linarith [le_abs_self rest]) hdp
    let K : MassActionKinetics N :=
      { rateConst := fun r ↦ if r = rp then kp else if r = rn then kn else 1
        rateConst_pos := fun r ↦ by split_ifs <;> [exact hkp; exact hkn; exact one_pos] }
    have hcoeff0 : N.oneSpeciesCoeff i₀ K (a k₀) = 0 := by
      rw [oneSpeciesCoeff_def]
      have hall_k0 : ∀ r : ↥N.reactions, r.val.1 i₀ = a k₀ := fun r ↦ by
        have hmem : r.val.1 i₀ ∈ oneSpeciesReactants R :=
          mem_oneSpeciesReactants_iff.mpr ⟨r.val.2 i₀,
            (N.mem_projOneSpeciesReactions_iff i₀).mpr ⟨r.val, r.property, hrall r.val r.property,
                rfl, rfl⟩⟩
        obtain ⟨j, hj⟩ := (Finset.orderIsoOfFin (oneSpeciesReactants R) rfl).surjective ⟨_, hmem⟩
        rw [hsub j] at hj; exact (congrArg Subtype.val hj).symm
      have hrewrite :
          (∑ r : ↥N.reactions, @ite _ (r.val.1 i₀ = a k₀) (Classical.dec _)
            (K.rateConst r * ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ))) 0) =
          ∑ r : ↥N.reactions, K.rateConst r * ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ)) :=
        Finset.sum_congr rfl fun r _ ↦ by simp only [hall_k0 r, ite_true]
      rw [hrewrite, ← Finset.add_sum_erase _ _ (Finset.mem_univ rp),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp_ne_rn.symm, Finset.mem_univ rn⟩)]
      have h1 : K.rateConst rp * ((rp.val.2 i₀ : ℝ) - (rp.val.1 i₀ : ℝ)) = 1 + |rest| - rest := by
        simp only [K, ite_true, kp]; exact div_mul_cancel₀ _ hdp.ne'
      have h2 : K.rateConst rn * ((rn.val.2 i₀ : ℝ) - (rn.val.1 i₀ : ℝ)) = -(1 + |rest|) := by
        simp only [K, hrp_ne_rn.symm, ite_false, ite_true, kn]
        calc ((1 + |rest|) / dn) * ((r_n.2 i₀ : ℝ) - (r_n.1 i₀ : ℝ)) =
              -((1 + |rest|) / dn * dn) := by simp [dn]; ring
          _ = -(1 + |rest|) := by rw [div_mul_cancel₀ _ hdn.ne']
      have h3 : (∑ r ∈ (Finset.univ.erase rp).erase rn,
          K.rateConst r * ((r.val.2 i₀ : ℝ) - (r.val.1 i₀ : ℝ))) = rest := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : r ≠ rn := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ rp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [K, hr1, hr2]
      rw [h1, h2, h3]; ring
    have hP_zero : ∀ u : ℝ, N.oneSpeciesPoly i₀ K u = 0 := fun u ↦ by
      rw [N.oneSpeciesPoly_apply, Finset.sum_eq_single k₀ (fun j _ hj ↦ absurd (hsub j) hj)
        (fun h ↦ absurd (Finset.mem_univ k₀) h), hcoeff0, zero_mul]
    let x_one : S → ℝ := fun _ ↦ 1
    have hx_eq : x_one ∈ N.posEquilibria K.toPowerLawKinetics.rate := by
      refine (ReactionNetwork.mem_posEquilibria_iff _ _).mpr ⟨fun _ ↦ one_pos, ?_⟩
      rw [hfac K x_one]; change _ • (N.oneSpeciesPoly i₀ K (x_one i₀) • v) = 0
      rw [hP_zero, zero_smul, smul_zero]
    have hP_has : HasDerivAt (N.oneSpeciesPoly i₀ K) 0 (x_one i₀) :=
      (hasDerivAt_const (x_one i₀) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hP_zero)
    have hμ := N.fderiv_speciesRate_at_root hv_i0 β K (hfac K) (hP_zero _) hP_has
    obtain ⟨X, hX⟩ := hAll K ⟨x_one, hx_eq⟩
    have hstab := ((ReactionNetwork.hasStableACR_iff _ _ _).mp hX).2 x_one hx_eq
    have hμ_neg :=
      ((N.isLinearlyStableOnStoich_iff_of_rank_one hrank _ x_one hv_mem hv_ne hμ).mp hstab).2
    rw [mul_zero] at hμ_neg
    exact lt_irrefl _ hμ_neg
  exact (ArrowDiagram.hasMstPattern_iff _).mpr ⟨hp_ge2, hnr, hnl, hmono⟩

/-- **Meshkat–Shiu–Torres theorem**: for a rank-one chemical reaction network `N`, under
mass-action kinetics `N` admits a positive steady state for some rate constants and has stable
ACR in some species whenever a positive steady state exists iff there exists a species `i₀` whose
projected one-species network is nonempty with a Meshkat–Shiu–Torres arrow diagram and whose
reactant complexes agree on all species other than `i₀`. -/
theorem exists_hasStableACR_iff_of_rank_one {S : Type*} [Fintype S]
    (N : ReactionNetwork S) (hrank : N.rank = 1) :
    ((∃ K : MassActionKinetics N, (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty) ∧
      ∀ K : MassActionKinetics N,
        (N.posEquilibria K.toPowerLawKinetics.rate).Nonempty →
          ∃ X : S, N.HasStableACR K.toPowerLawKinetics.rate X) ↔
    ∃ i₀ : S, (N.projOneSpeciesReactions i₀).Nonempty ∧
      ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀) ∧
      N.ReactantsAgreeOutside i₀ := by
  constructor
  · rintro ⟨⟨K₀, x₀, hx₀⟩, hAll⟩
    obtain ⟨i₀, hi₀⟩ := hAll K₀ ⟨x₀, hx₀⟩
    obtain ⟨hne, hagree⟩ := mst_necessity_ext_agree N hrank K₀ hx₀ hi₀ hAll
    exact ⟨i₀, hne, mst_necessity_hasMstPattern N hrank hne hagree ⟨K₀, x₀, hx₀⟩ hAll, hagree⟩
  · rintro ⟨i₀, hne, hpat, hagree⟩
    exact ⟨N.exists_posEquilibria_of_hasMstPattern hrank hne hpat hagree,
      fun K hpos ↦ ⟨i₀, N.hasStableACR_of_hasMstPattern hrank hne hpat hagree K hpos⟩⟩

end NecessityAndTheorem

end ReactionNetwork

end Dynamics

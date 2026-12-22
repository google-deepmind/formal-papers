module

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Probability.Gaussian.WhiteNoise.Model
public import TauCeti.Probability.Process.DyadicGrid

import PaperLib.Probability.FunctionalLimit.PathSlutsky
import PaperLib.Probability.Gaussian.WhiteNoise.Filtration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp

/-!
# Cameron--Martin Hellinger Formulas for Gaussian White Noise

This module proves the exact Cameron--Martin Hellinger affinity and squared Hellinger distance
formulas for the path-space Gaussian white noise model `PaperLib.ProbabilityTheory.gwnLaw` on
`C(unitInterval, ℝ)` via dyadic filtration martingale limits:

1. **Dyadic increment map (`PaperLib.ProbabilityTheory.dyadicIncrements`,
   `PaperLib.ProbabilityTheory.comap_dyadicIncrements_eq_dyadicObservationFiltration`,
   `PaperLib.ProbabilityTheory.map_dyadicIncrements_gwnLaw`)**: shows that `dyadicIncrements m`
   generates the level-`m` dyadic observation `σ`-algebra `TauCeti.dyadicObservationFiltration 1 m`
   and pushes `gwnLaw σ f` forward to the exact finite product Gaussian law
   `(Measure.dirac 0).prod (Measure.pi fun k ↦ gaussianReal μ_k (σ^2 / 2^m))`.
2. **Cameron--Martin Hellinger formulas (`PaperLib.ProbabilityTheory.ehellingerAffinity_gwnLaw`,
   `PaperLib.ProbabilityTheory.ehellingerSq_gwnLaw`,
   `PaperLib.ProbabilityTheory.sqHellingerDist_gwnLaw`,
   `PaperLib.ProbabilityTheory.ehellingerSq_gwnLaw_inv_sqrt`,
   `PaperLib.ProbabilityTheory.sqHellingerDist_gwnLaw_inv_sqrt`)**: combines filtration convergence
   (`PaperLib.InformationTheory.tendsto_ehellingerAffinity_trim`), product Gaussian affinity, and
   dyadic `L^2([0, 1])` conditional expectation convergence to prove
   $$\mathrm{Aff}(P_{\sigma, f}, P_{\sigma, g})
     = \exp\!\left(-\frac{1}{8\sigma^2} \int_0^1 (f(x) - g(x))^2\,dx\right)$$
   and the corresponding formulas for `InformationTheory.ehellingerSq` and
   `InformationTheory.sqHellingerDist`, together with the zero-noise singularity witness
   `PaperLib.ProbabilityTheory.ehellingerAffinity_gwnLaw_zero_noise_ne`.

## Main definitions

* `PaperLib.ProbabilityTheory.dyadicIncrements`: dyadic increment map on `C(unitInterval, ℝ)`.

## Main results

* `PaperLib.ProbabilityTheory.dyadicIncrements_def`,
  `PaperLib.ProbabilityTheory.continuous_dyadicIncrements`,
  `PaperLib.ProbabilityTheory.measurable_dyadicIncrements`,
  `PaperLib.ProbabilityTheory.comap_dyadicIncrements_eq_dyadicObservationFiltration`,
  `PaperLib.ProbabilityTheory.map_dyadicIncrements_gwnLaw`
* `PaperLib.ProbabilityTheory.ehellingerAffinity_gwnLaw`,
  `PaperLib.ProbabilityTheory.ehellingerSq_gwnLaw`,
  `PaperLib.ProbabilityTheory.sqHellingerDist_gwnLaw`,
  `PaperLib.ProbabilityTheory.ehellingerSq_gwnLaw_inv_sqrt`,
  `PaperLib.ProbabilityTheory.sqHellingerDist_gwnLaw_inv_sqrt`,
  `PaperLib.ProbabilityTheory.ehellingerAffinity_gwnLaw_zero_noise_ne`

## References

* R. H. Cameron and W. T. Martin, *Transformations of Wiener integrals under translations*,
  Ann. of Math. (2) **45** (1944), 386–396. DOI: `10.2307/1969276`.
* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. (2) **49** (1948),
  214–224. DOI: `10.2307/1969123`.
* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs **62**, American
  Mathematical Society, 1998. DOI: `10.1090/surv/062`.
* Alexis Derumigny, Johannes Schmidt-Hieber, *Lower bounds for the trade-off between bias and
  mean absolute deviation*, arXiv:2303.11706 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Dyadic increment map and exact product Gaussian law -/

section DyadicIncrements

/-- Dyadic increment map $\Delta_m \colon C([0, 1], \mathbb{R}) \to \mathbb{R} \times
\mathbb{R}^{2^m}$ sending $\gamma$ to $(\gamma(0), (\gamma(t_{m, k+1}) - \gamma(t_{m, k}))_{k
< 2^m})$, where $t_{m, k} = k / 2^m$. -/
def dyadicIncrements (m : ℕ) (γ : C(unitInterval, ℝ)) : ℝ × (Fin (2 ^ m) → ℝ) :=
  (γ 0, fun k : Fin (2 ^ m) ↦
    γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.succ) -
      γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.castSucc))

/-- Definitional expansion of `dyadicIncrements`. -/
theorem dyadicIncrements_def (m : ℕ) (γ : C(unitInterval, ℝ)) :
    dyadicIncrements m γ =
      (γ 0, fun k : Fin (2 ^ m) ↦
        γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.succ) -
          γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.castSucc)) := by rfl

/-- `dyadicIncrements m` is continuous on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem continuous_dyadicIncrements (m : ℕ) : Continuous (dyadicIncrements m) :=
  (continuous_eval_const (0 : unitInterval)).prodMk
    (continuous_pi fun _ ↦ (continuous_eval_const _).sub (continuous_eval_const _))

/-- `dyadicIncrements m` is Borel measurable on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_dyadicIncrements (m : ℕ) : Measurable (dyadicIncrements m) :=
  (continuous_dyadicIncrements m).measurable

private lemma continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def dyadicDiffHomeomorph (m : ℕ) :
    (Fin (2 ^ m + 1) → ℝ) ≃ₜ ℝ × (Fin (2 ^ m) → ℝ) where
  toFun y := (y 0, fun k : Fin (2 ^ m) ↦ y k.succ - y k.castSucc)
  invFun p i := p.1 + ∑ j : Fin (2 ^ m), if (j : ℕ) < i.val then p.2 j else 0
  left_inv y := by
    ext ⟨i, hi⟩
    have hsum : ∀ n (hn : n < 2 ^ m + 1),
        y 0 + ∑ j : Fin (2 ^ m), (if (j : ℕ) < n then y j.succ - y j.castSucc else 0) =
          y ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : k < 2 ^ m + 1 := by omega
        have hk2 : k < 2 ^ m := by omega
        have hstep :
            ∑ j : Fin (2 ^ m), (if (j : ℕ) < k + 1 then y j.succ - y j.castSucc else 0) =
              (∑ j : Fin (2 ^ m), (if (j : ℕ) < k then y j.succ - y j.castSucc else 0)) +
                (y ⟨k + 1, hk⟩ - y ⟨k, hk'⟩) := by
          have heq :
              (y ⟨k + 1, hk⟩ - y ⟨k, hk'⟩) =
                ∑ j : Fin (2 ^ m), if j = ⟨k, hk2⟩ then y j.succ - y j.castSucc else 0 := by
            simp
          rw [heq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : (j : ℕ) = k
          · have hj : j = ⟨k, hk2⟩ := Fin.ext hjk
            simp [hj]
          · have hjne : j ≠ ⟨k, hk2⟩ := fun h ↦ hjk (congrArg Fin.val h)
            have hlt_iff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
            simp [hjne, hlt_iff]
        rw [hstep, ← add_assoc, ih hk']
        ring
    exact hsum i hi
  right_inv p := by
    ext
    · simp
    · rename_i k
      simp only
      have hdiff :
          (∑ j : Fin (2 ^ m), if (j : ℕ) < k.val + 1 then p.2 j else 0) -
            (∑ j : Fin (2 ^ m), if (j : ℕ) < k.val then p.2 j else 0) = p.2 k := by
        rw [← Finset.sum_sub_distrib]
        have hsingle : ∀ j : Fin (2 ^ m),
            (if (j : ℕ) < k.val + 1 then p.2 j else 0) -
              (if (j : ℕ) < k.val then p.2 j else 0) =
              if j = k then p.2 j else 0 := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp
          · have hne : (j : ℕ) ≠ k.val := fun h ↦ hjk (Fin.ext h)
            have hlt : (j : ℕ) < k.val + 1 ↔ (j : ℕ) < k.val := by omega
            by_cases hjlt : (j : ℕ) < k.val <;> simp [hjk, hlt, hjlt]
        simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      simp only [Fin.val_succ, Fin.val_castSucc]
      linarith
  continuous_toFun :=
    (continuous_apply 0).prodMk
      (continuous_pi fun _ ↦ (continuous_apply _).sub (continuous_apply _))
  continuous_invFun := continuous_pi fun i ↦
    continuous_fst.add (continuous_finset_sum_aux (Finset.univ : Finset (Fin (2 ^ m)))
      (fun (j : Fin (2 ^ m)) (p : ℝ × (Fin (2 ^ m) → ℝ)) ↦ if (j : ℕ) < i.val then p.2 j else 0)
      fun j _ ↦ by
        split_ifs
        exacts [(continuous_apply j).comp continuous_snd, continuous_const])

/-- The $\sigma$-algebra generated by `dyadicIncrements m` equals
`TauCeti.dyadicObservationFiltration 1 m`. -/
theorem comap_dyadicIncrements_eq_dyadicObservationFiltration (m : ℕ) :
    MeasurableSpace.comap (dyadicIncrements m) inferInstance =
      TauCeti.dyadicObservationFiltration (Y := ℝ) 1 m := by
  let e : (Fin (2 ^ m + 1) → ℝ) ≃ᵐ ℝ × (Fin (2 ^ m) → ℝ) :=
    (dyadicDiffHomeomorph m).toMeasurableEquiv
  have h0 : TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m 0 = 0 := by
    ext; simp [TauCeti.coe_dyadicPoint]
  have hcomp : dyadicIncrements m =
      e ∘ (fun γ : C(unitInterval, ℝ) ↦ fun k : Fin (2 ^ m + 1) ↦
        γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k)) := by
    funext γ
    refine Prod.ext ?_ ?_
    · simp [e, dyadicIncrements_def, dyadicDiffHomeomorph, h0]
    · simp [e, dyadicIncrements_def, dyadicDiffHomeomorph]
  have he_comap : MeasurableSpace.comap e inferInstance =
      (inferInstance : MeasurableSpace (Fin (2 ^ m + 1) → ℝ)) := by
    refine le_antisymm e.measurable.comap_le fun s hs ↦
      ⟨e '' s, e.measurableSet_image.mpr hs, e.preimage_image s⟩
  rw [hcomp, ← MeasurableSpace.comap_comp, he_comap]
  exact (TauCeti.dyadicObservationFiltration_apply (Y := ℝ) 1 m).symm

private lemma measure_dirac_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (ν : Measure β) [SigmaFinite ν] :
    (Measure.dirac a).prod ν = ν.map (fun b ↦ (a, b)) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hmeas : Measurable (fun b : β ↦ (a, b)) := by fun_prop
  rw [Measure.map_apply hmeas (hs.prod ht)]
  by_cases ha : a ∈ s
  · rw [Measure.dirac_apply_of_mem ha, one_mul]
    congr 1; ext b; simp [ha]
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem ha, zero_mul]
    have hempty : (fun b ↦ (a, b)) ⁻¹' (s ×ˢ t) = ∅ := by ext b; simp [ha]
    rw [hempty, measure_empty]

private lemma map_pi_coord {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (P : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    {g : (i : ι) → X i → Y i} (hg : ∀ i, Measurable (g i)) :
    (Measure.pi P).map (fun x i ↦ g i (x i)) = Measure.pi fun i ↦ (P i).map (g i) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun (x : ∀ i, X i) i ↦ g i (x i)) :=
    Measurable.of_eval fun i ↦ (hg i).comp (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ∀ i, X i) i ↦ g i (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ g i ⁻¹' s i := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Measure.map_apply (hg i) (hs i)).symm

private lemma map_dyadicIncrements_stdWienerMeasure (m : ℕ) :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (dyadicIncrements m) =
      (Measure.dirac (0 : ℝ)).prod
        (Measure.pi fun _ : Fin (2 ^ m) ↦ gaussianReal 0 (((2 : ℝ≥0) ^ m)⁻¹)) := by
  let tgrid : Fin (2 ^ m + 1) → ℝ≥0 := fun k ↦
    ⟨(TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k : ℝ),
      (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k).property.1⟩
  have ht_mono : Monotone tgrid := fun i j hij ↦ by
    change (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m i : ℝ) ≤
      TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m j
    simp only [TauCeti.coe_dyadicPoint]
    exact TauCeti.monotone_dyadicNode zero_le_one m hij
  have hU := hasLaw_unitIntervalRestrict_stdWienerMeasure
    isPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess
  have hind := hasIndepIncrements_gluedWienerProcess (2 ^ m) tgrid ht_mono
  let incr : (ℕ → C(unitInterval, ℝ)) → Fin (2 ^ m) → ℝ := fun ω k ↦
    gluedWienerProcess (tgrid k.succ) ω - gluedWienerProcess (tgrid k.castSucc) ω
  have hincr_law :
      HasLaw incr (Measure.pi fun _ : Fin (2 ^ m) ↦ gaussianReal 0 (((2 : ℝ≥0) ^ m)⁻¹))
        stdWienerInfinitePi := by
    refine iIndepFun.hasLaw_pi (fun k ↦ ?_) hind
    have hk_le : tgrid k.castSucc ≤ tgrid k.succ := ht_mono (Fin.castSucc_le_succ k)
    have hlaw_k := hasLaw_sub_gluedWienerProcess hk_le
    have hdiff_eq : tgrid k.succ - tgrid k.castSucc = ((2 : ℝ≥0) ^ m)⁻¹ := by
      apply NNReal.eq
      rw [NNReal.coe_sub hk_le]
      have hsucc : (tgrid k.succ : ℝ) =
          (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.succ : ℝ) := rfl
      have hcast : (tgrid k.castSucc : ℝ) =
          (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.castSucc : ℝ) := rfl
      rw [hsucc, hcast]
      simp only [TauCeti.coe_dyadicPoint, Fin.val_succ, Fin.val_castSucc, TauCeti.dyadicNode_succ,
        add_sub_cancel_left, sub_zero, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div]
    rwa [hdiff_eq] at hlaw_k
  let D : C(unitInterval, ℝ) → Fin (2 ^ m) → ℝ := fun γ k ↦
    γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.succ) -
      γ (TauCeti.dyadicPoint (zero_le_one : (0 : ℝ) ≤ 1) m k.castSucc)
  have hD_meas : Measurable D :=
    Measurable.of_eval fun k ↦
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hDU : incr = D ∘ unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess := by
    ext ω k
    simp only [incr, D, Function.comp_apply, unitIntervalRestrict_apply]
    rfl
  have hD_law : HasLaw D
      (Measure.pi fun _ : Fin (2 ^ m) ↦ gaussianReal 0 (((2 : ℝ≥0) ^ m)⁻¹))
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    refine ⟨hD_meas.aemeasurable, ?_⟩
    rw [← hU.map_eq, AEMeasurable.map_map_of_aemeasurable hD_meas.aemeasurable hU.aemeasurable,
      ← hDU, hincr_law.map_eq]
  have hae_pair :
      dyadicIncrements m =ᵐ[(stdWienerMeasure : Measure C(unitInterval, ℝ))] fun γ ↦ (0, D γ) := by
    filter_upwards [ae_eval_zero_wienerMeasure 1] with γ hγ
    ext <;> simp [dyadicIncrements_def, D, hγ]
  let f₀ : (Fin (2 ^ m) → ℝ) → ℝ × (Fin (2 ^ m) → ℝ) := fun d ↦ (0, d)
  have hf₀ : Measurable f₀ := by fun_prop
  have hcomp_prod : (fun γ : C(unitInterval, ℝ) ↦ ((0 : ℝ), D γ)) = f₀ ∘ D := rfl
  rw [Measure.map_congr hae_pair, hcomp_prod, ← Measure.map_map hf₀ hD_meas,
    hD_law.map_eq, measure_dirac_prod]

/-- **Dyadic increment product Gaussian law under `gwnLaw σ f`**: for any `σ : ℝ`,
`IntegrableOn f (Set.Icc 0 1) volume`, and `m : ℕ`, the pushforward of `gwnLaw σ f` along
`dyadicIncrements m` equals `(Measure.dirac 0).prod (Measure.pi fun k ↦ gaussianReal μ_k v)`,
where `μ_k = ∫ t in (k / 2 ^ m)..((k + 1) / 2 ^ m), f t` and `v = σ ^ 2 / 2 ^ m`. -/
theorem map_dyadicIncrements_gwnLaw (σ : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (m : ℕ) :
    (gwnLaw σ f).map (dyadicIncrements m) =
      (Measure.dirac (0 : ℝ)).prod
        (Measure.pi fun k : Fin (2 ^ m) ↦
          gaussianReal
            (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), f t)
            (NNReal.mk (σ ^ 2 / (2 : ℝ) ^ m) (by positivity))) := by
  let μ : Fin (2 ^ m) → ℝ := fun k ↦
    ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), f t
  let A : ℝ × (Fin (2 ^ m) → ℝ) → ℝ × (Fin (2 ^ m) → ℝ) :=
    fun p ↦ (σ * p.1, fun k ↦ σ * p.2 k + μ k)
  have hA_meas : Measurable A :=
    (measurable_const.mul measurable_fst).prodMk
      (Measurable.of_eval fun k ↦ (measurable_const.mul ((measurable_pi_apply k).comp
        measurable_snd)).add measurable_const)
  have hcomp :
      dyadicIncrements m ∘ (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval f) =
        A ∘ dyadicIncrements m := by
    ext w
    · simp [A, dyadicIncrements_def, antiderivUnitInterval_apply_zero]
    · rename_i k
      simp only [Function.comp_apply, A, dyadicIncrements_def, add_apply,
        smul_apply, smul_eq_mul]
      have hsub := antiderivUnitInterval_sub_apply hf
        (TauCeti.dyadicPoint zero_le_one m k.castSucc)
        (TauCeti.dyadicPoint zero_le_one m k.succ)
      have hsub' :
          antiderivUnitInterval f (TauCeti.dyadicPoint zero_le_one m k.succ) -
            antiderivUnitInterval f (TauCeti.dyadicPoint zero_le_one m k.castSucc) = μ k := by
        simpa only [μ, TauCeti.coe_dyadicPoint, TauCeti.dyadicNode_def, Fin.val_succ,
          Fin.val_castSucc, zero_add, sub_zero, mul_one, Nat.cast_add, Nat.cast_one] using hsub
      linarith
  have hshift_meas :
      Measurable (fun w : C(unitInterval, ℝ) ↦ σ • w + antiderivUnitInterval f) :=
    ((continuous_const_smul σ).add continuous_const).measurable
  rw [gwnLaw_def, Measure.map_map (measurable_dyadicIncrements m) hshift_meas,
    hcomp, ← Measure.map_map hA_meas (measurable_dyadicIncrements m),
    map_dyadicIncrements_stdWienerMeasure m]
  let g₁ : ℝ → ℝ := fun y₀ ↦ σ * y₀
  let g₂ : (Fin (2 ^ m) → ℝ) → (Fin (2 ^ m) → ℝ) := fun d k ↦ σ * d k + μ k
  have hg₁ : Measurable g₁ := by fun_prop
  have hg₂ : Measurable g₂ := Measurable.of_eval fun k ↦ by fun_prop
  rw [show A = Prod.map g₁ g₂ by ext <;> rfl,
    ← Measure.map_prod_map (Measure.dirac (0 : ℝ))
      (Measure.pi fun _ : Fin (2 ^ m) ↦ gaussianReal 0 (((2 : ℝ≥0) ^ m)⁻¹)) hg₁ hg₂,
    Measure.map_dirac' hg₁, show g₁ 0 = 0 by simp [g₁]]
  dsimp only [g₂]
  rw [map_pi_coord _ (g := fun (k : Fin (2 ^ m)) (x : ℝ) ↦ σ * x + μ k) fun _ ↦ by fun_prop]
  have hcoord : ∀ k : Fin (2 ^ m),
      (gaussianReal (0 : ℝ) (((2 : ℝ≥0) ^ m)⁻¹)).map (fun x : ℝ ↦ σ * x + μ k) =
        gaussianReal
          (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), f t)
          (NNReal.mk (σ ^ 2 / (2 : ℝ) ^ m) (by positivity)) := fun k ↦ by
    have hm1 : Measurable (fun y : ℝ ↦ y + μ k) := by fun_prop
    have hm2 : Measurable (fun x : ℝ ↦ σ * x) := by fun_prop
    have hv_eq : (NNReal.mk (σ ^ 2) (sq_nonneg σ) * ((2 : ℝ≥0) ^ m)⁻¹ : ℝ≥0) =
        NNReal.mk (σ ^ 2 / (2 : ℝ) ^ m) (by positivity) := by
      apply NNReal.eq
      change σ ^ 2 * ((2 : ℝ) ^ m)⁻¹ = σ ^ 2 / (2 : ℝ) ^ m
      rw [div_eq_mul_inv]
    rw [show (fun x : ℝ ↦ σ * x + μ k) = (fun y : ℝ ↦ y + μ k) ∘ (fun x : ℝ ↦ σ * x) from rfl,
      ← Measure.map_map hm1 hm2, gaussianReal_map_const_mul σ,
      gaussianReal_map_add_const (μ k), mul_zero, zero_add, hv_eq]
  simp_rw [hcoord]

end DyadicIncrements

/-! ### Dyadic $L^2([0, 1])$ averaging convergence and Cameron--Martin Hellinger formulas -/

section DyadicL2Convergence

private lemma dyadicCell_two_pow_add_eq (m : ℕ) (k : Fin (2 ^ m)) :
    TauCeti.unitInterval.dyadicCell (2 ^ m + k.val) =
      TauCeti.unitInterval.cellFin (2 ^ m) ⁻¹' {k} := by
  have hk_lt : k.val < 2 ^ m := k.isLt
  have hlog : Nat.log 2 (2 ^ m + k.val) = m := by
    refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) ?_
    rw [pow_succ]; omega
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx (by positivity), hlog,
    Nat.add_sub_cancel_left, TauCeti.unitInterval.preimage_cellFin_singleton]

private lemma subtype_val_image_cellFin (m : ℕ) (k : Fin (2 ^ m)) :
    ((↑) : unitInterval → ℝ) '' (TauCeti.unitInterval.cellFin (2 ^ m) ⁻¹' {k}) =ᵐ[volume]
      Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [TauCeti.unitInterval.preimage_cellFin_singleton]
  rcases Nat.lt_or_ge (k.val + 1) (2 ^ m) with hlt | hge
  · have ha : (k.val : ℝ) / 2 ^ m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).2 (by exact_mod_cast k.isLt.le)⟩
    have hb : ((k.val : ℝ) + 1) / 2 ^ m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).2 (by exact_mod_cast hlt.le)⟩
    have hset :
        TauCeti.unitInterval.cellIdx (2 ^ m) ⁻¹' {(k : ℕ)} =
          Set.Ico (⟨(k.val : ℝ) / 2 ^ m, ha⟩ : unitInterval)
            ⟨((k.val : ℝ) + 1) / 2 ^ m, hb⟩ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
        ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
      simpa using TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hlt x
    rw [hset, unitInterval.image_subtypeVal_Ico]
    exact Ico_ae_eq_Ioc
  · have hk_eq : k.val = 2 ^ m - 1 := by have := k.isLt; omega
    have ha : (k.val : ℝ) / 2 ^ m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).2 (by exact_mod_cast k.isLt.le)⟩
    have hset :
        TauCeti.unitInterval.cellIdx (2 ^ m) ⁻¹' {(k : ℕ)} =
          Set.Ici (⟨(k.val : ℝ) / 2 ^ m, ha⟩ : unitInterval) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, ← Subtype.coe_le_coe]
      simpa only [← hk_eq, Nat.cast_pow, Nat.cast_ofNat] using
        TauCeti.unitInterval.cellIdx_eq_sub_one_iff (m := 2 ^ m) x
    have himg :
        ((↑) : unitInterval → ℝ) '' Set.Ici (⟨(k.val : ℝ) / 2 ^ m, ha⟩ : unitInterval) =
          Set.Icc ((k.val : ℝ) / 2 ^ m) 1 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ici, Set.mem_Icc, Subtype.exists, ← Subtype.coe_le_coe,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨⟨_, hy1⟩, hy0⟩ ↦ ⟨hy0, hy1⟩, fun ⟨hy0, hy1⟩ ↦ ⟨⟨ha.1.trans hy0, hy1⟩, hy0⟩⟩
    have htop_one : ((k.val : ℝ) + 1) / (2 : ℝ) ^ m = 1 := by
      have hk1 : (k.val : ℝ) + 1 = (2 : ℝ) ^ m := by
        exact_mod_cast (show k.val + 1 = 2 ^ m by omega)
      rw [hk1, div_self hm_pos.ne']
    rw [hset, himg, htop_one]
    exact Ioc_ae_eq_Icc.symm

private lemma setAverage_dyadicCell_two_pow (h : ℝ → ℝ) (m : ℕ) (k : Fin (2 ^ m)) :
    (⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ m + k.val), h (y : ℝ)) =
      (2 : ℝ) ^ m * ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), h t := by
  have hcell : TauCeti.unitInterval.dyadicCell (2 ^ m + k.val) =
      TauCeti.unitInterval.cellFin (2 ^ m) ⁻¹' {k} := dyadicCell_two_pow_add_eq m k
  have hvol :
      (volume : Measure unitInterval) (TauCeti.unitInterval.dyadicCell (2 ^ m + k.val)) =
        ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [hcell, TauCeti.unitInterval.preimage_cellFin_singleton,
      TauCeti.unitInterval.volume_preimage_cellIdx k.isLt]
    simp
  have hvol_real :
      (volume : Measure unitInterval).real (TauCeti.unitInterval.dyadicCell (2 ^ m + k.val)) =
        ((2 : ℝ) ^ m)⁻¹ := by
    rw [measureReal_def, hvol, ENNReal.toReal_inv, ENNReal.toReal_pow]
    simp
  have hk_le : ((k : ℝ) / (2 : ℝ) ^ m) ≤ (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
    gcongr; linarith
  have hint_set :
      ∫ y in TauCeti.unitInterval.dyadicCell (2 ^ m + k.val), h (y : ℝ) =
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), h t := by
    rw [hcell, intervalIntegral.integral_of_le hk_le]
    let img : Set ℝ :=
      ((↑) : unitInterval → ℝ) '' (TauCeti.unitInterval.cellFin (2 ^ m) ⁻¹' {k})
    have hsub_icc : img ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨y, _, rfl⟩; exact y.property
    have hm_coe := unitInterval.measurePreserving_subtypeVal.setIntegral_preimage_emb
      unitInterval.measurableEmbedding_subtypeVal h img
    rw [Subtype.val_injective.preimage_image] at hm_coe
    change _ = ∫ t, h t ∂(volume.restrict (Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m)
      (((k : ℝ) + 1) / (2 : ℝ) ^ m)))
    rw [hm_coe, Measure.restrict_restrict_of_subset hsub_icc,
      Measure.restrict_congr_set (subtype_val_image_cellFin m k)]
  rw [setAverage_eq, hvol_real, inv_inv, smul_eq_mul, hint_set]

private lemma dyadicAtom_two_pow_eq (m : ℕ) (x : unitInterval) :
    TauCeti.unitInterval.dyadicAtom (2 ^ m) x = 2 ^ m + TauCeti.unitInterval.cellFin (2 ^ m) x := by
  refine (TauCeti.unitInterval.dyadicAtom_eq_iff ⟨by omega, ?_⟩).mpr ?_
  · have := (TauCeti.unitInterval.cellFin (2 ^ m) x).isLt; omega
  · rw [dyadicCell_two_pow_add_eq]; rfl

private lemma tendsto_dyadic_sq_sum_integral {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Tendsto
      (fun m : ℕ ↦ ∑ k : Fin (2 ^ m), (2 : ℝ) ^ m *
        (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), h t) ^ 2)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, h x ^ 2)) := by
  let hI : unitInterval → ℝ := fun x ↦ h x
  have hhI : MemLp hI 2 (volume : Measure unitInterval) :=
    hh.comp_measurePreserving unitInterval.measurePreserving_subtypeVal
  have hhI_int : Integrable hI (volume : Measure unitInterval) := hhI.integrable one_le_two
  let hL : Lp ℝ 2 (volume : Measure unitInterval) := hhI.toLp hI
  have hm_lp : ∀ m : ℕ,
      MemLp (volume[hI | TauCeti.unitInterval.dyadicFiltration (2 ^ m)]) 2
        (volume : Measure unitInterval) :=
    fun m ↦ hhI.condExp (by norm_num)
  let Fm (m : ℕ) : Lp ℝ 2 (volume : Measure unitInterval) :=
    (hm_lp m).toLp (volume[hI | TauCeti.unitInterval.dyadicFiltration (2 ^ m)])
  have htend_eLp :
      Tendsto (fun m : ℕ ↦ eLpNorm (volume[hI | TauCeti.unitInterval.dyadicFiltration (2 ^ m)] - hI)
          2 (volume : Measure unitInterval))
        atTop (𝓝 0) :=
    (TauCeti.unitInterval.tendsto_eLpNorm_condExp_dyadicFiltration one_le_two (by simp) hhI).comp
      (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  have htend_Lp : Tendsto Fm atTop (𝓝 hL) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ m, ‖Fm m - hL‖ =
        (eLpNorm (volume[hI | TauCeti.unitInterval.dyadicFiltration (2 ^ m)] - hI) 2
          (volume : Measure unitInterval)).toReal := fun m ↦ by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Fm m) hL, (hm_lp m).coeFn_toLp, hhI.coeFn_toLp]
        with x hsub hFm hhL
      rw [hsub, Pi.sub_apply, hFm, hhL, Pi.sub_apply]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_eLp
  have hnorm_sq_tend : Tendsto (fun m : ℕ ↦ ‖Fm m‖ ^ 2) atTop (𝓝 (‖hL‖ ^ 2)) :=
    ((continuous_norm.tendsto hL).comp htend_Lp).pow 2
  have h_lim_eq : ‖hL‖ ^ 2 = ∫ x in (0 : ℝ)..1, h x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ x : unitInterval, inner ℝ (hL x) (hL x) = ∫ x : unitInterval, h x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hhI.coeFn_toLp] with x hx
      have hx' : (hL x : ℝ) = h x := hx
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx']
    rw [hcongr, ← TauCeti.intervalIntegral_eq_integral_unitInterval (fun x ↦ h x ^ 2)]
  have h_term_eq : ∀ m : ℕ,
      ‖Fm m‖ ^ 2 =
        ∑ k : Fin (2 ^ m), (2 : ℝ) ^ m *
          (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), h t) ^ 2 := fun m ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    let c (k : Fin (2 ^ m)) : ℝ :=
      (2 : ℝ) ^ m * ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), h t
    have hce_ae := TauCeti.unitInterval.condExp_dyadicFiltration_ae_eq (2 ^ m) hhI_int
    have hcongr :
        ∫ x : unitInterval, inner ℝ (Fm m x) (Fm m x) =
          ∫ x : unitInterval, (c (TauCeti.unitInterval.cellFin (2 ^ m) x)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(hm_lp m).coeFn_toLp, hce_ae] with x hxFm hxce
      have hxFm' : (Fm m x : ℝ) = volume[hI | TauCeti.unitInterval.dyadicFiltration (2 ^ m)] x :=
        hxFm
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hxFm', hxce,
        dyadicAtom_two_pow_eq m x]
      dsimp only [hI, c]
      rw [setAverage_dyadicCell_two_pow h m (TauCeti.unitInterval.cellFin (2 ^ m) x)]
    have hint_map :
        ∫ x : unitInterval, (c (TauCeti.unitInterval.cellFin (2 ^ m) x)) ^ 2 =
          ∫ k : Fin (2 ^ m), (c k) ^ 2 ∂(uniformOn Set.univ) := by
      rw [← (TauCeti.unitInterval.measurePreserving_cellFin (m := 2 ^ m)).map_eq,
        integral_map TauCeti.unitInterval.measurable_cellFin.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
    rw [hcongr, hint_map]
    have hunif :
        ∫ k : Fin (2 ^ m), (c k) ^ 2 ∂(uniformOn Set.univ) =
          ((2 : ℝ) ^ m)⁻¹ * ∑ k : Fin (2 ^ m), (c k) ^ 2 := by
      rw [integral_fintype Integrable.of_finite]
      have hsing : ∀ k : Fin (2 ^ m),
          (uniformOn (Set.univ : Set (Fin (2 ^ m)))).real {k} = ((2 : ℝ) ^ m)⁻¹ := fun k ↦ by
        rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
        simp [ENNReal.toReal_inv]
      simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]
    rw [hunif, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp [h2m_ne]
  simpa only [h_term_eq, h_lim_eq] using hnorm_sq_tend

end DyadicL2Convergence

/-! ### Cameron--Martin Hellinger affinity and squared Hellinger distance formulas -/

section CameronMartinHellinger

private lemma ehellingerAffinity_trim_congr {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m₁ m₂ : MeasurableSpace Ω} (heq : m₁ = m₂) (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀)
    (P Q : @Measure Ω m₀) :
    @InformationTheory.ehellingerAffinity Ω m₁ (P.trim h₁) (Q.trim h₁) =
      @InformationTheory.ehellingerAffinity Ω m₂ (P.trim h₂) (Q.trim h₂) := by
  subst heq
  rfl

/-- **Cameron--Martin Hellinger affinity formula for Gaussian white noise**:
for nonzero noise scale `σ ≠ 0` and regression functions `f, g ∈ L^2([0, 1])`,
`ehellingerAffinity (gwnLaw σ f) (gwnLaw σ g) =
  ENNReal.ofReal (Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2))))`. -/
theorem ehellingerAffinity_gwnLaw {σ : ℝ} (hσ : σ ≠ 0) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    InformationTheory.ehellingerAffinity (gwnLaw σ f) (gwnLaw σ g) =
      ENNReal.ofReal (Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2)))) := by
  have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hf.integrable one_le_two
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := hg.integrable one_le_two
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace C(unitInterval, ℝ)) :=
    TauCeti.dyadicObservationFiltration (Y := ℝ) 1
  have hgen : ⨆ m, ℱ m = (inferInstance : MeasurableSpace C(unitInterval, ℝ)) :=
    TauCeti.iSup_dyadicObservationFiltration (Y := ℝ) 1
  have htend_aff := PaperLib.InformationTheory.tendsto_ehellingerAffinity_trim ℱ hgen
    (gwnLaw σ f) (gwnLaw σ g)
  have hterm : ∀ m : ℕ,
      @InformationTheory.ehellingerAffinity C(unitInterval, ℝ) (ℱ m)
          ((gwnLaw σ f).trim (ℱ.le m)) ((gwnLaw σ g).trim (ℱ.le m)) =
        ENNReal.ofReal (Real.exp (-((∑ k : Fin (2 ^ m), (2 : ℝ) ^ m *
          (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
            (f t - g t)) ^ 2) / (8 * σ ^ 2)))) := fun m ↦ by
    have hcomap : ℱ m =
        MeasurableSpace.comap (dyadicIncrements m) inferInstance :=
      (comap_dyadicIncrements_eq_dyadicObservationFiltration m).symm
    have hmeas_m : Measurable (dyadicIncrements m) := measurable_dyadicIncrements m
    have htrim :
        @InformationTheory.ehellingerAffinity C(unitInterval, ℝ) (ℱ m)
            ((gwnLaw σ f).trim (ℱ.le m)) ((gwnLaw σ g).trim (ℱ.le m)) =
          InformationTheory.ehellingerAffinity
            ((gwnLaw σ f).map (dyadicIncrements m))
            ((gwnLaw σ g).map (dyadicIncrements m)) :=
      (ehellingerAffinity_trim_congr hcomap (ℱ.le m) hmeas_m.comap_le
        (gwnLaw σ f) (gwnLaw σ g)).trans
        (PaperLib.InformationTheory.ehellingerAffinity_trim_eq_map hmeas_m (gwnLaw σ f)
          (gwnLaw σ g))
    let v : ℝ≥0 := NNReal.mk (σ ^ 2 / (2 : ℝ) ^ m) (by positivity)
    have hv : v ≠ 0 := by
      rw [← NNReal.coe_ne_zero]
      exact div_ne_zero (pow_ne_zero 2 hσ) (pow_ne_zero m two_ne_zero)
    rw [htrim, map_dyadicIncrements_gwnLaw σ hf_int m, map_dyadicIncrements_gwnLaw σ hg_int m]
    have hdir :
        InformationTheory.ehellingerAffinity
            ((Measure.dirac (0 : ℝ)).prod (Measure.pi fun k : Fin (2 ^ m) ↦
              gaussianReal (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), f t)
                v))
            ((Measure.dirac (0 : ℝ)).prod (Measure.pi fun k : Fin (2 ^ m) ↦
              gaussianReal (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t)
                v)) =
          InformationTheory.ehellingerAffinity
            (Measure.pi fun k : Fin (2 ^ m) ↦
              gaussianReal (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), f t)
                v)
            (Measure.pi fun k : Fin (2 ^ m) ↦
              gaussianReal (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t)
                v) :=
      PaperLib.InformationTheory.ehellingerAffinity_prod_dirac_left (0 : ℝ) _ _
    rw [show NNReal.mk (σ ^ 2 / (2 : ℝ) ^ m) (by positivity) = v from rfl, hdir,
      PaperLib.InformationTheory.ehellingerAffinity_pi_gaussianReal _ _ (fun _ ↦ v) (fun _ ↦ hv)]
    congr 2
    rw [neg_inj, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hf_k : IntervalIntegrable f volume ((k : ℝ) / (2 : ℝ) ^ m)
        (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
      rw [intervalIntegrable_iff]
      refine hf_int.mono_set (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ?_ ?_))
      · refine ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast k.isLt.le)⟩
      · refine ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast k.isLt)⟩
    have hg_k : IntervalIntegrable g volume ((k : ℝ) / (2 : ℝ) ^ m)
        (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
      rw [intervalIntegrable_iff]
      refine hg_int.mono_set (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ?_ ?_))
      · refine ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast k.isLt.le)⟩
      · refine ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast k.isLt)⟩
    rw [← intervalIntegral.integral_sub hf_k hg_k]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    change _ / (8 * (σ ^ 2 / (2 : ℝ) ^ m)) = _
    field_simp [hσ, h2m_ne]
  have htend_rhs :
      Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal (Real.exp (-((∑ k : Fin (2 ^ m), (2 : ℝ) ^ m *
          (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
            (f t - g t)) ^ 2) / (8 * σ ^ 2)))))
        atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) /
          (8 * σ ^ 2)))))) := by
    have hcont : Continuous (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(u / (8 * σ ^ 2))))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp
          ((continuous_id : Continuous (fun u : ℝ ↦ u)).div_const (8 * σ ^ 2)).neg)
    exact (hcont.tendsto _).comp (tendsto_dyadic_sq_sum_integral (hf.sub hg))
  simp_rw [hterm] at htend_aff
  exact tendsto_nhds_unique htend_aff htend_rhs

/-- **Cameron--Martin squared Hellinger distance formula (`ℝ≥0∞`) for Gaussian white noise**:
for nonzero noise scale `σ ≠ 0` and regression functions `f, g ∈ L^2([0, 1])`,
`ehellingerSq (gwnLaw σ f) (gwnLaw σ g) =
  ENNReal.ofReal (1 - Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2))))`. -/
theorem ehellingerSq_gwnLaw {σ : ℝ} (hσ : σ ≠ 0) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    InformationTheory.ehellingerSq (gwnLaw σ f) (gwnLaw σ g) =
      ENNReal.ofReal (1 - Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2)))) := by
  have hsum := InformationTheory.ehellingerSq_add_ehellingerAffinity
    (μ := gwnLaw σ f) (ν := gwnLaw σ g)
  have haff := ehellingerAffinity_gwnLaw hσ hf hg
  have haff_le : InformationTheory.ehellingerAffinity (gwnLaw σ f) (gwnLaw σ g) ≤ 1 := by
    rw [haff]
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
    have hnum_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hden_pos : 0 < 8 * σ ^ 2 := by positivity
    linarith [div_nonneg hnum_nn hden_pos.le]
  have haff_fin : InformationTheory.ehellingerAffinity (gwnLaw σ f) (gwnLaw σ g) ≠ ∞ :=
    (haff_le.trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.eq_sub_of_add_eq haff_fin hsum, haff, ← ENNReal.ofReal_one,
    ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- **Cameron--Martin squared Hellinger distance formula (`ℝ`) for Gaussian white noise**:
for nonzero noise scale `σ ≠ 0` and regression functions `f, g ∈ L^2([0, 1])`,
`InformationTheory.sqHellingerDist (gwnLaw σ f) (gwnLaw σ g) =
  1 - Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2)))`. -/
theorem sqHellingerDist_gwnLaw {σ : ℝ} (hσ : σ ≠ 0) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    InformationTheory.sqHellingerDist (gwnLaw σ f) (gwnLaw σ g) =
      1 - Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2))) := by
  have hsq := InformationTheory.sqHellingerDist_eq_half_add_sub_integral
    (gwnLaw σ f) (gwnLaw σ g)
  rw [probReal_univ, probReal_univ] at hsq
  have haff_eq :
      InformationTheory.hellingerAffinity (gwnLaw σ f) (gwnLaw σ g) =
        Real.exp (-((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / (8 * σ ^ 2))) := by
    have he := InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity
      (μ := gwnLaw σ f) (ν := gwnLaw σ g)
    rw [ehellingerAffinity_gwnLaw hσ hf hg] at he
    exact ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
      (InformationTheory.hellingerAffinity_nonneg _ _)).1 he).symm
  rw [InformationTheory.hellingerAffinity_def] at haff_eq
  rw [hsq, haff_eq]
  ring

/-- **Sample-size specialization (`ℝ≥0∞`) of the Gaussian white noise squared Hellinger formula**:
for `n ≥ 1`, noise scale `σ = (Real.sqrt n)⁻¹` (`σ² = 1 / n`), and `f, g ∈ L^2([0, 1])`,
`ehellingerSq (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
  ENNReal.ofReal (1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)))`. -/
theorem ehellingerSq_gwnLaw_inv_sqrt {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    InformationTheory.ehellingerSq (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
      ENNReal.ofReal (1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ : (Real.sqrt n)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne'
  rw [ehellingerSq_gwnLaw hσ hf hg]
  congr 3
  rw [inv_pow, Real.sq_sqrt hn_pos.le]
  field_simp [hn_pos.ne']

/-- **Sample-size specialization (`ℝ`) of the Gaussian white noise squared Hellinger formula**:
for `n ≥ 1`, noise scale `σ = (Real.sqrt n)⁻¹` (`σ² = 1 / n`), and `f, g ∈ L^2([0, 1])`,
`sqHellingerDist (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
  1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))`. -/
theorem sqHellingerDist_gwnLaw_inv_sqrt {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    InformationTheory.sqHellingerDist (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
      1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ : (Real.sqrt n)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne'
  rw [sqHellingerDist_gwnLaw hσ hf hg]
  congr 2
  rw [inv_pow, Real.sq_sqrt hn_pos.le]
  field_simp [hn_pos.ne']

/-- **Zero-noise singularity sharpness**: at `σ = 0`, whenever `antiderivUnitInterval f ≠
antiderivUnitInterval g` (in particular, when continuous drifts differ at some point of `(0, 1]`),
the Gaussian white noise laws `gwnLaw 0 f` and `gwnLaw 0 g` are mutually singular Dirac measures
with vanishing Hellinger affinity `0`. -/
theorem ehellingerAffinity_gwnLaw_zero_noise_ne {f g : ℝ → ℝ}
    (hne : antiderivUnitInterval f ≠ antiderivUnitInterval g) :
    InformationTheory.ehellingerAffinity (gwnLaw 0 f) (gwnLaw 0 g) = 0 := by
  rw [gwnLaw_zero_noise, gwnLaw_zero_noise, InformationTheory.ehellingerAffinity_def,
    InformationTheory.hellingerIntegral_eq_zero_iff (by norm_num) (by norm_num)]
  exact ⟨{antiderivUnitInterval f}ᶜ, (measurableSet_singleton _).compl, by simp,
    by simp [hne.symm]⟩

end CameronMartinHellinger

end PaperLib.ProbabilityTheory

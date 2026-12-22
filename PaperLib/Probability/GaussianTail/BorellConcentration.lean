module

public import PaperLib.Probability.GaussianTail.FiniteBorellConcentration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Vitale and Borell–TIS Concentration for Continuous Gaussian Processes

Extensions of Vitale's exponential inequality and the Borell–TIS sub-Gaussian concentration bounds
from `PaperLib.Probability.GaussianTail.FiniteBorellConcentration` to almost-surely continuous
centered Gaussian processes on compact second-countable spaces, together with sharpness and
non-vacuity witnesses:

1. **Continuous Gaussian processes on compact second-countable spaces**:
   `integrable_iSup_abs_of_isGaussianProcess`, `integrable_iSup_of_isGaussianProcess`,
   `integral_exp_iSup_sub_half_variance_le`, `hasSubgaussianMGF_iSup_sub_integral`, and
   `measureReal_iSup_sub_integral_ge_le`.
2. **Sharpness and non-vacuity witnesses**:
   `integral_exp_iSup_sub_half_variance_unique_eq` and `exists_vitale_and_borell_tis_witness`.

## References

* B. L. S. Prakasa Rao, *Maximal inequalities for bifractional Brownian motion*,
  arXiv:2406.06944 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section CompactHelpers

private lemma ciSup_eq_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    (⨆ i : ι, u i) = Finset.univ.sup' Finset.univ_nonempty u :=
  le_antisymm (ciSup_le fun i ↦ Finset.le_sup' u (Finset.mem_univ i))
    (let ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
     hi₀ ▸ le_ciSup (Finite.bddAbove_range u) i₀)

private lemma continuous_finsetSup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · rw [show (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
            fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from
          funext fun x ↦ Finset.sup'_insert ht _]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_iSup_sub {ι : Type*} [Finite ι] [Nonempty ι] (c : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, (v i - c i)) := by
  have := Fintype.ofFinite ι; simp_rw [ciSup_eq_sup'_univ]
  exact continuous_finsetSup' Finset.univ_nonempty
    fun i _ ↦ (continuous_apply i).sub continuous_const

private lemma continuous_iSup_apply {ι : Type*} [Finite ι] [Nonempty ι] :
    Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, v i) := by
  simpa only [sub_zero] using continuous_iSup_sub (fun _ : ι ↦ (0 : ℝ))

private lemma continuous_finsetSup'_abs {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (fun v : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ |v k|) :=
  continuous_finsetSup' Finset.univ_nonempty fun k _ ↦ (continuous_apply k).abs

private lemma integral_map_eq_of_map_eq {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace E] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → E} {Y : Ω₂ → E} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    (hmap : P₁.map X = P₂.map Y) {f : E → ℝ} (hf : AEStronglyMeasurable f (P₁.map X)) :
    ∫ w, f (X w) ∂P₁ = ∫ w, f (Y w) ∂P₂ := by
  rw [← integral_map hX hf, hmap, integral_map hY (hmap ▸ hf)]

private lemma exp_neg_half_div_toNNReal {σ2 a : ℝ} (hσ2 : 0 ≤ σ2) :
    Real.exp (-a ^ 2 / (2 * (σ2.toNNReal : ℝ))) = Real.exp (-(1 / 2) * (a ^ 2 / σ2)) := by
  rw [Real.coe_toNNReal _ hσ2]
  rcases hσ2.eq_or_lt with h0 | hpos
  · simp [← h0]
  · congr 1; field_simp [hpos.ne']

private lemma measure_map_eq_of_hasGaussianLaw_of_cov_eq {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → ι → ℝ} {Y : Ω₂ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ w, X w i ∂P₁ = 0) (hEY : ∀ i, ∫ w, Y w i ∂P₂ = 0)
    (hcov : ∀ i j, cov[fun w ↦ X w i, fun w ↦ X w j; P₁] =
      cov[fun w ↦ Y w i, fun w ↦ Y w j; P₂]) :
    P₁.map X = P₂.map Y := by
  classical
  have := Fintype.ofFinite ι
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  have hX_lp : HasGaussianLaw (fun w ↦ eLp (X w)) P₁ := hX.map_equiv_fun eLp
  have hY_lp : HasGaussianLaw (fun w ↦ eLp (Y w)) P₂ := hY.map_equiv_fun eLp
  have : IsGaussian (P₁.map (fun w ↦ eLp (X w))) := hX_lp.isGaussian_map
  have : IsGaussian (P₂.map (fun w ↦ eLp (Y w))) := hY_lp.isGaussian_map
  have hmap_lp : P₁.map (fun w ↦ eLp (X w)) = P₂.map (fun w ↦ eLp (Y w)) := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [integral_map hX_lp.aemeasurable (by fun_prop),
        integral_map hY_lp.aemeasurable (by fun_prop),
        eLp.integral_comp_comm X, eLp.integral_comp_comm Y]
      congr 1; ext i
      rw [eval_integral (fun j ↦ (hX.eval j).integrable),
        eval_integral (fun j ↦ (hY.eval j).integrable), hEX i, hEY i]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
      have hprojX (k : ι) :
          (fun u : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k, u⟫) ∘
            (fun w ↦ eLp (X w)) = fun w ↦ X w k := by ext w; simp [eLp, PiLp.inner_apply]
      have hprojY (k : ι) :
          (fun u : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k, u⟫) ∘
            (fun w ↦ eLp (Y w)) = fun w ↦ Y w k := by ext w; simp [eLp, PiLp.inner_apply]
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov ((memLp_map_measure_iff
          (by fun_prop) hX_lp.aemeasurable).mpr hX_lp.memLp_two),
        covarianceBilin_apply_eq_cov ((memLp_map_measure_iff
          (by fun_prop) hY_lp.aemeasurable).mpr hY_lp.memLp_two),
        covariance_map (by fun_prop) (by fun_prop) hX_lp.aemeasurable,
        covariance_map (by fun_prop) (by fun_prop) hY_lp.aemeasurable,
        hprojX i, hprojX j, hprojY i, hprojY j, hcov i j]
  have h1 : (P₁.map (fun w ↦ eLp (X w))).map eLp.symm = P₁.map X := by
    rw [AEMeasurable.map_map_of_aemeasurable eLp.symm.continuous.aemeasurable hX_lp.aemeasurable]
    rfl
  have h2 : (P₂.map (fun w ↦ eLp (Y w))).map eLp.symm = P₂.map Y := by
    rw [AEMeasurable.map_map_of_aemeasurable eLp.symm.continuous.aemeasurable hY_lp.aemeasurable]
    rfl
  rw [← h1, ← h2, hmap_lp]

end CompactHelpers

/-! ### Continuous Gaussian processes on compact second-countable spaces -/

section CompactProcess

variable {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T]
  [CompactSpace T] [SecondCountableTopology T] [Nonempty T]

omit [SecondCountableTopology T] in
private lemma iSup_eq_iSup_denseRange {s : ℕ → T} (hs : DenseRange s)
    {f : T → ℝ} (hf : Continuous f) : (⨆ t : T, f t) = ⨆ n : ℕ, f (s n) := by
  have hbT : BddAbove (Set.range f) := (isCompact_range hf).bddAbove
  have hbN : BddAbove (Set.range fun n : ℕ ↦ f (s n)) :=
    hbT.mono (Set.range_comp_subset_range s f)
  refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun n ↦ le_ciSup hbT (s n))
  refine isClosed_Iic.closure_subset_iff.mpr
    (by rintro y ⟨x, ⟨n, rfl⟩, rfl⟩; exact le_ciSup hbN n)
    (image_closure_subset_closure_image hf (Set.mem_image_of_mem f (hs t)))

private lemma iSup_nat_eq_iSup_prefix (u : ℕ → ℝ) (hu : BddAbove (Set.range u)) :
    (⨆ n : ℕ, u n) =
      ⨆ N : ℕ, (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) u := by
  have hbP : BddAbove
      (Set.range fun N : ℕ ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u) :=
    let ⟨M, hM⟩ := hu
    ⟨M, Set.forall_mem_range.mpr fun _ ↦ Finset.sup'_le _ _ fun k _ ↦ hM (Set.mem_range_self k)⟩
  exact le_antisymm
    (ciSup_le fun n ↦ (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (le_ciSup hbP n))
    (ciSup_le fun _ ↦ Finset.sup'_le _ _ fun k _ ↦ le_ciSup hu k)

omit [CompactSpace T] [Nonempty T] in
private lemma continuous_variance_of_isGaussianProcess {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) : Continuous (fun t : T ↦ Var[X t; P]) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [continuous_iff_seqContinuous]
  intro u a hua
  let φ (t : T) : ℂ := ∫ ω, Complex.exp ((X t ω : ℂ) * Complex.I) ∂P
  have hφ_eq (t : T) : φ t = Complex.exp (-(Var[X t; P] / 2 : ℝ)) := by
    have hcf : charFun (P.map (X t)) 1 = φ t := by
      rw [charFun_apply_real]
      simpa [φ] using integral_map (hX.aemeasurable t)
        (f := fun z : ℝ ↦ Complex.exp ((1 : ℝ) * (z : ℂ) * Complex.I))
        ((by fun_prop : Continuous fun z : ℝ ↦
          Complex.exp ((1 : ℝ) * (z : ℂ) * Complex.I)).aestronglyMeasurable)
    rw [← hcf, (hX.hasGaussianLaw_eval t).map_eq_gaussianReal, hEX t, charFun_gaussianReal]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, one_pow, mul_one,
      zero_sub, Real.coe_toNNReal _ (variance_nonneg _ P), Complex.ofReal_div,
      Complex.ofReal_ofNat]
  have hφ_lim : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ a)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable.comp_aemeasurable
        (hX.aemeasurable (u n)))) (integrable_const (1 : ℝ))
      (fun _ ↦ .of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hcont] with ω hω
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp ((hω.tendsto a).comp hua)).mul_const
        Complex.I)
  have hvar_eq (t : T) : Var[X t; P] = -2 * Real.log ‖φ t‖ := by
    rw [hφ_eq t, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.log_exp]; ring
  have hcont_fn : ContinuousAt (fun z : ℂ ↦ -2 * Real.log ‖z‖) (φ a) :=
    continuousAt_const.mul ((Real.continuousAt_log (norm_ne_zero_iff.mpr
      (by rw [hφ_eq a]; exact Complex.exp_ne_zero _))).comp continuous_norm.continuousAt)
  simpa only [Function.comp_def, hvar_eq] using hcont_fn.tendsto.comp hφ_lim

omit [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T] in
private lemma hasGaussianLaw_eval_seq {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (s : ℕ → T) (N : ℕ) :
    HasGaussianLaw (fun (w : Ω) (k : Fin (N + 1)) ↦ X (s k) w) P := by
  classical
  let I : Finset T := Finset.univ.image fun k : Fin (N + 1) ↦ s k
  exact (hX.hasGaussianLaw I).map_fun
    ({ toFun v k := v ⟨s k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
       map_add' _ _ := rfl, map_smul' _ _ := rfl
       cont := continuous_pi fun k ↦
         continuous_apply (⟨s k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : ↥I) } :
      (↥I → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))

omit [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T] in
private lemma fernique_prod_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} (hY : HasGaussianLaw Y P)
    (hEY : ∀ i, ∫ w, Y w i ∂P = 0) (a b : ℝ) :
    P {w | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|) ≤ a} *
      P {w | b < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)} ≤
      P {w | (b - a) / √2 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)} ^ 2 := by
  let U : Ω × Ω → ι → ℝ := fun p ↦ Y p.1
  let V : Ω × Ω → ι → ℝ := fun p ↦ Y p.2
  have hfst : (P.prod P).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (P.prod P).map Prod.snd = P := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmapU : (P.prod P).map U = P.map Y := by
    change (P.prod P).map (Y ∘ Prod.fst) = P.map Y
    rw [← AEMeasurable.map_map_of_aemeasurable (hfst.symm ▸ hY.aemeasurable)
      measurable_fst.aemeasurable, hfst]
  have hmapV : (P.prod P).map V = P.map Y := by
    change (P.prod P).map (Y ∘ Prod.snd) = P.map Y
    rw [← AEMeasurable.map_map_of_aemeasurable (hsnd.symm ▸ hY.aemeasurable)
      measurable_snd.aemeasurable, hsnd]
  have hU : HasGaussianLaw U (P.prod P) :=
    ⟨(hfst.symm ▸ hY.aemeasurable).comp_measurable measurable_fst, hmapU ▸ hY.isGaussian_map⟩
  have hV : HasGaussianLaw V (P.prod P) :=
    ⟨(hsnd.symm ▸ hY.aemeasurable).comp_measurable measurable_snd, hmapV ▸ hY.isGaussian_map⟩
  have hind : IndepFun U V (P.prod P) := indepFun_prod₀ hY.aemeasurable hY.aemeasurable
  have hUV : HasGaussianLaw (fun p ↦ (U p, V p)) (P.prod P) := hind.hasGaussianLaw hU hV
  let L₁ : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun q := Sum.elim q.1 q.2, map_add' _ _ := by ext x; cases x <;> rfl
      map_smul' _ _ := by ext x; cases x <;> rfl
      cont := continuous_pi fun x ↦ match x with
        | .inl i => (continuous_apply i).comp continuous_fst
        | .inr i => (continuous_apply i).comp continuous_snd }
  let L₂ : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun q := Sum.elim ((√2)⁻¹ • (q.1 + q.2)) ((√2)⁻¹ • (q.1 - q.2))
      map_add' _ _ := by ext x; cases x <;> simp [smul_eq_mul] <;> ring
      map_smul' _ _ := by ext x; cases x <;> simp [smul_eq_mul] <;> ring
      cont := continuous_pi fun x ↦ match x with
        | .inl i => continuous_const.mul
            (((continuous_apply i).comp continuous_fst).add
              ((continuous_apply i).comp continuous_snd))
        | .inr i => continuous_const.mul
            (((continuous_apply i).comp continuous_fst).sub
              ((continuous_apply i).comp continuous_snd)) }
  have hE {Z : Ω × Ω → ι → ℝ} (hZ : HasGaussianLaw Z (P.prod P))
      (hZm : (P.prod P).map Z = P.map Y) (i : ι) : ∫ p, Z p i ∂(P.prod P) = 0 := by
    rw [integral_map_eq_of_map_eq hZ.aemeasurable hY.aemeasurable hZm
      (continuous_apply i).aestronglyMeasurable, hEY i]
  have hcov_eq (i j : ι) : cov[fun p ↦ U p i, fun p ↦ U p j; P.prod P] =
      cov[fun p ↦ V p i, fun p ↦ V p j; P.prod P] := by
    rw [← covariance_map_fun (continuous_apply i).aestronglyMeasurable
          (continuous_apply j).aestronglyMeasurable hU.aemeasurable,
        ← covariance_map_fun (continuous_apply i).aestronglyMeasurable
          (continuous_apply j).aestronglyMeasurable hV.aemeasurable, hmapU, hmapV]
  have hcov_zero (i j : ι) : cov[fun p ↦ U p i, fun p ↦ V p j; P.prod P] = 0 :=
    (hind.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
      (hU.eval i).memLp_two (hV.eval j).memLp_two
  have hcov_zero' (i j : ι) : cov[fun p ↦ V p i, fun p ↦ U p j; P.prod P] = 0 := by
    rw [covariance_comm, hcov_zero]
  have hlin (s₁ s₂ : ℝ) (i j : ι) :
      cov[fun p ↦ (√2)⁻¹ * U p i + ((√2)⁻¹ * s₁) * V p i,
          fun p ↦ (√2)⁻¹ * U p j + ((√2)⁻¹ * s₂) * V p j; P.prod P] =
        (1 + s₁ * s₂) / 2 * cov[fun p ↦ U p i, fun p ↦ U p j; P.prod P] := by
    have hmU (k : ι) : MemLp (fun p ↦ U p k) 2 (P.prod P) := (hU.eval k).memLp_two
    have hmV (k : ι) : MemLp (fun p ↦ V p k) 2 (P.prod P) := (hV.eval k).memLp_two
    rw [show (fun p ↦ (√2)⁻¹ * U p i + ((√2)⁻¹ * s₁) * V p i) =
          (fun p ↦ (√2)⁻¹ * U p i) + (fun p ↦ ((√2)⁻¹ * s₁) * V p i) from rfl,
      show (fun p ↦ (√2)⁻¹ * U p j + ((√2)⁻¹ * s₂) * V p j) =
          (fun p ↦ (√2)⁻¹ * U p j) + (fun p ↦ ((√2)⁻¹ * s₂) * V p j) from rfl,
      covariance_add_left ((hmU i).const_mul _) ((hmV i).const_mul _)
        (((hmU j).const_mul _).add ((hmV j).const_mul _)),
      covariance_add_right ((hmU i).const_mul _) ((hmU j).const_mul _) ((hmV j).const_mul _),
      covariance_add_right ((hmV i).const_mul _) ((hmU j).const_mul _) ((hmV j).const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right,
      hcov_zero, hcov_zero', hcov_eq]
    have hinv2 : (√2)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
    ring_nf; simp only [hinv2]; ring
  have hlaw : (P.prod P).map (fun p ↦ L₂ (U p, V p)) =
      (P.prod P).map (fun p ↦ L₁ (U p, V p)) := by
    refine measure_map_eq_of_hasGaussianLaw_of_cov_eq (hUV.map_fun L₂) (hUV.map_fun L₁)
      (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
    · cases x with
      | inl i =>
          simp only [L₂, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            Sum.elim_inl, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [integral_const_mul, integral_add (hU.eval i).integrable (hV.eval i).integrable,
            hE hU hmapU i, hE hV hmapV i, add_zero, mul_zero]
      | inr i =>
          simp only [L₂, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            Sum.elim_inr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [integral_const_mul, integral_sub (hU.eval i).integrable (hV.eval i).integrable,
            hE hU hmapU i, hE hV hmapV i, sub_zero, mul_zero]
    · cases x with
      | inl i => simpa [L₁] using hE hU hmapU i
      | inr i => simpa [L₁] using hE hV hmapV i
    · cases x with
      | inl i => cases y with
        | inl j => simpa [L₂, L₁, one_mul] using hlin 1 1 i j
        | inr j =>
            simpa [L₂, L₁, one_mul, neg_mul, sub_eq_add_neg, hcov_zero] using hlin 1 (-1) i j
      | inr i => cases y with
        | inl j =>
            simpa [L₂, L₁, one_mul, neg_mul, sub_eq_add_neg, hcov_zero'] using hlin (-1) 1 i j
        | inr j =>
            simpa [L₂, L₁, one_mul, neg_mul, sub_eq_add_neg, hcov_eq] using hlin (-1) (-1) i j
  let g (z : ι ⊕ ι → ℝ) : ℝ × ℝ :=
    (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ |z (Sum.inl i)|,
     Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ |z (Sum.inr i)|)
  have hg_cont : Continuous g :=
    (continuous_finsetSup' Finset.univ_nonempty fun i _ ↦ (continuous_apply _).abs).prodMk
      (continuous_finsetSup' Finset.univ_nonempty fun i _ ↦ (continuous_apply _).abs)
  let S : Set (ℝ × ℝ) := Ioi ((b - a) / √2) ×ˢ Ioi ((b - a) / √2)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  have hmeas_eq : (P.prod P) {p | g (L₂ (U p, V p)) ∈ S} =
      (P.prod P) {p | g (L₁ (U p, V p)) ∈ S} := by
    have hpre (L : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ)) :
        (P.prod P) {p | g (L (U p, V p)) ∈ S} =
          ((P.prod P).map (fun p ↦ L (U p, V p))) (g ⁻¹' S) := by
      have haeL : AEMeasurable (fun p ↦ L (U p, V p)) (P.prod P) :=
        L.continuous.measurable.comp_aemeasurable hUV.aemeasurable
      rw [← Measure.map_apply_of_aemeasurable hg_cont.measurable.aemeasurable hS_meas,
        AEMeasurable.map_map_of_aemeasurable hg_cont.aemeasurable haeL]
      exact (Measure.map_apply_of_aemeasurable
        (hg_cont.measurable.comp_aemeasurable haeL) hS_meas).symm
    exact (hpre L₂).trans ((congr_arg (fun ν : Measure (ι ⊕ ι → ℝ) ↦ ν (g ⁻¹' S)) hlaw).trans
      (hpre L₁).symm)
  have hsub : {w | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|) ≤ a} ×ˢ
      {w | b < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)} ⊆
      {p | g (L₂ (U p, V p)) ∈ S} := by
    rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
    simp only [Set.mem_ofPred_eq] at hw₁ hw₂
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ |Y w₂ i|)
    rw [hi₀] at hw₂
    have hUi₀ : |Y w₁ i₀| ≤ a :=
      (Finset.le_sup' (f := fun i : ι ↦ |Y w₁ i|) (Finset.mem_univ i₀)).trans hw₁
    have hpos : 0 < (√2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    have h1 : (b - a) / √2 < |(√2)⁻¹ * (Y w₁ i₀ + Y w₂ i₀)| := by
      rw [abs_mul, abs_of_pos hpos, div_eq_inv_mul]; refine mul_lt_mul_of_pos_left ?_ hpos
      linarith [show |Y w₂ i₀| ≤ |Y w₁ i₀ + Y w₂ i₀| + |Y w₁ i₀| by
        simpa [sub_eq_add_neg] using abs_add_le (Y w₁ i₀ + Y w₂ i₀) (-Y w₁ i₀)]
    have h2 : (b - a) / √2 < |(√2)⁻¹ * (Y w₁ i₀ - Y w₂ i₀)| := by
      rw [abs_mul, abs_of_pos hpos, div_eq_inv_mul]; refine mul_lt_mul_of_pos_left ?_ hpos
      linarith [show |Y w₂ i₀| ≤ |Y w₁ i₀| + |Y w₁ i₀ - Y w₂ i₀| by
        simpa [abs_sub_comm] using abs_sub_le (Y w₁ i₀) 0 (Y w₁ i₀ - Y w₂ i₀)]
    simp only [S, g, L₂, U, V, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    exact ⟨h1.trans_le (Finset.le_sup' (f := fun i ↦ |(√2)⁻¹ * (Y w₁ i + Y w₂ i)|)
      (Finset.mem_univ i₀)),
      h2.trans_le (Finset.le_sup' (f := fun i ↦ |(√2)⁻¹ * (Y w₁ i - Y w₂ i)|)
      (Finset.mem_univ i₀))⟩
  have hS1 : {p : Ω × Ω | g (L₁ (U p, V p)) ∈ S} =
      {w | (b - a) / √2 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)} ×ˢ
        {w | (b - a) / √2 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)} := by
    ext ⟨w₁, w₂⟩; simp [S, g, L₁, U, V]
  calc P {w | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|) ≤ a} *
        P {w | b < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)}
      = (P.prod P) ({w | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|) ≤ a} ×ˢ
          {w | b < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)}) :=
        (Measure.prod_prod _ _).symm
    _ ≤ (P.prod P) {p | g (L₁ (U p, V p)) ∈ S} := (measure_mono hsub).trans_eq hmeas_eq
    _ = P {w | (b - a) / √2 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y w i|)} ^ 2 := by
        rw [hS1, Measure.prod_prod, pow_two]

omit [MeasurableSpace Ω] [SecondCountableTopology T] in
private lemma iSup_process_eq_iSup_fin {Y : T → Ω → ℝ} {s : ℕ → T} (hs : DenseRange s)
    {w : Ω} (hw : Continuous (Y · w)) :
    (⨆ t : T, Y t w) =
      ⨆ N : ℕ, Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ Y (s k) w := by
  have hbN : BddAbove (Set.range fun n : ℕ ↦ Y (s n) w) :=
    ((isCompact_range hw).bddAbove).mono (Set.range_comp_subset_range s (fun t ↦ Y t w))
  rw [iSup_eq_iSup_denseRange hs hw, iSup_nat_eq_iSup_prefix _ hbN]
  congr 1; ext N
  exact le_antisymm
    (Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (fun j : Fin (N + 1) ↦ Y (s j) w)
      (Finset.mem_univ ⟨k, Finset.mem_range.mp hk⟩))
    (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun k : ℕ ↦ Y (s k) w)
      (Finset.mem_range.mpr j.isLt))

omit [MeasurableSpace Ω] [SecondCountableTopology T] in
private lemma tendsto_iSup_process_fin {Y : T → Ω → ℝ} {s : ℕ → T} (hs : DenseRange s)
    {w : Ω} (hw : Continuous (Y · w)) :
    Tendsto
      (fun N : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ Y (s k) w)
      atTop (𝓝 (⨆ t : T, Y t w)) := by
  rw [iSup_process_eq_iSup_fin hs hw]
  have hbN : BddAbove (Set.range fun N : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ Y (s k) w) :=
    let ⟨M, hM⟩ := (isCompact_range hw).bddAbove
    ⟨M, Set.forall_mem_range.mpr fun _ ↦
      Finset.sup'_le _ _ fun j _ ↦ hM (Set.mem_range_self (s j))⟩
  exact tendsto_atTop_ciSup (fun _ N hMN ↦ Finset.sup'_le _ _ fun j _ ↦
    Finset.le_sup' (fun k : Fin (N + 1) ↦ Y (s k) w)
      (Finset.mem_univ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hMN 1)⟩)) hbN

omit [SecondCountableTopology T] in
private lemma aemeasurable_iSup_process {P : Measure Ω} {Y : T → Ω → ℝ}
    (hY_cont : ∀ᵐ w ∂P, Continuous (Y · w)) {s : ℕ → T} (hs : DenseRange s)
    (hfin : ∀ N : ℕ, AEMeasurable
      (fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ Y (s k) w) P) :
    AEMeasurable (fun w ↦ ⨆ t : T, Y t w) P :=
  aemeasurable_of_tendsto_metrizable_ae' hfin
    (by filter_upwards [hY_cont] with w hw using tendsto_iSup_process_fin hs hw)

/-- **Integrability of the absolute supremum of an a.s. continuous centered Gaussian process**
on a compact second-countable nonempty space. -/
theorem integrable_iSup_abs_of_isGaussianProcess {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) : Integrable (fun w ↦ ⨆ t : T, |X t w|) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
  let Z (w : Ω) : ℝ := ⨆ t : T, |X t w|
  let F (N : ℕ) (w : Ω) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ |X (s k) w|
  have hZ_aem : AEMeasurable Z P := aemeasurable_iSup_process (Y := fun t w ↦ |X t w|)
    (by filter_upwards [hcont] with w hw using hw.abs) hs fun N ↦
      continuous_finsetSup'_abs.aemeasurable.comp_aemeasurable
        (hasGaussianLaw_eval_seq hX s N).aemeasurable
  have hF_le_Z {w : Ω} (hw : Continuous (X · w)) (N : ℕ) : F N w ≤ Z w :=
    Finset.sup'_le _ _ fun k _ ↦ le_ciSup (isCompact_range hw.abs).bddAbove (s k)
  have hfernique (a b : ℝ) :
      P {w | Z w ≤ a} * P {w | b < Z w} ≤ P {w | (b - a) / √2 < Z w} ^ 2 := by
    have hlim : Tendsto (fun N ↦ P {w | b < F N w}) atTop (𝓝 (P {w | b < Z w})) := by
      have heq : P {w | b < Z w} = P (⋃ N : ℕ, {w | b < F N w}) := by
        refine measure_congr ?_; filter_upwards [hcont] with w hw
        have hbN : BddAbove (Set.range fun N : ℕ ↦ F N w) :=
          ⟨Z w, Set.forall_mem_range.mpr (hF_le_Z hw)⟩
        have hZw : Z w = ⨆ N : ℕ, F N w :=
          iSup_process_eq_iSup_fin (Y := fun t w' ↦ |X t w'|) hs hw.abs
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hZw, lt_ciSup_iff hbN]
      rw [heq]
      refine tendsto_measure_iUnion_atTop fun M N hMN w (hw : b < F M w) ↦ hw.trans_le ?_
      exact Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun k : Fin (N + 1) ↦ |X (s k) w|)
        (Finset.mem_univ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hMN 1)⟩)
    refine le_of_tendsto_of_tendsto'
      (ENNReal.Tendsto.const_mul hlim (Or.inr (measure_ne_top P {w | Z w ≤ a})))
      tendsto_const_nhds fun N ↦ ?_
    have h1 : P {w | Z w ≤ a} ≤ P {w | F N w ≤ a} := measure_mono_ae
      (by filter_upwards [hcont] with w hw; exact fun hZ ↦ (hF_le_Z hw N).trans hZ)
    have h2 : P {w | (b - a) / √2 < F N w} ≤ P {w | (b - a) / √2 < Z w} := measure_mono_ae
      (by filter_upwards [hcont] with w hw; exact fun hF ↦ hF.trans_le (hF_le_Z hw N))
    exact (mul_le_mul_of_nonneg_right h1 (zero_le (α := ℝ≥0∞))).trans
      ((fernique_prod_bound (hasGaussianLaw_eval_seq hX s N) (fun k ↦ hEX (s k)) a b).trans
        (pow_le_pow_left h2 2))
  have huniv : (⋃ n : ℕ, {w | Z w ≤ (n : ℝ) + 1}) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (Z w); exact ⟨n, by linarith⟩
  have hlim_u : Tendsto (fun n : ℕ ↦ P {w | Z w ≤ (n : ℝ) + 1}) atTop (𝓝 1) := by
    rw [← measure_univ (μ := P), ← huniv]
    exact tendsto_measure_iUnion_atTop fun m n hmn w (hw : Z w ≤ (m : ℝ) + 1) ↦
      hw.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have h34eq : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4,
      ENNReal.ofReal_div_of_pos (by norm_num)]
  obtain ⟨n₀, hn₀⟩ := (hlim_u.eventually_const_le (show (3 / 4 : ℝ≥0∞) < 1 by
    rw [h34eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))).exists
  let a : ℝ := (n₀ : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  let t : ℕ → ℝ := Nat.rec a (fun _ prev ↦ √2 * prev + a)
  have ht_pos (n : ℕ) : 0 < t n := by
    induction n with
    | zero => exact ha_pos
    | succ n ih => exact add_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) ih) ha_pos
  have ht_le (n : ℕ) : t n ≤ a * (5 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
        have hsqrt2 : √2 ≤ 3 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hpow1 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hps : a * (5 / 2 : ℝ) ^ (n + 1) = (3 / 2) * (a * (5 / 2) ^ n) + a * (5 / 2) ^ n := by
          ring
        change √2 * t n + a ≤ a * (5 / 2 : ℝ) ^ (n + 1)
        nlinarith [ht_pos n, ih, hsqrt2, hpow1, hps]
  have htail (n : ℕ) : P {w | t n < Z w} ≤ ENNReal.ofReal ((3 / 4) * (1 / 3) ^ (n + 1)) := by
    induction n with
    | zero =>
        change P {w | a < Z w} ≤ ENNReal.ofReal ((3 / 4) * (1 / 3) ^ 1)
        rw [show {w | a < Z w} = {w | Z w ≤ a}ᶜ by ext w; simp [not_le],
          prob_compl_eq_one_sub₀ (nullMeasurableSet_le hZ_aem aemeasurable_const),
          show ENNReal.ofReal ((3 / 4) * (1 / 3) ^ 1) = 1 - (3 / 4 : ℝ≥0∞) by
            rw [h34eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num]
        exact tsub_le_tsub_left hn₀ 1
    | succ n ih =>
        have hstep : (t (n + 1) - a) / √2 = t n := by
          change (√2 * t n + a - a) / √2 = t n
          rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
        have hmul : (3 / 4 : ℝ≥0∞) * P {w | t (n + 1) < Z w} ≤
            (3 / 4 : ℝ≥0∞) * ENNReal.ofReal ((3 / 4) * (1 / 3) ^ (n + 2)) := by
          refine ((mul_le_mul_of_nonneg_right hn₀ (zero_le (α := ℝ≥0∞))).trans
            (hfernique a (t (n + 1)))).trans (by
              rw [hstep]; refine (pow_le_pow_left ih 2).trans ?_
              rw [h34eq, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h13 : (1 / 3 : ℝ) ^ (n + 1) ≤ 1 / 3 :=
                pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
              have h13_succ : (1 / 3 : ℝ) ^ (n + 2) = (1 / 3) ^ (n + 1) * (1 / 3) := by ring
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (n + 1), h13, h13_succ])
        have hinv43 : (4 / 3 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) = 1 := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_div_of_pos
            (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        simpa [← mul_assoc, hinv43] using
          mul_le_mul_of_nonneg_left hmul (zero_le (α := ℝ≥0∞) : 0 ≤ (4 / 3 : ℝ≥0∞))
  have ht_ge (n : ℕ) : ((n : ℝ) + 1) * a ≤ t n := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
        have : 1 ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        change ((n + 1 : ℕ) + 1 : ℝ) * a ≤ √2 * t n + a; push_cast; nlinarith [ht_pos n]
  have hpt_bound (w : Ω) : ENNReal.ofReal (Z w) ≤ ENNReal.ofReal a +
      ∑' n : ℕ, Set.indicator {w' | t n < Z w'} (fun _ ↦ ENNReal.ofReal (t (n + 1))) w := by
    by_cases hZa : Z w ≤ a
    · exact (ENNReal.ofReal_le_ofReal hZa).trans le_self_add
    · push Not at hZa
      have hex : ∃ m : ℕ, Z w ≤ t (m + 1) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (Z w / a)
        exact ⟨m, (((div_lt_iff₀ ha_pos).mp hm).le.trans (by push_cast; nlinarith)).trans
          (ht_ge (m + 1))⟩
      have hk_gt : t (Nat.find hex) < Z w := by
        cases hkeq : Nat.find hex with
        | zero => exact hZa
        | succ m => exact lt_of_not_ge (Nat.find_min hex (by omega : m < Nat.find hex))
      have hle := CompleteLattice.summable.le_tsum' (f := fun n ↦
        Set.indicator {w' | t n < Z w'} (fun _ ↦ ENNReal.ofReal (t (n + 1))) w) (Nat.find hex)
      rw [Set.indicator_of_mem hk_gt] at hle
      exact ((ENNReal.ofReal_le_ofReal (Nat.find_spec hex)).trans hle).trans le_add_self
  have hlint : ∫⁻ w, ENNReal.ofReal (Z w) ∂P < ⊤ := calc
    ∫⁻ w, ENNReal.ofReal (Z w) ∂P
      ≤ ∫⁻ w, (ENNReal.ofReal a + ∑' n : ℕ, Set.indicator {w' | t n < Z w'}
          (fun _ ↦ ENNReal.ofReal (t (n + 1))) w) ∂P := lintegral_mono hpt_bound
    _ ≤ ENNReal.ofReal a + ∑' n : ℕ, ENNReal.ofReal (t (n + 1)) * P {w' | t n < Z w'} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum (f := fun n w ↦ Set.indicator {w' | t n < Z w'}
            (fun _ ↦ ENNReal.ofReal (t (n + 1))) w) fun n ↦
              aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hZ_aem)]
        exact add_le_add le_rfl (CompleteLattice.summable.tsum_le_tsum
          (fun n ↦ lintegral_indicator_const_le _ _) CompleteLattice.summable)
    _ ≤ ENNReal.ofReal a + ∑' n : ℕ, ENNReal.ofReal ((3 / 4) * a * (5 / 6 : ℝ) ^ (n + 1)) := by
        refine add_le_add le_rfl (CompleteLattice.summable.tsum_le_tsum (fun n ↦
          (mul_le_mul_of_nonneg_left (htail n) (zero_le (α := ℝ≥0∞))).trans (by
            rw [← ENNReal.ofReal_mul (ht_pos (n + 1)).le]; refine ENNReal.ofReal_le_ofReal ?_
            have hle1 : t (n + 1) * ((3 / 4) * (1 / 3 : ℝ) ^ (n + 1)) ≤
                (a * (5 / 2 : ℝ) ^ (n + 1)) * ((3 / 4) * (1 / 3 : ℝ) ^ (n + 1)) := by
              gcongr; exact ht_le (n + 1)
            refine hle1.trans_eq ?_
            rw [show (5 / 6 : ℝ) = (5 / 2) * (1 / 3) by norm_num, mul_pow]; ring))
          CompleteLattice.summable)
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (5 / 6 : ℝ) < 1)).mul_left
            ((3 / 4) * a * (5 / 6)) |>.congr fun n ↦ by ring)]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  exact ⟨hZ_aem.aestronglyMeasurable, by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.iSup_nonneg fun t ↦ abs_nonneg (X t _))] using hlint⟩

/-- **Integrability of the supremum of an a.s. continuous centered Gaussian process**
on a compact second-countable nonempty space. -/
theorem integrable_iSup_of_isGaussianProcess {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) : Integrable (fun w ↦ ⨆ t : T, X t w) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
  have hae : AEMeasurable (fun w ↦ ⨆ t : T, X t w) P := aemeasurable_iSup_process hcont hs fun N ↦
    continuous_iSup_apply.aemeasurable.comp_aemeasurable
      (hasGaussianLaw_eval_seq hX s N).aemeasurable |>.congr
        (.of_forall fun w ↦ by simp [ciSup_eq_sup'_univ])
  refine (integrable_iSup_abs_of_isGaussianProcess hX hEX hcont).mono' hae.aestronglyMeasurable ?_
  filter_upwards [hcont] with w hw
  obtain ⟨t₀⟩ := ‹Nonempty T›; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (X t₀ w), le_ciSup (isCompact_range hw).bddAbove t₀,
      le_ciSup (isCompact_range hw.abs).bddAbove t₀],
    ciSup_le fun t ↦ (le_abs_self _).trans (le_ciSup (isCompact_range hw.abs).bddAbove t)⟩

private lemma tendsto_integral_iSup_seq {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) {s : ℕ → T} (hs : DenseRange s) :
    Tendsto (fun N : ℕ ↦ ∫ w, (⨆ k : Fin (N + 1), X (s k) w) ∂P) atTop
      (𝓝 (∫ w, (⨆ t : T, X t w) ∂P)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine tendsto_integral_of_dominated_convergence (fun w ↦ ⨆ t : T, |X t w|)
    (fun N ↦ (integrable_iSup_of_hasGaussianLaw_fintype
      (hasGaussianLaw_eval_seq hX s N) (fun k ↦ hEX (s k))).aestronglyMeasurable)
    (integrable_iSup_abs_of_isGaussianProcess hX hEX hcont) (fun N ↦ ?_)
    (by filter_upwards [hcont] with w hw
        simpa only [ciSup_eq_sup'_univ] using tendsto_iSup_process_fin hs hw)
  filter_upwards [hcont] with w hw; rw [Real.norm_eq_abs, abs_le]
  have h1 : -(⨆ t : T, |X t w|) ≤ X (s 0) w := by
    linarith [neg_abs_le (X (s 0) w), le_ciSup (isCompact_range hw.abs).bddAbove (s 0)]
  exact ⟨h1.trans (le_ciSup (Finite.bddAbove_range fun k : Fin (N + 1) ↦ X (s k) w) 0),
    ciSup_le fun k ↦ (le_abs_self _).trans (le_ciSup (isCompact_range hw.abs).bddAbove (s k))⟩

/-- **Vitale's (1996) exponential inequality for a.s. continuous centered Gaussian processes**
on a compact second-countable nonempty space:
`∫ w, exp (⨆ t, (X t w - (1 / 2) * Var[X t; P])) dP ≤ exp (∫ w, (⨆ t, X t w) dP)`. -/
theorem integral_exp_iSup_sub_half_variance_le {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) :
    ∫ w, Real.exp (⨆ t : T, (X t w - (1 / 2) * Var[X t; P])) ∂P ≤
      Real.exp (∫ w, (⨆ t : T, X t w) ∂P) := by
  by_cases hintL : Integrable (fun w ↦ Real.exp (⨆ t : T, (X t w - (1 / 2) * Var[X t; P]))) P
  · have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
    have hvar_cont := continuous_variance_of_isGaussianProcess hX hEX hcont
    let fL (N : ℕ) (w : Ω) : ℝ :=
      Real.exp (⨆ k : Fin (N + 1), (X (s k) w - (1 / 2) * Var[X (s k); P]))
    have hstep (N : ℕ) : ∫ w, fL N w ∂P ≤ Real.exp (∫ w, (⨆ k : Fin (N + 1), X (s k) w) ∂P) :=
      integral_exp_iSup_sub_half_variance_le_of_isGaussianProcess_fintype
        ⟨fun I ↦ (hasGaussianLaw_eval_seq hX s N).map_fun
          ({ toFun v i := v i.val, map_add' _ _ := rfl, map_smul' _ _ := rfl
             cont := continuous_pi fun i ↦ continuous_apply i.val } :
            (Fin (N + 1) → ℝ) →L[ℝ] (↥I → ℝ))⟩ (fun k ↦ hEX (s k))
    have hlimL : Tendsto (fun N ↦ ∫ w, fL N w ∂P) atTop
        (𝓝 (∫ w, Real.exp (⨆ t : T, (X t w - (1 / 2) * Var[X t; P])) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun w ↦ Real.exp (⨆ t : T, (X t w - (1 / 2) * Var[X t; P])))
        (fun N ↦ (Real.continuous_exp.comp
          (continuous_iSup_sub _)).aestronglyMeasurable.comp_aemeasurable
          (hasGaussianLaw_eval_seq hX s N).aemeasurable) hintL (fun N ↦ ?_) ?_
      · filter_upwards [hcont] with w hw
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (ciSup_le fun k ↦
          le_ciSup (isCompact_range (hw.sub (continuous_const.mul hvar_cont))).bddAbove (s k))
      · filter_upwards [hcont] with w hw
        have ht := tendsto_iSup_process_fin (Y := fun t w' ↦ X t w' - (1 / 2) * Var[X t; P]) hs
          (hw.sub (continuous_const.mul hvar_cont))
        simp_rw [fL, ciSup_eq_sup'_univ]; exact Real.continuous_exp.continuousAt.tendsto.comp ht
    exact le_of_tendsto_of_tendsto' hlimL
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_integral_iSup_seq hX hEX hcont hs))
      hstep
  · rw [integral_undef hintL]; exact (Real.exp_pos _).le

/-- **Borell–TIS sub-Gaussian MGF bound for a.s. continuous centered Gaussian processes**
on a compact second-countable nonempty space. -/
theorem hasSubgaussianMGF_iSup_sub_integral {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) :
    HasSubgaussianMGF (fun w ↦ (⨆ t : T, X t w) - ∫ w', (⨆ t : T, X t w') ∂P)
      ((⨆ t : T, Var[X t; P]).toNNReal) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq T
  have hvar_bdd : BddAbove (Set.range fun t : T ↦ Var[X t; P]) :=
    (isCompact_range (continuous_variance_of_isGaussianProcess hX hEX hcont)).bddAbove
  let σ2 : ℝ := ⨆ t : T, Var[X t; P]
  let S_N (N : ℕ) (w : Ω) : ℝ := ⨆ k : Fin (N + 1), X (s k) w
  let S (w : Ω) : ℝ := ⨆ t : T, X t w
  have hS_aem : AEMeasurable S P := aemeasurable_iSup_process hcont hs fun N ↦
    (continuous_finsetSup' Finset.univ_nonempty fun k _ ↦
      continuous_apply k).aemeasurable.comp_aemeasurable
      (hasGaussianLaw_eval_seq hX s N).aemeasurable
  have hS_lim : ∀ᵐ w ∂P, Tendsto (fun N ↦ S_N N w) atTop (𝓝 (S w)) := by
    filter_upwards [hcont] with w hw
    simpa only [S_N, S, ciSup_eq_sup'_univ] using tendsto_iSup_process_fin hs hw
  have hmean_lim := tendsto_integral_iSup_seq hX hEX hcont hs
  have hfatou (t : ℝ) : ∫⁻ w, ENNReal.ofReal (Real.exp (t * (S w - ∫ w', S w' ∂P))) ∂P ≤
      ENNReal.ofReal (Real.exp (↑(σ2.toNNReal) * t ^ 2 / 2)) := by
    have hlim_ae : ∀ᵐ w ∂P,
        liminf (fun N ↦ ENNReal.ofReal (Real.exp (t * (S_N N w - ∫ w', S_N N w' ∂P)))) atTop =
          ENNReal.ofReal (Real.exp (t * (S w - ∫ w', S w' ∂P))) := by
      filter_upwards [hS_lim] with w hw
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul (hw.sub hmean_lim)))).liminf_eq
    rw [← lintegral_congr_ae hlim_ae]
    refine (lintegral_liminf_le' fun N ↦
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul
          (measurable_id.sub measurable_const)))).aemeasurable.comp_aemeasurable
        (integrable_iSup_of_hasGaussianLaw_fintype
          (hasGaussianLaw_eval_seq hX s N) (fun k ↦ hEX (s k))).aemeasurable).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun N ↦ ?_)))
    have hsubN := hasSubgaussianMGF_iSup_sub_integral_of_hasGaussianLaw
      (hasGaussianLaw_eval_seq hX s N) (fun k ↦ hEX (s k))
    change ∫⁻ w, ENNReal.ofReal (Real.exp (t * ((⨆ k : Fin (N + 1), X (s k) w) -
      ∫ w', (⨆ k : Fin (N + 1), X (s k) w') ∂P))) ∂P ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hsubN.integrable_exp_mul t)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hsubN.mgf_le t).trans (Real.exp_le_exp.mpr ?_))
    have : ((⨆ k : Fin (N + 1), Var[X (s k); P]).toNNReal : ℝ) ≤ (σ2.toNNReal : ℝ) :=
      NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (ciSup_le fun k ↦ le_ciSup hvar_bdd (s k)))
    nlinarith [sq_nonneg t]
  have hint (t : ℝ) : Integrable (fun w ↦ Real.exp (t * (S w - ∫ w', S w' ∂P))) P :=
    ⟨(Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
      continuous_const))).aemeasurable.comp_aemeasurable hS_aem |>.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun w ↦ ‖Real.exp (t * (S w - ∫ w', S w' ∂P))‖ₑ) =
          fun w ↦ ENNReal.ofReal (Real.exp (t * (S w - ∫ w', S w' ∂P))) from
        funext fun w ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
      exact (hfatou t).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, fun t ↦ ?_⟩
  rw [mgf, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hint t) (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hfatou t

/-- **Borell–TIS upper-tail concentration for a.s. continuous centered Gaussian processes**
on a compact second-countable nonempty space. -/
theorem measureReal_iSup_sub_integral_ge_le {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ t, ∫ w : Ω, X t w ∂P = 0)
    (hcont : ∀ᵐ w ∂P, Continuous (X · w)) {a : ℝ} (ha : 0 ≤ a) :
    P.real {w | a ≤ (⨆ t : T, X t w) - ∫ w', (⨆ t : T, X t w') ∂P} ≤
      Real.exp (-(1 / 2) * (a ^ 2 / ⨆ t : T, Var[X t; P])) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact ((hasSubgaussianMGF_iSup_sub_integral hX hEX hcont).measure_ge_le ha).trans_eq
    (exp_neg_half_div_toNNReal ((variance_nonneg _ P).trans (le_ciSup
      (isCompact_range (continuous_variance_of_isGaussianProcess hX hEX hcont)).bddAbove t₀)))

end CompactProcess

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- **Exact equality in Vitale's inequality on a singleton index set**. -/
theorem integral_exp_iSup_sub_half_variance_unique_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Unique ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hEX : ∀ i, ∫ w : Ω, X i w ∂P = 0) :
    ∫ w, Real.exp (⨆ i : ι, (X i w - (1 / 2) * Var[X i; P])) ∂P =
      Real.exp (∫ w, (⨆ i : ι, X i w) ∂P) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  simp_rw [ciSup_unique, hEX default, Real.exp_zero]
  let v : ℝ≥0 := (Var[X default; P]).toNNReal
  have hv : (v : ℝ) = Var[X default; P] := Real.coe_toNNReal _ (variance_nonneg _ P)
  have hmap : P.map (X default) = gaussianReal 0 v := by
    rw [(hX.hasGaussianLaw_eval default).map_eq_gaussianReal, hEX default]
  rw [show (fun w ↦ Real.exp (X default w - (1 / 2) * Var[X default; P])) =
      fun w ↦ Real.exp (-(1 / 2) * Var[X default; P]) * Real.exp (1 * X default w) from
      funext fun w ↦ by rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
  have hmgf : ∫ w, Real.exp (1 * X default w) ∂P = Real.exp ((1 / 2) * Var[X default; P]) := by
    rw [← integral_map (hX.aemeasurable default)
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (1 * x)).aestronglyMeasurable, hmap]
    have h0 := congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
    rw [mgf] at h0; simpa [hv, div_eq_inv_mul, mul_comm] using h0
  rw [hmgf, ← Real.exp_add]; norm_num

/-- **Non-degenerate witness showing strict inequality in Vitale's bound and positive variance**.
-/
theorem exists_vitale_and_borell_tis_witness :
    ∃ (X : Bool → ℝ → ℝ),
      IsGaussianProcess X (gaussianReal 0 1) ∧
      (∀ b, ∫ x, X b x ∂(gaussianReal 0 1) = 0) ∧
      0 < (⨆ b : Bool, Var[X b; gaussianReal 0 1]) ∧
      ∫ x, Real.exp (⨆ b : Bool, (X b x - (1 / 2) * Var[X b; gaussianReal 0 1]))
          ∂(gaussianReal 0 1) <
        Real.exp (∫ x, (⨆ b : Bool, X b x) ∂(gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let X : Bool → ℝ → ℝ := fun b x ↦ if b then x else -x
  have hGP : IsGaussianProcess X γ := ⟨fun I ↦
    (⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩ : HasGaussianLaw id γ).map_fun
      ({ toFun x i := if i.val then x else -x
         map_add' x y := by ext i; by_cases h : i.val = true <;> simp [h, add_comm]
         map_smul' c x := by ext i; by_cases h : i.val = true <;> simp [h]
         cont := continuous_pi fun i ↦ by
           by_cases h : i.val = true
           · simp only [h, ↓reduceIte]; exact continuous_id
           · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact continuous_neg } :
        ℝ →L[ℝ] (↥I → ℝ))⟩
  have hEX (b : Bool) : ∫ x, X b x ∂γ = 0 := by
    cases b
    · simpa [X, γ, integral_id_gaussianReal] using (integral_neg (μ := γ) (fun x : ℝ ↦ x))
    · simp [X, γ, integral_id_gaussianReal]
  have hvar (b : Bool) : Var[X b; γ] = 1 := by
    cases b
    · simp only [X, Bool.false_eq_true, ↓reduceIte, γ]; exact (variance_fun_neg).trans (by simp)
    · simp [X, γ]
  have hbool (f : Bool → ℝ) : (⨆ b : Bool, f b) = max (f true) (f false) :=
    le_antisymm (ciSup_le fun b ↦ by cases b <;> simp)
      (max_le (le_ciSup (Finite.bddAbove_range f) true)
        (le_ciSup (Finite.bddAbove_range f) false))
  have hmgf (t : ℝ) : ∫ x, Real.exp (t * x - 1 / 2) ∂γ = Real.exp (t ^ 2 / 2 - 1 / 2) := by
    have h0 := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) t; rw [mgf] at h0
    have h0' : ∫ x : ℝ, Real.exp (t * x) ∂γ = Real.exp (t ^ 2 / 2) := by
      simpa only [id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] using h0
    rw [show (fun x : ℝ ↦ Real.exp (t * x - 1 / 2)) =
        fun x ↦ Real.exp (-(1 / 2)) * Real.exp (t * x)
        from funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring,
      integral_const_mul, h0', ← Real.exp_add]; congr 1; ring
  have hint_t (t : ℝ) : Integrable (fun x ↦ Real.exp (t * x - 1 / 2)) γ := by
    rw [show (fun x : ℝ ↦ Real.exp (t * x - 1 / 2)) =
        fun x ↦ Real.exp (-(1 / 2)) * Real.exp (t * x)
      from funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring]
    exact (integrable_exp_mul_gaussianReal t).const_mul _
  have hpt (x : ℝ) :
      Real.exp (|x| - 1 / 2) ≤ Real.exp (1 * x - 1 / 2) + Real.exp (-1 * x - 1 / 2) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos (-1 * x - 1 / 2)]
    · rw [abs_of_nonpos hx, show -x = -1 * x by ring]; linarith [Real.exp_pos (1 * x - 1 / 2)]
  have hLHS : ∫ x, Real.exp (⨆ b : Bool, (X b x - (1 / 2) * Var[X b; γ])) ∂γ ≤ 2 := by
    simp_rw [hvar, mul_one, hbool,
      show ∀ x, max (X true x - 1 / 2) (X false x - 1 / 2) = |x| - 1 / 2 from fun x ↦ by
        simp [X, max_sub_sub_right, abs_eq_max_neg]]
    refine (integral_mono (((hint_t 1).add (hint_t (-1))).mono' (by fun_prop)
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt y))
      ((hint_t 1).add (hint_t (-1))) hpt).trans_eq ?_
    change ∫ x : ℝ, (Real.exp (1 * x - 1 / 2) + Real.exp (-1 * x - 1 / 2)) ∂γ = 2
    rw [integral_add (hint_t 1) (hint_t (-1)), hmgf 1, hmgf (-1)]; norm_num
  have hRHS : 2 < Real.exp (∫ x, (⨆ b : Bool, X b x) ∂γ) := by
    simp_rw [hbool, show ∀ x, max (X true x) (X false x) = |x| from fun x ↦ by
      simp [X, abs_eq_max_neg]]
    change 2 < Real.exp (∫ x, |x| ∂gaussianReal 0 1)
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hint_abs : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * |x|) :=
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.congr (.of_forall
        fun x ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |x|]
          congr 1; ring)
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * |x|)
        (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * x) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ by dsimp; rw [abs_of_pos hx]
    have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two))).neg
    have hIoi : ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2) * |x| = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x :=
        ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
      have hderiv (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) :
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * x) x :=
        ((hd x).exp.neg : HasDerivAt (fun t ↦ -Real.exp (-(t ^ 2) / 2)) _ x).congr_deriv (by ring)
      exact (integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (hint_abs.integrableOn.congr_fun hcongr measurableSet_Ioi) hlim).trans (by norm_num)
    have hIic : ∫ x in Iic (0 : ℝ), Real.exp (-(x ^ 2) / 2) * |x| = 1 := by
      have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) * |x|)
        (Iic 0)
      rw [show (Neg.neg ⁻¹' Iic (0 : ℝ)) = Ici (0 : ℝ) by ext x; simp,
        setIntegral_congr_set Ioi_ae_eq_Ici.symm] at hneg
      simpa [hIoi] using hneg.symm
    have htot : ∫ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * |x| = √(2 / Real.pi) := by
      rw [show (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * |x|) =
          fun x ↦ (√(2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * |x|) from
            funext fun x ↦ by ring,
        integral_const_mul, ← integral_add_compl measurableSet_Iic hint_abs, compl_Iic,
        hIic, hIoi, ← Real.sqrt_sq (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹ * (1 + 1)),
        mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      congr 1; field_simp; ring
    rw [show (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) =
        fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * |x| from
      funext fun x ↦ by simp only [neg_div], htot]
    have h710 : (7 / 10 : ℝ) < √(2 / Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    have h1 : (1 + 7 / 1000 : ℝ) ^ 100 ≤ Real.exp (7 / 10) := by
      have h0 : (1 + 7 / 1000 : ℝ) ≤ Real.exp (7 / 1000) := by
        rw [add_comm]; exact Real.add_one_le_exp (7 / 1000)
      simpa [show (100 : ℝ) * (7 / 1000) = 7 / 10 by norm_num] using
        (pow_le_pow_left₀ (by positivity) h0 100).trans_eq (exp_natCast_mul 100 (7 / 1000)).symm
    exact (by linarith [show (2 : ℝ) < (1 + 7 / 1000 : ℝ) ^ 100 by norm_num] :
      (2 : ℝ) < Real.exp (7 / 10)).trans (Real.exp_lt_exp.mpr h710)
  have hvar_pos : 0 < (⨆ b : Bool, Var[X b; γ]) := by rw [hbool]; simp [hvar]
  exact ⟨X, hGP, hEX, hvar_pos, hLHS.trans_lt hRHS⟩

end Witnesses

end ProbabilityTheory

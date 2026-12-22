module

public import PaperLib.Analysis.ParabolicCauchyRegularity.SlabCoeffRegularity

import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple

/-!
# Gelfand-Triple Weak $L^2$ Energy Dissipation and Contraction

Gelfand-triple energy dissipation on `W1p volume ⊤ 2 ↪ Lp ℝ 2` for weak divergence-form parabolic
solutions on $(0, T_1) \times \mathbb{R}^d$, yielding both $L^2$ energy dissipation
$\|u(t)\|_{L^2} \le \|u_0\|_{L^2}$ and the $L^2$ contraction estimate
$\|u(t) - w(t)\|_{L^2} \le \|u_0 - w_0\|_{L^2}$ against any comparison weak solution $w$ in
$C((0, T_1); H^1(\mathbb{R}^d))$ with $L^2$ trace $w_0$ at $0^+$.

## Main declarations

- `TauCeti.PDE.IsWeakParabolicDivSolutionOn.sub`: linearity of weak parabolic solutions.
- `TauCeti.PDE.eLpNorm_two_le_of_isWeakParabolicDivSolutionOn`: Gelfand-triple $L^2$ energy
  dissipation for weak solutions in $C((0, T_1); H^1(\mathbb{R}^d))$ with $L^2$ trace at $0^+$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.eLpNorm_two_le`: $L^2$ energy dissipation
  `eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume` for all $t \in [0, T)$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.eLpNorm_two_sub_le`: $L^2$ contraction
  `eLpNorm (u t - w t) 2 volume ≤ eLpNorm (u₀ - w₀) 2 volume` against a comparison weak solution.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Topology

/-! ### Gelfand-Triple $L^2$ Energy Dissipation and Contraction -/

section GelfandEnergy

variable {d m : ℕ}

private lemma restrict_top_eq_volume :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma integral_restrict_top_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    ∫ v, f v ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
    ∫ v, f v :=
  congrArg (integral · f) restrict_top_eq_volume

private lemma ae_volume_of_ae_restrict_top {α : Type*}
    {f g : EuclideanSpace ℝ (Fin d) → α}
    (h : f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))] g) :
    f =ᵐ[volume] g := by
  rwa [restrict_top_eq_volume] at h

private lemma norm_lp_top_eq_eLpNorm {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖u‖ = (eLpNorm (u : EuclideanSpace ℝ (Fin d) → E) 2 volume).toReal := by
  have heq : eLpNorm (u : EuclideanSpace ℝ (Fin d) → E) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNorm (u : EuclideanSpace ℝ (Fin d) → E) 2 volume :=
    congrArg (fun μ ↦ eLpNorm (u : EuclideanSpace ℝ (Fin d) → E) 2 μ) restrict_top_eq_volume
  rw [Lp.norm_def, heq]

private lemma memLp_lp_top {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (u : EuclideanSpace ℝ (Fin d) → E) 2 volume := by
  have hcast : ∀ f : EuclideanSpace ℝ (Fin d) → E,
      MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) →
      MemLp f 2 volume := fun f hf ↦ by rwa [restrict_top_eq_volume] at hf
  exact hcast _ (Lp.memLp u)

private lemma continuousOn_locallyIntegrableOn_real {F : Type*} [NormedAddCommGroup F]
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → F} (hf : ContinuousOn f s) :
    LocallyIntegrableOn f s volume :=
  hf.locallyIntegrableOn hs

private lemma integrable_smul_of_continuousOn_Ioo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} {g : ℝ → ℝ} {h : ℝ → F}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Set.Ioo a b)
    (hh : ContinuousOn h (Set.Ioo a b)) :
    Integrable (fun t ↦ g t • h t) volume := by
  have hcont : Continuous (fun t ↦ g t • h t) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    by_cases ht : t ∈ tsupport g
    · exact hg.continuousAt.smul (hh.continuousAt (isOpen_Ioo.mem_nhds (hgs ht)))
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds ht] with s hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  have hcs : HasCompactSupport (fun t ↦ g t • h t) :=
    HasCompactSupport.of_support_subset_isCompact hgc fun t ht ↦
      subset_tsupport g fun h0 ↦ ht (by dsimp only; rw [h0, zero_smul])
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma continuousOn_memLp_Ioo_real {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact MemLp.of_bound
    ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun t ht ↦ hC t (Set.Ioo_subset_Icc_self ht)))

private lemma norm_le_of_gelfandDual_nonpos {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {a b : ℝ} (hab : a < b) {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : ContinuousOn u (Set.Icc a b)) (hu' : ContinuousOn u' (Set.Icc a b))
    (hnonpos : ∀ r ∈ Set.Ioc a b, u' r (u r) ≤ 0) :
    ‖ι (u b)‖ ≤ ‖ι (u a)‖ := by
  have henergy := hweak.norm_sq_sub_norm_sq_eq_of_gelfandDual
    (continuousOn_memLp_Ioo_real hu) (continuousOn_memLp_Ioo_real hu')
    (ι.continuous.comp_continuousOn hu) EventuallyEq.rfl
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  dsimp only [Function.comp_apply] at henergy
  have hint_nonpos : ∫ r in a..b, u' r (u r) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall hnonpos))
  have hsq_le : ‖ι (u b)‖ ^ 2 ≤ ‖ι (u a)‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (ι (u b)), norm_nonneg (ι (u a))]

private lemma aestronglyMeasurable_toEuclideanLin
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, Continuous (fun v ↦ M v i j))
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun v ↦ (M v).toEuclideanLin (g v)) volume := by
  have heq : (fun v ↦ (M v).toEuclideanLin (g v)) = fun v ↦
      ∑ i : Fin d, (∑ j : Fin d, M v i j * g v j) • EuclideanSpace.single i (1 : ℝ) := by
    ext v i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.single_apply]
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hcoord : AEStronglyMeasurable (fun v ↦ ∑ j : Fin d, M v i j * g v j) volume :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hM i j).aestronglyMeasurable.mul
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hg)
  exact hcoord.smul aestronglyMeasurable_const

private lemma integrable_inner_toEuclideanLin
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hM_cont : ∀ i j, Continuous (fun v ↦ M v i j))
    (hM_bdd : ∀ v ξ, ‖(M v).toEuclideanLin ξ‖ ≤ C * ‖ξ‖)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun v ↦ inner ℝ (f v) ((M v).toEuclideanLin (g v))) volume := by
  have hMg : MemLp (fun v ↦ (M v).toEuclideanLin (g v)) 2 volume :=
    (hg.norm.const_mul C).mono'
      (aestronglyMeasurable_toEuclideanLin hM_cont hg.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ hM_bdd v (g v))
  exact (hf.norm.integrable_mul hMg.norm).mono'
    (hf.aestronglyMeasurable.inner hMg.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f v) ((M v).toEuclideanLin (g v)))

private lemma norm_integral_inner_toEuclideanLin_le
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM_cont : ∀ i j, Continuous (fun v ↦ M v i j))
    (hM_bdd : ∀ v ξ, ‖(M v).toEuclideanLin ξ‖ ≤ C * ‖ξ‖)
    (f g : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :
    |∫ v, inner ℝ (f v) ((M v).toEuclideanLin (g v))| ≤ C * ‖f‖ * ‖g‖ := by
  have hf_mem : MemLp (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 volume :=
    memLp_lp_top f
  have hg_mem : MemLp (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 volume :=
    memLp_lp_top g
  have hnf_sq : ∫ v, ‖f v‖ ^ 2 = ‖f‖ ^ 2 := by
    have hi := L2.inner_def (𝕜 := ℝ) f f
    rw [real_inner_self_eq_norm_sq (x := f), integral_restrict_top_eq] at hi
    exact (integral_congr_ae
      (Eventually.of_forall fun v ↦ (real_inner_self_eq_norm_sq (f v)).symm)).trans hi.symm
  have hng_sq : ∫ v, ‖g v‖ ^ 2 = ‖g‖ ^ 2 := by
    have hi := L2.inner_def (𝕜 := ℝ) g g
    rw [real_inner_self_eq_norm_sq (x := g), integral_restrict_top_eq] at hi
    exact (integral_congr_ae
      (Eventually.of_forall fun v ↦ (real_inner_self_eq_norm_sq (g v)).symm)).trans hi.symm
  have hcs : ∫ v, ‖f v‖ * ‖g v‖ ≤ ‖f‖ * ‖g‖ := by
    have hint_f2 : Integrable (fun v ↦ ‖f v‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem
    have hint_g2 : Integrable (fun v ↦ ‖g v‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
    have hint_fg : Integrable (fun v ↦ ‖f v‖ * ‖g v‖) volume :=
      hf_mem.norm.integrable_mul hg_mem.norm
    have hstep : ∀ t > 0, ∫ v, ‖f v‖ * ‖g v‖ ≤ (t / 2) * ‖f‖ ^ 2 + (1 / (2 * t)) * ‖g‖ ^ 2 := by
      intro t ht
      have hpt : ∀ v, ‖f v‖ * ‖g v‖ ≤ (t / 2) * ‖f v‖ ^ 2 + (1 / (2 * t)) * ‖g v‖ ^ 2 := fun v ↦ by
        have hsq : 0 ≤ (t * ‖f v‖ - ‖g v‖) ^ 2 := sq_nonneg _
        have h2t : (0 : ℝ) < 2 * t := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
        have : (t * ‖f v‖ ^ 2) / 2 + ‖g v‖ ^ 2 / (2 * t) - ‖f v‖ * ‖g v‖ =
            (t * ‖f v‖ - ‖g v‖) ^ 2 / (2 * t) := by field_simp; ring
        linarith [div_nonneg hsq h2t.le]
      calc ∫ v, ‖f v‖ * ‖g v‖
          ≤ ∫ v, ((t / 2) * ‖f v‖ ^ 2 + (1 / (2 * t)) * ‖g v‖ ^ 2) :=
            integral_mono hint_fg ((hint_f2.const_mul _).add (hint_g2.const_mul _)) hpt
        _ = (t / 2) * (∫ v, ‖f v‖ ^ 2) + (1 / (2 * t)) * (∫ v, ‖g v‖ ^ 2) := by
            rw [integral_add (hint_f2.const_mul _) (hint_g2.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = (t / 2) * ‖f‖ ^ 2 + (1 / (2 * t)) * ‖g‖ ^ 2 := by rw [hnf_sq, hng_sq]
    by_cases hf0 : ‖f‖ = 0
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [hf0, zero_mul, zero_add]
      have h := hstep ((‖g‖ ^ 2 + 1) / (2 * ε)) (by positivity)
      rw [hf0, zero_pow two_ne_zero, mul_zero, zero_add] at h
      have hbound : 1 / (2 * ((‖g‖ ^ 2 + 1) / (2 * ε))) * ‖g‖ ^ 2 ≤ ε := by
        have hden : 0 < ‖g‖ ^ 2 + 1 := by positivity
        have hrew : 1 / (2 * ((‖g‖ ^ 2 + 1) / (2 * ε))) * ‖g‖ ^ 2 =
            ε * (‖g‖ ^ 2 / (‖g‖ ^ 2 + 1)) := by field_simp
        rw [hrew]
        exact mul_le_of_le_one_right hε.le ((div_le_one hden).mpr (by linarith))
      exact h.trans hbound
    · by_cases hg0 : ‖g‖ = 0
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [hg0, mul_zero, zero_add]
        have h := hstep (2 * ε / (‖f‖ ^ 2 + 1)) (by positivity)
        rw [hg0, zero_pow two_ne_zero, mul_zero, add_zero] at h
        have hbound : 2 * ε / (‖f‖ ^ 2 + 1) / 2 * ‖f‖ ^ 2 ≤ ε := by
          have hden : 0 < ‖f‖ ^ 2 + 1 := by positivity
          have hrew : 2 * ε / (‖f‖ ^ 2 + 1) / 2 * ‖f‖ ^ 2 =
              ε * (‖f‖ ^ 2 / (‖f‖ ^ 2 + 1)) := by field_simp
          rw [hrew]
          exact mul_le_of_le_one_right hε.le ((div_le_one hden).mpr (by linarith))
        exact h.trans hbound
      · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
        have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
        have h := hstep (‖g‖ / ‖f‖) (div_pos hg_pos hf_pos)
        have heq : (‖g‖ / ‖f‖ / 2) * ‖f‖ ^ 2 + (1 / (2 * (‖g‖ / ‖f‖))) * ‖g‖ ^ 2 = ‖f‖ * ‖g‖ := by
          field_simp; ring
        exact h.trans_eq heq
  have hint_in := integrable_inner_toEuclideanLin hM_cont hM_bdd hf_mem hg_mem
  have hint_rhs : Integrable (fun v ↦ C * (‖f v‖ * ‖g v‖)) volume :=
    (hf_mem.norm.integrable_mul hg_mem.norm).const_mul C
  calc |∫ v, inner ℝ (f v) ((M v).toEuclideanLin (g v))|
      ≤ ∫ v, ‖inner ℝ (f v) ((M v).toEuclideanLin (g v))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ v, C * (‖f v‖ * ‖g v‖) := integral_mono hint_in.norm hint_rhs fun v ↦ by
        rw [Real.norm_eq_abs]
        calc |inner ℝ (f v) ((M v).toEuclideanLin (g v))|
            ≤ ‖f v‖ * ‖(M v).toEuclideanLin (g v)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖f v‖ * (C * ‖g v‖) := mul_le_mul_of_nonneg_left (hM_bdd v (g v)) (norm_nonneg _)
          _ = C * (‖f v‖ * ‖g v‖) := by ring
    _ = C * ∫ v, ‖f v‖ * ‖g v‖ := integral_const_mul C _
    _ ≤ C * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hcs hC
    _ = C * ‖f‖ * ‖g‖ := by ring

private noncomputable def dualFluxAt
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hM_cont : ∀ i j, Continuous (fun v ↦ M v i j))
    (hM_bdd : ∀ v ξ, ‖(M v).toEuclideanLin ξ‖ ≤ C * ‖ξ‖)
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    StrongDual ℝ (TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ -∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M x).toEuclideanLin (TauCeti.W1p.gradient u x))
      map_add' := fun v₁ v₂ ↦ by
        have h1 := integrable_inner_toEuclideanLin hM_cont hM_bdd
          (memLp_lp_top (TauCeti.W1p.gradient v₁)) (memLp_lp_top (TauCeti.W1p.gradient u))
        have h2 := integrable_inner_toEuclideanLin hM_cont hM_bdd
          (memLp_lp_top (TauCeti.W1p.gradient v₂)) (memLp_lp_top (TauCeti.W1p.gradient u))
        rw [← neg_add, ← integral_add h1 h2]
        congr 1
        refine integral_congr_ae ?_
        have hadd : (TauCeti.W1p.gradient (v₁ + v₂) : EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
            (TauCeti.W1p.gradient v₁ : EuclideanSpace ℝ (Fin d) → _) +
              TauCeti.W1p.gradient v₂ := by
          rw [map_add]
          exact ae_volume_of_ae_restrict_top
            (Lp.coeFn_add (TauCeti.W1p.gradient v₁) (TauCeti.W1p.gradient v₂))
        exact hadd.mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, inner_add_left]
      map_smul' := fun c v ↦ by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_neg, ← integral_const_mul]
        congr 1
        refine integral_congr_ae ?_
        have hsm : (TauCeti.W1p.gradient (c • v) : EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
            c • (TauCeti.W1p.gradient v : EuclideanSpace ℝ (Fin d) → _) := by
          rw [map_smul]
          exact ae_volume_of_ae_restrict_top (Lp.coeFn_smul c (TauCeti.W1p.gradient v))
        exact hsm.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_left] }
    (C * ‖u‖) fun v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_neg]
      calc |∫ x, inner ℝ (TauCeti.W1p.gradient v x)
              ((M x).toEuclideanLin (TauCeti.W1p.gradient u x))|
          ≤ C * ‖TauCeti.W1p.gradient v‖ * ‖TauCeti.W1p.gradient u‖ :=
            norm_integral_inner_toEuclideanLin_le hC hM_cont hM_bdd
              (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient u)
        _ ≤ C * ‖v‖ * ‖u‖ := by
            have h1 := TauCeti.W1p.norm_gradient_le v
            have h2 := TauCeti.W1p.norm_gradient_le u
            gcongr
        _ = C * ‖u‖ * ‖v‖ := by ring

private lemma dualFluxAt_apply
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hM_cont : ∀ i j, Continuous (fun v ↦ M v i j))
    (hM_bdd : ∀ v ξ, ‖(M v).toEuclideanLin ξ‖ ≤ C * ‖ξ‖)
    (u v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    dualFluxAt M C hC hM_cont hM_bdd u v =
      -∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M x).toEuclideanLin (TauCeti.W1p.gradient u x)) := rfl

private lemma norm_dualFluxAt_sub_le
    {M₁ M₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hM₁_cont : ∀ i j, Continuous (fun v ↦ M₁ v i j))
    (hM₂_cont : ∀ i j, Continuous (fun v ↦ M₂ v i j))
    (hM₁_bdd : ∀ v ξ, ‖(M₁ v).toEuclideanLin ξ‖ ≤ C * ‖ξ‖)
    (hM₂_bdd : ∀ v ξ, ‖(M₂ v).toEuclideanLin ξ‖ ≤ C * ‖ξ‖)
    (hdiff_bdd : ∀ v ξ, ‖(M₁ v - M₂ v).toEuclideanLin ξ‖ ≤ L * ‖ξ‖)
    (u₁ u₂ : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    ‖dualFluxAt M₁ C hC hM₁_cont hM₁_bdd u₁ - dualFluxAt M₂ C hC hM₂_cont hM₂_bdd u₂‖ ≤
      L * ‖u₂‖ + C * ‖u₁ - u₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, dualFluxAt_apply, dualFluxAt_apply, Real.norm_eq_abs, neg_sub_neg]
  have h1 := integrable_inner_toEuclideanLin hM₂_cont hM₂_bdd
    (memLp_lp_top (TauCeti.W1p.gradient v)) (memLp_lp_top (TauCeti.W1p.gradient u₂))
  have h2 := integrable_inner_toEuclideanLin hM₁_cont hM₁_bdd
    (memLp_lp_top (TauCeti.W1p.gradient v)) (memLp_lp_top (TauCeti.W1p.gradient u₁))
  have hmid := integrable_inner_toEuclideanLin hM₁_cont hM₁_bdd
    (memLp_lp_top (TauCeti.W1p.gradient v)) (memLp_lp_top (TauCeti.W1p.gradient u₂))
  have ha : (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))) -
      (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₂ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))) =
      ∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₁ x - M₂ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x)) := by
    rw [← integral_sub hmid h1]
    congr 1; ext x; rw [map_sub, LinearMap.sub_apply, inner_sub_right]
  have hb : (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient u₁ x))) -
      (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))) =
      ∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient (u₁ - u₂) x)) := by
    rw [← integral_sub h2 hmid]
    refine integral_congr_ae ?_
    have hsub : (TauCeti.W1p.gradient (u₁ - u₂) : EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume]
        (TauCeti.W1p.gradient u₁ : EuclideanSpace ℝ (Fin d) → _) - TauCeti.W1p.gradient u₂ := by
      rw [map_sub]
      exact ae_volume_of_ae_restrict_top
        (Lp.coeFn_sub (TauCeti.W1p.gradient u₁) (TauCeti.W1p.gradient u₂))
    exact hsub.mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply, map_sub, inner_sub_right]
  have hsplit : (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₂ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))) -
      (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient u₁ x))) =
      -(∫ x, inner ℝ (TauCeti.W1p.gradient v x)
          ((M₁ x - M₂ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))) -
      (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
          ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient (u₁ - u₂) x))) := by linarith
  rw [hsplit]
  have hterm1 := norm_integral_inner_toEuclideanLin_le (M := fun x ↦ M₁ x - M₂ x) hL
    (fun i j ↦ (hM₁_cont i j).sub (hM₂_cont i j)) hdiff_bdd
    (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient u₂)
  have hterm2 := norm_integral_inner_toEuclideanLin_le hC hM₁_cont hM₁_bdd
    (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient (u₁ - u₂))
  have hv_g := TauCeti.W1p.norm_gradient_le v
  have hu2_g := TauCeti.W1p.norm_gradient_le u₂
  have hud_g := TauCeti.W1p.norm_gradient_le (u₁ - u₂)
  have habs_le : ∀ a b : ℝ, |-a - b| ≤ |a| + |b| := fun a b ↦ by
    calc |-a - b| = |-(a + b)| := by ring_nf
      _ = |a + b| := abs_neg _
      _ ≤ |a| + |b| := abs_add_le _ _
  calc |-(∫ x, inner ℝ (TauCeti.W1p.gradient v x)
            ((M₁ x - M₂ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))) -
        (∫ x, inner ℝ (TauCeti.W1p.gradient v x)
            ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient (u₁ - u₂) x)))|
      ≤ |∫ x, inner ℝ (TauCeti.W1p.gradient v x)
            ((M₁ x - M₂ x).toEuclideanLin (TauCeti.W1p.gradient u₂ x))| +
        |∫ x, inner ℝ (TauCeti.W1p.gradient v x)
            ((M₁ x).toEuclideanLin (TauCeti.W1p.gradient (u₁ - u₂) x))| := habs_le _ _
    _ ≤ L * ‖TauCeti.W1p.gradient v‖ * ‖TauCeti.W1p.gradient u₂‖ +
        C * ‖TauCeti.W1p.gradient v‖ * ‖TauCeti.W1p.gradient (u₁ - u₂)‖ :=
        add_le_add hterm1 hterm2
    _ ≤ L * ‖v‖ * ‖u₂‖ + C * ‖v‖ * ‖u₁ - u₂‖ := by gcongr
    _ = (L * ‖u₂‖ + C * ‖u₁ - u₂‖) * ‖v‖ := by ring

/-- Linearity (difference) of weak divergence-form parabolic solutions under spatial continuity
and uniform boundedness of the diffusion matrix field. -/
theorem IsWeakParabolicDivSolutionOn.sub {T Lam : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : ∀ t ∈ Set.Ioo 0 T, ∀ i j, Continuous (fun v ↦ A t v i j))
    (hA_bdd : ∀ t ∈ Set.Ioo 0 T, ∀ v ξ, ‖(A t v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsWeakParabolicDivSolutionOn T A u₁)
    (h₂ : IsWeakParabolicDivSolutionOn T A u₂) :
    IsWeakParabolicDivSolutionOn T A (fun t ↦ u₁ t - u₂ t) := by
  refine ⟨fun t ht ↦ (h₁.1 t ht).sub (h₂.1 t ht), fun ψ hψ ↦ ?_⟩
  obtain ⟨hint₁a, hint₁b, hid₁⟩ := h₁.2 ψ hψ
  obtain ⟨hint₂a, hint₂b, hid₂⟩ := h₂.2 ψ hψ
  have hK_space : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.1.image continuous_snd
  have heq_a : EqOn (fun t ↦ ∫ v, (u₁ t - u₂ t) v * deriv (fun s ↦ ψ (s, v)) t)
      (fun t ↦ (∫ v, u₁ t v * deriv (fun s ↦ ψ (s, v)) t) -
        ∫ v, u₂ t v * deriv (fun s ↦ ψ (s, v)) t) (Set.Ioo 0 T) := fun t ht ↦ by
    have hdt_L2 : MemLp (fun v ↦ deriv (fun s ↦ ψ (s, v)) t) 2 volume := by
      have hcd : Continuous (fun v ↦ deriv (fun s ↦ ψ (s, v)) t) := by
        have heq : (fun v ↦ deriv (fun s ↦ ψ (s, v)) t) = fun v ↦ fderiv ℝ ψ (t, v) (1, 0) :=
          funext fun v ↦ by
            simpa [Function.comp_def] using ((hψ.1.differentiable (by simp) (t, v)).hasFDerivAt.comp
              t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const v t))).hasDerivAt.deriv
        rw [heq]
        exact ((hψ.1.continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const
      have hcs : HasCompactSupport (fun v ↦ deriv (fun s ↦ ψ (s, v)) t) :=
        HasCompactSupport.of_support_subset_isCompact hK_space fun v hv ↦ by
          by_contra hnot
          have hnot' : (t, v) ∉ tsupport ψ := fun hm ↦ hnot ⟨(t, v), hm, rfl⟩
          have h0 : (fun s ↦ ψ (s, v)) =ᶠ[𝓝 t] 0 := Filter.mem_of_superset
            ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
              ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot'))
            fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs
          exact hv (by dsimp only; rw [h0.deriv_eq]; simp)
      exact hcd.memLp_of_hasCompactSupport hcs
    have hi1 : Integrable (fun v ↦ u₁ t v * deriv (fun s ↦ ψ (s, v)) t) volume :=
      (h₁.1 t ht).memLp_two.integrable_mul hdt_L2
    have hi2 : Integrable (fun v ↦ u₂ t v * deriv (fun s ↦ ψ (s, v)) t) volume :=
      (h₂.1 t ht).memLp_two.integrable_mul hdt_L2
    dsimp only
    rw [← integral_sub hi1 hi2]
    congr 1; ext v; simp [sub_mul]
  have heq_b : EqOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u₁ t - u₂ t) v)))
      (fun t ↦ (∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u₁ t) v))) -
        ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u₂ t) v))) (Set.Ioo 0 T) := fun t ht ↦ by
    have hgrad_L2 : MemLp (fun v ↦ gradient (fun w ↦ ψ (t, w)) v) 2 volume := by
      have hcd_slice : ContDiff ℝ ∞ (fun w ↦ ψ (t, w)) :=
        hψ.1.comp (contDiff_const.prodMk contDiff_id)
      have hcd : Continuous (gradient (fun w ↦ ψ (t, w))) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          (hcd_slice.continuous_fderiv (by simp))
      have hcs : HasCompactSupport (gradient (fun w ↦ ψ (t, w))) :=
        HasCompactSupport.of_support_subset_isCompact hK_space fun v hv ↦ by
          by_contra hnot
          have hnot' : (t, v) ∉ tsupport ψ := fun hm ↦ hnot ⟨(t, v), hm, rfl⟩
          have h0 : (fun w ↦ ψ (t, w)) =ᶠ[𝓝 v] 0 := Filter.mem_of_superset
            ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
              ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot'))
            fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs
          have hg0 : gradient (fun w ↦ ψ (t, w)) v = 0 := by
            have hgr := ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq h0).hasGradientAt
            simpa using hgr.gradient
          exact hv hg0
      exact hcd.memLp_of_hasCompactSupport hcs
    have hi1 := integrable_inner_toEuclideanLin (hA_cont t ht) (hA_bdd t ht)
      hgrad_L2 (h₁.1 t ht).memLp_wholeSpaceWeakGradient
    have hi2 := integrable_inner_toEuclideanLin (hA_cont t ht) (hA_bdd t ht)
      hgrad_L2 (h₂.1 t ht).memLp_wholeSpaceWeakGradient
    dsimp only
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ((wholeSpaceWeakGradient_sub_ae (h₁.1 t ht) (h₂.1 t ht)).mono
      fun v hv ↦ ?_)
    dsimp only; rw [hv, Pi.sub_apply, map_sub, inner_sub_right]
  refine ⟨(hint₁a.sub hint₂a).congr_fun heq_a.symm measurableSet_Ioo,
    (hint₁b.sub hint₂b).congr_fun heq_b.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq_a,
    setIntegral_congr_fun measurableSet_Ioo heq_b,
    integral_sub hint₁a hint₂a, integral_sub hint₁b hint₂b]
  linarith

private lemma w1p_lift_continuousOn {T₁ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    (hz_H1 : ∀ t ∈ Set.Ioo 0 T₁, MemWholeSpaceSobolevH1 (z t))
    (hZ_val : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.value (Z t) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] z t)
    (hZ_grad : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.gradient (Z t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] wholeSpaceWeakGradient (z t))
    (hz_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (z t - z t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0)) :
    ContinuousOn Z (Set.Ioo 0 T₁) := by
  intro t₀ ht₀
  refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).mono_left nhdsWithin_le_nhds
  have hlim_real : Tendsto (fun t ↦ (eLpNorm (z t - z t₀) 2 volume +
      eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume).toReal)
      (𝓝 t₀) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hz_cont t₀ ht₀)
  filter_upwards [isOpen_Ioo.mem_nhds ht₀, hlim_real.eventually (Metric.ball_mem_nhds 0 hε)] with
    t ht hball
  rw [dist_eq_norm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hball
  have hv_ae : (TauCeti.W1p.value (Z t - Z t₀) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume] z t - z t₀ :=
    (ae_volume_of_ae_restrict_top (TauCeti.W1p.value_sub_ae (Z t) (Z t₀))).trans
      ((hZ_val t ht).sub (hZ_val t₀ ht₀))
  have hg_ae : (TauCeti.W1p.gradient (Z t - Z t₀) : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀) := by
    have hsub : (TauCeti.W1p.gradient (Z t - Z t₀) : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
        (TauCeti.W1p.gradient (Z t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) -
        TauCeti.W1p.gradient (Z t₀) := by
      rw [map_sub]
      exact ae_volume_of_ae_restrict_top
        (Lp.coeFn_sub (TauCeti.W1p.gradient (Z t)) (TauCeti.W1p.gradient (Z t₀)))
    exact hsub.trans ((hZ_grad t ht).sub (hZ_grad t₀ ht₀))
  have h1_lt : eLpNorm (z t - z t₀) 2 volume ≠ ⊤ :=
    ((hz_H1 t ht).memLp_two.sub (hz_H1 t₀ ht₀).memLp_two).eLpNorm_lt_top.ne
  have h2_lt : eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume ≠
      ⊤ := ((hz_H1 t ht).memLp_wholeSpaceWeakGradient.sub
        (hz_H1 t₀ ht₀).memLp_wholeSpaceWeakGradient).eLpNorm_lt_top.ne
  calc ‖Z t - Z t₀‖
      ≤ ‖TauCeti.W1p.value (Z t - Z t₀)‖ + ‖TauCeti.W1p.gradient (Z t - Z t₀)‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
    _ = (eLpNorm (z t - z t₀) 2 volume).toReal +
          (eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2
            volume).toReal := by
        rw [norm_lp_top_eq_eLpNorm, norm_lp_top_eq_eLpNorm,
          eLpNorm_congr_ae hv_ae, eLpNorm_congr_ae hg_ae]
    _ = (eLpNorm (z t - z t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2
            volume).toReal := (ENNReal.toReal_add h1_lt h2_lt).symm
    _ < ε := hball

private lemma integral_strongDual_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → StrongDual ℝ V} (hf : Integrable f volume) (v : V) :
    (∫ t, f t) v = ∫ t, f t v :=
  ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hf).symm

private lemma gelfandDual_integral_eval_testFunction
    {T₁ a b : ℝ} {A_t : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    {Z' : ℝ → StrongDual ℝ (TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)}
    (hsub_oo : Set.Ioo a b ⊆ Set.Ioo 0 T₁)
    (hz : IsWeakParabolicDivSolutionOn T₁ A_t z)
    (hZ_val : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.value (Z t) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] z t)
    (hZ_grad : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.gradient (Z t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] wholeSpaceWeakGradient (z t))
    (hZ'_apply : ∀ t ∈ Set.Ioo 0 T₁, ∀ v, Z' t v =
      -∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((A_t t x).toEuclideanLin (TauCeti.W1p.gradient (Z t) x)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφ_supp_oo : tsupport φ ⊆ Set.Ioo a b)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    (∫ t, lineDeriv ℝ φ t 1 *
        ⟪TauCeti.W1p.value (Z t),
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ
            (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 η)⟫_ℝ) =
      -∫ t, φ t * Z' t (TauCeti.W1p.ofTestFunctionₗ
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 η) := by
  have hline : ∀ t, lineDeriv ℝ φ t 1 = deriv φ t := fun t ↦ by
    rw [(hφ.differentiable (by simp) t).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  let v := TauCeti.W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 η
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ φ p.1 * (η : EuclideanSpace ℝ (Fin d) → ℝ) p.2
  have hψ_sub : tsupport ψ ⊆ tsupport φ ×ˢ tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) :=
    closure_minimal (fun p hp ↦ by
      rw [Function.mem_support] at hp
      exact ⟨subset_tsupport φ (left_ne_zero_of_mul hp),
        subset_tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) (right_ne_zero_of_mul hp)⟩)
      ((isClosed_tsupport φ).prod (isClosed_tsupport _))
  have hψ : IsSpacetimeTestFunctionOn T₁ ψ :=
    ⟨(hφ.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd),
      IsCompact.of_isClosed_subset (hφc.prod η.hasCompactSupport) (isClosed_tsupport ψ) hψ_sub,
      fun p hp ↦ ⟨hsub_oo (hφ_supp_oo (hψ_sub hp).1), trivial⟩⟩
  have hweak := (hz.2 ψ hψ).2.2
  have hL_eq : (∫ t, lineDeriv ℝ φ t 1 * ⟪TauCeti.W1p.value (Z t), TauCeti.W1p.value v⟫_ℝ) =
      ∫ t in Set.Ioo 0 T₁, ∫ x, z t x * deriv (fun s ↦ ψ (s, x)) t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T₁) fun t ht ↦ ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hline t, L2.inner_def (𝕜 := ℝ), integral_restrict_top_eq, ← integral_const_mul]
      refine integral_congr_ae (((hZ_val t ht).and
        (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) η)).mono
        fun x ⟨h1, h2⟩ ↦ ?_)
      have hd : deriv (fun s ↦ ψ (s, x)) t =
          deriv φ t * (η : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        simp [ψ]
      dsimp only
      rw [h1, h2, hd, RCLike.inner_apply, conj_trivial]; ring
    · have hnot : t ∉ tsupport φ := fun hm ↦ ht (hsub_oo (hφ_supp_oo hm))
      have h0 : φ =ᶠ[𝓝 t] 0 := Filter.mem_of_superset
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
        fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
      rw [hline t, h0.deriv_eq]; simp
  have hR_eq : (-∫ t, φ t * Z' t v) =
      ∫ t in Set.Ioo 0 T₁, ∫ x, inner ℝ (gradient (fun w ↦ ψ (t, w)) x)
        ((A_t t x).toEuclideanLin (wholeSpaceWeakGradient (z t) x)) := by
    rw [← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T₁)
      fun t ht ↦ ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hZ'_apply t ht v, mul_neg, neg_neg, ← integral_const_mul]
      refine integral_congr_ae (((hZ_grad t ht).and
        (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) η)).mono
        fun x ⟨h1, h2⟩ ↦ ?_)
      have hg : gradient (fun w ↦ ψ (t, w)) x =
          φ t • gradient (η : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        simp only [ψ, gradient, fderiv_const_mul (η.contDiff.differentiable (by simp) x) (φ t),
          map_smul]
      dsimp only
      rw [h1, h2, hg, real_inner_smul_left]
    · have hnot : t ∉ tsupport φ := fun hm ↦ ht (hsub_oo (hφ_supp_oo hm))
      rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  rw [hL_eq, hR_eq]
  linarith

private lemma hasWeakLineDerivOn_strongDual_of_dense {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {U U' : ℝ → StrongDual ℝ V}
    (hU_cont : ContinuousOn U (Set.Ioo a b))
    (hU'_cont : ContinuousOn U' (Set.Ioo a b))
    {dMap : D → V} (hdense : DenseRange dMap)
    (heval : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∀ η : D, (∫ t, lineDeriv ℝ φ t 1 * U t (dMap η)) = -∫ t, φ t * U' t (dMap η)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ U U' 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff
    (continuousOn_locallyIntegrableOn_real measurableSet_Ioo hU_cont)
    (continuousOn_locallyIntegrableOn_real measurableSet_Ioo hU'_cont)]
  intro φ hφ hφc hφs
  have hline : ∀ t, lineDeriv ℝ φ t 1 = deriv φ t := fun t ↦ by
    rw [(hφ.differentiable (by simp) t).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hφ_supp_oo : tsupport φ ⊆ Set.Ioo a b := hφs
  have hL_int : Integrable (fun t ↦ lineDeriv ℝ φ t 1 • U t) volume := by
    have hcont_g : Continuous (fun t ↦ lineDeriv ℝ φ t 1) := by
      simp_rw [hline]; exact hφ.continuous_deriv (by simp)
    have htsupp_g : tsupport (fun t ↦ lineDeriv ℝ φ t 1) ⊆ tsupport φ :=
      closure_minimal (fun t ht ↦ by
        by_contra hnot
        have h0 : φ =ᶠ[𝓝 t] 0 := Filter.mem_of_superset
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
          fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
        exact ht (by dsimp only; rw [hline t, h0.deriv_eq]; simp))
        (isClosed_tsupport φ)
    exact integrable_smul_of_continuousOn_Ioo hcont_g
      (IsCompact.of_isClosed_subset hφc (isClosed_tsupport _) htsupp_g)
      (htsupp_g.trans hφ_supp_oo) hU_cont
  have hR_int : Integrable (fun t ↦ φ t • U' t) volume :=
    integrable_smul_of_continuousOn_Ioo hφ.continuous hφc hφ_supp_oo hU'_cont
  refine ContinuousLinearMap.ext (congrFun (DenseRange.equalizer hdense
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    (funext fun η ↦ ?_)))
  dsimp only [Function.comp_apply]
  rw [integral_strongDual_apply hL_int, neg_apply, integral_strongDual_apply hR_int]
  simp only [smul_apply, smul_eq_mul]
  exact heval φ hφ hφc hφ_supp_oo η

private lemma hasWeakLineDerivOn_gelfandDual_of_weakParabolic
    {T₁ a b : ℝ} {A_t : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    {Z' : ℝ → StrongDual ℝ (TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)}
    (ha : 0 < a) (hb : b < T₁)
    (hz : IsWeakParabolicDivSolutionOn T₁ A_t z)
    (hZ_val : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.value (Z t) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] z t)
    (hZ_grad : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.gradient (Z t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] wholeSpaceWeakGradient (z t))
    (hZ'_apply : ∀ t ∈ Set.Ioo 0 T₁, ∀ v, Z' t v =
      -∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((A_t t x).toEuclideanLin (TauCeti.W1p.gradient (Z t) x)))
    (hZ_cont : ContinuousOn Z (Set.Ioo 0 T₁))
    (hZ'_cont : ContinuousOn Z' (Set.Ioo 0 T₁)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := ⊤) (p := 2)).gelfandDual
        ((TauCeti.W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := ⊤) (p := 2)) (Z t))) Z' 1 := by
  let ι := TauCeti.W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Omega := ⊤) (p := 2)
  have hsub_oo : Set.Ioo a b ⊆ Set.Ioo 0 T₁ := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩
  exact hasWeakLineDerivOn_strongDual_of_dense
    ((ι.gelfandDual.comp ι).continuous.comp_continuousOn (hZ_cont.mono hsub_oo))
    (hZ'_cont.mono hsub_oo)
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top
      (E := EuclideanSpace ℝ (Fin d)) (mu := volume) (p := 2) (by simp))
    fun φ hφ hφc hφs η ↦ by
      simp only [ContinuousLinearMap.gelfandDual_apply]
      exact gelfandDual_integral_eval_testFunction hsub_oo hz hZ_val hZ_grad hZ'_apply
        hφ hφc hφs η

/-- **Gelfand-triple $L^2$ energy dissipation for weak divergence-form parabolic solutions**:
any weak solution `z` on `(0, T₁)` with `z ∈ C((0, T₁); H¹(ℝ^d))` and `z(t) → z₀` in `L²(ℝ^d)` as
`t → 0⁺` satisfies `eLpNorm (z t) 2 volume ≤ eLpNorm z₀ 2 volume` for every `t ∈ (0, T₁)`. -/
theorem eLpNorm_two_le_of_isWeakParabolicDivSolutionOn {T₁ Lam L_t : ℝ} (hT₁ : 0 < T₁)
    (hLam : 0 ≤ Lam) (hLt : 0 ≤ L_t)
    {A_t : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_nonneg : ∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, 0 ≤ inner ℝ ξ ((A_t t v).toEuclideanLin ξ))
    (hA_bdd : ∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, ‖(A_t t v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_cont : ∀ t ∈ Set.Ioo 0 T₁, ∀ i j, Continuous (fun v ↦ A_t t v i j))
    (hA_lip : ∀ t₁ ∈ Set.Ioo 0 T₁, ∀ t₂ ∈ Set.Ioo 0 T₁, ∀ v ξ,
      ‖(A_t t₁ v - A_t t₂ v).toEuclideanLin ξ‖ ≤ L_t * |t₁ - t₂| * ‖ξ‖)
    {z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {z₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz : IsWeakParabolicDivSolutionOn T₁ A_t z) (hz₀ : MemLp z₀ 2 volume)
    (hz_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (z t - z t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (z t) - wholeSpaceWeakGradient (z t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0))
    (hz_zero : Tendsto (fun t ↦ eLpNorm (z t - z₀) 2 volume) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Set.Ioo 0 T₁, eLpNorm (z t) 2 volume ≤ eLpNorm z₀ 2 volume := by
  classical
  let Z : ℝ → TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 := fun t ↦
    if ht : t ∈ Set.Ioo 0 T₁ then Classical.choose (hz.1 t ht).exists_w1p else 0
  have hZ_val : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.value (Z t) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] z t := fun t ht ↦ by
    dsimp only [Z]; rw [dite_eq_left ht]
    exact (Classical.choose_spec (hz.1 t ht).exists_w1p).1
  have hZ_grad : ∀ t ∈ Set.Ioo 0 T₁,
      (TauCeti.W1p.gradient (Z t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] wholeSpaceWeakGradient (z t) := fun t ht ↦ by
    dsimp only [Z]; rw [dite_eq_left ht]
    exact (Classical.choose_spec (hz.1 t ht).exists_w1p).2
  have hnorm_val : ∀ t ∈ Set.Ioo 0 T₁,
      ‖TauCeti.W1p.value (Z t)‖ = (eLpNorm (z t) 2 volume).toReal := fun t ht ↦ by
    rw [norm_lp_top_eq_eLpNorm, eLpNorm_congr_ae (hZ_val t ht)]
  have hZ_cont : ContinuousOn Z (Set.Ioo 0 T₁) :=
    w1p_lift_continuousOn hz.1 hZ_val hZ_grad hz_cont
  let Z' : ℝ → StrongDual ℝ (TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :=
    fun t ↦
      if ht : t ∈ Set.Ioo 0 T₁ then
        dualFluxAt (A_t t) Lam hLam (hA_cont t ht) (hA_bdd t ht) (Z t)
      else 0
  have hZ'_apply : ∀ t ∈ Set.Ioo 0 T₁, ∀ v, Z' t v =
      -∫ x, inner ℝ (TauCeti.W1p.gradient v x)
        ((A_t t x).toEuclideanLin (TauCeti.W1p.gradient (Z t) x)) := fun t ht v ↦ by
    dsimp only [Z']; rw [dite_eq_left ht, dualFluxAt_apply]
  have hZ'_cont : ContinuousOn Z' (Set.Ioo 0 T₁) := by
    intro t₀ ht₀
    refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).mono_left nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun t ↦ L_t * |t - t₀| * ‖Z t₀‖ + Lam * ‖Z t - Z t₀‖)
        (𝓝 t₀) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ L_t * |t - t₀| * ‖Z t₀‖) (𝓝 t₀) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ L_t * |t - t₀| * ‖Z t₀‖) :=
          (continuous_const.mul (continuous_id.sub continuous_const).abs).mul continuous_const
        simpa using hcont.tendsto t₀
      have h2 : Tendsto (fun t ↦ Lam * ‖Z t - Z t₀‖) (𝓝 t₀) (𝓝 0) := by
        have hZc := hZ_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
        have hsub : Tendsto (fun t ↦ ‖Z t - Z t₀‖) (𝓝 t₀) (𝓝 0) := by
          simpa only [Pi.sub_apply, sub_self, norm_zero] using
            (hZc.sub (continuousAt_const (y := Z t₀))).norm.tendsto
        simpa using (tendsto_const_nhds (x := Lam)).mul hsub
      simpa using h1.add h2
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hlim_rhs.eventually (gt_mem_nhds hε)] with t ht hlt
    rw [dist_eq_norm]
    have hop : ‖Z' t - Z' t₀‖ ≤ L_t * |t - t₀| * ‖Z t₀‖ + Lam * ‖Z t - Z t₀‖ := by
      dsimp only [Z']; rw [dite_eq_left ht, dite_eq_left ht₀]
      exact norm_dualFluxAt_sub_le hLam (by positivity) (hA_cont t ht) (hA_cont t₀ ht₀)
        (hA_bdd t ht) (hA_bdd t₀ ht₀) (hA_lip t ht t₀ ht₀) (Z t) (Z t₀)
    exact hop.trans_lt hlt
  have hmono : ∀ a b, 0 < a → a < b → b < T₁ →
      (eLpNorm (z b) 2 volume).toReal ≤ (eLpNorm (z a) 2 volume).toReal := by
    intro a b ha hab hb
    have hsub_cc : Set.Icc a b ⊆ Set.Ioo 0 T₁ := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have hweak_gelfand := hasWeakLineDerivOn_gelfandDual_of_weakParabolic ha hb hz
      hZ_val hZ_grad hZ'_apply hZ_cont hZ'_cont
    have hnorm_le := norm_le_of_gelfandDual_nonpos hab hweak_gelfand
      (hZ_cont.mono hsub_cc) (hZ'_cont.mono hsub_cc) fun r hr ↦ by
        have hr_oo : r ∈ Set.Ioo 0 T₁ := hsub_cc ⟨hr.1.le, hr.2⟩
        rw [hZ'_apply r hr_oo (Z r), neg_nonpos]
        exact integral_nonneg fun x ↦ hA_nonneg r hr_oo x (TauCeti.W1p.gradient (Z r) x)
    rw [hnorm_val a ⟨ha, hab.trans hb⟩, hnorm_val b ⟨ha.trans hab, hb⟩] at hnorm_le
    exact hnorm_le
  intro t ht
  have hlim_zero_real : Tendsto (fun a ↦ (eLpNorm (z a) 2 volume).toReal) (𝓝[>] 0)
      (𝓝 (eLpNorm z₀ 2 volume).toReal) := by
    have hdiff_real : Tendsto (fun a ↦ (eLpNorm (z a - z₀) 2 volume).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hz_zero
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hT₁, hdiff_real.eventually (Metric.ball_mem_nhds 0 hε)] with
      a ha hball
    rw [Real.dist_eq]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hball
    have hza_fin : eLpNorm (z a) 2 volume ≠ ⊤ := (hz.1 a ha).memLp_two.eLpNorm_lt_top.ne
    have hz0_fin : eLpNorm z₀ 2 volume ≠ ⊤ := hz₀.eLpNorm_lt_top.ne
    have hzd_fin : eLpNorm (z a - z₀) 2 volume ≠ ⊤ :=
      ((hz.1 a ha).memLp_two.sub hz₀).eLpNorm_lt_top.ne
    have h1 : (eLpNorm (z a) 2 volume).toReal ≤
        (eLpNorm z₀ 2 volume).toReal + (eLpNorm (z a - z₀) 2 volume).toReal := by
      rw [← ENNReal.toReal_add hz0_fin hzd_fin]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hz0_fin, hzd_fin⟩) ?_
      have := eLpNorm_add_le (f := z₀) (g := z a - z₀) (p := 2) (μ := volume) one_le_two
      simpa [add_sub_cancel] using this
    have h2 : (eLpNorm z₀ 2 volume).toReal ≤
        (eLpNorm (z a) 2 volume).toReal + (eLpNorm (z a - z₀) 2 volume).toReal := by
      rw [← ENNReal.toReal_add hza_fin hzd_fin]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hza_fin, hzd_fin⟩) ?_
      have hneg : eLpNorm (z₀ - z a) 2 volume = eLpNorm (z a - z₀) 2 volume := by
        rw [← neg_sub, eLpNorm_neg]
      rw [← hneg]
      have := eLpNorm_add_le (f := z a) (g := z₀ - z a) (p := 2) (μ := volume) one_le_two
      simpa [add_sub_cancel] using this
    rw [abs_sub_lt_iff]; constructor <;> linarith
  have hreal_le : (eLpNorm (z t) 2 volume).toReal ≤ (eLpNorm z₀ 2 volume).toReal :=
    ge_of_tendsto hlim_zero_real (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.1) fun a ha ↦
      hmono a t ha.1 ha.2 ht.2)
  exact (ENNReal.toReal_le_toReal (hz.1 t ht).memLp_two.eLpNorm_lt_top.ne
    hz₀.eLpNorm_lt_top.ne).mp hreal_le

/-- **$L^2$ energy dissipation** for every regular coupled parabolic–ODE solution on `[0, T)`:
`eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume` for all `t ∈ [0, T)`. -/
theorem IsRegularParabolicODESolutionOn.eLpNorm_two_le
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    ∀ t ∈ Set.Ico 0 T, eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hsol.2.2.1]
  · set T₁ : ℝ := (t + T) / 2
    have hT₁_pos : 0 < T₁ := by dsimp [T₁]; linarith [ht.2]
    have hT₁_lt : T₁ < T := by dsimp [T₁]; linarith [ht.2]
    have ht_oo : t ∈ Set.Ioo 0 T₁ := ⟨ht_pos, by dsimp [T₁]; linarith [ht.2]⟩
    obtain ⟨lam, Lam, C_A, M_y, a, b, hlam_pos, hlam_le, hCA_nn, hMy_nn, ha_parab, ha_eq, _,
      hA_lip⟩ := hsol.exists_parabolic_holder_coeffs_on_slab hsys hinit hT₁_pos hT₁_lt
    have hsub_co : Set.Icc 0 T₁ ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
    set K_y : Set (EuclideanSpace ℝ (Fin m)) := y '' Set.Icc 0 T₁
    have hKy_comp : IsCompact K_y := isCompact_Icc.image_of_continuousOn
      (hsol.continuousOn_ode.mono hsub_co)
    have hKy_sub : K_y ⊆ U := by rintro _ ⟨s, hs, rfl⟩; exact hsol.2.2.2.1 s (hsub_co hs)
    obtain ⟨Lam', hLam'_pos, hA_op⟩ := hsys.2.2.1.norm_toEuclideanLin_le hKy_sub hKy_comp
    have hcont_H1 : ∀ t₀ ∈ Set.Ioo 0 T₁,
        Tendsto (fun s ↦ eLpNorm (u s - u t₀) 2 volume +
            eLpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume)
          (𝓝 t₀) (𝓝 0) := fun t₀ ht₀ ↦ by
      have ht₀_T : t₀ ∈ Set.Ioo 0 T := ⟨ht₀.1, ht₀.2.trans hT₁_lt⟩
      have hlim := hsol.2.2.2.2.2.2.2.2.1 t₀ ht₀_T
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_T] with s hs
      have hH1 : MemWholeSpaceSobolevH1 (u s - u t₀) :=
        (hsol.2.2.2.2.2.2.2.1 s hs).1.2.sub (hsol.2.2.2.2.2.2.2.1 t₀ ht₀_T).1.2
      classical
      rw [parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hH1 h,
        weightedSpaceLENorm_apply, eLpNorm_congr_ae
          (wholeSpaceWeakGradient_sub_ae (hsol.2.2.2.2.2.2.2.1 s hs).1.2
            (hsol.2.2.2.2.2.2.2.1 t₀ ht₀_T).1.2)]
      exact add_le_add (le_add_of_nonneg_left zero_le) le_rfl
    have hzero_L2 : Tendsto (fun s ↦ eLpNorm (u s - u₀) 2 volume) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsol.2.2.2.2.2.2.2.2.2.1
        (Eventually.of_forall fun _ ↦ zero_le)
        (Eventually.of_forall fun s ↦ by
          rw [weightedSpaceLENorm_apply]; exact le_add_of_nonneg_left zero_le)
    exact eLpNorm_two_le_of_isWeakParabolicDivSolutionOn hT₁_pos hLam'_pos.le
      (by positivity : 0 ≤ (d : ℝ) * (C_A * M_y))
      (fun s hs v ξ ↦ by
        have hq := ha_parab.nonneg_quadraticForm
          (TauCeti.ParabolicSpaceTime.slabMk v ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) ξ
        have heq : (Matrix.of fun i j ↦ a i j
            (TauCeti.ParabolicSpaceTime.slabMk v ⟨s, ⟨hs.1.le, hs.2.le⟩⟩)).toQuadraticForm' ξ =
            inner ℝ ξ ((A (y s) v).toEuclideanLin ξ) := by
          simp [Matrix.toQuadraticForm'_apply, PiLp.inner_apply, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, ha_eq, mul_comm]
        rwa [heq] at hq)
      (fun s hs v ξ ↦ hA_op (y s) ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩ v ξ)
      (fun s hs i j ↦ continuousOn_univ.mp
        ((hsys.2.2.1.2.1 i j).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun w _ ↦ ⟨hsol.2.2.2.1 s ⟨hs.1.le, hs.2.trans hT₁_lt⟩, trivial⟩))
      (fun s₁ hs₁ s₂ hs₂ v ξ ↦ by
        have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := A (y s₁) v - A (y s₂) v)
          (ε := C_A * M_y * |s₁ - s₂|)
          (fun i j ↦ by
            simpa [Real.norm_eq_abs] using
              hA_lip s₁ ⟨hs₁.1.le, hs₁.2.le⟩ s₂ ⟨hs₂.1.le, hs₂.2.le⟩ v i j) ξ
        simpa [mul_assoc] using h)
      (hsol.2.2.2.2.2.2.2.2.2.2.mono hT₁_lt.le) hinit.1.1.2 hcont_H1 hzero_L2 t ht_oo

/-- **$L^2$ contraction** between a regular coupled parabolic–ODE solution `u` and any comparison
weak solution `w` on `(0, T₁)` (`0 < T₁ < T`) with `w ∈ C((0, T₁); H¹(ℝ^d))` and `L²` trace `w₀`
at `0⁺`. -/
theorem IsRegularParabolicODESolutionOn.eLpNorm_two_sub_le
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ w₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T)
    (hw_weak : IsWeakParabolicDivSolutionOn T₁ (fun t v ↦ A (y t) v) w)
    (hw₀ : MemLp w₀ 2 volume)
    (hw_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun t ↦ eLpNorm (w t - w t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (w t) - wholeSpaceWeakGradient (w t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0))
    (hw_zero : Tendsto (fun t ↦ eLpNorm (w t - w₀) 2 volume) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Set.Ioo 0 T₁, eLpNorm (u t - w t) 2 volume ≤ eLpNorm (u₀ - w₀) 2 volume := by
  obtain ⟨lam, Lam, C_A, M_y, a, b, hlam_pos, hlam_le, hCA_nn, hMy_nn, ha_parab, ha_eq, _,
    hA_lip⟩ := hsol.exists_parabolic_holder_coeffs_on_slab hsys hinit hT₁_pos hT₁_lt
  have hsub_co : Set.Icc 0 T₁ ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  set K_y : Set (EuclideanSpace ℝ (Fin m)) := y '' Set.Icc 0 T₁
  have hKy_comp : IsCompact K_y := isCompact_Icc.image_of_continuousOn
    (hsol.continuousOn_ode.mono hsub_co)
  have hKy_sub : K_y ⊆ U := by rintro _ ⟨s, hs, rfl⟩; exact hsol.2.2.2.1 s (hsub_co hs)
  obtain ⟨Lam', hLam'_pos, hA_op⟩ := hsys.2.2.1.norm_toEuclideanLin_le hKy_sub hKy_comp
  have hA_cont : ∀ s ∈ Set.Ioo 0 T₁, ∀ i j, Continuous (fun v ↦ A (y s) v i j) := fun s hs i j ↦
    continuousOn_univ.mp
      ((hsys.2.2.1.2.1 i j).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun w _ ↦ ⟨hsol.2.2.2.1 s ⟨hs.1.le, hs.2.trans hT₁_lt⟩, trivial⟩)
  have hA_bdd : ∀ s ∈ Set.Ioo 0 T₁, ∀ v ξ, ‖(A (y s) v).toEuclideanLin ξ‖ ≤ Lam' * ‖ξ‖ :=
    fun s hs v ξ ↦ hA_op (y s) ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩ v ξ
  have hdiff_weak : IsWeakParabolicDivSolutionOn T₁ (fun t v ↦ A (y t) v) (fun t ↦ u t - w t) :=
    (hsol.2.2.2.2.2.2.2.2.2.2.mono hT₁_lt.le).sub hA_cont hA_bdd hw_weak
  have hu_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun s ↦ eLpNorm (u s - u t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0) := fun t₀ ht₀ ↦ by
    have ht₀_T : t₀ ∈ Set.Ioo 0 T := ⟨ht₀.1, ht₀.2.trans hT₁_lt⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsol.2.2.2.2.2.2.2.2.1 t₀ ht₀_T) (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀_T] with s hs
    have hH1 : MemWholeSpaceSobolevH1 (u s - u t₀) :=
      (hsol.2.2.2.2.2.2.2.1 s hs).1.2.sub (hsol.2.2.2.2.2.2.2.1 t₀ ht₀_T).1.2
    classical
    rw [parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hH1 h,
      weightedSpaceLENorm_apply, eLpNorm_congr_ae
        (wholeSpaceWeakGradient_sub_ae (hsol.2.2.2.2.2.2.2.1 s hs).1.2
          (hsol.2.2.2.2.2.2.2.1 t₀ ht₀_T).1.2)]
    exact add_le_add (le_add_of_nonneg_left zero_le) le_rfl
  have hdiff_cont : ∀ t₀ ∈ Set.Ioo 0 T₁,
      Tendsto (fun s ↦ eLpNorm ((u s - w s) - (u t₀ - w t₀)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (u s - w s) -
            wholeSpaceWeakGradient (u t₀ - w t₀)) 2 volume)
        (𝓝 t₀) (𝓝 0) := fun t₀ ht₀ ↦ by
    have hsum : Tendsto (fun s ↦ (eLpNorm (u s - u t₀) 2 volume +
        eLpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume) +
        (eLpNorm (w s - w t₀) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (w s) - wholeSpaceWeakGradient (w t₀)) 2 volume))
        (𝓝 t₀) (𝓝 0) := by
      simpa using (hu_cont t₀ ht₀).add (hw_cont t₀ ht₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs
    have hv_eq : (u s - w s) - (u t₀ - w t₀) = (u s - u t₀) - (w s - w t₀) := by ext v; simp; ring
    have hv_le : eLpNorm ((u s - w s) - (u t₀ - w t₀)) 2 volume ≤
        eLpNorm (u s - u t₀) 2 volume + eLpNorm (w s - w t₀) 2 volume := by
      rw [hv_eq, sub_eq_add_neg]
      simpa only [eLpNorm_neg] using eLpNorm_add_le (f := u s - u t₀) (g := -(w s - w t₀))
        (p := 2) (μ := volume) one_le_two
    have hg_ae : wholeSpaceWeakGradient (u s - w s) - wholeSpaceWeakGradient (u t₀ - w t₀)
        =ᵐ[volume] (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) -
          (wholeSpaceWeakGradient (w s) - wholeSpaceWeakGradient (w t₀)) := by
      have h1 := wholeSpaceWeakGradient_sub_ae
        (hsol.2.2.2.2.2.2.2.1 s ⟨hs.1, hs.2.trans hT₁_lt⟩).1.2 (hw_weak.1 s hs)
      have h2 := wholeSpaceWeakGradient_sub_ae
        (hsol.2.2.2.2.2.2.2.1 t₀ ⟨ht₀.1, ht₀.2.trans hT₁_lt⟩).1.2 (hw_weak.1 t₀ ht₀)
      filter_upwards [h1, h2] with v hv1 hv2
      simp only [Pi.sub_apply] at hv1 hv2 ⊢; rw [hv1, hv2]; abel
    have hg_le : eLpNorm (wholeSpaceWeakGradient (u s - w s) -
          wholeSpaceWeakGradient (u t₀ - w t₀)) 2 volume ≤
        eLpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (w s) - wholeSpaceWeakGradient (w t₀)) 2 volume := by
      rw [eLpNorm_congr_ae hg_ae, sub_eq_add_neg]
      simpa only [eLpNorm_neg] using eLpNorm_add_le
        (f := wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀))
        (g := -(wholeSpaceWeakGradient (w s) - wholeSpaceWeakGradient (w t₀)))
        (p := 2) (μ := volume) one_le_two
    calc eLpNorm ((u s - w s) - (u t₀ - w t₀)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (u s - w s) -
            wholeSpaceWeakGradient (u t₀ - w t₀)) 2 volume
        ≤ (eLpNorm (u s - u t₀) 2 volume + eLpNorm (w s - w t₀) 2 volume) +
          (eLpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume +
            eLpNorm (wholeSpaceWeakGradient (w s) - wholeSpaceWeakGradient (w t₀)) 2 volume) :=
          add_le_add hv_le hg_le
      _ = _ := by ac_rfl
  have hdiff_zero : Tendsto (fun s ↦ eLpNorm ((u s - w s) - (u₀ - w₀)) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto (fun s ↦ eLpNorm (u s - u₀) 2 volume) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsol.2.2.2.2.2.2.2.2.2.1
        (Eventually.of_forall fun _ ↦ zero_le)
        (Eventually.of_forall fun s ↦ by
          rw [weightedSpaceLENorm_apply]; exact le_add_of_nonneg_left zero_le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hu0.add hw_zero) (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun s ↦ ?_)
    have hv_eq : (u s - w s) - (u₀ - w₀) = (u s - u₀) - (w s - w₀) := by ext v; simp; ring
    rw [hv_eq, sub_eq_add_neg]
    simpa only [eLpNorm_neg] using eLpNorm_add_le (f := u s - u₀) (g := -(w s - w₀))
      (p := 2) (μ := volume) one_le_two
  exact eLpNorm_two_le_of_isWeakParabolicDivSolutionOn hT₁_pos hLam'_pos.le
    (by positivity : 0 ≤ (d : ℝ) * (C_A * M_y))
    (fun s hs v ξ ↦ by
      have hq := ha_parab.nonneg_quadraticForm
        (TauCeti.ParabolicSpaceTime.slabMk v ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) ξ
      have heq : (Matrix.of fun i j ↦ a i j
          (TauCeti.ParabolicSpaceTime.slabMk v ⟨s, ⟨hs.1.le, hs.2.le⟩⟩)).toQuadraticForm' ξ =
          inner ℝ ξ ((A (y s) v).toEuclideanLin ξ) := by
        simp [Matrix.toQuadraticForm'_apply, PiLp.inner_apply, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, ha_eq, mul_comm]
      rwa [heq] at hq)
    hA_bdd hA_cont
    (fun s₁ hs₁ s₂ hs₂ v ξ ↦ by
      have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := A (y s₁) v - A (y s₂) v)
        (ε := C_A * M_y * |s₁ - s₂|)
        (fun i j ↦ by
          simpa [Real.norm_eq_abs] using
            hA_lip s₁ ⟨hs₁.1.le, hs₁.2.le⟩ s₂ ⟨hs₂.1.le, hs₂.2.le⟩ v i j) ξ
      simpa [mul_assoc] using h)
    hdiff_weak (hinit.1.1.2.sub hw₀) hdiff_cont hdiff_zero

end GelfandEnergy

end TauCeti.PDE

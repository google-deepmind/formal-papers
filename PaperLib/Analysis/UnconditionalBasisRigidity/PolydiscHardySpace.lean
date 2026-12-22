module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Polydisc Hardy Space Completeness, Monotonicity, Pointwise Bounds, and Taylor Functionals

This module establishes the fundamental multivariate analytic and topological properties of
`PolydiscHardy p d` ($H_p(\mathbb{T}^d)$ for $0 < p < \infty$ and $d \in \mathbb{N}$):

1. **Product torus measure splitting**: `integral_polydiscTorus_succ` and iterated Fubini
   splittings for `polydiscTorusMeasure (d + 1)`.
2. **Poly-radial $L^p$ monotonicity and diagonal norm**: `polydiscRadialMean_mono` by induction on
   `d` from the 1D subharmonic monotonicity in `PolydiscHardyCore`, and
   `tendsto_polydiscRadialMean_diag` showing `polydiscRadialMean p f (fun _ ↦ t) → ‖f‖ ^ p` as
   `t → 1⁻`.
3. **Multivariate pointwise interior bounds**: `norm_rpow_apply_le_polydiscRadialMean`,
   `norm_rpow_apply_le`, `norm_apply_le`, and `norm_eval_le_of_le` on closed sub-polydiscs.
4. **Completeness**: `instCompleteSpace : CompleteSpace (PolydiscHardy p d)` via uniform Cauchyness
   on closed sub-polydiscs, 1D Weierstrass locally uniform limits, and Osgood's lemma.
5. **Continuous linear evaluation, Taylor coefficient functionals, and radial dilation**:
   `evalCLM`, `taylorCoeffCLM`, `taylorCoeffCLM_monomial`, `ext_of_taylorCoeffCLM_eq`, and
   `radDil` with `norm_dilate_rpow`, `norm_radDil_le`, and `taylorCoeffCLM_dilate`.

## Main declarations

- `PolydiscHardy.polydiscRadialPoint_cons`, `PolydiscHardy.integral_polydiscTorus_succ`
- `PolydiscHardy.polydiscRadialMean_mono`, `PolydiscHardy.tendsto_polydiscRadialMean_diag`
- `PolydiscHardy.norm_rpow_apply_le_polydiscRadialMean`, `PolydiscHardy.norm_rpow_apply_le`,
  `PolydiscHardy.norm_apply_le`, `PolydiscHardy.norm_eval_le_of_le`
- `PolydiscHardy.instCompleteSpace`
- `PolydiscHardy.evalCLM`, `PolydiscHardy.taylorCoeffCLM`, `PolydiscHardy.taylorCoeffCLM_monomial`,
  `PolydiscHardy.ext_of_taylorCoeffCLM_eq`
- `PolydiscHardy.radDil`, `PolydiscHardy.norm_dilate_rpow`, `PolydiscHardy.norm_radDil_le`,
  `PolydiscHardy.taylorCoeffCLM_dilate`
-/

public section

open Filter MeasureTheory Set
open scoped Topology Uniformity

namespace PolydiscHardy

/-! ### Section 1: Product torus measure splitting -/

section TorusSplitting

/-- Splitting `polydiscRadialPoint` along `Fin.cons` in dimension `d + 1`. -/
@[simp]
theorem polydiscRadialPoint_cons {d : ℕ} (r₀ : ℝ) (r' : Fin d → ℝ)
    (θ₀ : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)) :
    polydiscRadialPoint (Fin.cons (α := fun _ ↦ ℝ) r₀ r')
        (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') =
      Fin.cons (α := fun _ ↦ ℂ)
        ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀) (polydiscRadialPoint r' θ') := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [polydiscRadialPoint_apply, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero,
      PolydiscHardyCore.circleChar_def]
  · rw [polydiscRadialPoint_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
      polydiscRadialPoint_apply]

/-- Splitting an integral over `polydiscTorusMeasure (d + 1)` into a product integral over
`PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure d)`. -/
theorem integral_polydiscTorus_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (g : (Fin (d + 1) → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂polydiscTorusMeasure (d + 1) =
      ∫ p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)),
        g (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p.1 p.2)
        ∂(PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure d)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Fin (d + 1) → Measure (AddCircle (1 : ℝ)) :=
    fun _ ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩
  have h := ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp' g
  have hcast : ∀ p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ AddCircle (1 : ℝ)) 0).symm p =
        Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p.1 p.2 := fun p ↦ by
    ext i
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
  simpa only [μ, hcast] using h.symm

/-- Iterated Fubini splitting of a continuous integrand on `polydiscTorusMeasure (d + 1)` with the
first coordinate integrated outside. -/
theorem integral_polydiscTorusMeasure_succ_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {g : (Fin (d + 1) → AddCircle (1 : ℝ)) → E} (hg : Continuous g) :
    ∫ θ, g θ ∂polydiscTorusMeasure (d + 1) =
      ∫ θ₀, (∫ θ', g (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ')
        ∂polydiscTorusMeasure d) ∂PolydiscHardyCore.unitCircleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [integral_polydiscTorus_succ]
  have hcont : Continuous (fun p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
      g (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p.1 p.2)) :=
    hg.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
      (fun j ↦ (continuous_apply j).comp continuous_snd) i)
  exact integral_prod _ (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- Iterated Fubini splitting of a continuous integrand on `polydiscTorusMeasure (d + 1)` with the
first coordinate integrated inside. -/
theorem integral_polydiscTorusMeasure_succ_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {g : (Fin (d + 1) → AddCircle (1 : ℝ)) → E} (hg : Continuous g) :
    ∫ θ, g θ ∂polydiscTorusMeasure (d + 1) =
      ∫ θ', (∫ θ₀, g (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ')
        ∂PolydiscHardyCore.unitCircleMeasure) ∂polydiscTorusMeasure d := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [integral_polydiscTorus_succ]
  have hcont : Continuous (fun p : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
      g (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p.1 p.2)) :=
    hg.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
      (fun j ↦ (continuous_apply j).comp continuous_snd) i)
  exact integral_prod_symm _ (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

end TorusSplitting

/-! ### Section 2: Poly-radial monotonicity and diagonal limit -/

section Monotonicity

private lemma differentiable_cons_right {d : ℕ} (w : ℂ) :
    Differentiable ℂ (fun z' : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w z') :=
  differentiable_pi.mpr fun i ↦ Fin.cases (differentiable_const w) differentiable_apply i

private lemma differentiable_cons_left {d : ℕ} (z' : Fin d → ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w z') :=
  differentiable_pi.mpr fun i ↦
    Fin.cases differentiable_id (fun j ↦ differentiable_const (z' j)) i

private lemma continuous_rpow_norm_apply {p : ℝ} (hp : 0 < p) {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : ContinuousOn f (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun θ : Fin d → AddCircle (1 : ℝ) ↦ ‖f (polydiscRadialPoint r θ)‖ ^ p) :=
  ((hf.comp_continuous (continuous_polydiscRadialPoint r)
    (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦ Or.inr hp.le

/-- **Poly-radial $L^p$ monotonicity**: for every holomorphic function `f` on `unitPolydisc d` and
`0 < p`, the poly-radial $L^p$ mean `polydiscRadialMean p f r` is coordinatewise monotone in
`r ∈ [0, 1)^d`. -/
theorem polydiscRadialMean_mono {p : ℝ} (hp : 0 < p) {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) {r₁ r₂ : Fin d → ℝ}
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hr₁₂ : ∀ i, r₁ i ≤ r₂ i) (hr₂ : ∀ i, r₂ i < 1) :
    polydiscRadialMean p f r₁ ≤ polydiscRadialMean p f r₂ := by
  induction d with
  | zero =>
    have hEq : r₁ = r₂ := Subsingleton.elim r₁ r₂
    rw [hEq]
  | succ d ih =>
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hr₁_mem : ∀ i, r₁ i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ ⟨hr₁ i, (hr₁₂ i).trans_lt (hr₂ i)⟩
    have hr₂_mem : ∀ i, r₂ i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ ⟨(hr₁ i).trans (hr₁₂ i), hr₂ i⟩
    let rmid : Fin (d + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (r₁ 0) (Fin.tail r₂)
    have hrmid_mem : ∀ i, rmid i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦
      Fin.cases (hr₁_mem 0) (fun j ↦ hr₂_mem j.succ) i
    have hr₁_eq : r₁ = Fin.cons (α := fun _ ↦ ℝ) (r₁ 0) (Fin.tail r₁) :=
      (Fin.cons_self_tail r₁).symm
    have hr₂_eq : r₂ = Fin.cons (α := fun _ ↦ ℝ) (r₂ 0) (Fin.tail r₂) :=
      (Fin.cons_self_tail r₂).symm
    have hstep1 : polydiscRadialMean p f r₁ ≤ polydiscRadialMean p f rmid := by
      simp only [polydiscRadialMean_def]
      rw [integral_polydiscTorusMeasure_succ_left
        (continuous_rpow_norm_apply hp hf.continuousOn hr₁_mem),
        integral_polydiscTorusMeasure_succ_left
          (continuous_rpow_norm_apply hp hf.continuousOn hrmid_mem)]
      have hcont1 : Continuous (fun p_pair : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖f (polydiscRadialPoint r₁
            (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p_pair.1 p_pair.2))‖ ^ p) :=
        (continuous_rpow_norm_apply hp hf.continuousOn hr₁_mem).comp
          (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      have hcont2 : Continuous (fun p_pair : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖f (polydiscRadialPoint rmid
            (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p_pair.1 p_pair.2))‖ ^ p) :=
        (continuous_rpow_norm_apply hp hf.continuousOn hrmid_mem).comp
          (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      refine integral_mono
        (hcont1.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left
        (hcont2.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left fun θ₀ ↦ ?_
      let w₀ : ℂ := (r₁ 0 : ℂ) * PolydiscHardyCore.circleChar θ₀
      have hw₀ : ‖w₀‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₁ 0),
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact (hr₁_mem 0).2
      have hslice_diff : DifferentiableOn ℂ
          (fun z' : Fin d → ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w₀ z')) (unitPolydisc d) :=
        hf.comp (differentiable_cons_right w₀).differentiableOn fun z' hz' ↦
          mem_unitPolydisc_iff.mpr fun i ↦
            Fin.cases hw₀ (fun j ↦ mem_unitPolydisc_iff.mp hz' j) i
      have hih := ih hslice_diff (fun j ↦ hr₁ j.succ) (fun j ↦ hr₁₂ j.succ) (fun j ↦ hr₂ j.succ)
      rw [polydiscRadialMean_def, polydiscRadialMean_def] at hih
      conv_lhs => rw [hr₁_eq]
      simp_rw [rmid, polydiscRadialPoint_cons]
      exact hih
    have hstep2 : polydiscRadialMean p f rmid ≤ polydiscRadialMean p f r₂ := by
      simp only [polydiscRadialMean_def]
      rw [integral_polydiscTorusMeasure_succ_right
        (continuous_rpow_norm_apply hp hf.continuousOn hrmid_mem),
        integral_polydiscTorusMeasure_succ_right
          (continuous_rpow_norm_apply hp hf.continuousOn hr₂_mem)]
      have hcont1 : Continuous (fun p_pair : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖f (polydiscRadialPoint rmid
            (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p_pair.1 p_pair.2))‖ ^ p) :=
        (continuous_rpow_norm_apply hp hf.continuousOn hrmid_mem).comp
          (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      have hcont2 : Continuous (fun p_pair : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖f (polydiscRadialPoint r₂
            (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p_pair.1 p_pair.2))‖ ^ p) :=
        (continuous_rpow_norm_apply hp hf.continuousOn hr₂_mem).comp
          (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      refine integral_mono
        (hcont1.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_right
        (hcont2.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_right fun θ' ↦ ?_
      let z' : Fin d → ℂ := polydiscRadialPoint (Fin.tail r₂) θ'
      have hz' : z' ∈ unitPolydisc d :=
        polydiscRadialPoint_mem_unitPolydisc (fun j ↦ hr₂_mem j.succ) θ'
      have hslice_diff : DifferentiableOn ℂ (fun w : ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w z'))
          (Metric.ball (0 : ℂ) 1) :=
        hf.comp (differentiable_cons_left z').differentiableOn fun w hw ↦
          mem_unitPolydisc_iff.mpr fun i ↦
            Fin.cases (by simpa [Metric.mem_ball] using hw)
              (fun j ↦ mem_unitPolydisc_iff.mp hz' j) i
      have h1d := PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hslice_diff hp
        (hr₁ 0) (hr₁₂ 0) (hr₂ 0)
      conv_rhs => rw [hr₂_eq]
      simp_rw [rmid, polydiscRadialPoint_cons]
      exact h1d
    exact hstep1.trans hstep2

/-- As `t → 1⁻`, the diagonal poly-radial mean `polydiscRadialMean p f (fun _ ↦ t)` converges to
`‖f‖ ^ p`. -/
theorem tendsto_polydiscRadialMean_diag {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p d) :
    Tendsto (fun t : ℝ ↦ polydiscRadialMean p f (fun _ ↦ t)) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  have hp : 0 < p := Fact.out
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : ‖f‖ ^ p - ε < ⨆ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      polydiscRadialMean p f r.val := by
    rw [← norm_rpow_eq_iSup f]; linarith
  have hne : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  obtain ⟨⟨r, hr⟩, hrε⟩ := exists_lt_of_lt_ciSup hlt
  have hrmax : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < 1 ∧ ∀ i : Fin d, r i ≤ t₀ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      let t₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
      refine ⟨t₀, ?_, ?_, fun i ↦ Finset.le_sup' r (Finset.mem_univ i)⟩
      · exact (hr ⟨0, hd⟩).1.trans (Finset.le_sup' r (Finset.mem_univ ⟨0, hd⟩))
      · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hr i).2
  obtain ⟨t₀, ht₀0, ht₀1, hrt₀⟩ := hrmax
  filter_upwards [Ioo_mem_nhdsLT ht₀1] with t ht
  have ht_mem : ∀ _ : Fin d, t ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨ht₀0.trans ht.1.le, ht.2⟩
  have hlow : polydiscRadialMean p f r ≤ polydiscRadialMean p f (fun _ ↦ t) :=
    polydiscRadialMean_mono hp f.differentiableOn (fun i ↦ (hr i).1)
      (fun i ↦ (hrt₀ i).trans ht.1.le) (fun _ ↦ ht.2)
  have hupp : polydiscRadialMean p f (fun _ ↦ t) ≤ ‖f‖ ^ p :=
    polydiscRadialMean_le_norm_rpow f ht_mem
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Monotonicity

/-! ### Section 3: Multivariate pointwise interior bounds -/

section PointwiseBounds

private lemma exists_circleChar_eq_of_norm {w : ℂ} {R : ℝ} (hR : 0 < R) :
    ∃ φ : AddCircle (1 : ℝ),
      (R : ℂ) * (((‖w‖ / R : ℝ) : ℂ) * PolydiscHardyCore.circleChar φ) = w := by
  refine ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hR.ne',
    PolydiscHardyCore.circleChar_coe_real]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (2 * Real.pi * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ)) =
      (Complex.arg w : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg]
  exact Complex.norm_mul_exp_arg_mul_I w

private lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Pointwise interior bound for a holomorphic function `f` on `unitPolydisc d` in terms of a
larger poly-radial $L^p$ mean `polydiscRadialMean p f R`. -/
theorem norm_rpow_apply_le_polydiscRadialMean {p : ℝ} (hp : 0 < p) {d : ℕ}
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc d))
    {z : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, ‖z i‖ < R i) (hR1 : ∀ i, R i < 1) :
    ‖f z‖ ^ p ≤ (∏ i, (R i + ‖z i‖) / (R i - ‖z i‖)) * polydiscRadialMean p f R := by
  induction d with
  | zero =>
    have hpt : ∀ θ : Fin 0 → AddCircle (1 : ℝ), polydiscRadialPoint R θ = z :=
      fun _ ↦ Subsingleton.elim _ _
    rw [polydiscRadialMean_def]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hpt,
      integral_const, probReal_univ, one_smul, le_rfl]
  | succ d ih =>
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hR0 : ∀ i, 0 < R i := fun i ↦ lt_of_le_of_lt (_root_.norm_nonneg (z i)) (hR i)
    have hR_mem : ∀ i, R i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ ⟨(hR0 i).le, hR1 i⟩
    have hz_mem : z ∈ unitPolydisc (d + 1) :=
      mem_unitPolydisc_iff.mpr fun i ↦ (hR i).trans (hR1 i)
    set ρ : ℝ := ‖z 0‖ / R 0
    have hρ0 : 0 ≤ ρ := div_nonneg (_root_.norm_nonneg _) (hR0 0).le
    have hρ1 : ρ < 1 := (div_lt_one (hR0 0)).mpr (hR 0)
    obtain ⟨φ, hφ⟩ := exists_circleChar_eq_of_norm (w := z 0) (hR0 0)
    let G : ℂ → ℂ := fun w ↦ f (Fin.cons (α := fun _ ↦ ℂ) ((R 0 : ℂ) * w) (Fin.tail z))
    have hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (R 0)⁻¹) := by
      refine hf.comp ((differentiable_cons_left (Fin.tail z)).differentiableOn.comp
        ((differentiableOn_const _).mul differentiableOn_id) (mapsTo_univ _ _)) fun w hw ↦
        mem_unitPolydisc_iff.mpr fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ mem_unitPolydisc_iff.mp hz_mem j.succ) i
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp only [Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR0 0).le]
      exact (mul_lt_mul_of_pos_left hw (hR0 0)).trans_eq (mul_inv_cancel₀ (hR0 0).ne')
    have h1d := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
      ((one_lt_inv₀ (hR0 0)).mpr (hR1 0)) hG hp hρ0 hρ1 φ
    have hG_val : G ((ρ : ℂ) * PolydiscHardyCore.circleChar φ) = f z := by
      dsimp [G]; rw [hφ, Fin.cons_self_tail]
    rw [hG_val] at h1d
    have hratio : (1 + ρ) / (1 - ρ) = (R 0 + ‖z 0‖) / (R 0 - ‖z 0‖) := by
      dsimp [ρ]
      have hne : R 0 ≠ 0 := (hR0 0).ne'
      have hsub : R 0 - ‖z 0‖ ≠ 0 := sub_ne_zero.mpr (hR 0).ne'
      have hsub1 : 1 - ‖z 0‖ / R 0 ≠ 0 := sub_ne_zero.mpr hρ1.ne'
      field_simp [hne, hsub, hsub1]
    have hcont_bdy : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖G (PolydiscHardyCore.circleChar ψ)‖ ^ p) := by
      have hG_cont : ContinuousOn G (Metric.ball (0 : ℂ) (R 0)⁻¹) := hG.continuousOn
      exact ((hG_cont.comp_continuous PolydiscHardyCore.continuous_circleChar fun ψ ↦ by
        rw [Metric.mem_ball, dist_zero_right, PolydiscHardyCore.norm_circleChar]
        exact (one_lt_inv₀ (hR0 0)).mpr (hR1 0)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hstep1 : ‖f z‖ ^ p ≤ ((R 0 + ‖z 0‖) / (R 0 - ‖z 0‖)) *
        ∫ ψ, ‖f (Fin.cons (α := fun _ ↦ ℂ) ((R 0 : ℂ) * PolydiscHardyCore.circleChar ψ)
          (Fin.tail z))‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
      refine h1d.trans ?_
      rw [← integral_const_mul]
      refine integral_mono ?_ ((hcont_bdy.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _) fun ψ ↦ ?_
      · exact (((PolydiscHardyCore.continuous_poissonKernel hρ0 hρ1).comp
          (continuous_const.sub continuous_id)).mul hcont_bdy).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · rw [← hratio]
        exact mul_le_mul_of_nonneg_right (PolydiscHardyCore.poissonKernel_le hρ0 hρ1 _)
          (Real.rpow_nonneg (_root_.norm_nonneg _) p)
    have hstep2 : ∫ ψ, ‖f (Fin.cons (α := fun _ ↦ ℂ)
            ((R 0 : ℂ) * PolydiscHardyCore.circleChar ψ) (Fin.tail z))‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure ≤
        (∏ j : Fin d, (R j.succ + ‖z j.succ‖) / (R j.succ - ‖z j.succ‖)) *
          polydiscRadialMean p f R := by
      rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_succ_left
        (continuous_rpow_norm_apply hp hf.continuousOn hR_mem), ← integral_const_mul]
      have hcont_prod : Continuous (fun p_pair : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖f (polydiscRadialPoint R
            (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) p_pair.1 p_pair.2))‖ ^ p) :=
        (continuous_rpow_norm_apply hp hf.continuousOn hR_mem).comp
          (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      refine integral_mono
        (hcont_bdy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hcont_prod.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left.const_mul _) fun ψ ↦ ?_
      let w₀ : ℂ := (R 0 : ℂ) * PolydiscHardyCore.circleChar ψ
      have hw₀ : ‖w₀‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR0 0).le,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hR1 0
      have hslice_diff : DifferentiableOn ℂ
          (fun z' : Fin d → ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w₀ z')) (unitPolydisc d) :=
        hf.comp (differentiable_cons_right w₀).differentiableOn fun z' hz' ↦
          mem_unitPolydisc_iff.mpr fun i ↦
            Fin.cases hw₀ (fun j ↦ mem_unitPolydisc_iff.mp hz' j) i
      have hih := ih hslice_diff (z := Fin.tail z) (R := Fin.tail R)
        (fun j ↦ hR j.succ) (fun j ↦ hR1 j.succ)
      rw [polydiscRadialMean_def] at hih
      have hReq : R = Fin.cons (α := fun _ ↦ ℝ) (R 0) (Fin.tail R) := (Fin.cons_self_tail R).symm
      conv_rhs => rw [hReq]
      simp_rw [polydiscRadialPoint_cons]
      exact hih
    have hcoeff0 : 0 ≤ (R 0 + ‖z 0‖) / (R 0 - ‖z 0‖) :=
      div_nonneg (by linarith [hR0 0, _root_.norm_nonneg (z 0)]) (sub_pos.mpr (hR 0)).le
    calc
      ‖f z‖ ^ p
          ≤ ((R 0 + ‖z 0‖) / (R 0 - ‖z 0‖)) *
              ((∏ j : Fin d, (R j.succ + ‖z j.succ‖) / (R j.succ - ‖z j.succ‖)) *
                polydiscRadialMean p f R) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hcoeff0)
      _ = (∏ i, (R i + ‖z i‖) / (R i - ‖z i‖)) * polydiscRadialMean p f R := by
            rw [← mul_assoc, Fin.prod_univ_succ]

/-- Pointwise interior $p$-th power bound for `f : PolydiscHardy p d` at `z ∈ unitPolydisc d`. -/
theorem norm_rpow_apply_le {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p d)
    {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    ‖f z‖ ^ p ≤ (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) * ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  have hmax : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < 1 ∧ ∀ i : Fin d, ‖z i‖ ≤ t₀ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      let t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
      refine ⟨t₀, (_root_.norm_nonneg (z ⟨0, hd⟩)).trans
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hd⟩)),
        (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hzi i,
        fun i ↦ Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i)⟩
  obtain ⟨t₀, ht₀0, ht₀1, hzt₀⟩ := hmax
  have hlim : Tendsto (fun t : ℝ ↦ (∏ i : Fin d, (t + ‖z i‖) / (t - ‖z i‖)) * ‖f‖ ^ p)
      (𝓝[<] (1 : ℝ)) (𝓝 ((∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖)) * ‖f‖ ^ p)) := by
    have hprod : Tendsto (fun t : ℝ ↦ ∏ i : Fin d, (t + ‖z i‖) / (t - ‖z i‖))
        (𝓝[<] (1 : ℝ)) (𝓝 (∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖))) := by
      refine tendsto_finset_prod_real Finset.univ fun i _ ↦ ?_
      have hnum : Tendsto (fun t : ℝ ↦ t + ‖z i‖) (𝓝[<] (1 : ℝ)) (𝓝 (1 + ‖z i‖)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      have hden : Tendsto (fun t : ℝ ↦ t - ‖z i‖) (𝓝[<] (1 : ℝ)) (𝓝 (1 - ‖z i‖)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      exact hnum.div hden (sub_ne_zero.mpr (hzi i).ne')
    exact hprod.mul tendsto_const_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀1] with t ht
  have hzt : ∀ i : Fin d, ‖z i‖ < t := fun i ↦ lt_of_le_of_lt (hzt₀ i) ht.1
  have ht_mem : ∀ _ : Fin d, t ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨ht₀0.trans ht.1.le, ht.2⟩
  have hbound := norm_rpow_apply_le_polydiscRadialMean hp f.differentiableOn hzt (fun _ ↦ ht.2)
  refine hbound.trans (mul_le_mul_of_nonneg_left (polydiscRadialMean_le_norm_rpow f ht_mem) ?_)
  exact Finset.prod_nonneg fun i _ ↦
    div_nonneg (by linarith [ht₀0, ht.1, _root_.norm_nonneg (z i)]) (sub_pos.mpr (hzt i)).le

/-- Pointwise interior norm bound for `f : PolydiscHardy p d` at `z ∈ unitPolydisc d`. -/
theorem norm_apply_le {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p d)
    {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    ‖f z‖ ≤ (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) ^ (1 / p) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  have hprod_nn : 0 ≤ ∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖) :=
    Finset.prod_nonneg fun i _ ↦
      div_nonneg (by linarith [_root_.norm_nonneg (z i)]) (sub_pos.mpr (hzi i)).le
  calc
    ‖f z‖ = (‖f z‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ ((∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) * ‖f‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) p) (norm_rpow_apply_le f hz)
            (by positivity)
    _ = (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) ^ (1 / p) * ‖f‖ := by
          rw [Real.mul_rpow hprod_nn (Real.rpow_nonneg (norm_nonneg f) p),
            ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Uniform interior norm bound on the closed sub-polydisc `{z | ∀ i, ‖z i‖ ≤ r}` for
`0 ≤ r < 1`. -/
theorem norm_eval_le_of_le {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : Fin d → ℂ} (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖f z‖ ≤ (((1 + r) / (1 - r)) ^ d) ^ (1 / p) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hzi : ∀ i : Fin d, ‖z i‖ < 1 := fun i ↦ (hz i).trans_lt hr1
  have hz_mem : z ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr hzi
  refine (norm_apply_le f hz_mem).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  refine Real.rpow_le_rpow
    (Finset.prod_nonneg fun i _ ↦
      div_nonneg (by linarith [_root_.norm_nonneg (z i)]) (sub_pos.mpr (hzi i)).le)
    ?_ (by positivity)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hprod_le : ∀ s : Finset (Fin d),
      ∏ i ∈ s, (1 + ‖z i‖) / (1 - ‖z i‖) ≤ ∏ _ ∈ s, (1 + r) / (1 - r) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (by rw [div_le_div_iff₀ (sub_pos.mpr (hzi a)) h1r]; nlinarith [hz a]) ih
        (Finset.prod_nonneg fun i _ ↦
          div_nonneg (by linarith [_root_.norm_nonneg (z i)]) (sub_pos.mpr (hzi i)).le)
        (div_nonneg (by linarith) h1r.le)
  calc
    ∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖)
        ≤ ∏ _ : Fin d, (1 + r) / (1 - r) := hprod_le Finset.univ
    _ = ((1 + r) / (1 - r)) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end PointwiseBounds

/-! ### Section 4: Completeness of `PolydiscHardy p d` -/

section Completeness

private lemma isCountablyGenerated_uniformity {p : ℝ} {d : ℕ} [Fact (0 < p)] :
    (𝓤 (PolydiscHardy p d)).IsCountablyGenerated := by
  have hcount : (𝓤 (PolydiscHardy p d)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ((n : ℝ) + 1)⁻¹}) :=
    uniformity_hasBasis.to_hasBasis
      (fun ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        refine ⟨n, trivial, fun x hx ↦ ?_⟩
        change ‖x.1 - x.2‖ < ε
        exact lt_trans hx (by simpa [one_div] using hn))
      (fun n _ ↦ ⟨((n : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), subset_rfl⟩)
  exact hcount.isCountablyGenerated

/-- `PolydiscHardy p d` is a complete uniform space (`CompleteSpace`) for every `0 < p` and
`d : ℕ`. -/
instance instCompleteSpace {p : ℝ} {d : ℕ} [Fact (0 < p)] :
    CompleteSpace (PolydiscHardy p d) := by
  have : (𝓤 (PolydiscHardy p d)).IsCountablyGenerated := isCountablyGenerated_uniformity
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hp : 0 < p := Fact.out
  have hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε := by
    intro ε hε
    rw [cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu {x | ‖x.1 - x.2‖ < ε} (uniformity_hasBasis.mem_of_mem hε)
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  have hpt_cauchy : ∀ z ∈ unitPolydisc d, CauchySeq (fun n ↦ u n z) := by
    intro z hz
    have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) ^ (1 / p) + 1
    have hC_pos : 0 < C := by
      have hnn : 0 ≤ (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) ^ (1 / p) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦
          div_nonneg (by linarith [_root_.norm_nonneg (z i)]) (sub_pos.mpr (hzi i)).le) _
      linarith
    obtain ⟨N, hN⟩ := hu_cauchy (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← PolydiscHardy.sub_apply]
    calc
      ‖(u m - u n) z‖ ≤ (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) ^ (1 / p) * ‖u m - u n‖ :=
        norm_apply_le (u m - u n) hz
      _ ≤ C * ‖u m - u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  classical
  let g : (Fin d → ℂ) → ℂ := fun z ↦
    if z ∈ unitPolydisc d then limUnder atTop (fun n ↦ u n z) else 0
  have hpt_tendsto : ∀ z ∈ unitPolydisc d, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := by
    intro z hz
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (hpt_cauchy z hz)
    have hlim : limUnder atTop (fun n ↦ u n z) = w := hw.limUnder_eq
    simpa only [g, hz, ↓reduceIte, hlim] using hw
  have hunif : ∀ r : ℝ, 0 ≤ r → r < 1 →
      TendstoUniformlyOn (fun n z ↦ u n z) g atTop {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ r} := by
    intro r hr0 hr1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C : ℝ := (((1 + r) / (1 - r)) ^ d) ^ (1 / p) + 1
    have hC_pos : 0 < C := by
      have hnn : 0 ≤ (((1 + r) / (1 - r)) ^ d) ^ (1 / p) :=
        Real.rpow_nonneg (pow_nonneg (div_nonneg (by linarith) (sub_pos.mpr hr1).le) d) _
      linarith
    obtain ⟨N, hN⟩ := hu_cauchy (ε / (2 * C)) (div_pos hε (mul_pos two_pos hC_pos))
    refine eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
    have hz_mem : z ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun i ↦ (hz i).trans_lt hr1
    have hlim_dist : Tendsto (fun n ↦ dist (u n z) (u m z)) atTop (𝓝 (dist (g z) (u m z))) :=
      (hpt_tendsto z hz_mem).dist tendsto_const_nhds
    have hle : dist (g z) (u m z) ≤ ε / 2 := by
      refine le_of_tendsto hlim_dist (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      rw [dist_eq_norm, ← PolydiscHardy.sub_apply]
      calc
        ‖(u n - u m) z‖ ≤ (((1 + r) / (1 - r)) ^ d) ^ (1 / p) * ‖u n - u m‖ :=
          norm_eval_le_of_le (u n - u m) hr0 hr1 hz
        _ ≤ C * ‖u n - u m‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (hN n hn m hm).le hC_pos.le
        _ = ε / 2 := by field_simp [hC_pos.ne']
    linarith
  have hg_cont : ContinuousOn g (unitPolydisc d) := by
    intro z hz
    have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
    have hr_ex : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i : Fin d, ‖z i‖ < r := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        let t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
        have ht₀0 : 0 ≤ t₀ := (_root_.norm_nonneg (z ⟨0, hd⟩)).trans
          (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hd⟩))
        have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hzi i
        refine ⟨(t₀ + 1) / 2, by linarith, by linarith, fun i ↦ ?_⟩
        exact lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i))
          (by linarith)
    obtain ⟨r, hr0, hr1, hzr⟩ := hr_ex
    have hcont_r : ContinuousOn g {w : Fin d → ℂ | ∀ i, ‖w i‖ ≤ r} :=
      (hunif r hr0 hr1).continuousOn (Eventually.of_forall fun n ↦
        (u n).continuousOn.mono fun w hw ↦
          mem_unitPolydisc_iff.mpr fun i ↦ (hw i).trans_lt hr1).frequently
    have hopen : IsOpen {w : Fin d → ℂ | ∀ i, ‖w i‖ < r} := by
      have hEq : {w : Fin d → ℂ | ∀ i, ‖w i‖ < r} = ⋂ i : Fin d, {w : Fin d → ℂ | ‖w i‖ < r} := by
        ext w; simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const
    have hnhds : {w : Fin d → ℂ | ∀ i, ‖w i‖ ≤ r} ∈ 𝓝 z :=
      Filter.mem_of_superset (hopen.mem_nhds hzr) fun w hw i ↦ (hw i).le
    exact (hcont_r.continuousAt hnhds).continuousWithinAt
  have hg_diff : DifferentiableOn ℂ g (unitPolydisc d) := by
    refine (hg_cont.analyticOnNhd_of_differentiableAt_update (isOpen_unitPolydisc d)
      fun y hy i ↦ ?_).differentiableOn
    have hyi : ∀ j : Fin d, ‖y j‖ < 1 := mem_unitPolydisc_iff.mp hy
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
    let t₀ : ℝ := Finset.univ.sup' hne (fun j ↦ ‖y j‖)
    have ht₀0 : 0 ≤ t₀ := (_root_.norm_nonneg (y i)).trans
      (Finset.le_sup' (f := fun j ↦ ‖y j‖) (Finset.mem_univ i))
    have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun j _ ↦ hyi j
    set r : ℝ := (t₀ + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hyr : ∀ j : Fin d, ‖y j‖ < r := fun j ↦
      lt_of_le_of_lt (Finset.le_sup' (f := fun j ↦ ‖y j‖) (Finset.mem_univ j))
        (by dsimp [r]; linarith)
    have hunif_slice : TendstoUniformlyOn (fun n (x : ℂ) ↦ u n (Function.update y i x))
        (fun x : ℂ ↦ g (Function.update y i x)) atTop (Metric.ball (0 : ℂ) r) :=
      ((hunif r hr0 hr1).comp (fun x : ℂ ↦ Function.update y i x)).mono fun x hx j ↦ by
        by_cases hji : j = i
        · subst hji
          have hlt : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
          simpa using hlt.le
        · simp [Function.update_of_ne hji, (hyr j).le]
    have hslice_diff : DifferentiableOn ℂ (fun x : ℂ ↦ g (Function.update y i x))
        (Metric.ball (0 : ℂ) r) := by
      refine hunif_slice.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n ↦ ?_) Metric.isOpen_ball
      have hupd : Differentiable ℂ (fun x : ℂ ↦ Function.update y i x) :=
        differentiable_pi.mpr fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hfun : (fun x : ℂ ↦ Function.update y j x j) = id := funext fun x ↦ by simp
            rw [hfun]; exact differentiable_id
          · have hfun : (fun x : ℂ ↦ Function.update y i x j) = fun _ ↦ y j :=
              funext fun x ↦ Function.update_of_ne hji x y
            rw [hfun]; exact differentiable_const _
      refine (u n).differentiableOn.comp hupd.differentiableOn fun x hx ↦
        mem_unitPolydisc_iff.mpr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hlt : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
        simpa using hlt.trans hr1
      · simpa [Function.update_of_ne hji] using hyi j
    exact hslice_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
      simpa [Metric.mem_ball] using hyr i))
  have hmean_tendsto : ∀ (r : Fin d → ℝ), (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) →
      ∀ v : PolydiscHardy p d,
        Tendsto (fun n ↦ polydiscRadialMean p (u n - v) r) atTop
          (𝓝 (polydiscRadialMean p (fun z ↦ g z - v z) r)) := by
    intro r hr v
    have hr_max : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i : Fin d, r i ≤ ρ := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        let ρ : ℝ := Finset.univ.sup' hne r
        refine ⟨ρ, (hr ⟨0, hd⟩).1.trans (Finset.le_sup' r (Finset.mem_univ _)),
          (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hr i).2,
          fun i ↦ Finset.le_sup' r (Finset.mem_univ i)⟩
    obtain ⟨ρ, hρ0, hρ1, hrρ⟩ := hr_max
    have hunif_torus : TendstoUniformly (fun n θ ↦ u n (polydiscRadialPoint r θ))
        (fun θ ↦ g (polydiscRadialPoint r θ)) atTop := by
      rw [← tendstoUniformlyOn_univ]
      exact ((hunif ρ hρ0 hρ1).comp (polydiscRadialPoint r)).mono fun θ _ i ↦ by
        rw [norm_polydiscRadialPoint_apply, abs_of_nonneg (hr i).1]; exact hrρ i
    have hcont_gv :
        Continuous (fun θ ↦ g (polydiscRadialPoint r θ) - v (polydiscRadialPoint r θ)) :=
      (hg_cont.sub v.continuousOn).comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_gv.continuousOn
    obtain ⟨N0, hN0⟩ :=
      (Metric.tendstoUniformly_iff.mp hunif_torus 1 zero_lt_one).exists_forall_of_atTop
    have hbound_n : ∀ n ≥ N0, ∀ θ, ‖(u n - v) (polydiscRadialPoint r θ)‖ ≤ max M0 0 + 1 := by
      intro n hn θ
      have h1 : dist (g (polydiscRadialPoint r θ)) (u n (polydiscRadialPoint r θ)) < 1 :=
        hN0 n hn θ
      rw [dist_eq_norm, _root_.norm_sub_rev] at h1
      have h2 : ‖g (polydiscRadialPoint r θ) - v (polydiscRadialPoint r θ)‖ ≤ max M0 0 :=
        (hM0 θ trivial).trans (le_max_left _ _)
      have hsplit : (u n - v) (polydiscRadialPoint r θ) =
          (u n (polydiscRadialPoint r θ) - g (polydiscRadialPoint r θ)) +
            (g (polydiscRadialPoint r θ) - v (polydiscRadialPoint r θ)) := by
        simp [PolydiscHardy.sub_apply]
      rw [hsplit]
      exact (_root_.norm_add_le _ _).trans (by linarith)
    set B : ℝ := (max M0 0 + 1) ^ p
    have hshift : Tendsto (fun k ↦ polydiscRadialMean p (u (k + N0) - v) r) atTop
        (𝓝 (polydiscRadialMean p (fun z ↦ g z - v z) r)) := by
      simp_rw [polydiscRadialMean_def]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
      · intro k
        exact (continuous_rpow_norm_apply hp (u (k + N0) - v).continuousOn hr).aestronglyMeasurable
      · intro k
        refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        exact Real.rpow_le_rpow (_root_.norm_nonneg _)
          (hbound_n (k + N0) (Nat.le_add_left N0 k) θ) hp.le
      · refine Eventually.of_forall fun θ ↦ ?_
        have ht1 : Tendsto (fun k ↦ (u (k + N0) - v) (polydiscRadialPoint r θ)) atTop
            (𝓝 (g (polydiscRadialPoint r θ) - v (polydiscRadialPoint r θ))) := by
          have hsub := ((hpt_tendsto (polydiscRadialPoint r θ)
            (polydiscRadialPoint_mem_unitPolydisc hr θ)).comp
            (tendsto_add_atTop_nat N0)).sub
            (tendsto_const_nhds (x := v (polydiscRadialPoint r θ)))
          simpa only [Function.comp_def, PolydiscHardy.sub_apply] using hsub
        exact ((continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp.le).tendsto _).comp ht1.norm
    exact (tendsto_add_atTop_iff_nat N0).mp hshift
  have hg_bound : SatisfiesPolydiscHardyBound p d g := by
    rw [satisfiesPolydiscHardyBound_iff]
    obtain ⟨N1, hN1⟩ := hu_cauchy 1 zero_lt_one
    set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
    set M : ℝ := (K * (1 + ‖u N1‖)) ^ p
    refine ⟨M, fun r hr ↦ ?_⟩
    have hlim := hmean_tendsto r hr 0
    have hcongr : polydiscRadialMean p (fun z ↦ g z - (0 : PolydiscHardy p d) z) r =
        polydiscRadialMean p g r := by
      simp [polydiscRadialMean_def]
    rw [hcongr] at hlim
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N1, fun n hn ↦ ?_⟩)
    rw [sub_zero]
    refine (polydiscRadialMean_le_norm_rpow (u n) hr).trans ?_
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    have hEq : u n = (u n - u N1) + u N1 := by abel
    calc
      ‖u n‖ = ‖(u n - u N1) + u N1‖ := by rw [← hEq]
      _ ≤ K * (‖u n - u N1‖ + ‖u N1‖) := norm_add_le_general _ _
      _ ≤ K * (1 + ‖u N1‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hN1 n hn N1 le_rfl).le le_rfl)
          (le_trans zero_le_two (le_max_left _ _))
  let f : PolydiscHardy p d := ⟨g, hg_diff, hg_bound, fun z hz ↦ by simp only [g, hz, ↓reduceIte]⟩
  refine ⟨f, ?_⟩
  rw [(nhds_hasBasis f).tendsto_right_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hu_cauchy (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
  change ‖f - u m‖ < ε
  rw [norm_sub_rev]
  have hrpow_le : ‖u m - f‖ ^ p ≤ (ε / 2) ^ p := by
    rw [norm_rpow_eq_iSup]
    have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
    have hlim := hmean_tendsto r hr (u m)
    have hcongr : polydiscRadialMean p (fun z ↦ g z - u m z) r =
        polydiscRadialMean p (u m - f) r := by
      simp only [polydiscRadialMean_def, PolydiscHardy.sub_apply]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      change ‖g (polydiscRadialPoint r θ) - u m (polydiscRadialPoint r θ)‖ ^ p =
        ‖u m (polydiscRadialPoint r θ) - g (polydiscRadialPoint r θ)‖ ^ p
      rw [_root_.norm_sub_rev]
    rw [hcongr] at hlim
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    exact (polydiscRadialMean_le_norm_rpow (u n - u m) hr).trans
      (Real.rpow_le_rpow (norm_nonneg _) (hN n hn m hm).le hp.le)
  have hle : ‖u m - f‖ ≤ ε / 2 := by
    calc
      ‖u m - f‖ = (‖u m - f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ((ε / 2) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow_le (by positivity)
      _ = ε / 2 := by
        rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp.ne', Real.rpow_one]
  linarith

end Completeness

/-! ### Section 5: Continuous linear evaluation, Taylor coefficients, and radial dilation -/

section FunctionalsAndDilation

private lemma continuous_of_norm_apply_le {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (φ : PolydiscHardy p d →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : PolydiscHardy p d, ‖φ f‖ ≤ C * ‖f‖) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Filter.HasBasis.tendsto_iff (nhds_hasBasis f₀) Metric.nhds_basis_ball]
  intro ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun f hf ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  calc
    ‖φ (f - f₀)‖ ≤ C * ‖f - f₀‖ := hbound (f - f₀)
    _ ≤ (C + 1) * ‖f - f₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = (C + 1) * ‖f₀ - f‖ := by rw [norm_sub_rev]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hf (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuous complex-linear point evaluation at `z : Fin d → ℂ` on `PolydiscHardy p d`. -/
noncomputable def evalCLM (p : ℝ) (d : ℕ) [Fact (0 < p)] (z : Fin d → ℂ) :
    PolydiscHardy p d →L[ℂ] ℂ :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ f z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by
      by_cases hz : z ∈ unitPolydisc d
      · have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
        refine continuous_of_norm_apply_le _ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦
          div_nonneg (by linarith [_root_.norm_nonneg (z i)]) (sub_pos.mpr (hzi i)).le) _)
          fun f ↦ norm_apply_le f hz
      · refine continuous_of_norm_apply_le _ le_rfl fun f ↦ ?_
        simp [f.eq_zero_of_notMem hz])

@[simp]
theorem evalCLM_apply (p : ℝ) (d : ℕ) [Fact (0 < p)] (z : Fin d → ℂ) (f : PolydiscHardy p d) :
    evalCLM p d z f = f z := by
  dsimp [evalCLM]

private lemma holomorphicTaylorCoeff_add {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) (hg : DifferentiableOn ℂ g (unitPolydisc d))
    (α : Fin d → ℕ) :
    Complex.holomorphicTaylorCoeff (fun z ↦ f z + g z) 0 α =
      Complex.holomorphicTaylorCoeff f 0 α + Complex.holomorphicTaylorCoeff g 0 α := by
  have hf' : ContDiffAt ℂ (∑ j, α j : ℕ) f 0 :=
    (hf.analyticAt_of_finiteDimensional
      ((isOpen_unitPolydisc d).mem_nhds (zero_mem_unitPolydisc d))).contDiffAt.of_le le_top
  have hg' : ContDiffAt ℂ (∑ j, α j : ℕ) g 0 :=
    (hg.analyticAt_of_finiteDimensional
      ((isOpen_unitPolydisc d).mem_nhds (zero_mem_unitPolydisc d))).contDiffAt.of_le le_top
  rw [Complex.holomorphicTaylorCoeff_def, Complex.holomorphicTaylorCoeff_def,
    Complex.holomorphicTaylorCoeff_def]
  have hterm : ∀ a : Fin (∑ j, α j) → Fin d,
      iteratedFDeriv ℂ (∑ j, α j) (fun z ↦ f z + g z) 0 (fun k ↦ Pi.single (a k) 1) =
        iteratedFDeriv ℂ (∑ j, α j) f 0 (fun k ↦ Pi.single (a k) 1) +
          iteratedFDeriv ℂ (∑ j, α j) g 0 (fun k ↦ Pi.single (a k) 1) := fun a ↦ by
    change iteratedFDeriv ℂ (∑ j, α j) (f + g) 0 (fun k ↦ Pi.single (a k) 1) = _
    rw [iteratedFDeriv_add_apply hf' hg']
    rfl
  simp_rw [hterm, Finset.sum_add_distrib, smul_add]

private lemma holomorphicTaylorCoeff_smul {d : ℕ} (c : ℂ) {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) (α : Fin d → ℕ) :
    Complex.holomorphicTaylorCoeff (fun z ↦ c * f z) 0 α =
      c * Complex.holomorphicTaylorCoeff f 0 α := by
  have hf' : ContDiffAt ℂ (∑ j, α j : ℕ) f 0 :=
    (hf.analyticAt_of_finiteDimensional
      ((isOpen_unitPolydisc d).mem_nhds (zero_mem_unitPolydisc d))).contDiffAt.of_le le_top
  rw [Complex.holomorphicTaylorCoeff_def, Complex.holomorphicTaylorCoeff_def]
  have h1 : ∀ a : Fin (∑ j, α j) → Fin d,
      iteratedFDeriv ℂ (∑ j, α j) (fun z ↦ c * f z) 0 (fun k ↦ Pi.single (a k) 1) =
        c * iteratedFDeriv ℂ (∑ j, α j) f 0 (fun k ↦ Pi.single (a k) 1) := fun a ↦ by
    change iteratedFDeriv ℂ (∑ j, α j) (fun z ↦ c • f z) 0 (fun k ↦ Pi.single (a k) 1) = _
    rw [iteratedFDeriv_const_smul_apply' hf']
    rfl
  simp_rw [h1, ← Finset.mul_sum, smul_eq_mul]
  ring

/-- Continuous complex-linear `α`-th Taylor coefficient functional at the origin on
`PolydiscHardy p d`. -/
noncomputable def taylorCoeffCLM (p : ℝ) (d : ℕ) [Fact (0 < p)] (α : Fin d → ℕ) :
    PolydiscHardy p d →L[ℂ] ℂ :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ Complex.holomorphicTaylorCoeff f 0 α
      map_add' := fun f g ↦ holomorphicTaylorCoeff_add f.differentiableOn g.differentiableOn α
      map_smul' := fun c f ↦ holomorphicTaylorCoeff_smul c f.differentiableOn α }
    (by
      set C : ℝ := ((3 : ℝ) ^ d) ^ (1 / p) * (2 : ℝ) ^ (∑ i : Fin d, α i)
      have hC_nn : 0 ≤ C := by
        dsimp [C]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
      refine continuous_of_norm_apply_le _ hC_nn fun f ↦ ?_
      have hsub : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)) ⊆
          unitPolydisc d := fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
        have hi := hz i trivial
        rw [Metric.mem_closedBall, dist_zero_right] at hi
        linarith
      have hb : ∀ ζ ∈ Set.univ.pi (fun _ : Fin d ↦ Metric.sphere (0 : ℂ) (1 / 2 : ℝ)),
          ‖f ζ‖ ≤ ((3 : ℝ) ^ d) ^ (1 / p) * ‖f‖ := fun ζ hζ ↦ by
        have hle := norm_eval_le_of_le f (r := 1 / 2) (by norm_num) (by norm_num) fun i ↦ by
          have hi := hζ i trivial
          rw [mem_sphere_zero_iff_norm] at hi
          exact hi.le
        have h3 : (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 := by norm_num
        rwa [h3] at hle
      have hcauchy := Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc d)
        f.differentiableOn (c := (0 : Fin d → ℂ)) (R := fun _ ↦ (1 / 2 : ℝ))
        (fun _ ↦ by norm_num) hsub hb α
      have hprod : ∏ j : Fin d, ((1 / 2 : ℝ)⁻¹) ^ α j = (2 : ℝ) ^ (∑ j : Fin d, α j) := by
        simp [Finset.prod_pow_eq_pow_sum]
      rw [hprod] at hcauchy
      change ‖Complex.holomorphicTaylorCoeff f 0 α‖ ≤ C * ‖f‖
      calc
        ‖Complex.holomorphicTaylorCoeff f 0 α‖
            ≤ (((3 : ℝ) ^ d) ^ (1 / p) * ‖f‖) * (2 : ℝ) ^ (∑ j : Fin d, α j) := hcauchy
        _ = C * ‖f‖ := by dsimp [C]; ring)

@[simp]
theorem taylorCoeffCLM_apply (p : ℝ) (d : ℕ) [Fact (0 < p)] (α : Fin d → ℕ)
    (f : PolydiscHardy p d) :
    taylorCoeffCLM p d α f = Complex.holomorphicTaylorCoeff f 0 α := by
  dsimp [taylorCoeffCLM]

/-- The `α`-th Taylor coefficient of `monomial p d β` is `1` if `α = β` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (p : ℝ) (d : ℕ) [Fact (0 < p)] (α β : Fin d → ℕ) :
    taylorCoeffCLM p d α (monomial p d β) = if α = β then 1 else 0 := by
  have hsub : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)) ⊆
      unitPolydisc d := fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
    have hi := hz i trivial
    rw [Metric.mem_closedBall, dist_zero_right] at hi
    linarith
  rw [taylorCoeffCLM_apply, Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff
    (isOpen_unitPolydisc d) (monomial p d β).differentiableOn (c := (0 : Fin d → ℂ))
    (R := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) hsub α, Complex.cauchyPowerCoeff_def]
  have hcongr : (∯ ζ in T((0 : Fin d → ℂ), (fun _ : Fin d ↦ (1 / 2 : ℝ))),
      (∏ j, (ζ j - (0 : Fin d → ℂ) j) ^ (α j + 1))⁻¹ • (monomial p d β) ζ) =
      ∯ ζ in T((0 : Fin d → ℂ), (fun _ : Fin d ↦ (1 / 2 : ℝ))),
        (∏ j, ζ j ^ β j / ζ j ^ (α j + 1)) := by
    dsimp only [torusIntegral]
    congr 1; funext θ; congr 1
    have hmem : torusMap (0 : Fin d → ℂ) (fun _ ↦ (1 / 2 : ℝ)) θ ∈ unitPolydisc d :=
      mem_unitPolydisc_iff.mpr fun i ↦ by
        simp [torusMap, Complex.norm_exp_ofReal_mul_I]
        norm_num
    rw [monomial_apply_of_mem β hmem]
    simp only [Pi.zero_apply, sub_zero, smul_eq_mul, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  rw [hcongr]
  have htorus := TauCeti.torusIntegral_prod_pow_div_pow α β (R := fun _ : Fin d ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num)
  rw [htorus]
  by_cases h : β = α
  · subst h
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    simp only [↓reduceIte, smul_eq_mul]
    rw [← mul_pow, inv_mul_cancel₀ h2pi, one_pow]
  · simp [h, Ne.symm h]

/-- Two elements of `PolydiscHardy p d` with identical Taylor coefficients at the origin are
equal. -/
theorem ext_of_taylorCoeffCLM_eq {p : ℝ} {d : ℕ} [Fact (0 < p)] {f g : PolydiscHardy p d}
    (h : ∀ α : Fin d → ℕ, taylorCoeffCLM p d α f = taylorCoeffCLM p d α g) : f = g := by
  ext z hz
  have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i : Fin d, ‖z i‖ < R := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      let t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
      have ht₀0 : 0 ≤ t₀ := (_root_.norm_nonneg (z ⟨0, hd⟩)).trans
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hd⟩))
      have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hzi i
      refine ⟨(t₀ + 1) / 2, by linarith, by linarith, fun i ↦ ?_⟩
      exact lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i))
        (by linarith)
  obtain ⟨R, hR0, hR1, hzR⟩ := hR_ex
  have hsub : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) R) ⊆ unitPolydisc d :=
    fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hw i trivial : ‖w i‖ ≤ R).trans_lt hR1
  have hz_ball : z ∈ Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) R := fun i _ ↦ by
    simpa [Metric.mem_ball] using hzR i
  have hf_sum := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc d)
    f.differentiableOn (c := (0 : Fin d → ℂ)) (fun _ ↦ hR0) hsub hz_ball
  have hg_sum := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc d)
    g.differentiableOn (c := (0 : Fin d → ℂ)) (fun _ ↦ hR0) hsub hz_ball
  have heq : (fun α : Fin d → ℕ ↦
      (∏ j, (z j - 0) ^ α j) • Complex.holomorphicTaylorCoeff f 0 α) =
      (fun α : Fin d → ℕ ↦
      (∏ j, (z j - 0) ^ α j) • Complex.holomorphicTaylorCoeff g 0 α) := by
    funext α; rw [← taylorCoeffCLM_apply p d α f, ← taylorCoeffCLM_apply p d α g, h α]
  have hf_sum' : HasSum (fun α : Fin d → ℕ ↦
      (∏ j, (z j - 0) ^ α j) • Complex.holomorphicTaylorCoeff f 0 α) (f z) := hf_sum
  have hg_sum' : HasSum (fun α : Fin d → ℕ ↦
      (∏ j, (z j - 0) ^ α j) • Complex.holomorphicTaylorCoeff g 0 α) (g z) := hg_sum
  rw [heq] at hf_sum'
  exact hf_sum'.unique hg_sum'

/-- Radial dilation `f_r(z) = f(r z)` of `f : PolydiscHardy p d` for `0 ≤ r < 1`. -/
noncomputable def radDil {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PolydiscHardy p d) : PolydiscHardy p d :=
  mkOfDifferentiableOn (fun z : Fin d → ℂ ↦ f (fun i ↦ (r : ℂ) * z i))
    (f.differentiableOn.comp (differentiable_pi.mpr fun i ↦
      (differentiable_const _).mul (differentiable_apply i)).differentiableOn fun z hz ↦
      mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_mul_of_nonneg_left (mem_unitPolydisc_iff.mp hz i).le hr0).trans_lt
          (by simpa using hr1))
    ((satisfiesPolydiscHardyBound_iff p d _).mpr ⟨‖f‖ ^ p, fun s hs ↦ by
      have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
          (fun i ↦ (r : ℂ) * polydiscRadialPoint s θ i) =
            polydiscRadialPoint (fun i ↦ r * s i) θ := fun θ ↦ by
        ext i; simp [polydiscRadialPoint_apply, mul_assoc]
      have hmean : polydiscRadialMean p (fun z ↦ f (fun i ↦ (r : ℂ) * z i)) s =
          polydiscRadialMean p f (fun i ↦ r * s i) := by
        simp only [polydiscRadialMean_def, hpt]
      rw [hmean]
      refine polydiscRadialMean_le_norm_rpow f fun i ↦ ⟨mul_nonneg hr0 (hs i).1, ?_⟩
      calc
        r * s i ≤ r * 1 := mul_le_mul_of_nonneg_left (hs i).2.le hr0
        _ < 1 := by linarith⟩)

@[simp]
theorem radDil_apply_of_mem {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PolydiscHardy p d) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    radDil hr0 hr1 f z = f (fun i ↦ (r : ℂ) * z i) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- The $p$-th power norm of `radDil hr0 hr1 f` equals the diagonal radial mean at radius `r`. -/
theorem norm_dilate_rpow {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PolydiscHardy p d) :
    ‖radDil hr0 hr1 f‖ ^ p = polydiscRadialMean p f (fun _ ↦ r) := by
  have hp : 0 < p := Fact.out
  have hmean : ∀ s : Fin d → ℝ, (∀ i, s i ∈ Set.Ico (0 : ℝ) 1) →
      polydiscRadialMean p (radDil hr0 hr1 f) s = polydiscRadialMean p f (fun i ↦ r * s i) := by
    intro s hs
    simp only [polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [radDil_apply_of_mem hr0 hr1 f (polydiscRadialPoint_mem_unitPolydisc hs θ),
      show (fun i ↦ (r : ℂ) * polydiscRadialPoint s θ i) =
        polydiscRadialPoint (fun i ↦ r * s i) θ from by
          ext i; simp [polydiscRadialPoint_apply, mul_assoc]]
  apply le_antisymm
  · rw [norm_rpow_eq_iSup]
    have : Nonempty {s : Fin d → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    rw [hmean s hs]
    exact polydiscRadialMean_mono hp f.differentiableOn
      (fun i ↦ mul_nonneg hr0 (hs i).1)
      (fun i ↦ mul_le_of_le_one_right hr0 (hs i).2.le)
      (fun _ ↦ hr1)
  · have hlim : Tendsto (fun t : ℝ ↦ polydiscRadialMean p f (fun _ ↦ r * t))
        (𝓝[<] (1 : ℝ)) (𝓝 (polydiscRadialMean p f (fun _ ↦ r))) := by
      have hcont_pt : ∀ θ : Fin d → AddCircle (1 : ℝ),
          Tendsto (fun t : ℝ ↦ ‖f (polydiscRadialPoint (fun _ ↦ r * t) θ)‖ ^ p)
            (𝓝[<] (1 : ℝ)) (𝓝 (‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ p)) := fun θ ↦ by
        have harg : Tendsto (fun t : ℝ ↦ polydiscRadialPoint (fun _ ↦ r * t) θ)
            (𝓝[<] (1 : ℝ)) (𝓝 (polydiscRadialPoint (fun _ ↦ r) θ)) := by
          refine tendsto_pi_nhds.mpr fun i ↦ ?_
          have h1 : Tendsto (fun t : ℝ ↦ ((r * t : ℝ) : ℂ) * AddCircle.fourier (T :=
              1) (1 : ℤ) (θ i))
              (𝓝 (1 : ℝ)) (𝓝 (((r * 1 : ℝ) : ℂ) * AddCircle.fourier (T := 1) (1 : ℤ) (θ i))) :=
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const).tendsto 1
          simpa only [polydiscRadialPoint_apply, mul_one] using h1.mono_left nhdsWithin_le_nhds
        have hf_at : ContinuousAt f (polydiscRadialPoint (fun _ ↦ r) θ) :=
          f.continuousOn.continuousAt ((isOpen_unitPolydisc d).mem_nhds
            (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr0, hr1⟩) θ))
        exact ((continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp.le).tendsto _).comp
          (hf_at.tendsto.comp harg).norm
      set B : ℝ := (((1 + r) / (1 - r)) ^ d) * ‖f‖ ^ p
      simp_rw [polydiscRadialMean_def]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
        (integrable_const B) (Eventually.of_forall hcont_pt)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact (continuous_rpow_norm_apply hp f.continuousOn fun _ ↦
          ⟨mul_nonneg hr0 ht.1.le,
            (mul_le_of_le_one_right hr0 ht.2.le).trans_lt hr1⟩).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        have hle := norm_eval_le_of_le f hr0 hr1 (z := polydiscRadialPoint (fun _ ↦ r * t) θ)
          fun i ↦ by
            rw [norm_polydiscRadialPoint_apply, abs_of_nonneg (mul_nonneg hr0 ht.1.le)]
            exact mul_le_of_le_one_right hr0 ht.2.le
        calc
          ‖f (polydiscRadialPoint (fun _ ↦ r * t) θ)‖ ^ p
              ≤ ((((1 + r) / (1 - r)) ^ d) ^ (1 / p) * ‖f‖) ^ p :=
                Real.rpow_le_rpow (_root_.norm_nonneg _) hle hp.le
          _ = B := by
                rw [Real.mul_rpow (Real.rpow_nonneg
                  (pow_nonneg (div_nonneg (by linarith) (sub_pos.mpr hr1).le) d) _)
                  (norm_nonneg f), ← Real.rpow_mul
                  (pow_nonneg (div_nonneg (by linarith) (sub_pos.mpr hr1).le) d),
                  one_div_mul_cancel hp.ne', Real.rpow_one]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have ht_mem : ∀ _ : Fin d, t ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨ht.1.le, ht.2⟩
    rw [← hmean (fun _ ↦ t) ht_mem]
    exact polydiscRadialMean_le_norm_rpow (radDil hr0 hr1 f) ht_mem

/-- Radial dilation is a contraction on `PolydiscHardy p d`. -/
theorem norm_radDil_le {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PolydiscHardy p d) : ‖radDil hr0 hr1 f‖ ≤ ‖f‖ := by
  have hp : 0 < p := Fact.out
  calc
    ‖radDil hr0 hr1 f‖ = (‖radDil hr0 hr1 f‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (‖f‖ ^ p) ^ (1 / p) := by
      refine Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) ?_ (by positivity)
      rw [norm_dilate_rpow hr0 hr1 f]
      exact polydiscRadialMean_le_norm_rpow f fun _ ↦ ⟨hr0, hr1⟩
    _ = ‖f‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Radial dilation scales the `α`-th Taylor coefficient by `r ^ (∑ i, α i)`. -/
theorem taylorCoeffCLM_dilate {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PolydiscHardy p d) (α : Fin d → ℕ) :
    taylorCoeffCLM p d α (radDil hr0 hr1 f) =
      ((r : ℂ) ^ (∑ i : Fin d, α i)) * taylorCoeffCLM p d α f := by
  set m : ℕ := ∑ i : Fin d, α i
  let L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (r : ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ)
  have hL0 : L 0 = 0 := map_zero L
  have hopenU : IsOpen (unitPolydisc d) := isOpen_unitPolydisc d
  have hopenV : IsOpen (L ⁻¹' unitPolydisc d) := hopenU.preimage L.continuous
  have h0U : (0 : Fin d → ℂ) ∈ unitPolydisc d := zero_mem_unitPolydisc d
  have h0V : (0 : Fin d → ℂ) ∈ L ⁻¹' unitPolydisc d := by simp [hL0]
  have hf_cd : ContDiffOn ℂ m f (unitPolydisc d) :=
    ((f.differentiableOn.analyticOnNhd_of_finiteDimensional hopenU).contDiffOn
      hopenU.uniqueDiffOn).of_le le_top
  have heq_nhds : (radDil hr0 hr1 f : (Fin d → ℂ) → ℂ) =ᶠ[𝓝 (0 : Fin d → ℂ)] (f ∘ L) := by
    filter_upwards [hopenU.mem_nhds h0U] with z hz
    rw [radDil_apply_of_mem hr0 hr1 f hz]
    rfl
  have hderiv : iteratedFDeriv ℂ m (radDil hr0 hr1 f) 0 =
      (iteratedFDeriv ℂ m f 0).compContinuousLinearMap fun _ ↦ L := by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq_nhds m).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen m hopenV h0V,
      L.iteratedFDerivWithin_comp_right hf_cd hopenU.uniqueDiffOn hopenV.uniqueDiffOn h0V le_rfl,
      hL0, iteratedFDerivWithin_of_isOpen m hopenU h0U]
  rw [taylorCoeffCLM_apply, taylorCoeffCLM_apply, Complex.holomorphicTaylorCoeff_def,
    Complex.holomorphicTaylorCoeff_def]
  change ((m.factorial : ℂ)⁻¹ •
      ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin d ↦ ∀ j, Fintype.card {k // a k = j} = α j),
        iteratedFDeriv ℂ m (radDil hr0 hr1 f) 0 (fun k ↦ Pi.single (a k) 1)) =
    (r : ℂ) ^ m * ((m.factorial : ℂ)⁻¹ •
      ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin d ↦ ∀ j, Fintype.card {k // a k = j} = α j),
        iteratedFDeriv ℂ m f 0 (fun k ↦ Pi.single (a k) 1))
  rw [hderiv]
  have hterm : ∀ a : Fin m → Fin d,
      ((iteratedFDeriv ℂ m f 0).compContinuousLinearMap fun _ ↦ L)
        (fun k ↦ Pi.single (a k) 1) =
        (r : ℂ) ^ m * iteratedFDeriv ℂ m f 0 (fun k ↦ Pi.single (a k) 1) := fun a ↦ by
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hL_apply : (fun k : Fin m ↦ L (Pi.single (a k) (1 : ℂ))) =
        fun k ↦ (r : ℂ) • Pi.single (a k) (1 : ℂ) := by
      funext k; rfl
    rw [hL_apply, ContinuousMultilinearMap.map_smul_univ]
    simp
  simp_rw [hterm, ← Finset.mul_sum, smul_eq_mul]
  ring

end FunctionalsAndDilation

end PolydiscHardy

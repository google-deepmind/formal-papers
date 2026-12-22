module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicPacking
public import PaperLib.Analysis.UnconditionalBasisRigidity.WaveletDecay
public import PaperLib.Analysis.UnconditionalBasisRigidity.HardyMaximal
public import PaperLib.Analysis.UnconditionalBasisRigidity.HardySynthesis

import PaperLib.Analysis.UnconditionalBasisRigidity.HardyAnalysis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Polydisc Tensor Wavelets, Boundary Means, and Multidimensional $H_p(\mathbb{T}^d)$ Bounds

This module bridges the 1D Hilbert-valued analytic wavelet synthesis and analysis theorems to the
$d$-dimensional polydisc Hardy space `PolydiscHardy p d` ($0 < p < 1$):

1. **Torus / interval integration bridge**: identifies `polydiscTorusMeasure (d + 1)` with the
   product of `AddCircle.haarAddCircle` (as an interval integral on `[0, 1]`) and
   `polydiscTorusMeasure d`, supporting Fubini integration in both orders.
2. **Entire functions in `PolydiscHardy p d`**: establishes radial $L^p$ monotonicity for entire
   functions `P : (Fin d → ℂ) → ℂ`, embeds them via `ofEntire`, proves the exact boundary norm
   identity `‖ofEntire p d hp2 P hP‖ ^ p = ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p`, and proves the
   $d$-dimensional interior Poisson bound.
3. **Multidimensional Hilbert-valued synthesis and analysis**: lifts `exists_wavelet_synthesis_1D`
   and `exists_wavelet_analysis_1D` by induction on `d` with constants `C_syn ^ d` and `C_ana ^ d`.
4. **Normalized tensor wavelets**: constructs `polydiscWavelet p d hp1 R : PolydiscHardy p d` and
   establishes exact two-sided `dyadicSquarePow` / `dyadicSquareNorm` equivalence on finite sums.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace PolydiscHardy

/-! ### Section 1: Torus / interval integral bridge and Fubini splitting -/

/-- Boundary point $z_i = e^{2 \pi i \theta_i}$ on $\mathbb{T}^d \subseteq \mathbb{C}^d$. -/
noncomputable def polydiscUnitPoint {d : ℕ} (θ : Fin d → AddCircle (1 : ℝ)) : Fin d → ℂ :=
  polydiscRadialPoint (fun _ ↦ 1) θ

theorem polydiscUnitPoint_def {d : ℕ} (θ : Fin d → AddCircle (1 : ℝ)) :
    polydiscUnitPoint θ = polydiscRadialPoint (fun _ ↦ 1) θ := by rfl

@[simp]
theorem polydiscUnitPoint_apply {d : ℕ} (θ : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    polydiscUnitPoint θ i = AddCircle.fourier (T := 1) (1 : ℤ) (θ i) := by
  rw [polydiscUnitPoint_def, polydiscRadialPoint_apply]; simp

theorem continuous_polydiscUnitPoint (d : ℕ) :
    Continuous (polydiscUnitPoint (d := d)) := by
  have heq : (polydiscUnitPoint (d := d)) = polydiscRadialPoint (fun _ ↦ 1) :=
    funext fun θ ↦ polydiscUnitPoint_def θ
  rw [heq]
  exact continuous_polydiscRadialPoint (fun _ ↦ 1)

private lemma fourier_one_coe_eq_unitCircle (t : ℝ) :
    AddCircle.fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ)) = HardyMaximal.unitCircle t := by
  rw [AddCircle.fourier_coe_apply]
  change Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  congr 1; push_cast; ring

private lemma vecNorm_finOne_eq (c : ℂ) :
    HardyMaximal.vecNorm (fun _ : Fin 1 ↦ c) = ‖c‖ := by
  have hsq : HardyMaximal.vecNorm (fun _ : Fin 1 ↦ c) ^ 2 = ‖c‖ ^ 2 := by
    simp [HardyMaximal.vecNorm_sq]
  nlinarith [HardyMaximal.vecNorm_nonneg (fun _ : Fin 1 ↦ c), _root_.norm_nonneg c]

private lemma polydiscRadialPoint_cons {d : ℕ} (r : Fin (d + 1) → ℝ)
    (a : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)) :
    polydiscRadialPoint r (Fin.cons a θ') =
      Fin.cons ((r 0 : ℂ) * AddCircle.fourier (T := 1) (1 : ℤ) a)
        (polydiscRadialPoint (fun j : Fin d ↦ r j.succ) θ') := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [polydiscRadialPoint_apply]

private lemma polydiscUnitPoint_cons {d : ℕ} (a : AddCircle (1 : ℝ))
    (θ' : Fin d → AddCircle (1 : ℝ)) :
    polydiscUnitPoint (Fin.cons a θ') =
      Fin.cons (AddCircle.fourier (T := 1) (1 : ℤ) a) (polydiscUnitPoint θ') := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [polydiscUnitPoint_apply]

private lemma integral_haarAddCircle_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : AddCircle (1 : ℝ) → E) :
    ∫ a, g a ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) =
      ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 g).symm

/-- Integration over the 0-dimensional torus evaluates at `0 : Fin 0 → AddCircle 1`. -/
theorem integral_polydiscTorusMeasure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : (Fin 0 → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂(polydiscTorusMeasure 0) = g 0 := by
  have hcongr : g = fun _ ↦ g 0 := funext fun θ ↦ by rw [Subsingleton.elim θ 0]
  rw [hcongr, integral_const, probReal_univ, one_smul]

/-- Fubini splitting of `polydiscTorusMeasure (d + 1)` with the `0`-th coordinate outside. -/
theorem integral_polydiscTorusMeasure_succ {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {g : (Fin (d + 1) → AddCircle (1 : ℝ)) → E}
    (hg : Integrable g (polydiscTorusMeasure (d + 1))) :
    ∫ θ, g θ ∂(polydiscTorusMeasure (d + 1)) =
      ∫ t in (0 : ℝ)..1,
        ∫ θ', g (Fin.cons (t : AddCircle (1 : ℝ)) θ') ∂(polydiscTorusMeasure d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ0 : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ AddCircle (1 : ℝ)) 0
  have hmp : MeasurePreserving e (polydiscTorusMeasure (d + 1))
      (μ0.prod (polydiscTorusMeasure d)) := by
    rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ0) 0
  have heq : ∫ θ, g θ ∂(polydiscTorusMeasure (d + 1)) =
      ∫ p, g (e.symm p) ∂(μ0.prod (polydiscTorusMeasure d)) := by
    rw [← hmp.integral_comp' (g := fun p ↦ g (e.symm p))]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp)
  have hint_prod : Integrable (fun p ↦ g (e.symm p)) (μ0.prod (polydiscTorusMeasure d)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hcomp : ((fun p ↦ g (e.symm p)) ∘ e) = g := funext fun θ ↦ by simp
    rwa [hcomp]
  rw [heq, integral_prod _ hint_prod, integral_haarAddCircle_one]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
  dsimp only
  have hsymm : e.symm ((t : AddCircle (1 : ℝ)), θ') = Fin.cons (t : AddCircle (1 : ℝ)) θ' := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
  rw [hsymm]

/-- Fubini splitting of `polydiscTorusMeasure (d + 1)` with the `0`-th coordinate inside. -/
theorem integral_polydiscTorusMeasure_succ_swap {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {g : (Fin (d + 1) → AddCircle (1 : ℝ)) → E}
    (hg : Integrable g (polydiscTorusMeasure (d + 1))) :
    ∫ θ, g θ ∂(polydiscTorusMeasure (d + 1)) =
      ∫ θ', (∫ t in (0 : ℝ)..1,
        g (Fin.cons (t : AddCircle (1 : ℝ)) θ')) ∂(polydiscTorusMeasure d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ0 : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ AddCircle (1 : ℝ)) 0
  have hmp : MeasurePreserving e (polydiscTorusMeasure (d + 1))
      (μ0.prod (polydiscTorusMeasure d)) := by
    rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ0) 0
  have heq : ∫ θ, g θ ∂(polydiscTorusMeasure (d + 1)) =
      ∫ p, g (e.symm p) ∂(μ0.prod (polydiscTorusMeasure d)) := by
    rw [← hmp.integral_comp' (g := fun p ↦ g (e.symm p))]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp)
  have hint_prod : Integrable (fun p ↦ g (e.symm p)) (μ0.prod (polydiscTorusMeasure d)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hcomp : ((fun p ↦ g (e.symm p)) ∘ e) = g := funext fun θ ↦ by simp
    rwa [hcomp]
  rw [heq, integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
  dsimp only
  rw [integral_haarAddCircle_one]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsymm : e.symm ((t : AddCircle (1 : ℝ)), θ') = Fin.cons (t : AddCircle (1 : ℝ)) θ' := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
  rw [hsymm]

/-- Every continuous function on the compact $d$-torus is integrable for
`polydiscTorusMeasure d`. -/
theorem integrable_of_continuous_polydiscTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : (Fin d → AddCircle (1 : ℝ)) → E} (hg : Continuous g) :
    Integrable g (polydiscTorusMeasure d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_intervalIntegral_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X] {f : X × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : X ↦ ∫ t in (0 : ℝ)..1, f (x, t) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hcp : IsCompact ((univ : Set X) ×ˢ Icc (0 : ℝ) 1) := isCompact_univ.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcp.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_of_dominated (bound := fun _ ↦ B)
    (fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ ?_) (integrableOn_const (by simp))
    (Eventually.of_forall fun t ↦ hf.comp (continuous_id.prodMk continuous_const))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hB (x, t) ⟨mem_univ x, Ioc_subset_Icc_self ht⟩

private lemma continuous_finCons_real_torus {d : ℕ} :
    Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
      Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) (q.1 : AddCircle (1 : ℝ)) q.2 :=
  continuous_pi fun i ↦ Fin.cases
    (by simp only [Fin.cons_zero]; exact QuotientAddGroup.continuous_mk.comp continuous_fst)
    (fun j ↦ by simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd) i

private lemma continuous_finCons_torus_real {d : ℕ} :
    Continuous fun q : (Fin d → AddCircle (1 : ℝ)) × ℝ ↦
      Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) (q.2 : AddCircle (1 : ℝ)) q.1 :=
  continuous_pi fun i ↦ Fin.cases
    (by simp only [Fin.cons_zero]; exact QuotientAddGroup.continuous_mk.comp continuous_snd)
    (fun j ↦ by simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_fst) i

private lemma differentiable_finCons_left {d : ℕ} (z' : Fin d → ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w z') :=
  differentiable_pi.mpr fun i ↦ Fin.cases
    (by simp only [Fin.cons_zero]; exact differentiable_id)
    (fun j ↦ by simp only [Fin.cons_succ]; exact differentiable_const (z' j)) i

private lemma differentiable_finCons_right {d : ℕ} (w : ℂ) :
    Differentiable ℂ (fun z' : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w z') :=
  differentiable_pi.mpr fun i ↦ Fin.cases
    (by simp only [Fin.cons_zero]; exact differentiable_const w)
    (fun j ↦ by simp only [Fin.cons_succ]; exact differentiable_apply j) i

/-! ### Section 2: Entire functions in `PolydiscHardy p d`, boundary norms, and Poisson bounds -/

/-- Poly-radial $L^p$ monotonicity for entire functions `P : (Fin d → ℂ) → ℂ` (`0 < p ≤ 2`). -/
theorem integral_entire_radial_mono {d : ℕ} {P : (Fin d → ℂ) → ℂ} (hP : Differentiable ℂ P)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) {r₁ r₂ : Fin d → ℝ}
    (hr0 : ∀ i, 0 ≤ r₁ i) (hr : ∀ i, r₁ i ≤ r₂ i) :
    polydiscRadialMean p P r₁ ≤ polydiscRadialMean p P r₂ := by
  induction d with
  | zero =>
    rw [polydiscRadialMean_def, polydiscRadialMean_def,
      integral_polydiscTorusMeasure_zero, integral_polydiscTorusMeasure_zero]
    rw [Subsingleton.elim (polydiscRadialPoint r₁ 0) (polydiscRadialPoint r₂ 0)]
  | succ d ih =>
    let r₁' : Fin d → ℝ := fun j ↦ r₁ j.succ
    let r₂' : Fin d → ℝ := fun j ↦ r₂ j.succ
    let r_mid : Fin (d + 1) → ℝ := Fin.cons (r₁ 0) r₂'
    have hcont : ∀ s : Fin (d + 1) → ℝ,
        Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
          ‖P (polydiscRadialPoint s θ)‖ ^ p := fun s ↦
      ((hP.continuous.comp (continuous_polydiscRadialPoint s)).norm).rpow_const
        fun _ ↦ Or.inr hp0.le
    have hstep1 : polydiscRadialMean p P r₁ ≤ polydiscRadialMean p P r_mid := by
      rw [polydiscRadialMean_def, polydiscRadialMean_def,
        integral_polydiscTorusMeasure_succ (integrable_of_continuous_polydiscTorus (hcont r₁)),
        integral_polydiscTorusMeasure_succ (integrable_of_continuous_polydiscTorus (hcont r_mid))]
      have hcont_t : ∀ s : Fin (d + 1) → ℝ,
          Continuous fun t : ℝ ↦
            ∫ θ', ‖P (polydiscRadialPoint s (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p
              ∂(polydiscTorusMeasure d) := fun s ↦ by
        have hcomp : Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
            ‖P (polydiscRadialPoint s (Fin.cons (q.1 : AddCircle (1 : ℝ)) q.2))‖ ^ p :=
          (hcont s).comp continuous_finCons_real_torus
        have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        obtain ⟨C, hC⟩ :=
          (isCompact_univ.image (hcont s).norm).isBounded.subset_closedBall 0
        exact continuous_of_dominated (bound := fun _ ↦ C)
          (fun t ↦ (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun t ↦ Eventually.of_forall fun θ' ↦ by
            have hmem := hC ⟨Fin.cons (t : AddCircle (1 : ℝ)) θ', mem_univ _, rfl⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
          (integrable_const _)
          (Eventually.of_forall fun θ' ↦ hcomp.comp (continuous_id.prodMk continuous_const))
      refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((hcont_t r₁).intervalIntegrable (μ := volume) 0 1)
        ((hcont_t r_mid).intervalIntegrable (μ := volume) 0 1) fun t _ ↦ ?_
      have hP_t : Differentiable ℂ fun z' : Fin d → ℂ ↦
          P (Fin.cons ((r₁ 0 : ℂ) * AddCircle.fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ)))
            z') :=
        hP.comp (differentiable_finCons_right _)
      have hih := ih hP_t (fun j ↦ hr0 j.succ) (fun j ↦ hr j.succ)
      rw [polydiscRadialMean_def, polydiscRadialMean_def] at hih
      simpa only [polydiscRadialPoint_cons, r₁', r₂', r_mid, Fin.cons_zero, Fin.cons_succ]
        using hih
    have hstep2 : polydiscRadialMean p P r_mid ≤ polydiscRadialMean p P r₂ := by
      rw [polydiscRadialMean_def, polydiscRadialMean_def,
        integral_polydiscTorusMeasure_succ_swap
          (integrable_of_continuous_polydiscTorus (hcont r_mid)),
        integral_polydiscTorusMeasure_succ_swap
          (integrable_of_continuous_polydiscTorus (hcont r₂))]
      have hcont_θ' : ∀ s : Fin (d + 1) → ℝ,
          Continuous fun θ' : Fin d → AddCircle (1 : ℝ) ↦
            ∫ t in (0 : ℝ)..1,
              ‖P (polydiscRadialPoint s (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p := fun s ↦ by
        have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        exact continuous_intervalIntegral_of_compact ((hcont s).comp continuous_finCons_torus_real)
      refine integral_mono
        (integrable_of_continuous_polydiscTorus (hcont_θ' r_mid))
        (integrable_of_continuous_polydiscTorus (hcont_θ' r₂)) fun θ' ↦ ?_
      let F : ℂ → Fin 1 → ℂ := fun w _ ↦
        P (Fin.cons w (polydiscRadialPoint r₂' θ'))
      have hF : ∀ m : Fin 1, Differentiable ℂ fun w ↦ F w m := fun _ ↦
        hP.comp (differentiable_finCons_left _)
      have h1D := HardyMaximal.integral_vecNorm_rpow_radial_mono hF hp0 hp2 (hr0 0) (hr 0)
      have hlhs : (∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (F ((r₁ 0 : ℂ) * HardyMaximal.unitCircle t)) ^ p) =
          ∫ t in (0 : ℝ)..1,
            ‖P (polydiscRadialPoint r_mid (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [vecNorm_finOne_eq, polydiscRadialPoint_cons, fourier_one_coe_eq_unitCircle]
          simp only [r_mid, r₂', Fin.cons_zero, Fin.cons_succ]
      have hrhs : (∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (F ((r₂ 0 : ℂ) * HardyMaximal.unitCircle t)) ^ p) =
          ∫ t in (0 : ℝ)..1,
            ‖P (polydiscRadialPoint r₂ (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [vecNorm_finOne_eq, polydiscRadialPoint_cons, fourier_one_coe_eq_unitCircle]
      rw [← hlhs, ← hrhs]
      exact h1D
    exact hstep1.trans hstep2

/-- Embed an entire function `P : (Fin d → ℂ) → ℂ` into `PolydiscHardy p d` (`0 < p ≤ 2`). -/
noncomputable def ofEntire (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp2 : p ≤ 2)
    (P : (Fin d → ℂ) → ℂ) (hP : Differentiable ℂ P) : PolydiscHardy p d :=
  mkOfDifferentiableOn P hP.differentiableOn
    ((satisfiesPolydiscHardyBound_iff p d P).mpr
      ⟨polydiscRadialMean p P (fun _ ↦ 1), fun _r hr ↦
        integral_entire_radial_mono hP Fact.out hp2 (fun i ↦ (hr i).1) (fun i ↦ (hr i).2.le)⟩)

@[simp]
theorem ofEntire_apply_of_mem (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp2 : p ≤ 2)
    (P : (Fin d → ℂ) → ℂ) (hP : Differentiable ℂ P) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    ofEntire p d hp2 P hP z = P z :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Exact boundary norm identity: `‖ofEntire p d hp2 P hP‖ ^ p = ∫ |P(e^{2πiθ})|^p dθ`. -/
theorem norm_ofEntire_rpow (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp2 : p ≤ 2)
    (P : (Fin d → ℂ) → ℂ) (hP : Differentiable ℂ P) :
    ‖ofEntire p d hp2 P hP‖ ^ p =
      ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d) := by
  have hp : 0 < p := Fact.out
  have hmean_eq : ∀ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) →
      polydiscRadialMean p (ofEntire p d hp2 P hP) r = polydiscRadialMean p P r := fun r hr ↦ by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    exact integral_congr_ae <| Eventually.of_forall fun θ ↦ by
      dsimp only
      rw [ofEntire_apply_of_mem p d hp2 P hP (polydiscRadialPoint_mem_unitPolydisc hr θ)]
  have hle : ‖ofEntire p d hp2 P hP‖ ^ p ≤
      ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d) := by
    have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    rw [norm_rpow_eq_iSup]
    refine ciSup_le fun r ↦ ?_
    rw [hmean_eq r.val r.property]
    have hunit : ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d) =
        polydiscRadialMean p P (fun _ ↦ 1) := by
      rw [polydiscRadialMean_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only; rw [polydiscUnitPoint_def])
    rw [hunit]
    exact integral_entire_radial_mono hP hp hp2
      (fun i ↦ (r.property i).1) (fun i ↦ (r.property i).2.le)
  have hge : ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d) ≤
      ‖ofEntire p d hp2 P hP‖ ^ p := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hcont_joint : Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
        ‖P (polydiscRadialPoint (fun _ ↦ q.1) q.2)‖ ^ p := by
      have hmap : Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
          polydiscRadialPoint (fun _ ↦ q.1) q.2 :=
        continuous_pi fun i ↦ by
          simp_rw [polydiscRadialPoint_apply]
          exact (Complex.continuous_ofReal.comp continuous_fst).mul
            ((AddCircle.fourier (T := 1) (1 : ℤ)).continuous.comp
              ((continuous_apply i).comp continuous_snd))
      exact ((hP.continuous.comp hmap).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Fin d → AddCircle (1 : ℝ)))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨C, hC⟩ := (hcp.image hcont_joint.norm).isBounded.subset_closedBall 0
    have htend : Tendsto (fun t : ℝ ↦ polydiscRadialMean p P (fun _ ↦ t))
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d))) := by
      simp_rw [polydiscRadialMean_def]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
        (integrable_const C) ?_
      · refine Eventually.of_forall fun t ↦ ?_
        exact (hcont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        refine Eventually.of_forall fun θ ↦ ?_
        have hmem := hC ⟨(t, θ), ⟨⟨ht.1.le, ht.2.le⟩, mem_univ θ⟩, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      · refine Eventually.of_forall fun θ ↦ ?_
        have hct := (hcont_joint.comp
          (continuous_id.prodMk (continuous_const (y := θ)))).tendsto (1 : ℝ)
        rw [polydiscUnitPoint_def]
        exact hct.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hr : ∀ _ : Fin d, t ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨ht.1.le, ht.2⟩
    rw [← hmean_eq (fun _ ↦ t) hr]
    exact polydiscRadialMean_le_norm_rpow (ofEntire p d hp2 P hP) hr
  exact le_antisymm hle hge

/-- Multidimensional interior Poisson pointwise bound for entire functions (`0 < p ≤ 2`). -/
theorem norm_entire_rpow_le_poisson {d : ℕ} {P : (Fin d → ℂ) → ℂ} (hP : Differentiable ℂ P)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    ‖P z‖ ^ p ≤
      (∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖)) *
        ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d) := by
  induction d with
  | zero =>
    rw [Fintype.prod_empty, one_mul, integral_polydiscTorusMeasure_zero,
      Subsingleton.elim (polydiscUnitPoint 0) z]
  | succ d ih =>
    let z' : Fin d → ℂ := fun j ↦ z j.succ
    have hz' : z' ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun j ↦
      mem_unitPolydisc_iff.mp hz j.succ
    have hz0 : ‖z 0‖ < 1 := mem_unitPolydisc_iff.mp hz 0
    let F : ℂ → Fin 1 → ℂ := fun w _ ↦ P (Fin.cons w z')
    have hF : ∀ m : Fin 1, Differentiable ℂ fun w ↦ F w m := fun _ ↦
      hP.comp (differentiable_finCons_left z')
    have h1D := HardyMaximal.vecNorm_rpow_le_poisson_mul_integral hF hp0 hp2 hz0
    have hFz : HardyMaximal.vecNorm (F (z 0)) ^ p = ‖P z‖ ^ p := by
      rw [vecNorm_finOne_eq]; congr 3; funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hFz] at h1D
    have hfac0_nn : 0 ≤ (1 + ‖z 0‖) / (1 - ‖z 0‖) :=
      div_nonneg (by positivity) (sub_pos.mpr hz0).le
    have hcont_L : Continuous fun t : ℝ ↦
        HardyMaximal.vecNorm (F (HardyMaximal.unitCircle t)) ^ p :=
      ((HardyMaximal.continuous_vecNorm fun m ↦ (hF m).continuous).comp
        HardyMaximal.continuous_unitCircle).rpow_const fun _ ↦ Or.inr hp0.le
    have hcont_P : Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        ‖P (polydiscUnitPoint θ)‖ ^ p :=
      ((hP.continuous.comp (continuous_polydiscUnitPoint (d + 1))).norm).rpow_const
        fun _ ↦ Or.inr hp0.le
    have hcont_inner : Continuous fun t : ℝ ↦
        ∫ θ', ‖P (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p
          ∂(polydiscTorusMeasure d) := by
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hcomp : Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖P (polydiscUnitPoint (Fin.cons (q.1 : AddCircle (1 : ℝ)) q.2))‖ ^ p :=
        hcont_P.comp continuous_finCons_real_torus
      obtain ⟨C, hC⟩ := (isCompact_univ.image hcont_P.norm).isBounded.subset_closedBall 0
      exact continuous_of_dominated (bound := fun _ ↦ C)
        (fun t ↦ (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun t ↦ Eventually.of_forall fun θ' ↦ by
          have hmem := hC ⟨Fin.cons (t : AddCircle (1 : ℝ)) θ', mem_univ _, rfl⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
        (integrable_const C)
        (Eventually.of_forall fun θ' ↦ hcomp.comp (continuous_id.prodMk continuous_const))
    have hpt : ∀ t : ℝ, HardyMaximal.vecNorm (F (HardyMaximal.unitCircle t)) ^ p ≤
        (∏ j : Fin d, (1 + ‖z j.succ‖) / (1 - ‖z j.succ‖)) *
          ∫ θ', ‖P (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p
            ∂(polydiscTorusMeasure d) := fun t ↦ by
      rw [vecNorm_finOne_eq]
      have hPt : Differentiable ℂ fun w' : Fin d → ℂ ↦
          P (Fin.cons (HardyMaximal.unitCircle t) w') :=
        hP.comp (differentiable_finCons_right _)
      have hih := ih hPt hz'
      refine hih.trans_eq ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
      dsimp only
      rw [polydiscUnitPoint_cons, fourier_one_coe_eq_unitCircle]
    have hint_le : ∫ t in (0 : ℝ)..1,
          HardyMaximal.vecNorm (F (HardyMaximal.unitCircle t)) ^ p ≤
        (∏ j : Fin d, (1 + ‖z j.succ‖) / (1 - ‖z j.succ‖)) *
          ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure (d + 1)) := by
      rw [integral_polydiscTorusMeasure_succ (integrable_of_continuous_polydiscTorus hcont_P),
        ← intervalIntegral.integral_const_mul]
      have hcont_rhs : Continuous fun t : ℝ ↦
          (∏ j : Fin d, (1 + ‖z j.succ‖) / (1 - ‖z j.succ‖)) *
            ∫ θ', ‖P (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ'))‖ ^ p
              ∂(polydiscTorusMeasure d) := continuous_const.mul hcont_inner
      exact intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (hcont_L.intervalIntegrable (μ := volume) 0 1)
        (hcont_rhs.intervalIntegrable (μ := volume) 0 1) fun t _ ↦ hpt t
    calc ‖P z‖ ^ p
        ≤ ((1 + ‖z 0‖) / (1 - ‖z 0‖)) *
            ∫ t in (0 : ℝ)..1, HardyMaximal.vecNorm (F (HardyMaximal.unitCircle t)) ^ p := h1D
      _ ≤ ((1 + ‖z 0‖) / (1 - ‖z 0‖)) *
            ((∏ j : Fin d, (1 + ‖z j.succ‖) / (1 - ‖z j.succ‖)) *
              ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure (d + 1))) :=
          mul_le_mul_of_nonneg_left hint_le hfac0_nn
      _ = (∏ i : Fin (d + 1), (1 + ‖z i‖) / (1 - ‖z i‖)) *
            ∫ θ, ‖P (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure (d + 1)) := by
          rw [Fin.prod_univ_succ, mul_assoc]

/-! ### Section 3: Multidimensional tensor wavelets & Hilbert-valued synthesis/analysis -/

/-- The $d$-dimensional tensor-product analytic wavelet polynomial
$\psi_R(z) = \prod_{i=1}^d \psi_{R_i}(z_i)$ of decay order `N`. -/
noncomputable def tensorWaveletPoly (N : ℕ) {d : ℕ} (R : DyadicRect d) (z : Fin d → ℂ) : ℂ :=
  ∏ i : Fin d, WaveletDecay.waveletPoly N (R i) (z i)

theorem tensorWaveletPoly_def (N : ℕ) {d : ℕ} (R : DyadicRect d) (z : Fin d → ℂ) :
    tensorWaveletPoly N R z = ∏ i : Fin d, WaveletDecay.waveletPoly N (R i) (z i) := by rfl

theorem differentiable_tensorWaveletPoly (N : ℕ) {d : ℕ} (R : DyadicRect d) :
    Differentiable ℂ (tensorWaveletPoly N R) := by
  have hfun : tensorWaveletPoly N R =
      fun z ↦ ∏ i ∈ (univ : Finset (Fin d)), WaveletDecay.waveletPoly N (R i) (z i) :=
    funext fun z ↦ tensorWaveletPoly_def N R z
  rw [hfun]
  have haux : ∀ s : Finset (Fin d),
      Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i ∈ s, WaveletDecay.waveletPoly N (R i) (z i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact ((WaveletDecay.differentiable_waveletPoly N (R i)).comp (differentiable_apply i)).mul ih
  exact haux univ

theorem continuous_tensorWaveletPoly (N : ℕ) {d : ℕ} (R : DyadicRect d) :
    Continuous (tensorWaveletPoly N R) :=
  (differentiable_tensorWaveletPoly N R).continuous

theorem tensorWaveletPoly_zero (N : ℕ) (R : DyadicRect 0) (z : Fin 0 → ℂ) :
    tensorWaveletPoly N R z = 1 := by
  rw [tensorWaveletPoly_def, Fintype.prod_empty]

theorem tensorWaveletPoly_cons (N : ℕ) {d : ℕ} (I : DyadicInterval) (R' : DyadicRect d)
    (w : ℂ) (z' : Fin d → ℂ) :
    tensorWaveletPoly N (Fin.cons I R') (Fin.cons w z') =
      WaveletDecay.waveletPoly N I w * tensorWaveletPoly N R' z' := by
  rw [tensorWaveletPoly_def, tensorWaveletPoly_def, Fin.prod_univ_succ]
  simp

/-- Discrete $d$-dimensional Hilbert-valued dyadic square function at grid point `x`. -/
noncomputable def dyadicSqMD {d M L : ℕ} (F : Finset (DyadicRect d))
    (c : DyadicRect d → Fin M → ℂ) (x : Fin d → Fin (2 ^ L)) : ℝ :=
  ∑ R ∈ F, if R.memGrid x then HardyMaximal.vecNorm (c R) ^ 2 / R.vol else 0

theorem dyadicSqMD_def {d M L : ℕ} (F : Finset (DyadicRect d))
    (c : DyadicRect d → Fin M → ℂ) (x : Fin d → Fin (2 ^ L)) :
    dyadicSqMD F c x =
      ∑ R ∈ F, if R.memGrid x then HardyMaximal.vecNorm (c R) ^ 2 / R.vol else 0 := by rfl

theorem dyadicSqMD_nonneg {d M L : ℕ} (F : Finset (DyadicRect d))
    (c : DyadicRect d → Fin M → ℂ) (x : Fin d → Fin (2 ^ L)) :
    0 ≤ dyadicSqMD F c x := by
  rw [dyadicSqMD_def]
  exact Finset.sum_nonneg fun R _ ↦ by
    split_ifs
    · exact div_nonneg (sq_nonneg _) R.vol_nonneg
    · exact le_rfl

private lemma memGrid_finCons_iff {d L : ℕ} (I : DyadicInterval) (R' : DyadicRect d)
    (x₀ : Fin (2 ^ L)) (x' : Fin d → Fin (2 ^ L)) :
    DyadicRect.memGrid (Fin.cons I R') (Fin.cons x₀ x') ↔
      I.memGrid x₀ ∧ R'.memGrid x' := by
  constructor
  · intro h; exact ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩
  · rintro ⟨h0, h'⟩ i; refine Fin.cases (by simpa using h0) (fun j ↦ by simpa using h' j) i

private lemma vol_finCons {d : ℕ} (I : DyadicInterval) (R' : DyadicRect d) :
    DyadicRect.vol (Fin.cons I R') = I.len * R'.vol := by
  rw [DyadicRect.vol_def, DyadicRect.vol_def, Fin.prod_univ_succ]; simp

private lemma tensorSum_split {d M : ℕ} (N : ℕ) (F : Finset (DyadicRect (d + 1)))
    (c : DyadicRect (d + 1) → Fin M → ℂ) (w : ℂ) (z' : Fin d → ℂ) :
    let F₀ : Finset DyadicInterval := F.image fun R ↦ R 0
    let F' : Finset (DyadicRect d) := F.image fun R ↦ fun j ↦ R j.succ
    let cExt : DyadicInterval → DyadicRect d → Fin M → ℂ := fun I R' ↦
      by classical exact if Fin.cons I R' ∈ F then c (Fin.cons I R') else 0
    (∑ R ∈ F, tensorWaveletPoly N R (Fin.cons w z') • c R) =
      ∑ I ∈ F₀, WaveletDecay.waveletPoly N I w •
        ∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I R' := by
  classical
  intro F₀ F' cExt
  have hprod_sum :
      (∑ I ∈ F₀, WaveletDecay.waveletPoly N I w •
          ∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I R') =
        ∑ p ∈ F₀ ×ˢ F',
          tensorWaveletPoly N (Fin.cons p.1 p.2) (Fin.cons w z') • cExt p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun R' _ ↦ ?_
    rw [tensorWaveletPoly_cons, smul_smul]
  rw [hprod_sum]
  let g : DyadicRect (d + 1) → DyadicInterval × DyadicRect d := fun R ↦ (R 0, fun j ↦ R j.succ)
  have hg_inj : ∀ R₁ R₂ : DyadicRect (d + 1), g R₁ = g R₂ → R₁ = R₂ := by
    intro R₁ R₂ h; funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) j
  have hsub : F.image g ⊆ F₀ ×ˢ F' := by
    intro p hp
    rcases mem_image.mp hp with ⟨R, hR, rfl⟩
    exact mem_product.mpr ⟨mem_image.mpr ⟨R, hR, rfl⟩, mem_image.mpr ⟨R, hR, rfl⟩⟩
  have hzero : ∀ p ∈ F₀ ×ˢ F', p ∉ F.image g →
      tensorWaveletPoly N (Fin.cons p.1 p.2) (Fin.cons w z') • cExt p.1 p.2 = 0 := by
    intro p _ hp
    have hnot : Fin.cons p.1 p.2 ∉ F := fun hmem ↦ hp (mem_image.mpr ⟨Fin.cons p.1 p.2, hmem,
      Prod.ext (by simp [g]) (funext fun j ↦ by simp [g])⟩)
    simp [cExt, hnot]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun R₁ _ R₂ _ h ↦ hg_inj R₁ R₂ h)]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hcons : Fin.cons (R 0) (fun j : Fin d ↦ R j.succ) = R :=
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  simp [g, cExt, hcons, hR]

private lemma dyadicSq1D_eq_vecNorm_sq {d M L : ℕ} (N : ℕ)
    (F₀ : Finset DyadicInterval) (F' : Finset (DyadicRect d))
    (cExt : DyadicInterval → DyadicRect d → Fin M → ℂ) (x₀ : Fin (2 ^ L))
    (z' : Fin d → ℂ) :
    let F₀x := F₀.filter fun I ↦ I.memGrid x₀
    let M' : ℕ := Fintype.card (F₀x × Fin M)
    let e : (F₀x × Fin M) ≃ Fin M' := Fintype.equivFin (F₀x × Fin M)
    let dCoeff : DyadicRect d → Fin M' → ℂ := fun R' k ↦
      ((Real.sqrt (e.symm k).1.val.len)⁻¹ : ℂ) * cExt (e.symm k).1.val R' (e.symm k).2
    HardySynthesis.dyadicSq1D F₀
        (fun I ↦ ∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I R') x₀ =
      HardyMaximal.vecNorm (∑ R' ∈ F', tensorWaveletPoly N R' z' • dCoeff R') ^ 2 := by
  intro F₀x M' e dCoeff
  rw [HardySynthesis.dyadicSq1D_def, HardyMaximal.vecNorm_sq]
  rw [← Fintype.sum_equiv e (fun p ↦ ‖(∑ R' ∈ F', tensorWaveletPoly N R' z' • dCoeff R') (e p)‖ ^ 2)
    (fun k ↦ ‖(∑ R' ∈ F', tensorWaveletPoly N R' z' • dCoeff R') k‖ ^ 2) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have hlhs : (∑ I ∈ F₀, if I.memGrid x₀ then
        HardyMaximal.vecNorm (∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I R') ^ 2 * I.len⁻¹
      else 0) =
      ∑ I ∈ F₀x,
        HardyMaximal.vecNorm (∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I R') ^ 2 / I.len := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ by rw [div_eq_mul_inv]
  rw [hlhs, ← Finset.sum_attach (s := F₀x) (f := fun I ↦
    HardyMaximal.vecNorm (∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I R') ^ 2 / I.len)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [HardyMaximal.vecNorm_sq, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hval : (∑ R' ∈ F', tensorWaveletPoly N R' z' • dCoeff R') (e (I, m)) =
      ((Real.sqrt I.val.len)⁻¹ : ℂ) *
        (∑ R' ∈ F', tensorWaveletPoly N R' z' • cExt I.val R') m := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dCoeff, Equiv.symm_apply_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun R' _ ↦ by ring
  rw [hval, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt I.val.len_nonneg, inv_mul_eq_div]

private lemma dyadicSqMD_cons_eq {d M L : ℕ} (F : Finset (DyadicRect (d + 1)))
    (c : DyadicRect (d + 1) → Fin M → ℂ) (x₀ : Fin (2 ^ L)) (x' : Fin d → Fin (2 ^ L)) :
    let F₀ : Finset DyadicInterval := F.image fun R ↦ R 0
    let F' : Finset (DyadicRect d) := F.image fun R ↦ fun j ↦ R j.succ
    let cExt : DyadicInterval → DyadicRect d → Fin M → ℂ := fun I R' ↦
      by classical exact if Fin.cons I R' ∈ F then c (Fin.cons I R') else 0
    let F₀x := F₀.filter fun I ↦ I.memGrid x₀
    let M' : ℕ := Fintype.card (F₀x × Fin M)
    let e : (F₀x × Fin M) ≃ Fin M' := Fintype.equivFin (F₀x × Fin M)
    let dCoeff : DyadicRect d → Fin M' → ℂ := fun R' k ↦
      ((Real.sqrt (e.symm k).1.val.len)⁻¹ : ℂ) * cExt (e.symm k).1.val R' (e.symm k).2
    dyadicSqMD F' dCoeff x' = dyadicSqMD F c (Fin.cons x₀ x') := by
  classical
  intro F₀ F' cExt F₀x M' e dCoeff
  rw [dyadicSqMD_def, dyadicSqMD_def]
  have hd_sq : ∀ R' : DyadicRect d,
      HardyMaximal.vecNorm (dCoeff R') ^ 2 =
        ∑ I ∈ F₀, if I.memGrid x₀ then HardyMaximal.vecNorm (cExt I R') ^ 2 / I.len else 0 := by
    intro R'
    rw [HardyMaximal.vecNorm_sq, ← Fintype.sum_equiv e
      (fun p ↦ ‖dCoeff R' (e p)‖ ^ 2) (fun k ↦ ‖dCoeff R' k‖ ^ 2) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hfilt : (∑ I ∈ F₀, if I.memGrid x₀ then
          HardyMaximal.vecNorm (cExt I R') ^ 2 / I.len else 0) =
        ∑ I ∈ F₀x, HardyMaximal.vecNorm (cExt I R') ^ 2 / I.len :=
      (Finset.sum_filter (s := F₀) (p := fun I ↦ I.memGrid x₀)
        (f := fun I ↦ HardyMaximal.vecNorm (cExt I R') ^ 2 / I.len)).symm
    rw [hfilt, ← Finset.sum_attach (s := F₀x)
      (f := fun I ↦ HardyMaximal.vecNorm (cExt I R') ^ 2 / I.len)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [HardyMaximal.vecNorm_sq, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [dCoeff, Equiv.symm_apply_apply]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt I.val.len_nonneg, inv_mul_eq_div]
  have hrew :
      (∑ R' ∈ F', if R'.memGrid x' then HardyMaximal.vecNorm (dCoeff R') ^ 2 / R'.vol else 0) =
      ∑ p ∈ F₀ ×ˢ F',
        if DyadicRect.memGrid (Fin.cons p.1 p.2) (Fin.cons x₀ x') then
          HardyMaximal.vecNorm (cExt p.1 p.2) ^ 2 / DyadicRect.vol (Fin.cons p.1 p.2)
        else 0 := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R' _ ↦ ?_
    rw [hd_sq R']
    by_cases hR' : R'.memGrid x'
    · rw [ite_eq_left hR', Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [memGrid_finCons_iff, vol_finCons]
      by_cases hI : I.memGrid x₀
      · simp only [hI, hR', and_self, ↓reduceIte, div_div]
      · simp [hI, hR']
    · rw [ite_eq_right hR']
      symm; refine Finset.sum_eq_zero fun I _ ↦ ?_
      simp [memGrid_finCons_iff, hR']
  rw [hrew]
  let g : DyadicRect (d + 1) → DyadicInterval × DyadicRect d := fun R ↦ (R 0, fun j ↦ R j.succ)
  have hg_inj : ∀ R₁ R₂ : DyadicRect (d + 1), g R₁ = g R₂ → R₁ = R₂ := by
    intro R₁ R₂ h; funext i
    refine Fin.cases (congrArg Prod.fst h) (fun j ↦ congrFun (congrArg Prod.snd h) j) i
  have hsub : F.image g ⊆ F₀ ×ˢ F' := by
    intro p hp
    rcases mem_image.mp hp with ⟨R, hR, rfl⟩
    exact mem_product.mpr ⟨mem_image.mpr ⟨R, hR, rfl⟩, mem_image.mpr ⟨R, hR, rfl⟩⟩
  have hzero : ∀ p ∈ F₀ ×ˢ F', p ∉ F.image g →
      (if DyadicRect.memGrid (Fin.cons p.1 p.2) (Fin.cons x₀ x') then
        HardyMaximal.vecNorm (cExt p.1 p.2) ^ 2 / DyadicRect.vol (Fin.cons p.1 p.2)
      else 0) = 0 := by
    intro p _ hp
    have hnot : Fin.cons p.1 p.2 ∉ F := fun hmem ↦ hp (mem_image.mpr ⟨Fin.cons p.1 p.2, hmem,
      Prod.ext (by simp [g]) (funext fun j ↦ by simp [g])⟩)
    simp [cExt, hnot]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun R₁ _ R₂ _ h ↦ hg_inj R₁ R₂ h)]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hcons : Fin.cons (R 0) (fun j : Fin d ↦ R j.succ) = R :=
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  simp [g, cExt, hcons, hR]

private lemma sum_grid_succ {d L : ℕ} (f : (Fin (d + 1) → Fin (2 ^ L)) → ℝ) :
    (∑ x : Fin (d + 1) → Fin (2 ^ L), f x) =
      ∑ x₀ : Fin (2 ^ L), ∑ x' : Fin d → Fin (2 ^ L), f (Fin.cons x₀ x') := by
  let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin (2 ^ L))
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

private lemma continuous_vecNorm_tensorSum {d M : ℕ} (N : ℕ) (F : Finset (DyadicRect d))
    (c : DyadicRect d → Fin M → ℂ) {p : ℝ} (hp0 : 0 < p) :
    Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
      HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) ^ p := by
  refine (HardyMaximal.continuous_vecNorm fun m ↦ ?_).rpow_const fun _ ↦ Or.inr hp0.le
  have hrew : (fun θ : Fin d → AddCircle (1 : ℝ) ↦
        (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) m) =
      fun θ ↦ ∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) * c R m := by
    ext θ; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrew]
  exact continuous_finsetSum _ fun R _ ↦
    ((continuous_tensorWaveletPoly N R).comp (continuous_polydiscUnitPoint d)).mul continuous_const

/-- **$d$-Dimensional Hilbert-Valued Analytic Wavelet Synthesis Inequality** (`0 < p < 1`). -/
theorem exists_wavelet_synthesis_MD {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M L : ℕ) (F : Finset (DyadicRect d)),
      (∀ R ∈ F, ∀ i : Fin d, (R i).level ≤ L) →
      ∀ (c : DyadicRect d → Fin M → ℂ),
        ∫ θ, HardyMaximal.vecNorm
            (∑ R ∈ F, tensorWaveletPoly (HardySynthesis.waveletOrder p) R
              (polydiscUnitPoint θ) • c R) ^ p ∂(polydiscTorusMeasure d) ≤
          C * (((2 : ℝ) ^ L) ^ d)⁻¹ *
            ∑ x : Fin d → Fin (2 ^ L), (dyadicSqMD F c x) ^ (p / 2) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := HardySynthesis.exists_wavelet_synthesis_1D hp0 hp1
  set N : ℕ := HardySynthesis.waveletOrder p
  refine ⟨C1 ^ d, pow_pos hC1_pos d, ?_⟩
  induction d with
  | zero =>
    intro M L F _ c
    rw [pow_zero, pow_zero, inv_one, mul_one, one_mul, integral_polydiscTorusMeasure_zero,
      Fintype.sum_unique]
    have hF_sub : F ⊆ {default} := fun R _ ↦ by
      rw [Finset.mem_singleton]; exact Subsingleton.elim R default
    rcases F.eq_empty_or_nonempty with rfl | ⟨R₀, hR₀⟩
    · simp [dyadicSqMD_def, HardyMaximal.vecNorm_zero,
        Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne']
    · have hFeq : F = {R₀} := by
        ext R; constructor
        · intro _; exact Finset.mem_singleton.mpr (Subsingleton.elim R R₀)
        · intro h; rwa [Finset.mem_singleton.mp h]
      rw [hFeq, Finset.sum_singleton, tensorWaveletPoly_zero, one_smul]
      have hsq : ∀ x : Fin 0 → Fin (2 ^ L),
          dyadicSqMD {R₀} c x = HardyMaximal.vecNorm (c R₀) ^ 2 := fun x ↦ by
        rw [dyadicSqMD_def, Finset.sum_singleton]
        have hmem : R₀.memGrid x := fun i ↦ Fin.elim0 i
        have hvol : R₀.vol = 1 := by rw [DyadicRect.vol_def, Fintype.prod_empty]
        rw [ite_eq_left hmem, hvol, div_one]
      rw [hsq, ← Real.rpow_natCast (HardyMaximal.vecNorm (c R₀)) 2,
        ← Real.rpow_mul (HardyMaximal.vecNorm_nonneg _), Nat.cast_ofNat,
        mul_div_cancel₀ p two_ne_zero]
  | succ d ih =>
    classical
    intro M L F hFL c
    let F₀ : Finset DyadicInterval := F.image fun R ↦ R 0
    let F' : Finset (DyadicRect d) := F.image fun R ↦ fun j ↦ R j.succ
    let cExt : DyadicInterval → DyadicRect d → Fin M → ℂ := fun I R' ↦
      if Fin.cons I R' ∈ F then c (Fin.cons I R') else 0
    have hF₀L : ∀ I ∈ F₀, I.level ≤ L := by
      intro I hI; rcases mem_image.mp hI with ⟨R, hR, rfl⟩; exact hFL R hR 0
    have hF'L : ∀ R' ∈ F', ∀ j : Fin d, (R' j).level ≤ L := by
      intro R' hR' j; rcases mem_image.mp hR' with ⟨R, hR, rfl⟩; exact hFL R hR j.succ
    have hcont_tot := continuous_vecNorm_tensorSum N F c hp0
    rw [integral_polydiscTorusMeasure_succ_swap (integrable_of_continuous_polydiscTorus hcont_tot)]
    let Cθ : (Fin d → AddCircle (1 : ℝ)) → DyadicInterval → Fin M → ℂ := fun θ' I ↦
      ∑ R' ∈ F', tensorWaveletPoly N R' (polydiscUnitPoint θ') • cExt I R'
    have h1D_pt : ∀ θ' : Fin d → AddCircle (1 : ℝ),
        (∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R
              (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ')) • c R) ^ p) ≤
          C1 * (((2 : ℝ) ^ L)⁻¹ *
            ∑ x₀ : Fin (2 ^ L), (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)) := fun θ' ↦ by
      have hrew : (∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R
              (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ')) • c R) ^ p) =
          ∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (∑ I ∈ F₀,
              WaveletDecay.waveletPoly N I (HardyMaximal.unitCircle t) • Cθ θ' I) ^ p :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [polydiscUnitPoint_cons, fourier_one_coe_eq_unitCircle]
          congr 2; exact tensorSum_split N F c (HardyMaximal.unitCircle t) (polydiscUnitPoint θ')
      rw [hrew]
      exact hC1 M L F₀ hF₀L (Cθ θ')
    have hcont_lhs : Continuous fun θ' : Fin d → AddCircle (1 : ℝ) ↦
        ∫ t in (0 : ℝ)..1, HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R
          (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ')) • c R) ^ p := by
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      exact continuous_intervalIntegral_of_compact (hcont_tot.comp continuous_finCons_torus_real)
    have hcont_sq : ∀ x₀ : Fin (2 ^ L), Continuous fun θ' : Fin d → AddCircle (1 : ℝ) ↦
        (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2) := fun x₀ ↦ by
      let F₀x := F₀.filter fun I ↦ I.memGrid x₀
      let M' := Fintype.card (F₀x × Fin M)
      let e := Fintype.equivFin (F₀x × Fin M)
      let dCoeff : DyadicRect d → Fin M' → ℂ := fun R' k ↦
        ((Real.sqrt (e.symm k).1.val.len)⁻¹ : ℂ) * cExt (e.symm k).1.val R' (e.symm k).2
      have hfun : (fun θ' ↦ (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)) =
          fun θ' ↦ HardyMaximal.vecNorm
            (∑ R' ∈ F', tensorWaveletPoly N R' (polydiscUnitPoint θ') • dCoeff R') ^ p := by
        ext θ'
        rw [dyadicSq1D_eq_vecNorm_sq N F₀ F' cExt x₀ (polydiscUnitPoint θ'),
          ← Real.rpow_natCast (HardyMaximal.vecNorm _) 2,
          ← Real.rpow_mul (HardyMaximal.vecNorm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ p two_ne_zero]
      rw [hfun]
      exact continuous_vecNorm_tensorSum N F' dCoeff hp0
    have hstep1 : (∫ θ', (∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R
              (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ')) • c R) ^ p)
            ∂(polydiscTorusMeasure d)) ≤
        C1 * (((2 : ℝ) ^ L)⁻¹ * ∑ x₀ : Fin (2 ^ L),
          ∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
            ∂(polydiscTorusMeasure d)) := by
      have hint_rhs : Integrable (fun θ' ↦ C1 * (((2 : ℝ) ^ L)⁻¹ *
          ∑ x₀ : Fin (2 ^ L), (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)))
          (polydiscTorusMeasure d) :=
        integrable_of_continuous_polydiscTorus
          (continuous_const.mul
            (continuous_const.mul (continuous_finsetSum _ fun x₀ _ ↦ hcont_sq x₀)))
      have hmono := integral_mono (integrable_of_continuous_polydiscTorus hcont_lhs) hint_rhs h1D_pt
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun x₀ _ ↦
          integrable_of_continuous_polydiscTorus (hcont_sq x₀)] at hmono
      exact hmono
    have hstep2 : ∀ x₀ : Fin (2 ^ L),
        (∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
            ∂(polydiscTorusMeasure d)) ≤
          C1 ^ d * (((2 : ℝ) ^ L) ^ d)⁻¹ *
            ∑ x' : Fin d → Fin (2 ^ L), (dyadicSqMD F c (Fin.cons x₀ x')) ^ (p / 2) := fun x₀ ↦ by
      let F₀x := F₀.filter fun I ↦ I.memGrid x₀
      let M' := Fintype.card (F₀x × Fin M)
      let e := Fintype.equivFin (F₀x × Fin M)
      let dCoeff : DyadicRect d → Fin M' → ℂ := fun R' k ↦
        ((Real.sqrt (e.symm k).1.val.len)⁻¹ : ℂ) * cExt (e.symm k).1.val R' (e.symm k).2
      have hrew_l : (∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
            ∂(polydiscTorusMeasure d)) =
          ∫ θ', HardyMaximal.vecNorm
            (∑ R' ∈ F', tensorWaveletPoly N R' (polydiscUnitPoint θ') • dCoeff R') ^ p
            ∂(polydiscTorusMeasure d) :=
        integral_congr_ae (Eventually.of_forall fun θ' ↦ by
          dsimp only
          rw [dyadicSq1D_eq_vecNorm_sq N F₀ F' cExt x₀ (polydiscUnitPoint θ'),
            ← Real.rpow_natCast (HardyMaximal.vecNorm _) 2,
            ← Real.rpow_mul (HardyMaximal.vecNorm_nonneg _), Nat.cast_ofNat,
            mul_div_cancel₀ p two_ne_zero])
      rw [hrew_l]
      have hih := ih M' L F' hF'L dCoeff
      refine hih.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun x' _ ↦ by
        rw [dyadicSqMD_cons_eq F c x₀ x']
    calc (∫ θ', (∫ t in (0 : ℝ)..1,
            HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R
              (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ')) • c R) ^ p)
            ∂(polydiscTorusMeasure d))
        ≤ C1 * (((2 : ℝ) ^ L)⁻¹ * ∑ x₀ : Fin (2 ^ L),
            ∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
              ∂(polydiscTorusMeasure d)) := hstep1
      _ ≤ C1 * (((2 : ℝ) ^ L)⁻¹ * ∑ x₀ : Fin (2 ^ L),
            (C1 ^ d * (((2 : ℝ) ^ L) ^ d)⁻¹ *
              ∑ x' : Fin d → Fin (2 ^ L), (dyadicSqMD F c (Fin.cons x₀ x')) ^ (p / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₀ _ ↦ hstep2 x₀) (by positivity))
            hC1_pos.le
      _ = C1 ^ (d + 1) * (((2 : ℝ) ^ L) ^ (d + 1))⁻¹ *
            ∑ x : Fin (d + 1) → Fin (2 ^ L), (dyadicSqMD F c x) ^ (p / 2) := by
          rw [← Finset.mul_sum, sum_grid_succ, pow_succ, pow_succ, mul_inv]; ring

/-- **$d$-Dimensional Hilbert-Valued Analytic Wavelet Analysis Inequality** (`0 < p < 1`). -/
theorem exists_wavelet_analysis_MD {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M L : ℕ) (F : Finset (DyadicRect d)),
      (∀ R ∈ F, ∀ i : Fin d, (R i).level ≤ L) →
      ∀ (c : DyadicRect d → Fin M → ℂ),
        (((2 : ℝ) ^ L) ^ d)⁻¹ *
            ∑ x : Fin d → Fin (2 ^ L), (dyadicSqMD F c x) ^ (p / 2) ≤
          C * ∫ θ, HardyMaximal.vecNorm
            (∑ R ∈ F, tensorWaveletPoly (HardySynthesis.waveletOrder p) R
              (polydiscUnitPoint θ) • c R) ^ p ∂(polydiscTorusMeasure d) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := HardyAnalysis.exists_wavelet_analysis_1D hp0 hp1
  set N : ℕ := HardySynthesis.waveletOrder p
  refine ⟨C1 ^ d, pow_pos hC1_pos d, ?_⟩
  induction d with
  | zero =>
    intro M L F _ c
    rw [pow_zero, pow_zero, inv_one, one_mul, one_mul, integral_polydiscTorusMeasure_zero,
      Fintype.sum_unique]
    rcases F.eq_empty_or_nonempty with rfl | ⟨R₀, hR₀⟩
    · simp [dyadicSqMD_def, HardyMaximal.vecNorm_zero,
        Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne']
    · have hFeq : F = {R₀} := by
        ext R; constructor
        · intro _; exact Finset.mem_singleton.mpr (Subsingleton.elim R R₀)
        · intro h; rwa [Finset.mem_singleton.mp h]
      rw [hFeq, Finset.sum_singleton, tensorWaveletPoly_zero, one_smul]
      have hsq : ∀ x : Fin 0 → Fin (2 ^ L),
          dyadicSqMD {R₀} c x = HardyMaximal.vecNorm (c R₀) ^ 2 := fun x ↦ by
        rw [dyadicSqMD_def, Finset.sum_singleton]
        have hmem : R₀.memGrid x := fun i ↦ Fin.elim0 i
        have hvol : R₀.vol = 1 := by rw [DyadicRect.vol_def, Fintype.prod_empty]
        rw [ite_eq_left hmem, hvol, div_one]
      rw [hsq, ← Real.rpow_natCast (HardyMaximal.vecNorm (c R₀)) 2,
        ← Real.rpow_mul (HardyMaximal.vecNorm_nonneg _), Nat.cast_ofNat,
        mul_div_cancel₀ p two_ne_zero]
  | succ d ih =>
    classical
    intro M L F hFL c
    let F₀ : Finset DyadicInterval := F.image fun R ↦ R 0
    let F' : Finset (DyadicRect d) := F.image fun R ↦ fun j ↦ R j.succ
    let cExt : DyadicInterval → DyadicRect d → Fin M → ℂ := fun I R' ↦
      if Fin.cons I R' ∈ F then c (Fin.cons I R') else 0
    have hF₀L : ∀ I ∈ F₀, I.level ≤ L := by
      intro I hI; rcases mem_image.mp hI with ⟨R, hR, rfl⟩; exact hFL R hR 0
    have hF'L : ∀ R' ∈ F', ∀ j : Fin d, (R' j).level ≤ L := by
      intro R' hR' j; rcases mem_image.mp hR' with ⟨R, hR, rfl⟩; exact hFL R hR j.succ
    let Cθ : (Fin d → AddCircle (1 : ℝ)) → DyadicInterval → Fin M → ℂ := fun θ' I ↦
      ∑ R' ∈ F', tensorWaveletPoly N R' (polydiscUnitPoint θ') • cExt I R'
    have hcont_tot := continuous_vecNorm_tensorSum N F c hp0
    have hcont_sq : ∀ x₀ : Fin (2 ^ L), Continuous fun θ' : Fin d → AddCircle (1 : ℝ) ↦
        (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2) := fun x₀ ↦ by
      let F₀x := F₀.filter fun I ↦ I.memGrid x₀
      let M' := Fintype.card (F₀x × Fin M)
      let e := Fintype.equivFin (F₀x × Fin M)
      let dCoeff : DyadicRect d → Fin M' → ℂ := fun R' k ↦
        ((Real.sqrt (e.symm k).1.val.len)⁻¹ : ℂ) * cExt (e.symm k).1.val R' (e.symm k).2
      have hfun : (fun θ' ↦ (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)) =
          fun θ' ↦ HardyMaximal.vecNorm
            (∑ R' ∈ F', tensorWaveletPoly N R' (polydiscUnitPoint θ') • dCoeff R') ^ p := by
        ext θ'
        rw [dyadicSq1D_eq_vecNorm_sq N F₀ F' cExt x₀ (polydiscUnitPoint θ'),
          ← Real.rpow_natCast (HardyMaximal.vecNorm _) 2,
          ← Real.rpow_mul (HardyMaximal.vecNorm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ p two_ne_zero]
      rw [hfun]
      exact continuous_vecNorm_tensorSum N F' dCoeff hp0
    have hcont_inner : Continuous fun θ' : Fin d → AddCircle (1 : ℝ) ↦
        ∫ t in (0 : ℝ)..1, HardyMaximal.vecNorm (∑ R ∈ F, tensorWaveletPoly N R
          (polydiscUnitPoint (Fin.cons (t : AddCircle (1 : ℝ)) θ')) • c R) ^ p := by
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      exact continuous_intervalIntegral_of_compact (hcont_tot.comp continuous_finCons_torus_real)
    have hstep1 : ∀ x₀ : Fin (2 ^ L),
        (((2 : ℝ) ^ L) ^ d)⁻¹ *
            ∑ x' : Fin d → Fin (2 ^ L), (dyadicSqMD F c (Fin.cons x₀ x')) ^ (p / 2) ≤
          C1 ^ d * ∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
            ∂(polydiscTorusMeasure d) := fun x₀ ↦ by
      let F₀x := F₀.filter fun I ↦ I.memGrid x₀
      let M' := Fintype.card (F₀x × Fin M)
      let e := Fintype.equivFin (F₀x × Fin M)
      let dCoeff : DyadicRect d → Fin M' → ℂ := fun R' k ↦
        ((Real.sqrt (e.symm k).1.val.len)⁻¹ : ℂ) * cExt (e.symm k).1.val R' (e.symm k).2
      have hih := ih M' L F' hF'L dCoeff
      have hlhs : (∑ x' : Fin d → Fin (2 ^ L), (dyadicSqMD F' dCoeff x') ^ (p / 2)) =
          ∑ x' : Fin d → Fin (2 ^ L), (dyadicSqMD F c (Fin.cons x₀ x')) ^ (p / 2) :=
        Finset.sum_congr rfl fun x' _ ↦ by rw [dyadicSqMD_cons_eq F c x₀ x']
      have hrhs : (∫ θ', HardyMaximal.vecNorm
            (∑ R' ∈ F', tensorWaveletPoly N R' (polydiscUnitPoint θ') • dCoeff R') ^ p
            ∂(polydiscTorusMeasure d)) =
          ∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
            ∂(polydiscTorusMeasure d) :=
        integral_congr_ae (Eventually.of_forall fun θ' ↦ by
          dsimp only
          rw [dyadicSq1D_eq_vecNorm_sq N F₀ F' cExt x₀ (polydiscUnitPoint θ'),
            ← Real.rpow_natCast (HardyMaximal.vecNorm _) 2,
            ← Real.rpow_mul (HardyMaximal.vecNorm_nonneg _), Nat.cast_ofNat,
            mul_div_cancel₀ p two_ne_zero])
      rw [hlhs, hrhs] at hih
      exact hih
    have hstep2 : (∫ θ', (((2 : ℝ) ^ L)⁻¹ *
            ∑ x₀ : Fin (2 ^ L), (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2))
            ∂(polydiscTorusMeasure d)) ≤
        C1 * ∫ θ, HardyMaximal.vecNorm
          (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) ^ p
          ∂(polydiscTorusMeasure (d + 1)) := by
      rw [integral_polydiscTorusMeasure_succ_swap
          (integrable_of_continuous_polydiscTorus hcont_tot),
        ← integral_const_mul]
      refine integral_mono
        (integrable_of_continuous_polydiscTorus
          (continuous_const.mul (continuous_finsetSum _ fun x₀ _ ↦ hcont_sq x₀)))
        (integrable_of_continuous_polydiscTorus (continuous_const.mul hcont_inner)) fun θ' ↦ ?_
      have h1D := hC1 M L F₀ hF₀L (Cθ θ')
      refine h1D.trans_eq ?_
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [polydiscUnitPoint_cons, fourier_one_coe_eq_unitCircle]
        congr 2; exact (tensorSum_split N F c (HardyMaximal.unitCircle t)
          (polydiscUnitPoint θ')).symm
    calc (((2 : ℝ) ^ L) ^ (d + 1))⁻¹ *
            ∑ x : Fin (d + 1) → Fin (2 ^ L), (dyadicSqMD F c x) ^ (p / 2)
        = ((2 : ℝ) ^ L)⁻¹ * ∑ x₀ : Fin (2 ^ L),
            ((((2 : ℝ) ^ L) ^ d)⁻¹ *
              ∑ x' : Fin d → Fin (2 ^ L), (dyadicSqMD F c (Fin.cons x₀ x')) ^ (p / 2)) := by
          rw [sum_grid_succ, pow_succ, mul_inv, ← Finset.mul_sum]; ring
      _ ≤ ((2 : ℝ) ^ L)⁻¹ * ∑ x₀ : Fin (2 ^ L),
            (C1 ^ d * ∫ θ', (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2)
              ∂(polydiscTorusMeasure d)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₀ _ ↦ hstep1 x₀) (by positivity)
      _ = C1 ^ d * ∫ θ', (((2 : ℝ) ^ L)⁻¹ *
            ∑ x₀ : Fin (2 ^ L), (HardySynthesis.dyadicSq1D F₀ (Cθ θ') x₀) ^ (p / 2))
            ∂(polydiscTorusMeasure d) := by
          rw [← Finset.mul_sum, integral_const_mul,
            integral_finsetSum _ fun x₀ _ ↦ integrable_of_continuous_polydiscTorus (hcont_sq x₀)]
          ring
      _ ≤ C1 ^ d * (C1 * ∫ θ, HardyMaximal.vecNorm
            (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) ^ p
            ∂(polydiscTorusMeasure (d + 1))) :=
          mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hC1_pos.le d)
      _ = C1 ^ (d + 1) * ∫ θ, HardyMaximal.vecNorm
            (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) ^ p
            ∂(polydiscTorusMeasure (d + 1)) := by rw [pow_succ]; ring

/-! ### Section 4: Normalized polydisc wavelets & exact `dyadicSquareNorm` equivalence -/

/-- The $H_p$-normalized tensor analytic wavelet
$u_R(z) = |R|^{1/2 - 1/p} \prod_{i=1}^d \psi_{R_i}(z_i)$ in `PolydiscHardy p d` (`0 < p < 1`). -/
noncomputable def polydiscWavelet (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R : DyadicRect d) : PolydiscHardy p d :=
  ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) •
    ofEntire p d (by linarith) (tensorWaveletPoly (HardySynthesis.waveletOrder p) R)
      (differentiable_tensorWaveletPoly (HardySynthesis.waveletOrder p) R)

theorem polydiscWavelet_def (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R : DyadicRect d) :
    polydiscWavelet p d hp1 R =
      ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) •
        ofEntire p d (by linarith) (tensorWaveletPoly (HardySynthesis.waveletOrder p) R)
          (differentiable_tensorWaveletPoly (HardySynthesis.waveletOrder p) R) := by rfl

theorem polydiscWavelet_apply_of_mem (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R : DyadicRect d) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    polydiscWavelet p d hp1 R z =
      ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
        tensorWaveletPoly (HardySynthesis.waveletOrder p) R z := by
  rw [polydiscWavelet_def, smul_apply, ofEntire_apply_of_mem _ _ _ _ _ hz]

private lemma sum_polydiscWavelet_eq_ofEntire {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp1 : p < 1)
    (F : Finset (DyadicRect d)) (a : DyadicRect d → ℂ) :
    let P : (Fin d → ℂ) → ℂ := fun z ↦
      ∑ R ∈ F, (a R * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ)) *
        tensorWaveletPoly (HardySynthesis.waveletOrder p) R z
    have hP : Differentiable ℂ P := by
      have haux : ∀ s : Finset (DyadicRect d),
          Differentiable ℂ fun z ↦
            ∑ R ∈ s, (a R * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ)) *
              tensorWaveletPoly (HardySynthesis.waveletOrder p) R z := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert R s hR ih =>
          simp_rw [Finset.sum_insert hR]
          exact ((differentiable_const _).mul (differentiable_tensorWaveletPoly _ R)).add ih
      exact haux F
    (∑ R ∈ F, a R • polydiscWavelet p d hp1 R) = ofEntire p d (by linarith) P hP := by
  intro P hP
  ext z hz
  rw [ofEntire_apply_of_mem _ _ _ _ _ hz]
  have hsum_apply : ∀ (s : Finset (DyadicRect d)) (g : DyadicRect d → PolydiscHardy p d),
      (∑ R ∈ s, g R) z = ∑ R ∈ s, g R z := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert R s hR ih => simp [Finset.sum_insert hR, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [smul_apply, polydiscWavelet_apply_of_mem p d hp1 R hz, mul_assoc]

/-- Two-sided $p$-th power dyadic square-function equivalence for finite linear combinations of
`polydiscWavelet p d hp1` (`0 < p < 1`). -/
theorem exists_polydiscWavelet_dyadicSquarePow_equiv (p : ℝ) (d : ℕ) [Fact (0 < p)]
    (hp1 : p < 1) :
    ∃ (c_p C_p : ℝ), 0 < c_p ∧ 0 < C_p ∧
      ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → ℂ),
        c_p * dyadicSquarePow p F (fun R ↦ ‖a R‖) ≤
          ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ^ p ∧
        ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ^ p ≤
          C_p * dyadicSquarePow p F (fun R ↦ ‖a R‖) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨C_syn, hCsyn_pos, hsyn⟩ := exists_wavelet_synthesis_MD hp0 hp1 d
  obtain ⟨C_ana, hCana_pos, hana⟩ := exists_wavelet_analysis_MD hp0 hp1 d
  refine ⟨C_ana⁻¹, C_syn, inv_pos.mpr hCana_pos, hCsyn_pos, fun F a ↦ ?_⟩
  set N : ℕ := HardySynthesis.waveletOrder p
  set L : ℕ := DyadicRect.maxLevel F
  have hFL : ∀ R ∈ F, ∀ i : Fin d, (R i).level ≤ L := fun R hR i ↦
    DyadicRect.level_le_maxLevel hR i
  let c : DyadicRect d → Fin 1 → ℂ := fun R _ ↦
    a R * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ)
  let P : (Fin d → ℂ) → ℂ := fun z ↦ ∑ R ∈ F, c R 0 * tensorWaveletPoly N R z
  have hP : Differentiable ℂ P := by
    have haux : ∀ s : Finset (DyadicRect d),
        Differentiable ℂ fun z ↦ ∑ R ∈ s, c R 0 * tensorWaveletPoly N R z := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert R s hR ih =>
        simp_rw [Finset.sum_insert hR]
        exact ((differentiable_const _).mul (differentiable_tensorWaveletPoly N R)).add ih
    exact haux F
  have hnorm_eq : ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ^ p =
      ∫ θ, HardyMaximal.vecNorm
        (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) ^ p
        ∂(polydiscTorusMeasure d) := by
    rw [sum_polydiscWavelet_eq_ofEntire hp1 F a, norm_ofEntire_rpow p d (by linarith) P hP]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hv : (∑ R ∈ F, tensorWaveletPoly N R (polydiscUnitPoint θ) • c R) =
        fun _ : Fin 1 ↦ P (polydiscUnitPoint θ) := by
      ext i; rw [Subsingleton.elim i 0]
      simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    dsimp only
    rw [hv, vecNorm_finOne_eq]
  have hsq_eq : ∀ x : Fin d → Fin (2 ^ L),
      dyadicSqMD F c x = dyadicSqAt p F (fun R ↦ ‖a R‖) L x := fun x ↦ by
    rw [dyadicSqMD_def, dyadicSqAt_def]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs
    · rw [vecNorm_finOne_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg R.vol_nonneg _), mul_pow,
        ← Real.rpow_natCast (R.vol ^ (1 / 2 - 1 / p)) 2,
        ← Real.rpow_mul R.vol_nonneg, Nat.cast_ofNat, mul_div_assoc]
      congr 1
      have hexp : (1 / 2 - 1 / p) * 2 = 1 - 2 / p := by ring
      rw [hexp, Real.rpow_sub R.vol_pos, Real.rpow_one, div_div, mul_comm,
        ← div_div, div_self R.vol_pos.ne', one_div, ← Real.rpow_neg R.vol_nonneg]
    · rfl
  have hpow_eq : (((2 : ℝ) ^ L) ^ d)⁻¹ *
        ∑ x : Fin d → Fin (2 ^ L), (dyadicSqMD F c x) ^ (p / 2) =
      dyadicSquarePow p F (fun R ↦ ‖a R‖) := by
    rw [dyadicSquarePow_eq_gridAvg p F (fun R ↦ ‖a R‖) le_rfl, dyadicGridAvg_def, ← pow_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hsq_eq x]
  rw [hnorm_eq, ← hpow_eq]
  constructor
  · have h1 := hana 1 L F hFL c
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCana_pos.le)
    rw [inv_mul_cancel_left₀ hCana_pos.ne'] at h2
    exact h2
  · exact (hsyn 1 L F hFL c).trans_eq (by ring)

/-- Exact two-sided `dyadicSquareNorm` equivalence for finite linear combinations of
`polydiscWavelet p d hp1` (`0 < p < 1`). -/
theorem exists_polydiscWavelet_dyadicSquareNorm_equiv (p : ℝ) (d : ℕ) [Fact (0 < p)]
    (hp1 : p < 1) :
    ∃ c_u > (0 : ℝ), ∃ C_u > (0 : ℝ),
      ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → ℂ),
        c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤
          ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ∧
        ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ≤
          C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨c_p, C_p, hcp, hCp, hpow⟩ := exists_polydiscWavelet_dyadicSquarePow_equiv p d hp1
  refine ⟨c_p ^ (1 / p), Real.rpow_pos_of_pos hcp _, C_p ^ (1 / p), Real.rpow_pos_of_pos hCp _,
    fun F a ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hpow F a
  have hnorm_id : (‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ^ p) ^ (1 / p) =
      ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hsq_id : (dyadicSquarePow p F (fun R ↦ ‖a R‖)) ^ (1 / p) =
      dyadicSquareNorm p F (fun R ↦ ‖a R‖) := by
    rw [← dyadicSquareNorm_rpow hp0, ← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  constructor
  · have h1 := Real.rpow_le_rpow (mul_nonneg hcp.le (dyadicSquarePow_nonneg _ _ _)) hl
      (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hcp.le (dyadicSquarePow_nonneg _ _ _), hsq_id, hnorm_id] at h1
    exact h1
  · have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hu
      (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hCp.le (dyadicSquarePow_nonneg _ _ _), hsq_id, hnorm_id] at h2
    exact h2

end PolydiscHardy

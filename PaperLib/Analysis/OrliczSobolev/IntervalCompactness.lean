module

public import PaperLib.Analysis.OrliczSobolev.Interval

import PaperLib.Topology.UniformSpace.EquicontinuousClosure
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Subset Weak-Star Lower Semicontinuity and 1D Orlicz–Sobolev Compactness

Unconditional ($\Delta_2$-free) subset weak-star restriction (`extendByZeroCLM`, `restrictCLM`,
`orliczModular_restrict_le_liminf_of_weakStar`), compact-interval and global diagonal
Arzelà–Ascoli + weak-star sequential compactness for `MemW1PhiLoc`, and non-vacuity / properness
witnesses.

## Main declarations
* `OrliczSpace.extendByZeroCLM`, `OrliczSpace.restrictCLM`, `OrliczSpace.weakStar_tendsto_restrict`,
  `OrliczSpace.orliczModular_restrict_le_liminf_of_weakStar`.
* `exists_subseq_tendstoUniformlyOn_weakStar_Icc`,
  `exists_subseq_tendstoLocallyUniformly_weakStar_of_memW1PhiLoc_norm`,
  `exists_subseq_tendstoLocallyUniformly_weakStar_of_memW1PhiLoc`.
* `orliczIntervalModulus_one_pos`, `nontrivial_w1PhiInterval_real`,
  `not_mem_w1PhiIntervalSubmodule_step`, `exists_memW1PhiLoc_nontrivial`,
  `not_memW1PhiLoc_heaviside`.

## References

* Renan J. S. Isneri, Piero Montecchiari, *Prescribed--Energy Connecting Orbits for Quasilinear
  Conservative Systems*, arXiv:2606.22031 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Interval RealInnerProductSpace

namespace MeasureTheory

section SubsetWeakStar

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α}

private lemma eLuxemburgNorm_indicator_eq {s : Set α} (hs : MeasurableSet s) (f : α → E) :
    eLuxemburgNorm (toYoungFunction Φ) (s.indicator f) μ =
      eLuxemburgNorm (toYoungFunction Φ) f (μ.restrict s) := by
  have heq : ∀ c : ℝ≥0,
      ∫⁻ x, toYoungFunction Φ (‖s.indicator f x‖₊ / c) ∂μ =
        ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂(μ.restrict s) := fun c ↦ by
    rw [← lintegral_indicator hs]
    exact lintegral_congr fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx, toYoungFunction_apply, hΦ.out.map_zero]
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]; simp_rw [heq]

/-- Extending an element of `OrliczSpace E Φ (μ.restrict s)` by zero preserves `MemOrlicz`. -/
theorem OrliczSpace.memOrlicz_indicator {s : Set α} (hs : MeasurableSet s)
    (f : OrliczSpace E Φ (μ.restrict s)) : MemOrlicz (toYoungFunction Φ) (s.indicator f) μ := by
  refine memOrlicz_iff.2
    ⟨(OrliczSpace.stronglyMeasurable f).indicator hs |>.aestronglyMeasurable, ?_⟩
  rw [eLuxemburgNorm_indicator_eq hs f]; exact OrliczSpace.eLuxemburgNorm_lt_top f

/-- Restricting an element of `OrliczSpace E Φ μ` to any subset `s` preserves `MemOrlicz`. -/
theorem OrliczSpace.memOrlicz_restrict {s : Set α} (u : OrliczSpace E Φ μ) :
    MemOrlicz (toYoungFunction Φ) u (μ.restrict s) := by
  refine memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable u).restrict, ?_⟩
  refine lt_of_le_of_lt ?_ (OrliczSpace.eLuxemburgNorm_lt_top u)
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦ ⟨hc, iInf_mono' fun hint ↦
    ⟨(lintegral_mono' Measure.restrict_le_self le_rfl).trans hint, le_rfl⟩⟩

section NormedSubset

variable [NormedSpace ℝ E]

/-- Extension by zero `OrliczSpace E Φ (μ.restrict s) →L[ℝ] OrliczSpace E Φ μ` (isometry). -/
def OrliczSpace.extendByZeroCLM {s : Set α} (hs : MeasurableSet s) :
    OrliczSpace E Φ (μ.restrict s) →L[ℝ] OrliczSpace E Φ μ :=
  LinearMap.mkContinuous
    { toFun f := (OrliczSpace.memOrlicz_indicator hs f).toOrliczSpace (s.indicator f)
      map_add' f g := OrliczSpace.ext <| by
        have hfg := (ae_restrict_iff' hs).1 (OrliczSpace.coeFn_add f g)
        filter_upwards
          [OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_indicator hs (f + g)),
            OrliczSpace.coeFn_add (Φ := Φ)
              ((OrliczSpace.memOrlicz_indicator hs f).toOrliczSpace (s.indicator f))
              ((OrliczSpace.memOrlicz_indicator hs g).toOrliczSpace (s.indicator g)),
            OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_indicator hs f),
            OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_indicator hs g), hfg]
          with x hx0 hadd hxf hxg hxs_fg
        rw [hx0, hadd]; simp only [Pi.add_apply] at hxs_fg ⊢; rw [hxf, hxg]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, indicator_of_mem hxs, indicator_of_mem hxs]
          exact hxs_fg hxs
        · simp [hxs]
      map_smul' c f := OrliczSpace.ext <| by
        have hcf := (ae_restrict_iff' hs).1 (OrliczSpace.coeFn_smul c f)
        filter_upwards
          [OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_indicator hs (c • f)),
            OrliczSpace.coeFn_smul (Φ := Φ) c
              ((OrliczSpace.memOrlicz_indicator hs f).toOrliczSpace (s.indicator f)),
            OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_indicator hs f), hcf]
          with x hx0 hsm hxf hxs_cf
        rw [hx0]; simp only [RingHom.id_apply, hsm, Pi.smul_apply] at hxs_cf ⊢; rw [hxf]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, indicator_of_mem hxs]; exact hxs_cf hxs
        · simp [hxs, smul_zero] }
    1 fun f ↦ by
      change ‖(OrliczSpace.memOrlicz_indicator hs f).toOrliczSpace (s.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def,
        OrliczSpace.norm_def, luxemburgNorm_def, eLuxemburgNorm_indicator_eq hs f]

/-- Almost everywhere agreement of `OrliczSpace.extendByZeroCLM` with `s.indicator f`. -/
theorem OrliczSpace.coeFn_extendByZeroCLM {s : Set α} (hs : MeasurableSet s)
    (f : OrliczSpace E Φ (μ.restrict s)) :
    ⇑(OrliczSpace.extendByZeroCLM hs f) =ᵐ[μ] s.indicator f :=
  OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_indicator hs f)

/-- Action of `OrliczSpace.extendByZeroCLM` on indicator constants. -/
theorem OrliczSpace.extendByZeroCLM_indicatorConst {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμt : (μ.restrict s) t ≠ ∞) (c : E) :
    OrliczSpace.extendByZeroCLM (Φ := Φ) hs (OrliczSpace.indicatorConst ht hμt c) =
      OrliczSpace.indicatorConst (ht.inter hs) (by rwa [Measure.restrict_apply ht] at hμt) c := by
  have hμts : μ (t ∩ s) ≠ ∞ := by rwa [Measure.restrict_apply ht] at hμt
  apply OrliczSpace.ext
  filter_upwards [OrliczSpace.coeFn_extendByZeroCLM (Φ := Φ) hs
      (OrliczSpace.indicatorConst ht hμt c),
    OrliczSpace.coeFn_indicatorConst (Φ := Φ) (ht.inter hs) hμts c,
    (ae_restrict_iff' hs).1 (OrliczSpace.coeFn_indicatorConst (Φ := Φ) ht hμt c)]
    with x hx1 hx2 hind
  rw [hx1, hx2]; by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, hind hxs]; by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  · simp [hxs]

/-- `OrliczSpace.extendByZeroCLM` maps `orliczClosure` on `μ.restrict s` into `orliczClosure` on
`μ`. -/
theorem OrliczSpace.extendByZeroCLM_mem_orliczClosure {s : Set α} (hs : MeasurableSet s)
    (v : orliczClosure E Φ (μ.restrict s)) :
    OrliczSpace.extendByZeroCLM hs v.val ∈ orliczClosure E Φ μ := by
  have hle : orliczClosure E Φ (μ.restrict s) ≤
      (orliczClosure E Φ μ).comap
        (OrliczSpace.extendByZeroCLM (E := E) (Φ := Φ) hs).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_orliczClosure.preimage (OrliczSpace.extendByZeroCLM hs).continuous)
    refine Submodule.span_le.2 ?_; rintro _ ⟨t, ht, hμt, c, rfl⟩
    change OrliczSpace.extendByZeroCLM hs (OrliczSpace.indicatorConst ht hμt c) ∈
      orliczClosure E Φ μ
    rw [OrliczSpace.extendByZeroCLM_indicatorConst]; exact indicatorConst_mem_orliczClosure _ _ _
  exact hle v.property

/-- Restriction `OrliczSpace E Φ μ →L[ℝ] OrliczSpace E Φ (μ.restrict s)`. -/
def OrliczSpace.restrictCLM (μ : Measure α) (s : Set α) :
    OrliczSpace E Φ μ →L[ℝ] OrliczSpace E Φ (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun u := (OrliczSpace.memOrlicz_restrict (s := s) u).toOrliczSpace u
      map_add' u v := OrliczSpace.ext <| by
        filter_upwards
          [OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_restrict (s := s) (u + v)),
            OrliczSpace.coeFn_add (Φ := Φ)
              ((OrliczSpace.memOrlicz_restrict (s := s) u).toOrliczSpace u)
              ((OrliczSpace.memOrlicz_restrict (s := s) v).toOrliczSpace v),
            OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_restrict (s := s) u),
            OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_restrict (s := s) v),
            ae_restrict_of_ae (OrliczSpace.coeFn_add u v)] with x h0 h1 h2 h3 h4
        rw [h0, h1]; simp only [Pi.add_apply] at h4 ⊢; rw [h2, h3, h4]
      map_smul' c u := OrliczSpace.ext <| by
        filter_upwards
          [OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_restrict (s := s) (c • u)),
            OrliczSpace.coeFn_smul (Φ := Φ) c
              ((OrliczSpace.memOrlicz_restrict (s := s) u).toOrliczSpace u),
            OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_restrict (s := s) u),
            ae_restrict_of_ae (OrliczSpace.coeFn_smul c u)] with x h0 h1 h2 h3
        rw [h0]; simp only [RingHom.id_apply, h1, Pi.smul_apply] at h3 ⊢; rw [h2, h3] }
    1 fun u ↦ by
      change ‖(OrliczSpace.memOrlicz_restrict (s := s) u).toOrliczSpace u‖ ≤ 1 * ‖u‖
      rw [one_mul, OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def,
        OrliczSpace.norm_def, luxemburgNorm_def]
      refine ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_ne_top u) ?_
      rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
      exact iInf_mono fun c ↦ iInf_mono' fun hc ↦ ⟨hc, iInf_mono' fun hint ↦
        ⟨(lintegral_mono' Measure.restrict_le_self le_rfl).trans hint, le_rfl⟩⟩

/-- Almost everywhere agreement of `OrliczSpace.restrictCLM` with `u` on `μ.restrict s`. -/
theorem OrliczSpace.coeFn_restrictCLM (μ : Measure α) (s : Set α) (u : OrliczSpace E Φ μ) :
    ⇑(OrliczSpace.restrictCLM μ s u) =ᵐ[μ.restrict s] u :=
  OrliczSpace.coeFn_toOrliczSpace (OrliczSpace.memOrlicz_restrict (s := s) u)

/-- Contraction bound `‖OrliczSpace.restrictCLM μ s u‖ ≤ ‖u‖`. -/
theorem OrliczSpace.norm_restrictCLM_le (μ : Measure α) (s : Set α) (u : OrliczSpace E Φ μ) :
    ‖OrliczSpace.restrictCLM μ s u‖ ≤ ‖u‖ :=
  ((OrliczSpace.restrictCLM (E := E) (Φ := Φ) μ s).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

end NormedSubset

section InnerSubset

variable [InnerProductSpace ℝ E]

/-- Adjoint pairing identity between `restrictCLM` and `extendByZeroCLM`. -/
theorem OrliczSpace.integral_inner_restrictCLM_eq {s : Set α}
    (hs : MeasurableSet s) (u : OrliczSpace E Φ μ)
    (v : OrliczSpace E (nComplement Φ) (μ.restrict s)) :
    ∫ x, ⟪(OrliczSpace.restrictCLM μ s u) x, v x⟫ ∂(μ.restrict s) =
      ∫ x, ⟪u x, (OrliczSpace.extendByZeroCLM hs v) x⟫ ∂μ := by
  have h1 : ∫ x, ⟪(OrliczSpace.restrictCLM μ s u) x, v x⟫ ∂(μ.restrict s) =
      ∫ x in s, ⟪u x, v x⟫ ∂μ :=
    integral_congr_ae ((OrliczSpace.coeFn_restrictCLM μ s u).mono fun x hx ↦ congrArg (⟪·, v x⟫) hx)
  have h2 : ∫ x, ⟪u x, (OrliczSpace.extendByZeroCLM hs v) x⟫ ∂μ = ∫ x in s, ⟪u x, v x⟫ ∂μ := by
    calc ∫ x, ⟪u x, (OrliczSpace.extendByZeroCLM hs v) x⟫ ∂μ
        = ∫ x, s.indicator (fun y ↦ ⟪u y, v y⟫) x ∂μ :=
          integral_congr_ae ((OrliczSpace.coeFn_extendByZeroCLM hs v).mono fun x hx ↦ by
            change ⟪u x, (OrliczSpace.extendByZeroCLM hs v) x⟫ = _
            rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs])
      _ = ∫ x in s, ⟪u x, v x⟫ ∂μ := integral_indicator hs
  exact h1.trans h2.symm

/-- **Weak-star convergence passes to measurable subsets** (without `Δ₂`). -/
theorem OrliczSpace.weakStar_tendsto_restrict {ι : Type*} {l : Filter ι}
    {s : Set α} (hs : MeasurableSet s) {u : ι → OrliczSpace E Φ μ} {u₀ : OrliczSpace E Φ μ}
    (hw : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun i ↦ ∫ x, ⟪u i x, v.val x⟫ ∂μ) l (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ))) :
    ∀ v : orliczClosure E (nComplement Φ) (μ.restrict s),
      Tendsto (fun i ↦ ∫ x, ⟪(OrliczSpace.restrictCLM μ s (u i)) x, v.val x⟫ ∂(μ.restrict s)) l
        (𝓝 (∫ x, ⟪(OrliczSpace.restrictCLM μ s u₀) x, v.val x⟫ ∂(μ.restrict s))) := fun v ↦ by
  let w : orliczClosure E (nComplement Φ) μ :=
    ⟨OrliczSpace.extendByZeroCLM hs v.val, OrliczSpace.extendByZeroCLM_mem_orliczClosure hs v⟩
  simpa only [OrliczSpace.integral_inner_restrictCLM_eq hs _ v.val] using hw w

/-- **Subset weak-star modular lower semicontinuity** (without `Δ₂`). -/
theorem OrliczSpace.orliczModular_restrict_le_liminf_of_weakStar
    [SigmaFinite μ] {s : Set α} (hs : MeasurableSet s)
    {u : ℕ → OrliczSpace E Φ μ} {u₀ : OrliczSpace E Φ μ}
    (hw : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪u n x, v.val x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ))) :
    orliczModular (toYoungFunction Φ) u₀ (μ.restrict s) ≤
      liminf (fun n ↦ orliczModular (toYoungFunction Φ) (u n) (μ.restrict s)) atTop := by
  have hlsc :=
    OrliczSpace.orliczModular_le_liminf_of_weakStar (OrliczSpace.weakStar_tendsto_restrict hs hw)
  have heq₀ :=
    orliczModular_congr_ae (Φ := toYoungFunction Φ) (OrliczSpace.coeFn_restrictCLM μ s u₀)
  have heqn : ∀ n,
      orliczModular (toYoungFunction Φ) (OrliczSpace.restrictCLM μ s (u n)) (μ.restrict s) =
        orliczModular (toYoungFunction Φ) (u n) (μ.restrict s) := fun n ↦
    orliczModular_congr_ae (OrliczSpace.coeFn_restrictCLM μ s (u n))
  simpa only [heq₀, heqn] using hlsc

end InnerSubset

end SubsetWeakStar

section IntervalAndDiagonalCompactness

variable {E : Type*} [NormedAddCommGroup E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- **Compact-interval Arzelà–Ascoli + weak-star sequential compactness** on `[a, b]`
(without `Δ₂`). -/
theorem exists_subseq_tendstoUniformlyOn_weakStar_Icc
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b B R : ℝ} {q q' : ℕ → ℝ → E}
    (hq_cont : ∀ n, ContinuousOn (q n) (Icc a b))
    (hq_wk : ∀ n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (q n) (q' n) 1)
    (hq'_mem : ∀ n, MemOrlicz (toYoungFunction Φ) (q' n) (volume.restrict (Ioo a b)))
    (hB : ∀ n, ∀ t ∈ Icc a b, ‖q n t‖ ≤ B)
    (hR : ∀ n, luxemburgNorm Φ (q' n) (volume.restrict (Ioo a b)) ≤ R) :
    ∃ (φ : ℕ → ℕ) (q₀ : ℝ → E) (g₀ : OrliczSpace E Φ (volume.restrict (Ioo a b))),
      StrictMono φ ∧ ContinuousOn q₀ (Icc a b) ∧ TendstoUniformlyOn (q ∘ φ) q₀ atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, ‖q₀ t‖ ≤ max B 0) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ q₀ g₀ 1 ∧
      (∀ v : orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b)),
        Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪q' (φ n) t, v.val t⟫ ∂volume) atTop
          (𝓝 (∫ t in Ioo a b, ⟪g₀ t, v.val t⟫ ∂volume))) ∧
      (∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioo a b →
        ∫⁻ t in s, toYoungFunction Φ ‖g₀ t‖₊ ∂volume ≤
          liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop) := by
  let R₀ : ℝ := max R 0
  have hequi : EquicontinuousOn q (Icc a b) := by
    refine (equicontinuous_restrict_iff q).1 <| Metric.equicontinuous_of_continuity_modulus
      (fun δ ↦ orliczIntervalModulus Φ δ * R₀)
      (by simpa using (tendsto_orliczIntervalModulus_zero hΦ.out).mul_const R₀)
      ((Icc a b).domRestrict ∘ q) fun x y n ↦ ?_
    change dist (q n x) (q n y) ≤ orliczIntervalModulus Φ (dist x y) * R₀
    rw [dist_eq_norm, ← (hq_wk n).integral_eq_sub (hq'_mem n).integrableOn_Ioo (hq_cont n)
      EventuallyEq.rfl y.property x.property]
    refine ((hq'_mem n).norm_intervalIntegral_le y.property x.property).trans ?_
    simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using mul_le_mul_of_nonneg_left
      ((hR n).trans (le_max_left R 0)) (orliczIntervalModulus_nonneg hΦ.out _)
  let B₀ : ℝ := max B 0
  have hmemQ : ∀ n, ∀ z ∈ Icc a b, q n z ∈ Metric.closedBall (0 : E) B₀ := fun n z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hB n z hz).trans (le_max_left B 0)
  obtain ⟨q₀, φ₁, hφ₁, hq₀_cont, hq_unif, hq₀_Q, -⟩ :=
    hequi.exists_subseq_tendstoUniformlyOn_marked (ι := Empty)
      (a := (Empty.elim : Empty → ℝ)) (p := (Empty.elim : Empty → E))
      isCompact_Icc (isCompact_closedBall 0 B₀) (fun i ↦ i.elim) hmemQ (fun i ↦ i.elim)
  let u : ℕ → OrliczSpace E Φ (volume.restrict (Ioo a b)) := fun n ↦
    (hq'_mem (φ₁ n)).toOrliczSpace (q' (φ₁ n))
  have hu_bdd : ∃ M, ∀ n, ‖u n‖ ≤ M := ⟨R₀, fun n ↦ by
    dsimp [u]; rw [OrliczSpace.norm_toOrliczSpace]; exact (hR (φ₁ n)).trans (le_max_left R 0)⟩
  obtain ⟨φ₂, g₀, hφ₂, hwg⟩ := OrliczSpace.exists_subseq_weakStar_tendsto hu_bdd
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hq_unif' : TendstoUniformlyOn (q ∘ φ) q₀ atTop (Icc a b) :=
    fun u hu ↦ hφ₂.tendsto_atTop.eventually (hq_unif u hu)
  have hwg' : ∀ v : orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b)),
      Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪q' (φ n) t, v.val t⟫ ∂volume) atTop
        (𝓝 (∫ t in Ioo a b, ⟪g₀ t, v.val t⟫ ∂volume)) := fun v ↦
    (hwg v).congr fun n ↦ integral_congr_ae
      ((OrliczSpace.coeFn_toOrliczSpace (hq'_mem (φ n))).mono fun t ht ↦ by
        dsimp only [φ, Function.comp_apply] at ht ⊢; rw [ht])
  have hwk₀ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ q₀ g₀ 1 := by
    refine (TauCeti.hasWeakLineDerivOn_iff_testFunction).2 ⟨inferInstance,
      (hq₀_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo,
      (OrliczSpace.integrableOn_Ioo g₀).locallyIntegrableOn, fun ψ ↦ ?_⟩
    let dψ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
    have hdψ : (dψ : ℝ → ℝ) = fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    have hL : Tendsto (fun n ↦ ∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • q (φ n) t ∂volume) atTop
        (𝓝 (∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • q₀ t ∂volume)) := by
      simpa only [hdψ] using TauCeti.MeasureTheory.tendsto_integral_smul_of_tendstoUniformlyOn
        (μ := volume) dψ.continuous.continuousOn dψ.hasCompactSupport
        (Eventually.of_forall fun n ↦
          (hq_cont (φ n)).mono (dψ.tsupport_subset.trans Ioo_subset_Icc_self))
        (hq_unif'.mono (dψ.tsupport_subset.trans Ioo_subset_Icc_self))
    have hR_lim : Tendsto (fun n ↦ ∫ t, (ψ : ℝ → ℝ) t • q' (φ n) t ∂volume) atTop
        (𝓝 (∫ t, (ψ : ℝ → ℝ) t • g₀ t ∂volume)) := by
      let basis := stdOrthonormalBasis ℝ E
      obtain ⟨Mψ, hMψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
      have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
      have hvol : (volume.restrict (Ioo a b)) (Ioo a b) ≠ ∞ := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_self]; exact measure_Ioo_lt_top.ne
      have hψ0 : ∀ t ∉ Ioo a b, (ψ : ℝ → ℝ) t = 0 := fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ ht (ψ.tsupport_subset hm)
      have hcoord : ∀ i : Fin (Module.finrank ℝ E),
          Tendsto (fun n ↦ ⟪basis i, ∫ t, (ψ : ℝ → ℝ) t • q' (φ n) t ∂volume⟫) atTop
            (𝓝 ⟪basis i, ∫ t, (ψ : ℝ → ℝ) t • g₀ t ∂volume⟫) := fun i ↦ by
        let wfun : ℝ → E := fun t ↦ (ψ : ℝ → ℝ) t • basis i
        have hw_mem : MemOrlicz
            (toYoungFunction (nComplement Φ)) wfun (volume.restrict (Ioo a b)) :=
          memOrlicz_of_bdd_support
            (ψ.continuous.aestronglyMeasurable.smul aestronglyMeasurable_const).restrict
            measurableSet_Ioo hvol hMψ_nn
            (fun t ↦ by rw [norm_smul, basis.orthonormal.1 i, mul_one]; exact hMψ t)
            (fun t ht ↦ by simp [wfun, hψ0 t ht])
        have hw_cl : hw_mem.toOrliczSpace wfun ∈
            orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b)) := by
          refine mem_orliczClosure_of_ae_bound_of_support measurableSet_Ioo hvol hMψ_nn ?_ ?_
          · filter_upwards [OrliczSpace.coeFn_toOrliczSpace hw_mem] with t ht
            rw [ht, norm_smul, basis.orthonormal.1 i, mul_one]; exact hMψ t
          · filter_upwards [OrliczSpace.coeFn_toOrliczSpace hw_mem] with t ht hnt
            rw [ht]; simp [wfun, hψ0 t hnt]
        have heq_int : ∀ {h : ℝ → E}, LocallyIntegrableOn h (Ioo a b) →
            ⟪basis i, ∫ t, (ψ : ℝ → ℝ) t • h t ∂volume⟫ =
              ∫ t in Ioo a b, ⟪h t, (hw_mem.toOrliczSpace wfun) t⟫ ∂volume := fun {h} hh ↦ by
          rw [← innerSL_apply_apply (𝕜 := ℝ) (basis i) _,
            ← (innerSL ℝ (basis i)).integral_comp_comm (ψ.integrable_smul hh),
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by simp [hψ0 t ht])]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
            (OrliczSpace.coeFn_toOrliczSpace hw_mem)] with t ht hI
          rw [ht hI, innerSL_apply_apply, real_inner_comm, inner_smul_right, real_inner_smul_left]
        simpa only [heq_int (hq_wk _).locallyIntegrableOn_deriv,
          heq_int (OrliczSpace.integrableOn_Ioo g₀).locallyIntegrableOn] using
          hwg' ⟨hw_mem.toOrliczSpace wfun, hw_cl⟩
      have hsum : ∀ x : E, x = ∑ i, ⟪basis i, x⟫ • basis i := fun x ↦ (basis.sum_repr' x).symm
      rw [hsum (∫ t, (ψ : ℝ → ℝ) t • g₀ t ∂volume)]
      exact (tendsto_finsetSum _ fun i _ ↦ (hcoord i).smul_const (basis i)).congr
        fun n ↦ (hsum _).symm
    exact tendsto_nhds_unique
      (hL.congr fun n ↦ (hq_wk (φ n)).integral_lineDeriv_smul_eq_neg_integral_smul ψ) hR_lim.neg
  have hlsc : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioo a b →
      ∫⁻ t in s, toYoungFunction Φ ‖g₀ t‖₊ ∂volume ≤
        liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop := by
    intro s hs hs_sub
    have hm := OrliczSpace.orliczModular_restrict_le_liminf_of_weakStar hs hwg
    have hres_s : (volume.restrict (Ioo a b)).restrict s = volume.restrict s := by
      rw [Measure.restrict_restrict hs, inter_eq_left.2 hs_sub]
    simp_rw [orliczModular_def, hres_s] at hm
    refine hm.trans_eq ?_; congr 1; funext n
    exact lintegral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset hs_sub
      (OrliczSpace.coeFn_toOrliczSpace (hq'_mem (φ n)))).mono fun t ht ↦ by
        dsimp only [u, φ, Function.comp_apply] at ht ⊢; rw [ht]
  exact ⟨φ, q₀, g₀, hφ₁.comp hφ₂, hq₀_cont, hq_unif', fun t ht ↦ by
    simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hq₀_Q t ht, hwk₀, hwg', hlsc⟩

private theorem exists_subseq_diagonal_Icc (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ k (ρ : ℕ → ℕ), StrictMono ρ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (ρ ∘ τ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ idx : ℕ → ℕ, Tendsto idx atTop atTop ∧
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P k ρ ∧ ∀ n, φ (n + k) = ρ (idx n) := by
  choose τ hτ_mono hτ_P using hstep
  let build : ℕ → {ρ : ℕ → ℕ // StrictMono ρ} := Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
    ⟨prev.val ∘ τ k prev.val prev.property, prev.property.comp (hτ_mono k _ prev.property)⟩
  have hle_sub : ∀ {a b : ℕ},
      a ≤ b → ∃ σ : ℕ → ℕ, StrictMono σ ∧ (build b).val = (build a).val ∘ σ := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ b hab ih =>
        obtain ⟨σ₁, hσ₁, heq₁⟩ := ih; let τb := τ b (build b).val (build b).property
        refine ⟨σ₁ ∘ τb, hσ₁.comp (hτ_mono b _ (build b).property), ?_⟩
        calc (build (b + 1)).val = (build b).val ∘ τb := rfl
          _ = ((build a).val ∘ σ₁) ∘ τb := by rw [heq₁]
  let φ : ℕ → ℕ := fun n ↦ (build (n + 1)).val n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    change (build (n + 1)).val n <
      ((build (n + 1)).val ∘ τ (n + 1) (build (n + 1)).val (build (n + 1)).property) (n + 1)
    exact (build (n + 1)).property
      (lt_of_lt_of_le (Nat.lt_succ_self n) ((hτ_mono (n + 1) _ (build (n +
          1)).property).id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun k ↦ ?_⟩
  have htail : ∀ n, ∃ j ≥ n, φ (n + k) = (build (k + 1)).val j := fun n ↦ by
    obtain ⟨σ, hσ, heq⟩ := hle_sub (show k + 1 ≤ n + k + 1 by omega)
    refine ⟨σ (n + k), le_trans (Nat.le_add_right n k) (hσ.id_le (n + k)), ?_⟩
    change (build (n + k + 1)).val (n + k) = (build (k + 1)).val (σ (n + k))
    rw [heq, Function.comp_apply]
  choose idx hidx_ge hidx_eq using htail
  exact ⟨idx, tendsto_atTop_mono hidx_ge tendsto_id, (build (k + 1)).val, (build (k + 1)).property,
    hτ_P k (build k).val (build k).property, hidx_eq⟩

private lemma memOrlicz_of_continuousOn_Ioo {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    MemOrlicz (toYoungFunction Φ) f (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC_nn : 0 ≤ C := (norm_nonneg (f a)).trans (hC a (left_mem_Icc.2 hab.le))
  refine memOrlicz_of_orliczModular_le hΦ.out
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) (by
      rw [orliczModular_def]
      calc ∫⁻ t in Ioo a b, toYoungFunction Φ ‖f t‖₊ ∂volume
          ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal (Φ C) ∂volume := by
            refine setLIntegral_mono measurable_const fun t ht ↦ ?_
            rw [toYoungFunction_apply, coe_nnNorm]
            exact ENNReal.ofReal_le_ofReal (hΦ.out.strictMonoOn_Ici.monotoneOn
              (norm_nonneg _) hC_nn (hC t (Ioo_subset_Icc_self ht)))
        _ = ENNReal.ofReal (Φ C * (volume (Ioo a b)).toReal) := by
            rw [setLIntegral_const, ENNReal.ofReal_mul (hΦ.out.nonneg C),
              ENNReal.ofReal_toReal measure_Ioo_lt_top.ne])

private lemma measurableSet_nat_floor_abs_eq (k : ℕ) : MeasurableSet {t : ℝ | ⌊|t|⌋₊ = k} := by
  have heq : {t : ℝ | ⌊|t|⌋₊ = k} = (fun t : ℝ ↦ |t|) ⁻¹' Ici (k : ℝ) ∩
      (fun t : ℝ ↦ |t|) ⁻¹' Iio ((k : ℝ) + 1) := by
    ext t; simp [Nat.floor_eq_iff (abs_nonneg t)]
  rw [heq]
  exact (continuous_abs.measurable measurableSet_Ici).inter
    (continuous_abs.measurable measurableSet_Iio)

private lemma exists_orliczClosure_congr_measure [InnerProductSpace ℝ E] {μ ν : Measure ℝ}
    (hμν : μ = ν) (v : orliczClosure E (nComplement Φ) ν) :
    ∃ v' : orliczClosure E (nComplement Φ) μ, (v'.val : ℝ → E) =ᵐ[μ] v.val := by
  subst hμν; exact ⟨v, EventuallyEq.rfl⟩

private lemma weakStar_Ioo_of_subset [InnerProductSpace ℝ E] {a b : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : Ioo a b ⊆ s)
    {q' : ℕ → ℝ → E} {q₀' g : ℝ → E} (hg : q₀' =ᵐ[volume.restrict s] g)
    (hws : ∀ w : orliczClosure E (nComplement Φ) (volume.restrict s),
      Tendsto (fun n ↦ ∫ t in s, ⟪q' n t, w.val t⟫ ∂volume) atTop
        (𝓝 (∫ t in s, ⟪g t, w.val t⟫ ∂volume)))
    (v : orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b))) :
    Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪q' n t, v.val t⟫ ∂volume) atTop
      (𝓝 (∫ t in Ioo a b, ⟪q₀' t, v.val t⟫ ∂volume)) := by
  have hres : (volume.restrict s).restrict (Ioo a b) = volume.restrict (Ioo a b) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub]
  obtain ⟨v', hv'_ae⟩ := exists_orliczClosure_congr_measure (E := E) (Φ := Φ) hres v
  let w : orliczClosure E (nComplement Φ) (volume.restrict s) :=
    ⟨OrliczSpace.extendByZeroCLM measurableSet_Ioo v'.val,
      OrliczSpace.extendByZeroCLM_mem_orliczClosure measurableSet_Ioo v'⟩
  have hae_w : w.val =ᵐ[volume.restrict s] (Ioo a b).indicator v.val := by
    refine (OrliczSpace.coeFn_extendByZeroCLM (Φ :=
        nComplement Φ) measurableSet_Ioo v'.val).trans ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv'_ae] with t ht
    by_cases hI : t ∈ Ioo a b <;> simp [hI, ht]
  have hint_eq : ∀ f : ℝ → E,
      ∫ t in s, ⟪f t, w.val t⟫ ∂volume = ∫ t in Ioo a b, ⟪f t, v.val t⟫ ∂volume :=
    fun f ↦ by
      calc ∫ t in s, ⟪f t, w.val t⟫ ∂volume
          = ∫ t in s, (Ioo a b).indicator (fun r ↦ ⟪f r, v.val r⟫) t ∂volume := by
            refine setIntegral_congr_ae hs ?_
            filter_upwards [(ae_restrict_iff' hs).1 hae_w] with t ht hts
            rw [ht hts]; by_cases hI : t ∈ Ioo a b <;> simp [hI]
        _ = ∫ t in Ioo a b, ⟪f t, v.val t⟫ ∂volume := by
            rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub]
  have hright : ∫ t in s, ⟪g t, w.val t⟫ ∂volume = ∫ t in Ioo a b, ⟪q₀' t, v.val t⟫ ∂volume := by
    rw [hint_eq g]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
      (ae_restrict_of_ae_restrict_of_subset hsub hg)] with t ht hI
    rw [ht hI]
  simpa only [hint_eq (q' _), hright] using hws w

/-- **Global diagonal Arzelà–Ascoli + weak-star sequential compactness on `ℝ`**
(norm-bounded, without `Δ₂`). -/
theorem exists_subseq_tendstoLocallyUniformly_weakStar_of_memW1PhiLoc_norm
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {q q' : ℕ → ℝ → E}
    (hq_cont : ∀ n, Continuous (q n))
    (hq_loc : ∀ n, MemW1PhiLoc (q n) (q' n) Φ)
    (hB : ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ t ∈ Icc (-(k + 1 : ℝ)) (k + 1), ‖q n t‖ ≤ B)
    (hR : ∀ k : ℕ, ∃ R : ℝ,
      ∀ n, luxemburgNorm Φ (q' n) (volume.restrict (Ioo (-(k + 1 : ℝ)) (k + 1))) ≤ R) :
    ∃ (φ : ℕ → ℕ) (q₀ q₀' : ℝ → E),
      StrictMono φ ∧ Continuous q₀ ∧ MemW1PhiLoc q₀ q₀' Φ ∧
      TendstoLocallyUniformly (fun n ↦ q (φ n)) q₀ atTop ∧
      (∀ a b : ℝ, a < b →
        ∀ v : orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b)),
          Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪q' (φ n) t, v.val t⟫ ∂volume) atTop
            (𝓝 (∫ t in Ioo a b, ⟪q₀' t, v.val t⟫ ∂volume))) ∧
      (∀ s : Set ℝ, MeasurableSet s →
        ∫⁻ t in s, toYoungFunction Φ ‖q₀' t‖₊ ∂volume ≤
          liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop) := by
  let I (k : ℕ) : Set ℝ := Ioo (-(k + 1 : ℝ)) (k + 1)
  let K (k : ℕ) : Set ℝ := Icc (-(k + 1 : ℝ)) (k + 1)
  let P (k : ℕ) (ρ : ℕ → ℕ) : Prop :=
    ∃ (qk : ℝ → E) (gk : OrliczSpace E Φ (volume.restrict (I k))),
      ContinuousOn qk (K k) ∧ TendstoUniformlyOn (q ∘ ρ) qk atTop (K k) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨I k, isOpen_Ioo⟩ qk gk 1 ∧
      (∀ v : orliczClosure E (nComplement Φ) (volume.restrict (I k)),
        Tendsto (fun n ↦ ∫ t in I k, ⟪q' (ρ n) t, v.val t⟫ ∂volume) atTop
          (𝓝 (∫ t in I k, ⟪gk t, v.val t⟫ ∂volume))) ∧
      (∀ s : Set ℝ, MeasurableSet s → s ⊆ I k →
        ∫⁻ t in s, toYoungFunction Φ ‖gk t‖₊ ∂volume ≤
          liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (ρ n) t‖₊ ∂volume) atTop)
  have hstep : ∀ k (ρ : ℕ → ℕ), StrictMono ρ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (ρ ∘ τ) := by
    intro k ρ _; obtain ⟨B, hBk⟩ := hB k; obtain ⟨R, hRk⟩ := hR k
    obtain ⟨τ, qk, gk, hτ, h1, h2, _, h3, h4, h5⟩ := exists_subseq_tendstoUniformlyOn_weakStar_Icc
      (Φ := Φ) (q := fun n ↦ q (ρ n)) (q' := fun n ↦ q' (ρ n))
      (fun n ↦ (hq_cont (ρ n)).continuousOn) (fun n ↦ (hq_loc (ρ n)).hasWeakLineDerivOn_Ioo _ _)
      (fun n ↦ (hq_loc (ρ n)).memOrlicz_Ioo_right _ _) (fun n ↦ hBk (ρ n)) (fun n ↦ hRk (ρ n))
    exact ⟨τ, hτ, qk, gk, h1, h2, h3, h4, h5⟩
  obtain ⟨φ, hφ_mono, hdiag⟩ := exists_subseq_diagonal_Icc P hstep
  have hP_phi : ∀ k, P k φ := fun k ↦ by
    obtain ⟨idx, hidx, ρ, _, ⟨qk, gk, hqk_cont, hq_unif, hwk_k, hws_k, _⟩, hcomp⟩ := hdiag k
    have hq_phi : TendstoUniformlyOn (q ∘ φ) qk atTop (K k) := fun u hu ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hidx.eventually (hq_unif u hu))
      refine eventually_atTop.2 ⟨N + k, fun m hm ↦ ?_⟩
      have hle : N ≤ m - k := Nat.le_sub_of_add_le hm
      have hmk : m - k + k = m := Nat.sub_add_cancel (le_trans (Nat.le_add_left k N) hm)
      have h1 := hN (m - k) hle
      simpa only [Function.comp_apply, ← hcomp (m - k), hmk] using h1
    have hws_phi : ∀ v : orliczClosure E (nComplement Φ) (volume.restrict (I k)),
        Tendsto (fun n ↦ ∫ t in I k, ⟪q' (φ n) t, v.val t⟫ ∂volume) atTop
          (𝓝 (∫ t in I k, ⟪gk t, v.val t⟫ ∂volume)) := fun v ↦ by
      rw [← tendsto_add_atTop_iff_nat k]
      exact ((hws_k v).comp hidx).congr fun n ↦ by simp [hcomp n]
    have hlsc_phi : ∀ s : Set ℝ, MeasurableSet s → s ⊆ I k →
        ∫⁻ t in s, toYoungFunction Φ ‖gk t‖₊ ∂volume ≤
          liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop := by
      intro s hs hs_sub
      have hws_orlicz : ∀ v : orliczClosure E (nComplement Φ) (volume.restrict (I k)),
          Tendsto (fun n ↦ ∫ t, ⟪((hq_loc (φ n)).memOrlicz_Ioo_right _ _).toOrliczSpace
              (q' (φ n)) t, v.val t⟫ ∂(volume.restrict (I k))) atTop
            (𝓝 (∫ t, ⟪gk t, v.val t⟫ ∂(volume.restrict (I k)))) := fun v ↦
        (hws_phi v).congr fun n ↦ integral_congr_ae
          ((OrliczSpace.coeFn_toOrliczSpace
            ((hq_loc (φ n)).memOrlicz_Ioo_right _ _)).symm.mono fun t ht ↦ by rw [ht])
      have hm_s := OrliczSpace.orliczModular_restrict_le_liminf_of_weakStar hs hws_orlicz
      have hres_s : (volume.restrict (I k)).restrict s = volume.restrict s := by
        rw [Measure.restrict_restrict hs, inter_eq_left.2 hs_sub]
      simp_rw [orliczModular_def, hres_s] at hm_s
      refine hm_s.trans_eq ?_; congr 1; funext n
      exact lintegral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset hs_sub
        (OrliczSpace.coeFn_toOrliczSpace ((hq_loc (φ n)).memOrlicz_Ioo_right _ _))).mono
        fun t ht ↦ by dsimp only; rw [ht]
    exact ⟨qk, gk, hqk_cont, hq_phi, hwk_k, hws_phi, hlsc_phi⟩
  choose qk gk hqk_cont hq_unif hwk_k hws_k hlsc_k using hP_phi
  have hI_mono : ∀ {j k : ℕ}, j ≤ k → I j ⊆ I k := fun {j k} hjk ↦
    have hk' : (j : ℝ) ≤ k := Nat.cast_le.2 hjk; Ioo_subset_Ioo (by linarith) (by linarith)
  have hK_mono : ∀ {j k : ℕ}, j ≤ k → K j ⊆ K k := fun {j k} hjk ↦
    have hk' : (j : ℝ) ≤ k := Nat.cast_le.2 hjk; Icc_subset_Icc (by linarith) (by linarith)
  have hqk_agree : ∀ {j k : ℕ}, j ≤ k → ∀ t ∈ K j, qk j t = qk k t := fun {j k} hjk t ht ↦
    tendsto_nhds_unique ((hq_unif j).tendsto_at ht) ((hq_unif k).tendsto_at (hK_mono hjk ht))
  have hgk_agree : ∀ {j k : ℕ}, j ≤ k → gk j =ᵐ[volume.restrict (I j)] gk k := fun hjk ↦
    (hwk_k _).ae_eq <| ((hwk_k _).mono (hI_mono hjk)).congr_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
        (hqk_agree hjk t (Ioo_subset_Icc_self ht)).symm))
  let q₀ : ℝ → E := fun t ↦ qk ⌊|t|⌋₊ t
  let q₀' : ℝ → E := fun t ↦ gk ⌊|t|⌋₊ t
  have hmem_I : ∀ t : ℝ, t ∈ I ⌊|t|⌋₊ := fun t ↦ by
    have h2 := abs_lt.1 (Nat.lt_succ_floor |t|); push_cast at h2; exact h2
  have hq₀_eq : ∀ k, ∀ t ∈ K k, q₀ t = qk k t := fun k t ht ↦
    (hqk_agree (le_max_right k ⌊|t|⌋₊) t (Ioo_subset_Icc_self (hmem_I t))).trans
      (hqk_agree (le_max_left k ⌊|t|⌋₊) t ht).symm
  have hq₀_cont : Continuous q₀ := continuous_iff_continuousAt.2 fun t ↦
    (((hqk_cont ⌊|t|⌋₊).mono Ioo_subset_Icc_self).congr fun s hs ↦
      hq₀_eq ⌊|t|⌋₊ s (Ioo_subset_Icc_self hs)).continuousAt (isOpen_Ioo.mem_nhds (hmem_I t))
  have hq_loc_unif : TendstoLocallyUniformly (fun n ↦ q (φ n)) q₀ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro S hS
    rcases S.eq_empty_or_nonempty with rfl | _
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨M, hM⟩ := hS.isBounded.subset_closedBall (0 : ℝ); obtain ⟨k, hk⟩ := exists_nat_ge M
    have hM_le : ∀ t ∈ S, |t| ≤ M := fun t ht ↦ by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hM ht
    exact ((hq_unif k).congr_right fun t ht ↦ (hq₀_eq k t ht).symm).mono fun t ht ↦
      ⟨by linarith [abs_le.1 ((hM_le t ht).trans hk)],
        by linarith [abs_le.1 ((hM_le t ht).trans hk)]⟩
  have hq₀'_eq_ae : ∀ m, q₀' =ᵐ[volume.restrict (I m)] gk m := fun m ↦ by
    have hpart : I m = ⋃ k ∈ Finset.range (m + 1), (I m ∩ {t : ℝ | ⌊|t|⌋₊ = k}) := by
      ext t; simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun ht ↦ ⟨⌊|t|⌋₊, Nat.lt_succ_of_le ?_, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
      have hlt : |t| < ((m + 1 : ℕ) : ℝ) := by
        push_cast; exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact Nat.lt_succ_iff.1 ((Nat.floor_lt (abs_nonneg t)).2 hlt)
    have hae_fin := (ae_restrict_biUnion_finset_iff (fun k ↦ I m ∩ {t : ℝ | ⌊|t|⌋₊ = k})
      (Finset.range (m + 1)) (fun t ↦ q₀' t = gk m t)).2 fun k hk ↦ by
      have hsub : I m ∩ {t : ℝ | ⌊|t|⌋₊ = k} ⊆ I k := fun t ⟨_, hfl⟩ ↦ hfl ▸ hmem_I t
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter (measurableSet_nat_floor_abs_eq k)),
        ae_restrict_of_ae_restrict_of_subset hsub
          (hgk_agree (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
        with t ⟨_, ht_fl⟩ hgt
      dsimp [q₀']; rw [ht_fl]; exact hgt
    rwa [← hpart] at hae_fin
  have hcover : ∀ a b : ℝ, ∃ m : ℕ, Ioo a b ⊆ I m := fun a b ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge (max |a| |b|)
    exact ⟨m, Ioo_subset_Ioo (by linarith [neg_le_abs a, le_max_left |a| |b|])
      (by linarith [le_abs_self b, le_max_right |a| |b|])⟩
  have hq₀_loc : MemW1PhiLoc q₀ q₀' Φ := by
    rw [memW1PhiLoc_iff_forall_Ioo]; intro a b hab; obtain ⟨m, hsub⟩ := hcover a b
    have hwk_ab : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ q₀ q₀' 1 :=
      (((hwk_k m).congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ (hq₀_eq m t (Ioo_subset_Icc_self ht)).symm))).mono
        hsub).congr_ae_deriv (ae_restrict_of_ae_restrict_of_subset hsub (hq₀'_eq_ae m).symm)
    have hres_eq : (volume.restrict (I m)).restrict (Ioo a b) = volume.restrict (Ioo a b) := by
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub]
    have hres : MemOrlicz (toYoungFunction Φ) (gk m) (volume.restrict (Ioo a b)) :=
      hres_eq ▸ OrliczSpace.memOrlicz_restrict (gk m)
    exact ⟨hwk_ab, memOrlicz_of_continuousOn_Ioo hab hq₀_cont.continuousOn,
      hres.congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (hq₀'_eq_ae m).symm)⟩
  have hws_ab : ∀ a b : ℝ, a < b →
      ∀ v : orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b)),
        Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪q' (φ n) t, v.val t⟫ ∂volume) atTop
          (𝓝 (∫ t in Ioo a b, ⟪q₀' t, v.val t⟫ ∂volume)) := fun a b _ v ↦
    let ⟨m, hsub⟩ := hcover a b
    weakStar_Ioo_of_subset measurableSet_Ioo hsub (hq₀'_eq_ae m) (hws_k m) v
  have hq₀'_nn_meas : Measurable (fun t ↦ ‖q₀' t‖₊) := fun U hU ↦ by
    have hpre : (fun t ↦ ‖q₀' t‖₊) ⁻¹' U =
        ⋃ k : ℕ, ({t : ℝ | ⌊|t|⌋₊ = k} ∩ (fun t ↦ ‖gk k t‖₊) ⁻¹' U) := by
      ext t; simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq, q₀']
      exact ⟨fun ht ↦ ⟨⌊|t|⌋₊, rfl, ht⟩, fun ⟨k, hk, hgk⟩ ↦ hk ▸ hgk⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_nat_floor_abs_eq k).inter
      (((OrliczSpace.stronglyMeasurable (gk k)).nnNorm.measurable) hU)
  have hlsc_global : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ t in s, toYoungFunction Φ ‖q₀' t‖₊ ∂volume ≤
        liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop := by
    intro s hs
    let fn : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (s ∩ I k).indicator fun t ↦ toYoungFunction Φ ‖q₀' t‖₊
    have hsup_eq : ∫⁻ t in s, toYoungFunction Φ ‖q₀' t‖₊ ∂volume = ∫⁻ t, ⨆ k, fn k t ∂volume := by
      rw [← lintegral_indicator hs]; refine lintegral_congr fun t ↦ ?_
      by_cases hts : t ∈ s
      · refine le_antisymm ?_
          (iSup_le fun k ↦ by dsimp [fn]; by_cases hk : t ∈ s ∩ I k <;> simp [hts, hk])
        rw [indicator_of_mem hts]
        exact (le_iSup (fun k ↦ fn k t) ⌊|t|⌋₊).trans_eq' (by simp [fn, hts, hmem_I t])
      · simp [fn, hts]
    have hk_le : ∀ k, ∫⁻ t, fn k t ∂volume ≤
        liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop := fun k ↦ by
      rw [lintegral_indicator (hs.inter measurableSet_Ioo)]
      have heq_k : ∫⁻ t in s ∩ I k, toYoungFunction Φ ‖q₀' t‖₊ ∂volume =
          ∫⁻ t in s ∩ I k, toYoungFunction Φ ‖gk k t‖₊ ∂volume :=
        lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (hq₀'_eq_ae k)).mono fun t ht ↦ by dsimp only; rw [ht])
      rw [heq_k]
      exact (hlsc_k k (s ∩ I k) (hs.inter measurableSet_Ioo) inter_subset_right).trans
        (liminf_le_liminf (Eventually.of_forall fun n ↦
          lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl))
    have hfn_meas : ∀ k, Measurable (fn k) := fun k ↦
      (hΦ.out.isYoungFunction.measurable.comp hq₀'_nn_meas).indicator (hs.inter measurableSet_Ioo)
    have hfn_mono : Monotone fn := by
      intro k₁ k₂ hk t
      by_cases h1 : t ∈ s ∩ I k₁
      · have h2 : t ∈ s ∩ I k₂ := ⟨h1.1, hI_mono hk h1.2⟩; simp [fn, h1, h2]
      · simp [fn, h1]
    rw [hsup_eq, lintegral_iSup hfn_meas hfn_mono]; exact iSup_le hk_le
  exact ⟨φ, q₀, q₀', hφ_mono, hq₀_cont, hq₀_loc, hq_loc_unif, hws_ab, hlsc_global⟩

/-- **Global diagonal Arzelà–Ascoli + weak-star sequential compactness on `ℝ`**
(modular-bounded, without `Δ₂`). -/
theorem exists_subseq_tendstoLocallyUniformly_weakStar_of_memW1PhiLoc
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {q q' : ℕ → ℝ → E}
    (hq_cont : ∀ n, Continuous (q n))
    (hq_loc : ∀ n, MemW1PhiLoc (q n) (q' n) Φ)
    (hB : ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ t ∈ Icc (-(k + 1 : ℝ)) (k + 1), ‖q n t‖ ≤ B)
    (hC : ∀ k : ℕ, ∃ C : ℝ,
      ∀ n, ∫⁻ t in Ioo (-(k + 1 : ℝ)) (k + 1), toYoungFunction Φ ‖q' n t‖₊ ∂volume ≤
        ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (q₀ q₀' : ℝ → E),
      StrictMono φ ∧ Continuous q₀ ∧ MemW1PhiLoc q₀ q₀' Φ ∧
      TendstoLocallyUniformly (fun n ↦ q (φ n)) q₀ atTop ∧
      (∀ a b : ℝ, a < b →
        ∀ v : orliczClosure E (nComplement Φ) (volume.restrict (Ioo a b)),
          Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪q' (φ n) t, v.val t⟫ ∂volume) atTop
            (𝓝 (∫ t in Ioo a b, ⟪q₀' t, v.val t⟫ ∂volume))) ∧
      (∀ s : Set ℝ, MeasurableSet s →
        ∫⁻ t in s, toYoungFunction Φ ‖q₀' t‖₊ ∂volume ≤
          liminf (fun n ↦ ∫⁻ t in s, toYoungFunction Φ ‖q' (φ n) t‖₊ ∂volume) atTop) := by
  have hR : ∀ k : ℕ, ∃ R : ℝ,
      ∀ n, luxemburgNorm Φ (q' n) (volume.restrict (Ioo (-(k + 1 : ℝ)) (k + 1))) ≤ R := fun k ↦ by
    obtain ⟨C, hCk⟩ := hC k
    exact ⟨max 1 C, fun n ↦ luxemburgNorm_le_max_one_of_orliczModular_le hΦ.out
      (by simpa only [orliczModular_def] using hCk n)⟩
  exact exists_subseq_tendstoLocallyUniformly_weakStar_of_memW1PhiLoc_norm hq_cont hq_loc hB hR

end IntervalAndDiagonalCompactness

section NonVacuityWitnesses

/-- Non-vacuity witness: the interval continuity modulus at unit step `1` is strictly positive. -/
theorem orliczIntervalModulus_one_pos {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    0 < orliczIntervalModulus Φ 1 := orliczIntervalModulus_pos hΦ zero_lt_one

/-- Positive witness: `W1PhiInterval ℝ Φ a b` is nontrivial whenever `a < b`. -/
theorem nontrivial_w1PhiInterval_real {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {a b : ℝ}
    (hab : a < b) : Nontrivial (W1PhiInterval ℝ Φ a b) := by
  have h1 := memOrlicz_const_Ioo hΦ.out (1 : ℝ) a b
  let u₀ : OrliczSpace ℝ Φ (volume.restrict (Ioo a b)) := h1.toOrliczSpace (fun _ ↦ 1)
  have hwk : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u₀
      (0 : OrliczSpace ℝ Φ (volume.restrict (Ioo a b))) 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (1 : ℝ)).congr_ae
      (OrliczSpace.coeFn_toOrliczSpace h1).symm).congr_ae_deriv OrliczSpace.coeFn_zero.symm
  refine ⟨⟨W1PhiInterval.mk u₀ 0 hwk, 0, fun h0 ↦ ?_⟩⟩
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioo a b)] 0 :=
    (OrliczSpace.coeFn_toOrliczSpace h1).symm.trans
      ((OrliczSpace.ext_iff.1 (congrArg W1PhiInterval.value h0)).trans OrliczSpace.coeFn_zero)
  have hne : (ae (volume.restrict (Ioo a b))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simp [hab])
  obtain ⟨_, ht⟩ := hae.exists; exact one_ne_zero ht

/-- **Negative witness**: a jump step function fails weak differentiability on `(a, b)`. -/
theorem not_mem_w1PhiIntervalSubmodule_step {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {a b : ℝ}
    (hab : a < b) :
    ∃ (u u' : OrliczSpace ℝ Φ (volume.restrict (Ioo a b))),
      (u, u') ∉ w1PhiIntervalSubmodule ℝ Φ a b := by
  let f : ℝ → ℝ := fun t ↦ if t < (a + b) / 2 then 0 else 1
  have hvol : (volume.restrict (Ioo a b)) (Ioo a b) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self]; exact measure_Ioo_lt_top.ne
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  have hf_mem : MemOrlicz (toYoungFunction Φ) f (volume.restrict (Ioo a b)) :=
    (memOrlicz_of_bdd_support (Φ := Φ) (hf_meas.indicator measurableSet_Ioo) measurableSet_Ioo hvol
      zero_le_one (fun t ↦ by
        by_cases ht : t ∈ Ioo a b
        · rw [indicator_of_mem ht]; dsimp [f]; split_ifs <;> norm_num
        · rw [indicator_of_notMem ht]; norm_num) (fun t ht ↦ indicator_of_notMem ht _)).congr_ae
      ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ indicator_of_mem ht f))
  refine ⟨hf_mem.toOrliczSpace f, 0, fun hmem ↦ ?_⟩
  have hwk0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f 0 1 :=
    (((mem_w1PhiIntervalSubmodule_iff _).1 hmem).congr_ae
      (OrliczSpace.coeFn_toOrliczSpace hf_mem)).congr_ae_deriv OrliczSpace.coeFn_zero
  obtain ⟨c, hc⟩ := hwk0.exists_ae_eq_const
  have hleft : (ae (volume.restrict (Ioo a ((a + b) / 2)))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simp [show a < (a + b) / 2 by linarith])
  have hright : (ae (volume.restrict (Ioo ((a + b) / 2) b))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simp [show (a + b) / 2 < b by linarith])
  have hae1 : ∀ᵐ t ∂(volume.restrict (Ioo a ((a + b) / 2))), f t = c :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (by linarith)) hc
  have hae2 : ∀ᵐ t ∂(volume.restrict (Ioo ((a + b) / 2) b)), f t = c :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith) le_rfl) hc
  obtain ⟨t₁, ht₁, ht₁_mem⟩ := (hae1.and (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨t₂, ht₂, ht₂_mem⟩ := (hae2.and (ae_restrict_mem measurableSet_Ioo)).exists
  simp only [f, ht₁_mem.2, ↓reduceIte, not_lt.2 ht₂_mem.1.le] at ht₁ ht₂; linarith

/-- **Positive witness for `MemW1PhiLoc`**: nonzero constant functions satisfy `MemW1PhiLoc`. -/
theorem exists_memW1PhiLoc_nontrivial {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    ∃ u u' : ℝ → ℝ, u ≠ 0 ∧ Continuous u ∧ MemW1PhiLoc u u' Φ :=
  ⟨fun _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun h 0), continuous_const, MemW1PhiLoc.const hΦ 1⟩

/-- **Negative witness for `MemW1PhiLoc`**: the Heaviside step function fails `MemW1PhiLoc`. -/
theorem not_memW1PhiLoc_heaviside (Φ : ℝ → ℝ) :
    ∀ u' : ℝ → ℝ, ¬ MemW1PhiLoc (fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else 0) u' Φ := by
  intro u' h; have := h.1.completeSpace
  obtain ⟨v, hv_cont, hv_ae⟩ := (h.hasWeakLineDerivOn_Ioo (-1) 1).exists_continuousOn_ae_eq
    (h.integrableOn_deriv_Ioo (-1) 1)
  have hleft : EqOn v (fun _ ↦ (0 : ℝ)) (Ioo (-1) 0) := Measure.eqOn_open_of_ae_eq
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl zero_le_one)
        hv_ae.symm, ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [ht]; simp [not_le.2 hm.2])
    isOpen_Ioo (hv_cont.mono ((Ioo_subset_Ioo le_rfl zero_le_one).trans Ioo_subset_Icc_self))
    continuousOn_const
  have hright : EqOn v (fun _ ↦ (1 : ℝ)) (Ioo 0 1) := Measure.eqOn_open_of_ae_eq
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by norm_num) le_rfl)
        hv_ae.symm, ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [ht]; simp [hm.1.le])
    isOpen_Ioo (hv_cont.mono ((Ioo_subset_Ioo (by norm_num) le_rfl).trans Ioo_subset_Icc_self))
    continuousOn_const
  have hne1 : (𝓝[Ioo (-1 : ℝ) 0] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo (by norm_num)]; exact right_mem_Icc.2 (by norm_num)
  have hne2 : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo (by norm_num)]; exact left_mem_Icc.2 (by norm_num)
  have hv0_0 : v 0 = 0 := tendsto_nhds_unique
    ((hv_cont 0 (by norm_num)).mono_left
      (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl zero_le_one))))
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hleft ht).symm))
  have hv0_1 : v 0 = 1 := tendsto_nhds_unique
    ((hv_cont 0 (by norm_num)).mono_left
      (nhdsWithin_mono _
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) le_rfl))))
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hright ht).symm))
  linarith

end NonVacuityWitnesses

end MeasureTheory

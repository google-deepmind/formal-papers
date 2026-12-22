module

public import PaperLib.Analysis.MvPolynomial.ReflectionSubspace
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Spherical Harmonic Schur Orthogonality under the Orthogonal Group Haar Probability Measure

Establishes that evaluation on the last basis vector pushes forward `TauCeti.haarProb` on
`Matrix.orthogonalGroup (Fin (n + 1)) ℝ` to `uniformSphereMeasure`, proves joint continuity of
sphere reflections and spherical harmonic pullback inner products, proves `O(d)`-irreducibility
of real spherical harmonics, and deduces Klartag's Schur orthogonality identity on
`sphericalHarmonicLpSubmodule (Fin d) k`.

## Main declarations

* `MvPolynomial.map_orthogonalGroupLastColumn_haarProb`,
  `MvPolynomial.measurePreserving_orthogonalGroupLastColumn`: orbit-map pushforward from
  `TauCeti.haarProb (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)` to `uniformSphereMeasure`.
* `MvPolynomial.continuous_sphereReflectionEquiv_uncurry`,
  `MvPolynomial.continuous_sq_norm_reflectionAvgLp_toLp`,
  `MvPolynomial.continuous_inner_spherePullbackHarmonicEquiv`: joint continuity lemmas for sphere
  reflections and spherical harmonic pullbacks.
* `MvPolynomial.integral_sq_inner_haarProb`: Klartag's Schur orthogonality identity on
  `sphericalHarmonicLpSubmodule (Fin d) k` over
  `TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace MvPolynomial

/-! ### Section 1: Orbit-map pushforward of Haar probability measure on `O(n)` -/

section OrthogonalGroupProb

private lemma orthogonalGroupMeasure_univ_ne_zero (n : ℕ) :
    TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0 := by
  intro h
  have hpos := TauCeti.orthogonalGroupVolume_pos n
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real_def, h, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Orbit-map pushforward: the pushforward of `TauCeti.haarProb` on `O(n + 1)` under
`TauCeti.orthogonalGroupLastColumn n` (`g ↦ g e_n`) is
`uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))`. -/
theorem map_orthogonalGroupLastColumn_haarProb (n : ℕ) :
    (TauCeti.haarProb (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)).map
        (TauCeti.orthogonalGroupLastColumn n) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) := by
  let μ : Measure (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
    (TauCeti.orthogonalGroupMeasure (n + 1) Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure (n + 1)
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero (n + 1)) (measure_ne_top _ _)
  have hμ_eq : μ = TauCeti.haarProb (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
    Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ _ (by rw [hμ_univ, measure_univ])
  have hS_ne_zero : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere Set.univ ≠ 0 := by
    intro h
    have h0 : TauCeti.orthogonalGroupMeasure (n + 1) Set.univ = 0 := by
      rw [TauCeti.orthogonalGroupMeasure_univ_succ, h, zero_mul]
    exact orthogonalGroupMeasure_univ_ne_zero (n + 1) h0
  rw [← hμ_eq]
  dsimp only [μ]
  rw [Measure.map_smul _ (TauCeti.continuous_orthogonalGroupLastColumn n).measurable.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure, smul_smul,
    TauCeti.orthogonalGroupMeasure_univ_succ,
    ENNReal.mul_inv (Or.inl hS_ne_zero) (Or.inl (measure_ne_top _ _)),
    mul_assoc,
    ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero n) (measure_ne_top _ _),
    mul_one, ← uniformSphereMeasure_def]

/-- `TauCeti.orthogonalGroupLastColumn n` is measure-preserving from
`TauCeti.haarProb (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)` to `uniformSphereMeasure`. -/
theorem measurePreserving_orthogonalGroupLastColumn (n : ℕ) :
    MeasurePreserving (TauCeti.orthogonalGroupLastColumn n)
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ⟨(TauCeti.continuous_orthogonalGroupLastColumn n).measurable,
    map_orthogonalGroupLastColumn_haarProb n⟩

end OrthogonalGroupProb

/-! ### Section 2: Joint continuity of sphere reflections and Klartag's Schur orthogonality -/

section SchurOrthogonality

/-- Elementary continuity of a parametric integral `x ↦ ∫ y, F x y ∂μ` for a jointly continuous
function `F : X × Y → ℝ` when `Y` is compact and `μ` is a probability measure. Avoids requiring
`FirstCountableTopology X`. -/
private lemma continuous_integral_of_continuous_uncurry {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (F : X → Y → ℝ) (hF : Continuous fun p : X × Y ↦ F p.1 p.2) :
    Continuous fun x : X ↦ ∫ y : Y, F x y ∂μ := by
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hopen : ∀ y : Y, ∃ U ∈ nhds x0, ∃ V ∈ nhds y,
      ∀ x ∈ U, ∀ y' ∈ V, |F x y' - F x0 y'| < ε / 2 := by
    intro y
    have hcont : ContinuousAt (fun p : X × Y ↦ F p.1 p.2) (x0, y) := hF.continuousAt
    have hball : {p : X × Y | dist (F p.1 p.2) (F x0 y) < ε / 4} ∈ nhds (x0, y) :=
      Metric.tendsto_nhds.mp hcont (ε / 4) (by linarith)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hball
    rcases hball with ⟨U, hU, V, hV, hUV⟩
    refine ⟨U, hU, V, hV, fun x hx y' hy' ↦ ?_⟩
    have h1 : |F x y' - F x0 y| < ε / 4 := by
      simpa [Real.dist_eq] using hUV (Set.mk_mem_prod hx hy')
    have h2 : |F x0 y' - F x0 y| < ε / 4 := by
      simpa [Real.dist_eq] using hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hy')
    have htri : |F x y' - F x0 y'| ≤ |F x y' - F x0 y| + |F x0 y' - F x0 y| := by
      simpa [abs_sub_comm (F x0 y')] using abs_sub_le (F x y') (F x0 y) (F x0 y')
    linarith
  choose U hU V hV hbound using hopen
  have hcover : (Set.univ : Set Y) ⊆ ⋃ y : Y, interior (V y) := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ interior (V y))
    (fun _ ↦ isOpen_interior) hcover
  have hU_mem : (⋂ y ∈ s, U y) ∈ nhds x0 := (Filter.biInter_finset_mem s).mpr fun y _ ↦ hU y
  refine Filter.mem_of_superset hU_mem fun x hx ↦ ?_
  have hint (z : X) : Integrable (F z) μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change dist (∫ y, F x y ∂μ) (∫ y, F x0 y ∂μ) < ε
  rw [Real.dist_eq, ← integral_sub (hint x) (hint x0)]
  have hpt (y : Y) : ‖F x y - F x0 y‖ ≤ ε / 2 := by
    obtain ⟨y0, hy0s, hy0V⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    have hxU : x ∈ U y0 := (Set.mem_iInter₂.mp hx) y0 hy0s
    exact le_of_lt (by simpa [Real.norm_eq_abs] using hbound y0 x hxU y (interior_subset hy0V))
  have hle : |∫ y, (F x y - F x0 y) ∂μ| ≤ ε / 2 := by
    calc |∫ y, (F x y - F x0 y) ∂μ|
        = ‖∫ y, (F x y - F x0 y) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖F x y - F x0 y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y : Y, (ε / 2) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ hpt)
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  linarith

/-- Joint continuity of `(u, θ) ↦ sphereReflectionEquiv u.1 θ` on `S^{d-1} × S^{d-1}`. -/
theorem continuous_sphereReflectionEquiv_uncurry {d : ℕ} :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ sphereReflectionEquiv p.1.val p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hform : (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((sphereReflectionEquiv p.1.val).toEquiv.toFun p.2 : EuclideanSpace ℝ (Fin d))) =
      fun p ↦ p.2.val - (2 * ⟪p.1.val, p.2.val⟫) • p.1.val := by
    funext p
    change (sphereReflectionEquiv p.1.val p.2 : EuclideanSpace ℝ (Fin d)) = _
    rw [coe_sphereReflectionEquiv_apply, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere p.1]
    simp only [neg_sub, two_smul, ← add_smul]
    congr 2; push_cast; ring
  rw [hform]
  have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ p.1.val :=
    continuous_subtypeVal.comp continuous_fst
  have h2 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ p.2.val :=
    continuous_subtypeVal.comp continuous_snd
  have hscalar : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ 2 * ⟪p.1.val, p.2.val⟫ :=
    continuous_const.mul (h1.inner h2)
  have hprod : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (2 * ⟪p.1.val, p.2.val⟫) • p.1.val :=
    hscalar.smul h1
  exact h2.sub hprod

/-- Continuity of `u ↦ ‖reflectionAvgLpCLM u.1 (f.toLp ...)‖²` for `f : C(S^{d-1}, ℝ)`. -/
theorem continuous_sq_norm_reflectionAvgLp_toLp {d : ℕ} [NeZero d]
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ‖reflectionAvgLpCLM u.val
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ Y)‖ ^ 2 := by
  let σd := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun u θ ↦ (reflectionAvg u.val Y θ) ^ 2
  have hnorm_sq (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ‖reflectionAvgLpCLM u.val (ContinuousMap.toLp 2 σd ℝ Y)‖ ^ 2 = ∫ θ, F u θ ∂σd := by
    rw [reflectionAvgLpCLM_toLp, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(reflectionAvg u.val Y).coeFn_toLp (p := 2) (𝕜 := ℝ) σd] with θ hθ
    rw [hθ, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
  have hjoint : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ F p.1 p.2 := by
    have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ Y p.2 := Y.continuous.comp continuous_snd
    have h2 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ Y (sphereReflectionEquiv p.1.val p.2) :=
      Y.continuous.comp (continuous_sphereReflectionEquiv_uncurry (d := d))
    have havg : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ reflectionAvg p.1.val Y p.2 :=
      ((h1.add h2).div_const 2).congr fun p ↦ (reflectionAvg_apply p.1.val Y p.2).symm
    exact havg.pow 2
  exact (continuous_integral_of_continuous_uncurry σd F hjoint).congr fun u ↦ (hnorm_sq u).symm

/-- Continuity of `g ↦ ⟪spherePullbackHarmonicEquiv g k f, h⟫` on `O(d)`. -/
theorem continuous_inner_spherePullbackHarmonicEquiv {d k : ℕ} [NeZero d]
    (f h : sphericalHarmonicLpSubmodule (Fin d) k) :
    Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k f, h⟫ := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  obtain ⟨Yf, hYf⟩ := (sphericalHarmonicEquivLp k).surjective f
  obtain ⟨Yh, hYh⟩ := (sphericalHarmonicEquivLp k).surjective h
  let σd := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let Ff : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) := Yf.val
  let Fh : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) := Yh.val
  let K : Matrix.orthogonalGroup (Fin d) ℝ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun g θ ↦ Ff ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).unitSphereEquiv θ) * Fh θ
  have heq (g : Matrix.orthogonalGroup (Fin d) ℝ) :
      ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k f, h⟫ =
        ∫ θ, K g θ ∂σd := by
    rw [← hYf, ← hYh, Submodule.coe_inner, coe_spherePullbackHarmonicEquiv_apply,
      coe_sphericalHarmonicEquivLp_apply, coe_sphericalHarmonicEquivLp_apply, spherePullbackLp_toLp,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards
      [(spherePullback (Matrix.UnitaryGroup.toLinearIsometryEquiv g) Ff).coeFn_toLp
          (p := 2) (𝕜 := ℝ) σd,
        Fh.coeFn_toLp (p := 2) (𝕜 := ℝ) σd] with θ h1 h2
    rw [h1, h2, spherePullback_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hjoint : Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ K p.1 p.2 :=
    (Ff.continuous.comp
      Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere).mul
      (Fh.continuous.comp continuous_snd)
  exact (continuous_integral_of_continuous_uncurry σd K hjoint).congr fun g ↦ (heq g).symm

/-- Any degree-`k` harmonic polynomial invariant under all orthogonal transformations fixing `e_0`
that vanishes at `e_0` is identically zero. -/
private lemma eq_zero_of_harmonic_fixed_e0_eval_zero {d k : ℕ} [NeZero d]
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ harmonicSubmodule (Fin d) ℝ k)
    (hpinv : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1) = EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1 →
      ∀ x : EuclideanSpace ℝ (Fin d), eval (U x) p = eval x p)
    (hp0 : eval (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)) p = 0) :
    p = 0 := by
  let i0 : Fin d := ⟨0, NeZero.pos d⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have hphom : p.IsHomogeneous k := (mem_harmonicSubmodule_iff.mp hp).1
  have hpΔ : laplacian p = 0 := (mem_harmonicSubmodule_iff.mp hp).2
  have hradial (t : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d))
      (hy₁ : y₁ ∈ (ℝ ∙ e0)ᗮ) (hy₂ : y₂ ∈ (ℝ ∙ e0)ᗮ) (hnorm : ‖y₁‖ = ‖y₂‖) :
      eval (t • e0 + y₁) p = eval (t • e0 + y₂) p := by
    let R := (ℝ ∙ (y₁ - y₂))ᗮ.reflection
    have hRe0 : R e0 = e0 := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]
      have h1 : ⟪y₁, e0⟫ = 0 :=
        real_inner_comm e0 y₁ ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy₁
      have h2 : ⟪y₂, e0⟫ = 0 :=
        real_inner_comm e0 y₂ ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy₂
      linarith
    have hRsum : R (t • e0 + y₁) = t • e0 + y₂ := by
      rw [map_add, map_smul, hRe0, Submodule.reflection_sub hnorm]
    rw [← hRsum, hpinv R hRe0]
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) with hd1 | hd2
  · refine hphom.eq_zero_of_forall_eval_eq_zero fun x ↦ ?_
    have hx : x = x i0 • (e0 : Fin d → ℝ) := by
      ext j; have hj : j = i0 := Fin.ext (by omega); subst hj; simp [e0, i0]
    rw [hx, hphom.eval_smul, hp0, mul_zero]
  · let i1 : Fin d := ⟨1, hd2⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i1 1
    let r2' : MvPolynomial (Fin d) ℝ := ∑ j ∈ Finset.univ.erase i0, X j ^ 2
    let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ :=
      aeval fun j : Fin d ↦
        if j = i0 then (1 : Polynomial ℝ) else if j = i1 then Polynomial.X else 0
    have hφ_C (a : ℝ) : φ (C a) = Polynomial.C a := by
      change aeval _ (C a) = Polynomial.C a
      rw [aeval_C, Polynomial.algebraMap_eq]
    have hφ_eval (q : MvPolynomial (Fin d) ℝ) (s : ℝ) :
        (φ q).eval s = eval (e0 + s • e1 : EuclideanSpace ℝ (Fin d)) q := by
      have hcomp : Polynomial.aeval s (φ q) =
          aeval (fun j : Fin d ↦ Polynomial.aeval s
            (if j = i0 then (1 : Polynomial ℝ) else if j = i1 then Polynomial.X else 0)) q := by
        simpa [φ] using comp_aeval_apply (R := ℝ)
          (fun j : Fin d ↦
            if j = i0 then (1 : Polynomial ℝ) else if j = i1 then Polynomial.X else 0)
          (Polynomial.aeval s) q
      change Polynomial.aeval s (φ q) =
        aeval (fun j ↦ (e0 + s • e1 : EuclideanSpace ℝ (Fin d)) j) q
      rw [hcomp]; congr 1; ext j
      have h0 : e0.ofLp j = if j = i0 then 1 else 0 := by simp [e0, EuclideanSpace.single]
      have h1 : e1.ofLp j = if j = i1 then 1 else 0 := by simp [e1, EuclideanSpace.single]
      simp only [aeval_X]
      change Polynomial.aeval s
          (if j = i0 then (1 : Polynomial ℝ) else if j = i1 then Polynomial.X else 0) =
        e0.ofLp j + s * e1.ofLp j
      rw [h0, h1]
      by_cases hj0 : j = i0
      · subst hj0; simp [hi01]
      · by_cases hj1 : j = i1
        · subst hj1; simp [hi01.symm]
        · simp [hj0, hj1]
    have he1_orth : e1 ∈ (ℝ ∙ e0)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [e0, e1, EuclideanSpace.inner_single_left, hi01]
    have hφ_odd_zero (n : ℕ) (hn : Odd n) : (φ p).coeff n = 0 := by
      have hpoly : (φ p).comp (-Polynomial.X) = φ p := by
        apply Polynomial.funext; intro s
        rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hφ_eval, hφ_eval]
        simpa using hradial 1 ((-s) • e1) (s • e1) (Submodule.smul_mem _ _ he1_orth)
          (Submodule.smul_mem _ _ he1_orth) (by simp [norm_smul])
      have hcomp_coeff : ((φ p).comp (-Polynomial.X)).coeff n =
          (-1 : ℝ) ^ n * (φ p).coeff n := by
        have hneg : (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X := by
          simp
        rw [hneg, Polynomial.comp_C_mul_X_coeff, mul_comm]
      have hc := congrArg (fun q : Polynomial ℝ ↦ q.coeff n) hpoly
      rw [hcomp_coeff, hn.neg_one_pow] at hc
      linarith
    have hφ_deg : (φ p).natDegree ≤ k := by
      rw [p.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [monomial_eq, map_mul, hφ_C, Finsupp.prod, map_prod]
      have hdeg_s : s.sum (fun _ n ↦ n) = k := by
        simpa [Finsupp.weight_apply] using hphom (mem_support_iff.mp hs)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans (hdeg_s ▸ Finset.sum_le_sum fun j _ ↦ ?_)
      rw [map_pow]
      have hle1 : (φ (X j)).natDegree ≤ 1 := by simp only [φ, aeval_X]; split_ifs <;> simp
      exact Polynomial.natDegree_pow_le.trans
        ((Nat.mul_le_mul_left (s j) hle1).trans_eq (mul_one _))
    let c (m : ℕ) : ℝ := (φ p).coeff (2 * m)
    let Pc : MvPolynomial (Fin d) ℝ :=
      ∑ m ∈ Finset.range (k / 2 + 1), C (c m) * X i0 ^ (k - 2 * m) * r2' ^ m
    have hr2'_hom : r2'.IsHomogeneous 2 :=
      IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X ℝ j).pow 2
    have hPc_hom : Pc.IsHomogeneous k := by
      refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
      have hmle : 2 * m ≤ k := by have := Finset.mem_range.mp hm; omega
      have h1 := ((isHomogeneous_C (Fin d) (c m)).mul
        ((isHomogeneous_X ℝ i0).pow (k - 2 * m))).mul (hr2'_hom.pow m)
      have hdeg : 0 + 1 * (k - 2 * m) + 2 * m = k := by omega
      rwa [hdeg] at h1
    have hp_eq_Pc : p = Pc := by
      refine sub_eq_zero.mp ((hphom.sub hPc_hom).eq_zero_of_forall_eval_eq_zero fun x ↦ ?_)
      rw [map_sub, sub_eq_zero]
      have hne_eq (x : Fin d → ℝ) (hx0 : x i0 ≠ 0) : eval x p = eval x Pc := by
        let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
        let y : EuclideanSpace ℝ (Fin d) := v - x i0 • e0
        have hy_orth : y ∈ (ℝ ∙ e0)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
          have hve0 : ⟪e0, v⟫ = x i0 := by simp [e0, v, EuclideanSpace.inner_single_left]
          have he0e0 : ⟪e0, e0⟫ = 1 := by simp [e0]
          rw [hve0, he0e0]; ring
        let s : ℝ := ‖y‖ / x i0
        have hstep1 : eval x p = eval (x i0 • e0 + ‖y‖ • e1 : EuclideanSpace ℝ (Fin d)) p := by
          have hv_eq : v = x i0 • e0 + y := (add_sub_cancel (x i0 • e0) v).symm
          have hx_eq : x = (x i0 • e0 + y : EuclideanSpace ℝ (Fin d)).ofLp := by
            rw [← hv_eq]
          conv_lhs => rw [hx_eq]
          exact hradial (x i0) y (‖y‖ • e1) hy_orth (Submodule.smul_mem _ _ he1_orth)
            (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]; simp [e1])
        have hscale : (x i0 • e0 + ‖y‖ • e1 : EuclideanSpace ℝ (Fin d)).ofLp =
            x i0 • (e0 + s • e1 : EuclideanSpace ℝ (Fin d)).ofLp := by
          ext j; simp only [Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hx0]
        rw [hstep1, hscale, hphom.eval_smul, ← hφ_eval p s]
        have hφ_sum : (φ p).eval s = ∑ m ∈ Finset.range (k / 2 + 1), c m * s ^ (2 * m) := by
          rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by omega)]
          have hsplit : ∑ n ∈ Finset.range (k + 1), (φ p).coeff n * s ^ n =
              ∑ n ∈ (Finset.range (k + 1)).filter Even, (φ p).coeff n * s ^ n := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hne ↦ ?_
            simp only [Finset.mem_filter, hn, true_and] at hne
            rw [hφ_odd_zero n (Nat.not_even_iff_odd.mp hne), zero_mul]
          rw [hsplit]
          refine Finset.sum_nbij (fun n ↦ n / 2)
            (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega)
            (fun n₁ hn₁ n₂ hn₂ hdiv ↦ by
              have h1 := (Finset.mem_filter.mp hn₁).2
              have h2 := (Finset.mem_filter.mp hn₂).2
              rcases h1 with ⟨r₁, rfl⟩; rcases h2 with ⟨r₂, rfl⟩
              dsimp only at hdiv; omega)
            (fun m hm ↦ ⟨2 * m,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
                have := Finset.mem_range.mp hm; omega), ⟨m, by omega⟩⟩,
              by dsimp only; omega⟩)
            (fun n hn ↦ by
              rcases (Finset.mem_filter.mp hn).2 with ⟨r, rfl⟩
              simp [c, show (r + r) / 2 = r by omega, show 2 * r = r + r by omega])
        rw [hφ_sum, Finset.mul_sum]
        have hr2'_val : eval x r2' = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [r2', map_sum, map_pow, eval_X]
          have hy_coord (j : Fin d) : y j = if j = i0 then 0 else x j := by
            have h0 : e0.ofLp j = if j = i0 then 1 else 0 := by simp [e0, EuclideanSpace.single]
            simp only [y, PiLp.sub_apply, PiLp.smul_apply, v, smul_eq_mul, h0]
            split_ifs with hj <;> simp [hj]
          simp_rw [hy_coord]; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        simp only [Pc, map_sum, map_mul, map_pow, eval_C, eval_X, hr2'_val]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmle : 2 * m ≤ k := by have := Finset.mem_range.mp hm; omega
        dsimp only [s]; rw [div_pow, pow_mul,
          show x i0 ^ k = x i0 ^ (k - 2 * m) * x i0 ^ (2 * m) by
            rw [← pow_add, Nat.sub_add_cancel hmle]]
        have hxpow : x i0 ^ (2 * m) ≠ 0 := pow_ne_zero _ hx0
        field_simp
      by_cases hx0 : x i0 ≠ 0
      · exact hne_eq x hx0
      · push Not at hx0
        have hcont (q : MvPolynomial (Fin d) ℝ) :
            Continuous fun t : ℝ ↦ eval (fun j ↦ x j + if j = i0 then t else 0) q := by
          induction q using MvPolynomial.induction_on with
          | C a => simpa using continuous_const
          | add q₁ q₂ h1 h2 =>
            simp_rw [map_add]
            exact h1.add h2
          | mul_X q₁ j h1 =>
            simp_rw [map_mul, eval_X]
            refine h1.mul ?_
            by_cases hj : j = i0
            · simp only [hj, ↓reduceIte]; exact continuous_const.add continuous_id
            · simp only [hj, ↓reduceIte]; exact continuous_const
        have hlim : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          continuousWithinAt_id
        have hcongr : (fun t : ℝ ↦ eval (fun j ↦ x j + if j = i0 then t else 0) p) =ᶠ[
            nhdsWithin 0 {0}ᶜ]
            fun t : ℝ ↦ eval (fun j ↦ x j + if j = i0 then t else 0) Pc :=
          eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ hne_eq _ (by simpa [hx0] using ht)
        simpa using tendsto_nhds_unique (((hcont p).tendsto 0).comp hlim |>.congr' hcongr)
          (((hcont Pc).tendsto 0).comp hlim)
    have hc0 : c 0 = 0 := by
      dsimp only [c]
      rw [mul_zero, Polynomial.coeff_zero_eq_eval_zero, hφ_eval, zero_smul, add_zero]
      exact hp0
    have hφ_Δ : φ (laplacian Pc) = 0 := by rw [← hp_eq_Pc, hpΔ, map_zero]
    have hr2'_pderiv (j : Fin d) (hj : j ≠ i0) : pderiv j r2' = 2 * X j := by
      simp only [r2', map_sum]
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [pderiv_X, hlj])
        (fun h ↦ (h (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).elim)]
      simp [sq]; ring
    have hr2'_pderiv_i0 : pderiv i0 r2' = 0 := by
      simp only [r2', map_sum]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [pderiv_X, (Finset.ne_of_mem_erase hj).symm]
    have hpderiv_nat (j : Fin d) (n : ℕ) : pderiv j (n : MvPolynomial (Fin d) ℝ) = 0 := by
      have hC : (n : MvPolynomial (Fin d) ℝ) = C (n : ℝ) := by simp
      rw [hC, pderiv_C]
    have hΔ_r2'_pow (m : ℕ) :
        ∑ j ∈ Finset.univ.erase i0, pderiv j (pderiv j (r2' ^ (m + 1))) =
          C ((2 * (m + 1) * (2 * m + (d - 1)) : ℕ) : ℝ) * r2' ^ m := by
      have hterm (j : Fin d) (hj : j ∈ Finset.univ.erase i0) :
          pderiv j (pderiv j (r2' ^ (m + 1))) =
            C ((2 * (m + 1) : ℕ) : ℝ) * r2' ^ m +
            C ((4 * (m + 1) * m : ℕ) : ℝ) * X j ^ 2 * r2' ^ (m - 1) := by
        have hj0 : j ≠ i0 := Finset.ne_of_mem_erase hj
        rw [pderiv_pow, hr2'_pderiv j hj0, mul_assoc, pderiv_mul, hpderiv_nat, zero_mul,
          zero_add, pderiv_mul]
        have h2 : pderiv j (2 * X j : MvPolynomial (Fin d) ℝ) = 2 := by
          rw [pderiv_mul, show pderiv j (2 : MvPolynomial (Fin d) ℝ) = 0 from hpderiv_nat j 2,
            zero_mul, zero_add, pderiv_X_self, mul_one]
        rw [h2]
        cases m with
        | zero =>
          simp only [Nat.add_sub_cancel, pow_zero, zero_mul, Nat.zero_sub, Nat.cast_zero,
            mul_zero, map_zero, add_zero, one_mul, mul_one]
          have h1 : pderiv j (1 : MvPolynomial (Fin d) ℝ) = 0 := by simp
          rw [h1, zero_mul, zero_add]
          simp only [map_natCast]; push_cast; ring
        | succ m' =>
          rw [pderiv_pow, hr2'_pderiv j hj0, Nat.add_sub_cancel]
          simp only [map_natCast]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      have hsumX : ∑ j ∈ Finset.univ.erase i0,
          C ((4 * (m + 1) * m : ℕ) : ℝ) * X j ^ 2 * r2' ^ (m - 1) =
          C ((4 * (m + 1) * m : ℕ) : ℝ) * r2' ^ m := by
        cases m with
        | zero => simp
        | succ m' =>
          rw [Nat.add_sub_cancel, ← Finset.sum_mul, ← Finset.mul_sum]
          change _ * r2' * r2' ^ m' = _; rw [mul_assoc, ← pow_succ']
      rw [hsumX, nsmul_eq_mul]
      have hcast : ((2 * (m + 1) * (2 * m + (d - 1)) : ℕ) : MvPolynomial (Fin d) ℝ) =
          ((d - 1 : ℕ) : MvPolynomial (Fin d) ℝ) * ((2 * (m + 1) : ℕ) : MvPolynomial (Fin d) ℝ) +
          ((4 * (m + 1) * m : ℕ) : MvPolynomial (Fin d) ℝ) := by push_cast; ring
      simp only [map_natCast, hcast]; ring
    have hφ_r2' : φ r2' = Polynomial.X ^ 2 := by
      simp only [r2', map_sum, map_pow, φ, aeval_X]
      rw [Finset.sum_eq_single i1 (fun j hj hji1 ↦ by simp [Finset.ne_of_mem_erase hj, hji1])
        (fun h ↦ (h (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).elim)]
      simp [hi01.symm]
    have hφ_lap_term (m : ℕ) (_ : m ∈ Finset.range (k / 2 + 1)) :
        φ (laplacian (C (c m) * X i0 ^ (k - 2 * m) * r2' ^ m)) =
          Polynomial.C (c m * ((k - 2 * m) * (k - 2 * m - 1) : ℕ)) * Polynomial.X ^ (2 * m) +
          (if m = 0 then 0 else
            Polynomial.C (c m * (2 * m * (2 * (m - 1) + (d - 1)) : ℕ)) *
              Polynomial.X ^ (2 * (m - 1))) := by
      rw [laplacian_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), map_add]
      congr 1
      · have h1 : pderiv i0 (C (c m) * X i0 ^ (k - 2 * m) * r2' ^ m) =
            C (c m) * pderiv i0 (X i0 ^ (k - 2 * m)) * r2' ^ m := by
          rw [pderiv_mul, pderiv_pow, hr2'_pderiv_i0, mul_zero, mul_zero, add_zero, pderiv_C_mul]
        have h2 : pderiv i0 (pderiv i0 (C (c m) * X i0 ^ (k - 2 * m) * r2' ^ m)) =
            C (c m) * pderiv i0 (pderiv i0 (X i0 ^ (k - 2 * m))) * r2' ^ m := by
          rw [h1, pderiv_mul, show pderiv i0 (r2' ^ m) = 0 by
            rw [pderiv_pow, hr2'_pderiv_i0, mul_zero], mul_zero, add_zero, pderiv_C_mul]
        rw [h2, map_mul, map_mul, hφ_C]
        have hφ_r2'm : φ (r2' ^ m) = Polynomial.X ^ (2 * m) := by
          rw [map_pow, hφ_r2', ← pow_mul]
        have hp2 : φ (pderiv i0 (pderiv i0 (X i0 ^ (k - 2 * m)))) =
            Polynomial.C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) := by
          cases k - 2 * m with
          | zero => simp
          | succ a =>
            rw [pderiv_pow, pderiv_X_self, mul_one, pderiv_mul, hpderiv_nat, zero_mul, zero_add]
            cases a with
            | zero => simp
            | succ b =>
              rw [pderiv_pow, pderiv_X_self, mul_one, map_mul, map_natCast, map_mul, map_natCast,
                map_pow]
              simp [φ]
        rw [hφ_r2'm, hp2]; simp [mul_assoc]
      · have hj_eq (j : Fin d) (hj : j ∈ Finset.univ.erase i0) :
            pderiv j (pderiv j (C (c m) * X i0 ^ (k - 2 * m) * r2' ^ m)) =
              C (c m) * X i0 ^ (k - 2 * m) * pderiv j (pderiv j (r2' ^ m)) := by
          have hX0 : pderiv j (X i0 ^ (k - 2 * m) : MvPolynomial (Fin d) ℝ) = 0 := by
            rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm, mul_zero]
          rw [pderiv_mul, pderiv_C_mul, hX0, mul_zero, zero_mul, zero_add,
            pderiv_mul, pderiv_C_mul, hX0, mul_zero, zero_mul, zero_add]
        rw [Finset.sum_congr rfl hj_eq, ← Finset.mul_sum]
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hΔ_r2'_pow m', map_mul, map_mul, hφ_C, map_pow, show φ (X i0) = 1 by simp [φ],
            one_pow, mul_one, map_mul, hφ_C, map_pow, hφ_r2', ← pow_mul, mul_comm 2 m']
          simp [mul_assoc]
    have hc_zero : ∀ m, m < k / 2 + 1 → c m = 0 := by
      intro m
      induction m with
      | zero => intro _; exact hc0
      | succ m ih =>
        intro hm
        have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (2 * m)) hφ_Δ
        rw [Polynomial.coeff_zero] at hcoeff
        have hsum_lap : φ (laplacian Pc) =
            ∑ r ∈ Finset.range (k / 2 + 1),
              (Polynomial.C (c r * ((k - 2 * r) * (k - 2 * r - 1) : ℕ)) * Polynomial.X ^ (2 * r) +
                if r = 0 then 0 else
                  Polynomial.C (c r * (2 * r * (2 * (r - 1) + (d - 1)) : ℕ)) *
                    Polynomial.X ^ (2 * (r - 1))) := by
          simp only [Pc, map_sum]; exact Finset.sum_congr rfl hφ_lap_term
        have hcoeff_sum (s : Finset ℕ) (F : ℕ → Polynomial ℝ) :
            (∑ r ∈ s, F r).coeff (2 * m) = ∑ r ∈ s, (F r).coeff (2 * m) :=
          map_sum (Polynomial.lcoeff ℝ (2 * m)) F s
        rw [hsum_lap, hcoeff_sum] at hcoeff
        simp_rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] at hcoeff
        rw [Finset.sum_add_distrib] at hcoeff
        have hsum1 : ∑ r ∈ Finset.range (k / 2 + 1),
            (if 2 * m = 2 * r then c r * ((k - 2 * r) * (k - 2 * r - 1) : ℕ) else 0) =
            c m * ((k - 2 * m) * (k - 2 * m - 1) : ℕ) := by
          rw [Finset.sum_eq_single m (fun r _ hrm ↦ by simp [show 2 * m ≠ 2 * r by omega])
            (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)]
          simp
        have hsum2 : ∑ r ∈ Finset.range (k / 2 + 1),
            (if r = 0 then (0 : Polynomial ℝ) else
              Polynomial.C (c r * (2 * r * (2 * (r - 1) + (d - 1)) : ℕ)) *
                Polynomial.X ^ (2 * (r - 1))).coeff (2 * m) =
            c (m + 1) * (2 * (m + 1) * (2 * m + (d - 1)) : ℕ) := by
          rw [Finset.sum_eq_single (m + 1)
            (fun r _ hrm ↦ by
              split_ifs with hr0
              · simp
              · rw [Polynomial.coeff_C_mul_X_pow]; simp [show 2 * m ≠ 2 * (r - 1) by omega])
            (fun h ↦ (h (Finset.mem_range.mpr hm)).elim)]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        rw [hsum1, hsum2, ih (by omega), zero_mul, zero_add] at hcoeff
        have hpos_fac : ((2 * (m + 1) * (2 * m + (d - 1)) : ℕ) : ℝ) ≠ 0 := by
          have h1 : 0 < 2 * (m + 1) * (2 * m + (d - 1)) :=
            Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos m)) (by omega)
          exact Nat.cast_ne_zero.mpr h1.ne'
        exact (mul_eq_zero.mp hcoeff).resolve_right hpos_fac
    rw [hp_eq_Pc]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [hc_zero m (Finset.mem_range.mp hm), map_zero, zero_mul, zero_mul]

/-- Generic helper: if a linear isometry `E` on an inner product space fixes a vector `z` and
leaves a complete subspace `K` invariant, then `E` fixes `K.starProjection z`. -/
private lemma starProjection_fixed_of_linearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [CompleteSpace K] (U : E ≃ₗᵢ[ℝ] E)
    (hK_inv : ∀ f ∈ K, U f ∈ K) (hK_inv_symm : ∀ f ∈ K, U.symm f ∈ K)
    {z : E} (hz : U z = z) :
    U (K.starProjection z) = K.starProjection z := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK_inv _ (Submodule.starProjection_apply_mem K z)) fun w hw ↦ ?_).symm
  rw [show z - U (K.starProjection z) = U (z - K.starProjection z) by rw [map_sub, hz],
    ← U.symm.inner_map_map, U.symm_apply_apply]
  exact Submodule.starProjection_inner_eq_zero z (U.symm w) (hK_inv_symm w hw)

/-- Generic helper: if `U` is a linear isometry preserving `K` and `K`'s orthogonal complement,
then `Kᗮ` is also `U`-invariant. -/
private lemma orthogonal_mem_of_linearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Submodule ℝ E} (U : E ≃ₗᵢ[ℝ] E) (hK_inv_symm : ∀ f ∈ K, U.symm f ∈ K)
    {f : E} (hf : f ∈ Kᗮ) : U f ∈ Kᗮ := fun w hw ↦ by
  rw [← U.symm.inner_map_map, U.symm_apply_apply]
  exact hf (U.symm w) (hK_inv_symm w hw)

/-- Generic helper: adjoint identity `⟪U x, y⟫ = ⟪x, U.symm y⟫` for a linear isometry equivalence
over `ℝ`. -/
private lemma inner_linearIsometryEquiv_left
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪U x, y⟫ = ⟪x, U.symm y⟫ := by
  rw [← U.symm.inner_map_map, U.symm_apply_apply]

private lemma harmonic_orthogonal_zonal_contradiction {d k : ℕ} [NeZero d]
    {f1 f2 : sphericalHarmonicLpSubmodule (Fin d) k}
    (hf1_ne : f1 ≠ 0) (hf2_ne : f2 ≠ 0) (horth : ⟪f1, f2⟫ = 0)
    (hfix1 : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1) =
        EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1 →
      spherePullbackHarmonicEquiv U k f1 = f1)
    (hfix2 : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1) =
        EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1 →
      spherePullbackHarmonicEquiv U k f2 = f2) : False := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  rcases mem_sphericalHarmonicSubmodule_iff.mp ((sphericalHarmonicEquivLp k).symm f1).property with
    ⟨p1, hp1, hp1_eq⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp ((sphericalHarmonicEquivLp k).symm f2).property with
    ⟨p2, hp2, hp2_eq⟩
  have hinv_poly {f : sphericalHarmonicLpSubmodule (Fin d) k} {p : MvPolynomial (Fin d) ℝ}
      (hp : p ∈ harmonicSubmodule (Fin d) ℝ k)
      (hpeq : sphereEval p = ((sphericalHarmonicEquivLp k).symm f : C(_, ℝ)))
      (hfix : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), U e0 = e0 →
        spherePullbackHarmonicEquiv U k f = f) :
      ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), U e0 = e0 →
        ∀ x : EuclideanSpace ℝ (Fin d), eval (U x) p = eval x p := by
    intro U hU x
    have hcont : spherePullback U (sphereEval p) = sphereEval p := by
      have hlp := congrArg Subtype.val (hfix U hU)
      rw [coe_spherePullbackHarmonicEquiv_apply,
        ← (sphericalHarmonicEquivLp k).apply_symm_apply f,
        coe_sphericalHarmonicEquivLp_apply, spherePullbackLp_toLp, ← hpeq] at hlp
      exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) hlp
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hUx : U x ≠ 0 := by simpa using hx
      have h1 : eval (fun i ↦ x i) p = ‖x‖ ^ k * sphereEval p
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
        simpa using
          (mem_harmonicSubmodule_iff.mp hp).1.eval_algebraMap_eq_norm_pow_smul_sphereEval hx
      have h2 : eval (fun i ↦ (U x) i) p = ‖U x‖ ^ k * sphereEval p
          ⟨‖U x‖⁻¹ • U x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hUx)⟩ := by
        simpa using
          (mem_harmonicSubmodule_iff.mp hp).1.eval_algebraMap_eq_norm_pow_smul_sphereEval hUx
      have hnorm : ‖U x‖ = ‖x‖ := U.norm_map x
      have hu_eq : (⟨‖U x‖⁻¹ • U x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hUx)⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
          U.unitSphereEquiv
            ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
        ext; simp [hnorm, map_smul]
      have hev := congrArg (fun g : C(_, ℝ) ↦
        g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩) hcont
      rw [spherePullback_apply, ← hu_eq] at hev
      change eval (fun i ↦ (U x) i) p = eval (fun i ↦ x i) p
      rw [h2, h1, hev, hnorm]
  have hp1_inv := hinv_poly hp1 hp1_eq hfix1
  have hp2_inv := hinv_poly hp2 hp2_eq hfix2
  have hp1_e0_ne : eval e0 p1 ≠ 0 := fun h0 ↦ hf1_ne <| by
    have hp1_zero : p1 = 0 := eq_zero_of_harmonic_fixed_e0_eval_zero hp1 hp1_inv h0
    apply (sphericalHarmonicEquivLp k).symm.injective
    rw [map_zero]; apply Subtype.ext
    exact hp1_eq.symm.trans (by rw [hp1_zero, map_zero, Submodule.coe_zero])
  let a1 : ℝ := eval e0 p1
  let a2 : ℝ := eval e0 p2
  let q : MvPolynomial (Fin d) ℝ := a2 • p1 - a1 • p2
  have hq_zero : q = 0 := eq_zero_of_harmonic_fixed_e0_eval_zero
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ hp1) (Submodule.smul_mem _ _ hp2))
    (fun U hU x ↦ by
      simp only [q, map_sub, smul_eq_C_mul, map_mul, eval_C, hp1_inv U hU x, hp2_inv U hU x])
    (by simp only [q, map_sub, smul_eq_C_mul, map_mul, eval_C, a1, a2]; ring)
  have hf_dep : a2 • f1 = a1 • f2 := by
    apply (sphericalHarmonicEquivLp k).symm.injective; apply Subtype.ext
    rw [map_smul, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      ← hp1_eq, ← hp2_eq, ← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub]
    change sphereEval q = 0; rw [hq_zero, map_zero]
  have hinner := congrArg (fun x ↦ ⟪x, f2⟫) hf_dep
  have hl : ⟪a2 • f1, f2⟫ = a2 * ⟪f1, f2⟫ := real_inner_smul_left f1 f2 a2
  have hr : ⟪a1 • f2, f2⟫ = a1 * ⟪f2, f2⟫ := real_inner_smul_left f2 f2 a1
  rw [hl, hr, horth, mul_zero, real_inner_self_eq_norm_sq] at hinner
  exact hp1_e0_ne ((mul_eq_zero.mp hinner.symm).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf2_ne)))

/-- Every symmetric `O(d)`-equivariant operator on `sphericalHarmonicLpSubmodule (Fin d) k` is a
scalar multiple of the identity (`O(d)`-irreducibility of real spherical harmonics). -/
private lemma exists_unique_eigenspace_top_of_orthogonal_comm {d k : ℕ} [NeZero d]
    (T : sphericalHarmonicLpSubmodule (Fin d) k →L[ℝ] sphericalHarmonicLpSubmodule (Fin d) k)
    (hTsym : T.toLinearMap.IsSymmetric)
    (hTcomm : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ f, T (spherePullbackHarmonicEquiv U k f) = spherePullbackHarmonicEquiv U k (T f)) :
    ∃ c : ℝ, ∀ f, T f = c • f := by
  let V := sphericalHarmonicLpSubmodule (Fin d) k
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | hpos
  · have : Subsingleton V := Module.finrank_zero_iff.mp h0
    exact ⟨0, fun f ↦ Subsingleton.elim _ _⟩
  · let n := Module.finrank ℝ V
    let b := hTsym.eigenvectorBasis (rfl : Module.finrank ℝ V = n)
    let i0 : Fin n := ⟨0, hpos⟩
    let c : ℝ := hTsym.eigenvalues rfl i0
    let W : Submodule ℝ V := Module.End.eigenspace (T : V →ₗ[ℝ] V) c
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have hmem : b i0 ∈ W := (hTsym.hasEigenvector_eigenvectorBasis rfl i0).1
      rw [hbot, Submodule.mem_bot] at hmem
      exact (hTsym.hasEigenvector_eigenvectorBasis rfl i0).2 hmem
    have hW_inv (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {f : V}
        (hf : f ∈ W) : spherePullbackHarmonicEquiv U k f ∈ W := by
      rw [Module.End.mem_eigenspace_iff] at hf ⊢
      change T (spherePullbackHarmonicEquiv U k f) = c • spherePullbackHarmonicEquiv U k f
      rw [hTcomm U f]
      exact (congrArg (spherePullbackHarmonicEquiv U k) hf).trans (map_smul _ c f)
    suffices hW_top : W = ⊤ by
      refine ⟨c, fun f ↦ ?_⟩
      have hf : f ∈ W := by rw [hW_top]; trivial
      exact Module.End.mem_eigenspace_iff.mp hf
    have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    have : CompleteSpace W := W.isComplete_of_finiteDimensional.completeSpace_coe
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    let ξ0 : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨e0, by simp [e0]⟩
    have hproj_ne_zero (K : Submodule ℝ V) [CompleteSpace K] (hK_ne : K ≠ ⊥)
        (hK_inv : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ f ∈ K, spherePullbackHarmonicEquiv U k f ∈ K) :
        K.starProjection (sphericalHarmonicEquivLp k (zonalHarmonic k ξ0)) ≠ 0 := by
      intro hzero
      have hK_all (f : V) (hf : f ∈ K) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
          ((sphericalHarmonicEquivLp k).symm f : C(_, ℝ)) ξ = 0 := by
        obtain ⟨U, hU⟩ := MulAction.exists_smul_eq
          (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) ξ ξ0
        have hU_eq : U.unitSphereEquiv ξ = ξ0 := hU
        have hZ : spherePullbackHarmonicEquiv U k
            (sphericalHarmonicEquivLp k (zonalHarmonic k ξ0)) =
            sphericalHarmonicEquivLp k (zonalHarmonic k ξ) := by
          apply Subtype.ext
          rw [coe_spherePullbackHarmonicEquiv_apply, coe_sphericalHarmonicEquivLp_apply,
            coe_sphericalHarmonicEquivLp_apply, spherePullbackLp_toLp]
          congr 1; ext η
          rw [spherePullback_apply, ← hU_eq, zonalHarmonic_map_linearIsometryEquiv]
        have hinner0 : ⟪sphericalHarmonicEquivLp k (zonalHarmonic k ξ0),
            spherePullbackHarmonicEquiv U.symm k f⟫ = 0 := by
          simpa [hzero] using Submodule.starProjection_inner_eq_zero (K := K)
            (sphericalHarmonicEquivLp k (zonalHarmonic k ξ0))
            (spherePullbackHarmonicEquiv U.symm k f) (hK_inv U.symm f hf)
        rw [← (spherePullbackHarmonicEquiv U k).inner_map_map, hZ,
          ← spherePullbackHarmonicEquiv_symm, LinearIsometryEquiv.apply_symm_apply,
          ← (sphericalHarmonicEquivLp k).apply_symm_apply f,
          inner_sphericalHarmonicEquivLp_zonalHarmonic] at hinner0
        exact hinner0
      apply hK_ne; rw [Submodule.eq_bot_iff]; intro f hf
      apply (sphericalHarmonicEquivLp k).symm.injective; rw [map_zero]
      exact Subtype.ext (ContinuousMap.ext fun ξ ↦ hK_all f hf ξ)
    have hproj_fixed (K : Submodule ℝ V) [CompleteSpace K]
        (hK_inv : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ f ∈ K, spherePullbackHarmonicEquiv U k f ∈ K)
        (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (hUe0 : U e0 = e0) :
        spherePullbackHarmonicEquiv U k
          (K.starProjection (sphericalHarmonicEquivLp k (zonalHarmonic k ξ0))) =
          K.starProjection (sphericalHarmonicEquivLp k (zonalHarmonic k ξ0)) := by
      have hUξ0 : U.unitSphereEquiv ξ0 = ξ0 := by
        apply Subtype.ext
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        exact hUe0
      have hZ : spherePullbackHarmonicEquiv U k
          (sphericalHarmonicEquivLp k (zonalHarmonic k ξ0)) =
          sphericalHarmonicEquivLp k (zonalHarmonic k ξ0) := by
        apply Subtype.ext
        rw [coe_spherePullbackHarmonicEquiv_apply, coe_sphericalHarmonicEquivLp_apply,
          spherePullbackLp_toLp]
        congr 1; ext η
        rw [spherePullback_apply]
        conv_lhs => rw [← hUξ0]
        exact zonalHarmonic_map_linearIsometryEquiv k U ξ0 η
      exact starProjection_fixed_of_linearIsometryEquiv K (spherePullbackHarmonicEquiv U k)
        (hK_inv U) (fun f hf ↦ hK_inv U.symm f hf) hZ
    by_contra hW_ne_top
    have hWperp_ne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ hW_ne_top <| by
      have htop := congrArg Submodule.orthogonal hbot
      rwa [Submodule.bot_orthogonal_eq_top, Submodule.orthogonal_orthogonal] at htop
    have hWperp_inv (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {f : V}
        (hf : f ∈ Wᗮ) : spherePullbackHarmonicEquiv U k f ∈ Wᗮ :=
      orthogonal_mem_of_linearIsometryEquiv (spherePullbackHarmonicEquiv U k)
        (fun w hw ↦ hW_inv U.symm hw) hf
    have : CompleteSpace Wᗮ := Wᗮ.isComplete_of_finiteDimensional.completeSpace_coe
    exact harmonic_orthogonal_zonal_contradiction
      (hproj_ne_zero W hW_ne_bot (fun U _ hf ↦ hW_inv U hf))
      (hproj_ne_zero Wᗮ hWperp_ne_bot (fun U _ hf ↦ hWperp_inv U hf))
      (Submodule.inner_right_of_mem_orthogonal
        (Submodule.starProjection_apply_mem W _) (Submodule.starProjection_apply_mem Wᗮ _))
      (hproj_fixed W fun U _ hf ↦ hW_inv U hf)
      (hproj_fixed Wᗮ fun U _ hf ↦ hWperp_inv U hf)

/-- Generic helper: `⟪∫ g, F g ∂μ, w⟫ = ∫ g, ⟪F g, w⟫ ∂μ` in any real Hilbert space. -/
private lemma real_inner_integral_left {G E : Type*} [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : G → E} (hF : Integrable F μ) (w : E) :
    ⟪∫ g, F g ∂μ, w⟫ = ∫ g, ⟪F g, w⟫ ∂μ := by
  rw [real_inner_comm, ← integral_inner hF w]
  exact integral_congr_ae (ae_of_all _ fun g ↦ real_inner_comm (F g) w)

private lemma spherePullbackHarmonicEquiv_inv {d : ℕ} (k : ℕ)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g⁻¹) k =
      (spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k).symm := by
  ext1 v; apply Subtype.ext
  change spherePullbackLp (Matrix.UnitaryGroup.toLinearIsometryEquiv g⁻¹) v.val =
    spherePullbackLp (Matrix.UnitaryGroup.toLinearIsometryEquiv g).symm v.val
  refine congrArg (fun U ↦ spherePullbackLp U v.val) ?_
  ext1 x
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply g x

private lemma spherePullbackHarmonicEquiv_comp_mul {d : ℕ} (k : ℕ)
    (a b : Matrix.orthogonalGroup (Fin d) ℝ) (z : sphericalHarmonicLpSubmodule (Fin d) k) :
    spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv a) k
        (spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv b) k z) =
      spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (b * a)) k z := by
  apply Subtype.ext
  change spherePullbackLp (Matrix.UnitaryGroup.toLinearIsometryEquiv a)
      (spherePullbackLp (Matrix.UnitaryGroup.toLinearIsometryEquiv b) z.val) =
    spherePullbackLp (Matrix.UnitaryGroup.toLinearIsometryEquiv (b * a)) z.val
  rw [spherePullbackLp_comp_apply]
  refine congrArg (fun U ↦ spherePullbackLp U z.val) ?_
  ext1 x
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply b a x).symm

private lemma schur_averaging_op_comm {d : ℕ} (k : ℕ)
    (h : sphericalHarmonicLpSubmodule (Fin d) k)
    (T : sphericalHarmonicLpSubmodule (Fin d) k →L[ℝ] sphericalHarmonicLpSubmodule (Fin d) k)
    (hT_inner : ∀ v w, ⟪T v, w⟫ = ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
      ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k v, h⟫ *
        ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k w, h⟫
          ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ))
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : sphericalHarmonicLpSubmodule (Fin d) k) :
    T (spherePullbackHarmonicEquiv U k v) = spherePullbackHarmonicEquiv U k (T v) := by
  let g0 : Matrix.orthogonalGroup (Fin d) ℝ := Matrix.UnitaryGroup.ofLinearIsometryEquiv U
  have hU_eq : U = Matrix.UnitaryGroup.toLinearIsometryEquiv g0 :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv U).symm
  rw [hU_eq]
  refine ext_inner_right ℝ fun w ↦ ?_
  have h1 := hT_inner (spherePullbackHarmonicEquiv
    (Matrix.UnitaryGroup.toLinearIsometryEquiv g0) k v) w
  have h2 :
      ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g0) k (T v), w⟫ =
      ⟪T v,
        spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g0⁻¹) k w⟫ := by
    rw [spherePullbackHarmonicEquiv_inv k g0]
    exact inner_linearIsometryEquiv_left _ (T v) w
  rw [h1, h2, hT_inner v _]
  have hshift := MeasureTheory.integral_mul_left_eq_self
    (μ := TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ))
    (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k v, h⟫ *
        ⟪spherePullbackHarmonicEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (g0⁻¹ * g)) k w, h⟫)
    g0
  have hl : (∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
        ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k
            (spherePullbackHarmonicEquiv
              (Matrix.UnitaryGroup.toLinearIsometryEquiv g0) k v), h⟫ *
          ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k w, h⟫
            ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)) =
      ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
        ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv (g0 * g)) k v, h⟫ *
          ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv (g0⁻¹ * (g0 * g))) k w, h⟫
            ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ) :=
    integral_congr_ae (ae_of_all _ fun g ↦
      congrArg₂ (· * ·)
        (congrArg (⟪·, h⟫) (spherePullbackHarmonicEquiv_comp_mul k g g0 v))
        (congrArg (fun x ↦ ⟪spherePullbackHarmonicEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv x) k w, h⟫)
          (by rw [← mul_assoc, inv_mul_cancel, one_mul])))
  have hr : (∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
        ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k v, h⟫ *
          ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv (g0⁻¹ * g)) k w, h⟫
            ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)) =
      ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
        ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k v, h⟫ *
          ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k
            (spherePullbackHarmonicEquiv
              (Matrix.UnitaryGroup.toLinearIsometryEquiv g0⁻¹) k w), h⟫
            ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ) :=
    integral_congr_ae (ae_of_all _ fun g ↦
      congrArg (⟪spherePullbackHarmonicEquiv
        (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k v, h⟫ * ·)
        (congrArg (⟪·, h⟫) (spherePullbackHarmonicEquiv_comp_mul k g g0⁻¹ w).symm))
  exact hl.trans (hshift.trans hr)

private lemma exists_schur_averaging_op {d : ℕ} [NeZero d] (k : ℕ)
    (h : sphericalHarmonicLpSubmodule (Fin d) k) :
    ∃ T : sphericalHarmonicLpSubmodule (Fin d) k →L[ℝ] sphericalHarmonicLpSubmodule (Fin d) k,
      ∀ v w, ⟪T v, w⟫ = ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
        ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k v, h⟫ *
          ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k w, h⟫
            ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  let V := sphericalHarmonicLpSubmodule (Fin d) k
  let b := stdOrthonormalBasis ℝ V
  let ρ (g : Matrix.orthogonalGroup (Fin d) ℝ) : V ≃ₗᵢ[ℝ] V :=
    spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k
  have hinner_inv (g : Matrix.orthogonalGroup (Fin d) ℝ) (v : V) :
      ⟪v, ρ g⁻¹ h⟫ = ⟪ρ g v, h⟫ := by
    change
      ⟪v, spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g⁻¹) k h⟫ = _
    rw [spherePullbackHarmonicEquiv_inv k g, ← inner_linearIsometryEquiv_left (ρ g) v h]
  have hcont_inner (v : V) : Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ ⟪ρ g v, h⟫ :=
    continuous_inner_spherePullbackHarmonicEquiv v h
  have hcont_inv : Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ ρ g⁻¹ h := by
    have hexp : (fun g ↦ ρ g⁻¹ h) = fun g ↦ ∑ j, ⟪ρ g (b j), h⟫ • b j := by
      funext g
      rw [← b.sum_repr' (ρ g⁻¹ h)]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) (hinner_inv g (b j))
    rw [hexp]
    have hsum_cont : ∀ s : Finset (Fin (Module.finrank ℝ V)),
        Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ ∑ j ∈ s, ⟪ρ g (b j), h⟫ • b j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        have hadd : (fun g ↦ ∑ l ∈ insert j s, ⟪ρ g (b l), h⟫ • b l) =
            fun g ↦ ⟪ρ g (b j), h⟫ • b j + ∑ l ∈ s, ⟪ρ g (b l), h⟫ • b l :=
          funext fun g ↦ Finset.sum_insert hj
        rw [hadd]
        exact ((hcont_inner (b j)).smul continuous_const).add ih
    exact hsum_cont Finset.univ
  have hint_T (v : V) : Integrable (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ⟪ρ g v, h⟫ • ρ g⁻¹ h) (TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)) :=
    ((hcont_inner v).smul hcont_inv).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
          ⟪ρ g v, h⟫ • ρ g⁻¹ h ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)
        map_add' := fun v₁ v₂ ↦ by
          simp_rw [map_add, inner_add_left, add_smul]
          exact integral_add (hint_T v₁) (hint_T v₂)
        map_smul' := fun r v ↦ by
          have hfun : (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ ⟪ρ g (r • v), h⟫ • ρ g⁻¹ h) =
              fun g ↦ r • (⟪ρ g v, h⟫ • ρ g⁻¹ h) := funext fun g ↦ by
            rw [map_smul]
            have hs : ⟪r • ρ g v, h⟫ = r * ⟪ρ g v, h⟫ := real_inner_smul_left (ρ g v) h r
            exact (congrArg (· • ρ g⁻¹ h) hs).trans (smul_smul r ⟪ρ g v, h⟫ (ρ g⁻¹ h)).symm
          simpa only [RingHom.id_apply, hfun] using
            integral_smul r (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
              ⟪ρ g v, h⟫ • ρ g⁻¹ h) }, fun v w ↦ ?_⟩
  change ⟪∫ g, ⟪ρ g v, h⟫ • ρ g⁻¹ h ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ), w⟫ = _
  rw [real_inner_integral_left (hint_T v) w]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hs : ⟪⟪ρ g v, h⟫ • ρ g⁻¹ h, w⟫ = ⟪ρ g v, h⟫ * ⟪ρ g⁻¹ h, w⟫ :=
    real_inner_smul_left (ρ g⁻¹ h) w ⟪ρ g v, h⟫
  have hc : ⟪ρ g⁻¹ h, w⟫ = ⟪ρ g w, h⟫ := (real_inner_comm w (ρ g⁻¹ h)).trans (hinner_inv g w)
  exact hs.trans (congrArg (⟪ρ g v, h⟫ * ·) hc)

private lemma sum_sq_inner_orthonormalBasis_real {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (U : E ≃ₗᵢ[ℝ] E) (h : E) :
    ∑ j, ⟪U (b j), h⟫ * ⟪U (b j), h⟫ = ‖h‖ ^ 2 := by
  have hsq (j) : ⟪U (b j), h⟫ * ⟪U (b j), h⟫ = ‖⟪b j, U.symm h⟫‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, sq, inner_linearIsometryEquiv_left U (b j) h]
  simp_rw [hsq, b.sum_sq_norm_inner_right, U.symm.norm_map]

/-- **Klartag's Schur orthogonality identity on spherical harmonics**: for `d ≥ 1`, `k : ℕ`, and
`f, h ∈ sphericalHarmonicLpSubmodule (Fin d) k`,
`(dim S_k) * ∫ g, ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k f,
  h⟫² ∂(TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)) = ‖f‖² * ‖h‖²`. -/
theorem integral_sq_inner_haarProb {d : ℕ} [NeZero d] (k : ℕ)
    (f h : sphericalHarmonicLpSubmodule (Fin d) k) :
    (Module.finrank ℝ (sphericalHarmonicSubmodule (Fin d) k) : ℝ) *
      ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
        ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k f, h⟫ ^ 2
          ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ) = ‖f‖ ^ 2 * ‖h‖ ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  obtain ⟨T, hT_inner⟩ := exists_schur_averaging_op k h
  have hTsym : T.toLinearMap.IsSymmetric := fun v w ↦ by
    change ⟪T v, w⟫ = ⟪v, T w⟫
    rw [real_inner_comm (T w) v, hT_inner v w, hT_inner w v]
    exact integral_congr_ae (ae_of_all _ fun g ↦ mul_comm _ _)
  obtain ⟨c, hc⟩ := exists_unique_eigenspace_top_of_orthogonal_comm T hTsym
    (schur_averaging_op_comm k h T hT_inner)
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin d) k)
  have htrace1 : ∑ j, ⟪T (b j), b j⟫ =
      (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) k) : ℝ) * c := by
    have hterm (j) : ⟪T (b j), b j⟫ = c := by
      rw [hc (b j)]
      have hs : ⟪c • b j, b j⟫ = c * ⟪b j, b j⟫ := real_inner_smul_left (b j) (b j) c
      rw [hs, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htrace2 : ∑ j, ⟪T (b j), b j⟫ = ‖h‖ ^ 2 := by
    simp_rw [hT_inner]
    have hsum_int := (MeasureTheory.integral_finsetSum
      (μ := TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ))
      Finset.univ (f := fun j g ↦
        ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k (b j), h⟫ *
          ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k (b j), h⟫)
      fun j _ ↦ ((continuous_inner_spherePullbackHarmonicEquiv (b j) h).mul
        (continuous_inner_spherePullbackHarmonicEquiv (b j) h)).integrable_of_hasCompactSupport
        (.of_compactSpace _)).symm
    rw [hsum_int]
    have hpt (g : Matrix.orthogonalGroup (Fin d) ℝ) :
        ∑ j, ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k (b j), h⟫ *
          ⟪spherePullbackHarmonicEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k (b j), h⟫ =
            ‖h‖ ^ 2 :=
      sum_sq_inner_orthonormalBasis_real b
        (spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k) h
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hdim_eq : Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) k) =
      Module.finrank ℝ (sphericalHarmonicSubmodule (Fin d) k) :=
    (sphericalHarmonicEquivLp (σ := Fin d) k).symm.finrank_eq
  have hTf : ∫ g : Matrix.orthogonalGroup (Fin d) ℝ,
      ⟪spherePullbackHarmonicEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv g) k f, h⟫ ^ 2
        ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ) = c * ‖f‖ ^ 2 := by
    have h1 := hT_inner f f
    simp_rw [sq] at h1 ⊢
    rw [← h1, hc f]
    have hs : ⟪c • f, f⟫ = c * ⟪f, f⟫ := real_inner_smul_left f f c
    rw [hs, real_inner_self_eq_norm_sq, sq]
  rw [hTf, ← hdim_eq]
  linear_combination ‖f‖ ^ 2 * (htrace1.symm.trans htrace2)

end SchurOrthogonality

end MvPolynomial

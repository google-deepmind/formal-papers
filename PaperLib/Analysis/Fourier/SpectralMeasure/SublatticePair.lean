/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.LinearSpectralPair

import PaperLib.Analysis.Fourier.SpectralMeasure.SublatticeParseval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Sublattice Spectral Pair Characterization and Cylinder Witnesses

Pedersen's sublattice spectral pair characterization on $\mathbb{R}^{d_1 + d_2}$ and explicit
infinite-volume open cylinder witnesses:

1. **Sublattice spectral pair equivalence**:
   `MeasureTheory.tilesSpaceBy_sublatticeTileSet_iff_hasSpectralPairMeasure`, proving that for
   every invertible matrix $A \in \mathbb{R}^{(d_1 + d_2) \times (d_1 + d_2)}$, a measurable set
   $\Omega \subseteq \mathbb{R}^{d_1 + d_2}$ tiles space by translations along
   $A(\mathbb{Z}^{d_1} \times \{0\})$ if and only if
   $(\Omega, A^{\mathsf{T}}(\delta_{\mathbb{Z}^{d_1}} \times \mathfrak{m}_{d_2}))$
   is a spectral pair.
2. **Non-degenerate infinite-volume cylinder witness**:
   `MeasureTheory.sublatticeCylinderWitness` ($(0, 1)^{d_1} \times \mathbb{R}^{d_2}$) and
   `MeasureTheory.exists_nonId_matrix_sublattice_witness`, exhibiting an explicit non-identity
   invertible matrix $A = 2 I_{d_1 + d_2}$ and open infinite-volume spectral pair when $d_2 \neq 0$.

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Converse tiling and sublattice spectral pair characterization -/

section SublatticeCharacterization

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change Complex.reCLM (∫ a, ⟪(u : α → ℂ) a, (u : α → ℂ) a⟫_ℂ ∂ν) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
  refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast

private lemma memLp_toLp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [lp_norm_sq_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]

private lemma integrableOn_and_memLp_of_le_indicator {E : Type*}
    [MeasureSpace E] {A B : Set E} (hAB : A ⊆ B) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAlt : volume A < ⊤) {u : E → ℂ} (hu : Measurable u)
    (hle : ∀ z, ‖u z‖ ≤ A.indicator (fun _ ↦ (1 : ℝ)) z) :
    IntegrableOn u B volume ∧ MemLp u 2 (volume.restrict B) := by
  have hintA : IntegrableOn u A volume :=
    (integrableOn_const (s := A) (C := (1 : ℝ)) hAlt.ne).mono' hu.aestronglyMeasurable.restrict
      (ae_of_all _ fun z ↦ (hle z).trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z))
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAlt⟩
  have hmemA : MemLp u 2 (volume.restrict A) :=
    MemLp.of_bound hu.aestronglyMeasurable.restrict 1
      (ae_of_all _ fun z ↦ (hle z).trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z))
  have hind : B.indicator u = A.indicator u := by
    ext z; by_cases hzA : z ∈ A
    · simp [hzA, hAB hzA]
    · have hu0 : u z = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hzA] using hle z)
        (norm_nonneg _))
      by_cases hzB : z ∈ B <;> simp [hzA, hzB, hu0]
  exact ⟨(integrable_indicator_iff hB).mp (hind ▸ (integrable_indicator_iff hA).mpr hintA),
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mp
      (hind ▸ (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr hmemA)⟩

private lemma measure_inter_vadd_eq_zero_of_hasSpectralPairMeasure {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))}
    (hspec : HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ 1))
    {k : Fin d₁ → ℤ} (hk : k ≠ 0) :
    volume (Ω ∩ ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0) +ᵥ Ω)) = 0 := by
  let e := splitEuclideanEquiv d₁ d₂
  let μ := sublatticePairMeasure d₁ d₂ 1
  have hΩ : MeasurableSet Ω := hspec.measurableSet
  let m := e.symm (zLatticeVec k, 0)
  have hm_mem : m ∈ sublatticeTileSet d₁ d₂ 1 := mem_sublatticeTileSet_one_iff.mpr ⟨k, rfl⟩
  have hunion : Ω ∩ (m +ᵥ Ω) = ⋃ N : ℕ, (Ω ∩ (m +ᵥ Ω)) ∩ Metric.closedBall 0 N := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, hz, Nat.le_ceil ‖z‖⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  rw [hunion, measure_iUnion_null_iff]
  intro N
  let K := (Ω ∩ (m +ᵥ Ω)) ∩ Metric.closedBall 0 N
  have hK_meas : MeasurableSet K :=
    (hΩ.inter (MeasurableSet.const_vadd hΩ m)).inter measurableSet_closedBall
  have hK_sub : K ⊆ Ω := fun _ h ↦ h.1.1
  have hK_lt : volume K < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall 0 N).measure_lt_top
  have hmK_sub : -m +ᵥ K ⊆ Ω := fun z hz ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg] at hz
    have hz' : m + z ∈ m +ᵥ Ω := hz.1.2
    rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at hz'
  have hmK_meas : MeasurableSet (-m +ᵥ K) := MeasurableSet.const_vadd hK_meas (-m)
  have hmK_lt : volume (-m +ᵥ K) < ⊤ := by rw [measure_vadd]; exact hK_lt
  let C : ℂ := ∫ z in Ω,
    star (K.indicator (fun _ ↦ (1 : ℂ)) z) * (-m +ᵥ K).indicator (fun _ ↦ (1 : ℂ)) z ∂volume
  have hC_eq : ∀ t : EuclideanSpace ℝ (Fin d₁),
      (posExpChar (e.symm (t, 0)) m)⁻¹ * (volume.real K : ℂ) = C := by
    intro t
    let tVec := e.symm (t, 0)
    let f_t : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ :=
      fun z ↦ posExpChar tVec z * K.indicator (fun _ ↦ (1 : ℂ)) z
    let g_t : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ :=
      fun z ↦ posExpChar tVec z * (-m +ᵥ K).indicator (fun _ ↦ (1 : ℂ)) z
    have hf_meas : Measurable f_t :=
      (measurable_posExpChar tVec).mul (measurable_const.indicator hK_meas)
    have hg_meas : Measurable g_t :=
      (measurable_posExpChar tVec).mul (measurable_const.indicator hmK_meas)
    obtain ⟨hf_int, hf_mem⟩ := integrableOn_and_memLp_of_le_indicator hK_sub hK_meas hΩ hK_lt
      hf_meas (fun z ↦ by by_cases hz : z ∈ K <;> simp [f_t, hz])
    obtain ⟨hg_int, hg_mem⟩ := integrableOn_and_memLp_of_le_indicator hmK_sub hmK_meas hΩ hmK_lt
      hg_meas (fun z ↦ by by_cases hz : z ∈ -m +ᵥ K <;> simp [g_t, hz])
    have hfour_rel : ∀ ζ : EuclideanSpace ℝ (Fin (d₁ + d₂)),
        𝓕 (Ω.indicator g_t) ζ =
          (posExpChar tVec m)⁻¹ * Complex.exp ((↑(2 * Real.pi * ⟪m, ζ⟫_ℝ) * Complex.I)) *
            𝓕 (Ω.indicator f_t) ζ := by
      intro ζ
      have hind_g : Ω.indicator g_t = g_t := by
        ext z; by_cases hz : z ∈ -m +ᵥ K
        · simp [hmK_sub hz]
        · simp [g_t, hz]
      have hind_f : Ω.indicator f_t = f_t := by
        ext z; by_cases hz : z ∈ K
        · simp [hK_sub hz]
        · simp [f_t, hz]
      rw [hind_g, hind_f, Real.fourier_eq', Real.fourier_eq',
        ← integral_sub_right_eq_self _ m, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all volume fun z ↦ ?_)
      have hiff : z - m ∈ -m +ᵥ K ↔ z ∈ K := by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_sub_cancel]
      have hind_shift : (-m +ᵥ K).indicator (fun _ ↦ (1 : ℂ)) (z - m) =
          K.indicator (fun _ ↦ (1 : ℂ)) z := by
        by_cases hz : z ∈ K
        · simp [hz, hiff.mpr hz]
        · have hnz : z - m ∉ -m +ᵥ K := fun hm ↦ hz (hiff.mp hm)
          simp [hz, hnz]
      have hpc_sub : posExpChar tVec (z - m) = (posExpChar tVec m)⁻¹ * posExpChar tVec z := by
        simp only [posExpChar_eq_exp, inner_sub_right, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hexp_sub : Complex.exp ((↑(-2 * Real.pi * ⟪z - m, ζ⟫_ℝ) * Complex.I)) =
          Complex.exp ((↑(2 * Real.pi * ⟪m, ζ⟫_ℝ) * Complex.I)) *
            Complex.exp ((↑(-2 * Real.pi * ⟪z, ζ⟫_ℝ) * Complex.I)) := by
        rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
      simp only [g_t, f_t, smul_eq_mul, hind_shift, hpc_sub, hexp_sub]
      ring
    have hfour_ae :
        𝓕 (Ω.indicator g_t) =ᵐ[μ] fun ζ ↦ (posExpChar tVec m)⁻¹ * 𝓕 (Ω.indicator f_t) ζ := by
      filter_upwards [compl_mem_ae_iff.mpr
        (sublatticePairMeasure_compl_dualSublatticeSet d₁ d₂
          (by simp : (1 : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ).det ≠ 0))] with ζ hζ
      simp only [Set.mem_compl_iff, not_not] at hζ
      obtain ⟨n, hn⟩ := hζ m hm_mem
      have hexp1 : Complex.exp ((↑(2 * Real.pi * ⟪m, ζ⟫_ℝ) * Complex.I)) = 1 := by
        rw [real_inner_comm, hn, show (↑(2 * Real.pi * (n : ℝ)) * Complex.I) =
          ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hfour_rel ζ, hexp1, mul_one]
    have hpol := inner_fourier_indicator_eq hΩ hspec.2.2.1 hf_int hf_mem hg_int hg_mem
    have hL : ∫ ζ, star (𝓕 (Ω.indicator f_t) ζ) * 𝓕 (Ω.indicator g_t) ζ ∂μ =
        (posExpChar tVec m)⁻¹ * (volume.real K : ℂ) := by
      have hcongr : (fun ζ ↦ star (𝓕 (Ω.indicator f_t) ζ) * 𝓕 (Ω.indicator g_t) ζ) =ᵐ[μ]
          fun ζ ↦ (posExpChar tVec m)⁻¹ * ((‖𝓕 (Ω.indicator f_t) ζ‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hfour_ae] with ζ hζ
        rw [hζ, mul_left_comm, mul_comm (star _), Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      rw [integral_congr_ae hcongr, integral_const_mul, integral_complex_ofReal,
        hspec.integral_norm_fourier_sq hf_int hf_mem]
      have hdom : ∫ z in Ω, ‖f_t z‖ ^ 2 ∂volume = volume.real K := by
        rw [← integral_indicator hΩ,
          show Ω.indicator (fun z ↦ ‖f_t z‖ ^ 2) = K.indicator (fun _ ↦ (1 : ℝ)) by
            ext z; by_cases hz : z ∈ K
            · simp [hz, hK_sub hz, f_t]
            · by_cases hzΩ : z ∈ Ω <;> simp [hz, hzΩ, f_t],
          integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_one]
      rw [hdom]
    have hR : ∫ z in Ω, star (f_t z) * g_t z ∂volume = C := by
      refine setIntegral_congr_fun hΩ fun z _ ↦ ?_
      have h1 : star (posExpChar tVec z) * posExpChar tVec z = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_posExpChar, one_pow, Complex.ofReal_one]
      calc star (f_t z) * g_t z
          = (star (posExpChar tVec z) * posExpChar tVec z) *
              (star (K.indicator (fun _ ↦ (1 : ℂ)) z) * (-m +ᵥ K).indicator (fun _ ↦ (1 : ℂ)) z)
                := by dsimp only [f_t, g_t]; rw [star_mul]; ring
        _ = star (K.indicator (fun _ ↦ (1 : ℂ)) z) * (-m +ᵥ K).indicator (fun _ ↦ (1 : ℂ)) z := by
            rw [h1, one_mul]
    exact hL.symm.trans (hpol.trans hR)
  have h0 := hC_eq 0
  rw [show e.symm (0, 0) = (0 : EuclideanSpace ℝ (Fin (d₁ + d₂))) from by simp [e],
    posExpChar_zero_left, inv_one, one_mul] at h0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
  let t₀ : EuclideanSpace ℝ (Fin d₁) :=
    ((2 * (k i₀ : ℝ))⁻¹) • EuclideanSpace.single i₀ (1 : ℝ)
  have ht₀ := hC_eq t₀
  have hinner_half : ⟪e.symm (t₀, 0), m⟫_ℝ = 1 / 2 := by
    dsimp only [m, e]
    rw [inner_splitEuclideanEquiv, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, add_zero]
    simp only [t₀, real_inner_smul_left, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_one, one_mul, zLatticeVec_apply]
    have hk_ne : (k i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
    field_simp
  have hexp_neg1 : posExpChar (e.symm (t₀, 0)) m = -1 := by
    rw [posExpChar_eq_exp, hinner_half,
      show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [hexp_neg1, inv_neg, inv_one, neg_one_mul, ← h0] at ht₀
  have hreal0 : volume.real K = 0 := by
    have h2 : ((2 * volume.real K : ℝ) : ℂ) = 0 := by push_cast; linear_combination -ht₀
    linarith [Complex.ofReal_eq_zero.mp h2]
  exact (measureReal_eq_zero_iff hK_lt.ne).mp hreal0

private lemma tilesSpaceBy_one_of_hasSpectralPairMeasure {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))}
    (hspec : HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ 1)) :
    TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ 1) := by
  let e := splitEuclideanEquiv d₁ d₂
  let μ := sublatticePairMeasure d₁ d₂ 1
  have hΩ : MeasurableSet Ω := hspec.measurableSet
  have hcnt := countable_sublatticeTileSet_one d₁ d₂
  have hdisj_all : ∀ t₁ ∈ sublatticeTileSet d₁ d₂ 1, ∀ t₂ ∈ sublatticeTileSet d₁ d₂ 1,
      t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨k₁, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₁
    obtain ⟨k₂, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₂
    have hk_ne : k₂ - k₁ ≠ 0 := fun hsub ↦ hne (by rw [sub_eq_zero.mp hsub])
    have hvadd_eq : (e.symm (zLatticeVec k₁, 0) +ᵥ Ω) ∩ (e.symm (zLatticeVec k₂, 0) +ᵥ Ω) =
        e.symm (zLatticeVec k₁, 0) +ᵥ (Ω ∩ (e.symm (zLatticeVec (k₂ - k₁), 0) +ᵥ Ω)) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      have hsub_v : e.symm (zLatticeVec (k₂ - k₁), 0) =
          e.symm (zLatticeVec k₂, 0) - e.symm (zLatticeVec k₁, 0) := by
        apply e.injective; ext i <;> simp [e, zLatticeVec_sub]
      rw [hsub_v, show -(e.symm (zLatticeVec k₂, 0) - e.symm (zLatticeVec k₁, 0)) +
        (-e.symm (zLatticeVec k₁, 0) + z) = -e.symm (zLatticeVec k₂, 0) + z by abel]
    rw [hvadd_eq, measure_vadd]
    exact measure_inter_vadd_eq_zero_of_hasSpectralPairMeasure hspec hk_ne
  refine tilesSpaceBy_iff_sdiff_null.mpr ⟨hΩ, hcnt, hdisj_all, ?_⟩
  by_contra hD_ne
  let D := Set.univ \ ⋃ t ∈ sublatticeTileSet d₁ d₂ 1, t +ᵥ Ω
  have hD_meas : MeasurableSet D :=
    MeasurableSet.univ.diff (MeasurableSet.biUnion hcnt fun t _ ↦ MeasurableSet.const_vadd hΩ t)
  let Q : (Fin d₁ → ℤ) × ℕ → Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
    fun p ↦ e.symm '' ((zLatticeVec p.1 +ᵥ unitCubeIco d₁) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin d₂)) p.2)
  have hQ_eq : ∀ p, Q p = e ⁻¹' ((zLatticeVec p.1 +ᵥ unitCubeIco d₁) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin d₂)) p.2) := fun p ↦ by
    ext z; simp only [Q, Set.mem_image, Set.mem_preimage, Set.mem_prod]
    exact ⟨fun ⟨p', hp', hpz⟩ ↦ by rw [← hpz, e.apply_symm_apply]; exact hp',
      fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩⟩
  have hQ_meas : ∀ p, MeasurableSet (Q p) := fun p ↦
    hQ_eq p ▸ ((MeasurableSet.const_vadd (measurableSet_unitCubeIco d₁) _).prod
      measurableSet_ball).preimage e.continuous.measurable
  have huniv_Q : volume (Set.univ \ ⋃ p : (Fin d₁ → ℤ) × ℕ, Q p) = 0 := by
    let U₁ := Set.univ \ ⋃ t ∈ Set.range (zLatticeVec (d := d₁)), t +ᵥ unitCubeIco d₁
    have hsub : Set.univ \ ⋃ p : (Fin d₁ → ℤ) × ℕ, Q p ⊆ e ⁻¹' (U₁ ×ˢ Set.univ) := by
      intro z hz
      refine ⟨⟨trivial, fun hu ↦ hz.2 ?_⟩, trivial⟩
      obtain ⟨_, ⟨k, rfl⟩, hzk⟩ := Set.mem_iUnion₂.mp hu
      have hr : ((Nat.floor ‖(e z).2‖ : ℝ) + 1) = ((Nat.floor ‖(e z).2‖ + 1 : ℕ) : ℝ) := by
        push_cast; rfl
      have hlt : ‖(e z).2‖ < ((Nat.floor ‖(e z).2‖ + 1 : ℕ) : ℝ) :=
        hr ▸ Nat.lt_floor_add_one ‖(e z).2‖
      exact Set.mem_iUnion.mpr ⟨(k, Nat.floor ‖(e z).2‖ + 1), e z,
        ⟨hzk, by simp only [Metric.mem_ball, dist_zero_right]; exact hlt⟩, e.symm_apply_apply z⟩
    refine measure_mono_null hsub ?_
    have hU₁_meas : MeasurableSet U₁ := MeasurableSet.univ.diff
      (MeasurableSet.biUnion (Set.countable_range _) fun t _ ↦
        MeasurableSet.const_vadd (measurableSet_unitCubeIco d₁) t)
    rw [(measurePreserving_splitEuclideanEquiv d₁ d₂).measure_preimage
      (hU₁_meas.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod,
      (isTranslationalTileWith_unitCubeIco d₁).measure_univ_sdiff_eq_zero, zero_mul]
  have hex_p : ∃ p₀ : (Fin d₁ → ℤ) × ℕ, volume (D ∩ Q p₀) ≠ 0 := by
    classical
    by_contra hno; push Not at hno
    have hsub : D ⊆ (Set.univ \ ⋃ p, Q p) ∪ ⋃ p, (D ∩ Q p) := fun z hzD ↦
      if hzQ : z ∈ ⋃ p, Q p then Or.inr (let ⟨p, hzp⟩ := Set.mem_iUnion.mp hzQ
        Set.mem_iUnion.mpr ⟨p, hzD, hzp⟩) else Or.inl ⟨trivial, hzQ⟩
    exact hD_ne (measure_mono_null hsub (measure_union_null huniv_Q (measure_iUnion_null hno)))
  obtain ⟨p₀, hE_ne⟩ := hex_p
  let E := D ∩ Q p₀
  have hE_meas : MeasurableSet E := hD_meas.inter (hQ_meas p₀)
  have hE_pos : 0 < volume E := pos_iff_ne_zero.mpr hE_ne
  have hE_lt : volume E < ⊤ := by
    refine (measure_mono Set.inter_subset_right).trans_lt ?_
    rw [hQ_eq p₀, (measurePreserving_splitEuclideanEquiv d₁ d₂).measure_preimage
      (((MeasurableSet.const_vadd (measurableSet_unitCubeIco d₁) _).prod
        measurableSet_ball).nullMeasurableSet),
      Measure.prod_prod, measure_vadd, volume_unitCubeIco, one_mul]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d₂)) p₀.2).measure_lt_top
  have hE_disj_Ω : ∀ t ∈ sublatticeTileSet d₁ d₂ 1, Disjoint E (t +ᵥ Ω) := fun t ht ↦
    Set.disjoint_left.mpr fun _ hzE hzt ↦ hzE.1.2 (Set.mem_iUnion₂.mpr ⟨t, ht, hzt⟩)
  have hE_disj_E : ∀ t₁ ∈ sublatticeTileSet d₁ d₂ 1, ∀ t₂ ∈ sublatticeTileSet d₁ d₂ 1,
      t₁ ≠ t₂ → volume ((t₁ +ᵥ E) ∩ (t₂ +ᵥ E)) = 0 := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨k₁, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₁
    obtain ⟨k₂, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₂
    have hk_ne : p₀.1 + k₁ ≠ p₀.1 + k₂ := fun heq ↦ hne (by rw [add_left_cancel heq])
    have hsub : (e.symm (zLatticeVec k₁, 0) +ᵥ E) ∩ (e.symm (zLatticeVec k₂, 0) +ᵥ E) ⊆
        e ⁻¹' (((zLatticeVec (p₀.1 + k₁) +ᵥ unitCubeIco d₁) ∩
          (zLatticeVec (p₀.1 + k₂) +ᵥ unitCubeIco d₁)) ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin d₂)) p₀.2) := by
      rintro z ⟨⟨_, ⟨_, u₁, hu₁, rfl⟩, hz1⟩, ⟨_, ⟨_, u₂, hu₂, rfl⟩, hz2⟩⟩
      have hcoord : ∀ (k : Fin d₁ → ℤ) (u : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)),
          z ∈ e.symm (zLatticeVec k, 0) +ᵥ {e.symm u} →
          e z = (zLatticeVec k + u.1, u.2) := fun k u hz ↦ by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_singleton_iff] at hz
        have he := congrArg e hz
        simp only [map_add, map_neg, e.apply_symm_apply] at he
        apply Prod.ext
        · ext i; have h1 := congrArg (fun p ↦ p.1 i) he; simp [e] at h1 ⊢; linarith
        · ext j; have h2 := congrArg (fun p ↦ p.2 j) he; simpa [e] using h2
      have h1 := hcoord k₁ u₁ ⟨e.symm u₁, Set.mem_singleton _, hz1⟩
      have h2 := hcoord k₂ u₂ ⟨e.symm u₂, Set.mem_singleton _, hz2⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Prod.ext_iff] at h1; dsimp only at h1
        have hmem := Set.vadd_mem_vadd_set (a := zLatticeVec k₁) hu₁.1
        rw [vadd_vadd, vadd_eq_add, add_comm (zLatticeVec k₁) (zLatticeVec p₀.1),
          ← zLatticeVec_add] at hmem
        rw [h1.1]; exact hmem
      · rw [Prod.ext_iff] at h2; dsimp only at h2
        have hmem := Set.vadd_mem_vadd_set (a := zLatticeVec k₂) hu₂.1
        rw [vadd_vadd, vadd_eq_add, add_comm (zLatticeVec k₂) (zLatticeVec p₀.1),
          ← zLatticeVec_add] at hmem
        rw [h2.1]; exact hmem
      · rw [Prod.ext_iff] at h1; dsimp only at h1; rw [h1.2]; exact hu₁.2
    refine measure_mono_null hsub ?_
    have hm1 : MeasurableSet ((zLatticeVec (p₀.1 + k₁) +ᵥ unitCubeIco d₁) ∩
        (zLatticeVec (p₀.1 + k₂) +ᵥ unitCubeIco d₁)) :=
      (MeasurableSet.const_vadd (measurableSet_unitCubeIco d₁) _).inter
        (MeasurableSet.const_vadd (measurableSet_unitCubeIco d₁) _)
    rw [(measurePreserving_splitEuclideanEquiv d₁ d₂).measure_preimage
      (hm1.prod measurableSet_ball).nullMeasurableSet, Measure.prod_prod,
      (isTranslationalTileWith_unitCubeIco d₁).measure_inter_eq_zero ⟨p₀.1 + k₁, rfl⟩
        ⟨p₀.1 + k₂, rfl⟩ fun heq ↦ hk_ne (zLatticeVec_injective d₁ heq), zero_mul]
  let S := Ω ∪ E
  have hS : MeasurableSet S := hΩ.union hE_meas
  have hS_disj : ∀ t₁ ∈ sublatticeTileSet d₁ d₂ 1, ∀ t₂ ∈ sublatticeTileSet d₁ d₂ 1,
      t₁ ≠ t₂ → volume ((t₁ +ᵥ S) ∩ (t₂ +ᵥ S)) = 0 := by
    have hcross : ∀ a b : Fin d₁ → ℤ, ∀ z,
        z ∈ e.symm (zLatticeVec a, 0) +ᵥ Ω → z ∈ e.symm (zLatticeVec b, 0) +ᵥ E → False := by
      intro a b z hzΩ hzE
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hzΩ hzE
      refine (Set.disjoint_left.mp (hE_disj_Ω _ (mem_sublatticeTileSet_one_iff.mpr ⟨a - b, rfl⟩)))
        hzE ?_
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      have hsub_v : e.symm (zLatticeVec (a - b), 0) =
          e.symm (zLatticeVec a, 0) - e.symm (zLatticeVec b, 0) := by
        apply e.injective; ext i <;> simp [e, zLatticeVec_sub]
      rwa [show -e.symm (zLatticeVec (a - b), 0) + (-e.symm (zLatticeVec b, 0) + z) =
        -e.symm (zLatticeVec a, 0) + z by rw [hsub_v]; abel]
    intro t₁ ht₁ t₂ ht₂ hne
    have hsub : (t₁ +ᵥ S) ∩ (t₂ +ᵥ S) ⊆
        ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) ∪ ((t₁ +ᵥ E) ∩ (t₂ +ᵥ E)) := by
      rintro z ⟨hz1, hz2⟩
      rw [Set.vadd_set_union] at hz1 hz2
      rcases hz1 with hz1Ω | hz1E <;> rcases hz2 with hz2Ω | hz2E
      · exact Or.inl ⟨hz1Ω, hz2Ω⟩
      · obtain ⟨k₁, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₁
        obtain ⟨k₂, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₂
        exact False.elim (hcross k₁ k₂ z hz1Ω hz2E)
      · obtain ⟨k₁, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₁
        obtain ⟨k₂, rfl⟩ := mem_sublatticeTileSet_one_iff.mp ht₂
        exact False.elim (hcross k₂ k₁ z hz2Ω hz1E)
      · exact Or.inr ⟨hz1E, hz2E⟩
    exact measure_mono_null hsub
      (measure_union_null (hdisj_all t₁ ht₁ t₂ ht₂ hne) (hE_disj_E t₁ ht₁ t₂ ht₂ hne))
  have hS_fib_disj : ∀ᵐ y ∂volume, ∀ k₁ k₂ : Fin d₁ → ℤ, k₁ ≠ k₂ →
      volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ S y) ∩
        (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ S y)) = 0 := by
    rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
    by_cases hne : k₁ = k₂
    · subst hne; exact ae_of_all volume fun _ h ↦ (h rfl).elim
    · refine (volume_inter_vadd_sublattice_eq_zero_iff hS k₁ k₂).mp
        (hS_disj _ (mem_sublatticeTileSet_one_iff.mpr ⟨k₁, rfl⟩) _
          (mem_sublatticeTileSet_one_iff.mpr ⟨k₂, rfl⟩) fun heq ↦
          hne (zLatticeVec_injective d₁ (by simpa [e] using congrArg (fun z ↦ (e z).1) heq)))
        |>.mono fun y hy _ ↦ hy
  have hS_parseval : ∀ u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ,
      IntegrableOn u S volume → MemLp u 2 (volume.restrict S) →
      MemLp (𝓕 (S.indicator u)) 2 (sublatticePairMeasure d₁ d₂ 1) ∧
        ∫ ζ, ‖𝓕 (S.indicator u) ζ‖ ^ 2 ∂(sublatticePairMeasure d₁ d₂ 1) =
          ∫ z in S, ‖u z‖ ^ 2 ∂volume :=
    fun u hu₁ hu₂ ↦ parseval_sublattice_of_aedisjoint hS hS_fib_disj hu₁ hu₂
  let u₁ : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
  have hu₁_meas : Measurable u₁ := measurable_const.indicator hE_meas
  obtain ⟨hu₁_int, hu₁_mem⟩ := integrableOn_and_memLp_of_le_indicator
    Set.subset_union_right hE_meas hS hE_lt hu₁_meas
    (fun z ↦ by by_cases hz : z ∈ E <;> simp [u₁, hz])
  have hSu₁ : S.indicator u₁ = u₁ := by
    ext z; by_cases hz : z ∈ E <;> simp [S, u₁, hz]
  have hDisj_EΩ : Disjoint E Ω := by
    have h := hE_disj_Ω 0 (mem_sublatticeTileSet_one_iff.mpr ⟨0, by
      apply (splitEuclideanEquiv d₁ d₂).injective; ext i <;> simp⟩)
    rwa [zero_vadd] at h
  let g₁ : Lp ℂ 2 μ := (hS_parseval u₁ hu₁_int hu₁_mem).1.toLp (𝓕 (S.indicator u₁))
  have hg₁_orth : ∀ g₂ ∈ {g : Lp ℂ 2 μ | ∃ f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ,
      IntegrableOn f Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
      (g : _ → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)}, ⟪g₁, g₂⟫_ℂ = 0 := by
    rintro g₂ ⟨f, hf₁, hf₂, hg₂⟩
    let u₂ : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ := Ω.indicator f
    have hSu₂ : S.indicator u₂ = u₂ := by
      ext z; by_cases hz : z ∈ Ω <;> simp [S, u₂, hz]
    have hu₂_int : IntegrableOn u₂ S volume := by
      rw [← integrable_indicator_iff hS, hSu₂]
      exact (integrable_indicator_iff hΩ).mpr hf₁
    have hu₂_mem : MemLp u₂ 2 (volume.restrict S) := by
      rw [← memLp_indicator_iff_restrict hS.nullMeasurableSet, hSu₂]
      exact (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hf₂
    have hpol := inner_fourier_indicator_eq hS hS_parseval hu₁_int hu₁_mem hu₂_int hu₂_mem
    have hR0 : ∫ z in S, star (u₁ z) * u₂ z ∂volume = 0 := by
      have hpt : (fun z ↦ star (u₁ z) * u₂ z) = fun _ ↦ (0 : ℂ) := funext fun z ↦ by
        by_cases hzE : z ∈ E
        · simp [u₂, Set.disjoint_left.mp hDisj_EΩ hzE]
        · simp [u₁, hzE]
      rw [hpt, integral_zero]
    rw [hR0] at hpol
    rw [L2.inner_def]
    have hae_in : (fun ζ ↦ ⟪(g₁ : _ → ℂ) ζ, (g₂ : _ → ℂ) ζ⟫_ℂ) =ᵐ[μ]
        fun ζ ↦ star (𝓕 (S.indicator u₁) ζ) * 𝓕 (S.indicator u₂) ζ := by
      filter_upwards [(hS_parseval u₁ hu₁_int hu₁_mem).1.coeFn_toLp, hg₂] with ζ h₁ h₂
      rw [h₁, h₂, hSu₂, RCLike.inner_apply, mul_comm, Complex.star_def]
    rw [integral_congr_ae hae_in, hpol]
  have hg₁_self : ⟪g₁, g₁⟫_ℂ = 0 :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
      hg₁_orth (hspec.dense g₁)
  have hnorm_eq : ‖g₁‖ ^ 2 = volume.real E := by
    dsimp only [g₁]
    rw [memLp_toLp_norm_sq_eq_integral, (hS_parseval u₁ hu₁_int hu₁_mem).2,
      ← integral_indicator hS,
      show S.indicator (fun z ↦ ‖u₁ z‖ ^ 2) = E.indicator (fun _ ↦ (1 : ℝ)) by
        ext z; by_cases hz : z ∈ E
        · simp [S, hz, u₁]
        · by_cases hzS : z ∈ S <;> simp [hz, hzS, u₁],
      integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hg₁_norm0 : ‖g₁‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) g₁, hg₁_self, RCLike.zero_re]
  rw [hg₁_norm0] at hnorm_eq
  exact hE_pos.ne' ((measureReal_eq_zero_iff hE_lt.ne).mp hnorm_eq.symm)

private lemma tilesSpaceBy_one_iff_hasSpectralPairMeasure (d₁ d₂ : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) :
    TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ 1) ↔
      HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ 1) := by
  let e := splitEuclideanEquiv d₁ d₂
  constructor
  · intro hTile
    have hΩ : MeasurableSet Ω := hTile.measurableSet
    have hae_tile := (tilesSpaceBy_one_iff_ae_fiber hΩ).mp hTile
    have hae_pair : ∀ᵐ y ∂volume,
        HasSpectralPairMeasure (sublatticeFiberSlice d₁ d₂ Ω y)
          (diracComb (Set.range (zLatticeVec (d := d₁)))) ∧
        volume (sublatticeFiberSlice d₁ d₂ Ω y) = 1 := by
      filter_upwards [hae_tile] with y hy
      have hb := (isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis _).mp hy
      have hs : HasSetSpectrum (sublatticeFiberSlice d₁ d₂ Ω y)
          (Set.range (zLatticeVec (d := d₁))) :=
        hasSetSpectrum_euclideanSpace_iff.mpr
          (hasLebesgueSpectrum_iff_isSpectralPair.mpr
            (isExponentialOrthogonalBasis_iff_isSpectralPair.mp hb))
      have hvol1 : volume (sublatticeFiberSlice d₁ d₂ Ω y) = 1 := by
        have hvol_real : (volume (sublatticeFiberSlice d₁ d₂ Ω y)).toReal = 1 :=
          (hasUniformDensity_of_isExponentialOrthogonalBasis hb).unique
            (hasUniformDensity_range_zLatticeVec d₁)
        rw [← ENNReal.ofReal_toReal hy.volume_ne_top, hvol_real, ENNReal.ofReal_one]
      exact ⟨by simpa [hvol1] using hs.hasSpectralPairMeasure_diracComb, hvol1⟩
    have hΩ_fib_disj : ∀ᵐ y ∂volume, ∀ k₁ k₂ : Fin d₁ → ℤ, k₁ ≠ k₂ →
        volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) ∩
          (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y)) = 0 := by
      rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
      by_cases hne : k₁ = k₂
      · subst hne; exact ae_of_all volume fun _ h ↦ (h rfl).elim
      · refine (volume_inter_vadd_sublattice_eq_zero_iff hΩ k₁ k₂).mp
          (hTile.aedisjoint (mem_sublatticeTileSet_one_iff.mpr ⟨k₁, rfl⟩)
            (mem_sublatticeTileSet_one_iff.mpr ⟨k₂, rfl⟩) fun heq ↦
            hne (zLatticeVec_injective d₁ (by simpa [e] using congrArg (fun z ↦ (e z).1) heq)))
          |>.mono fun y hy _ ↦ hy
    have hparseval : ∀ u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ,
        IntegrableOn u Ω volume → MemLp u 2 (volume.restrict Ω) →
        MemLp (𝓕 (Ω.indicator u)) 2 (sublatticePairMeasure d₁ d₂ 1) ∧
          ∫ ζ, ‖𝓕 (Ω.indicator u) ζ‖ ^ 2 ∂(sublatticePairMeasure d₁ d₂ 1) =
            ∫ z in Ω, ‖u z‖ ^ 2 ∂volume :=
      fun u hu₁ hu₂ ↦ parseval_sublattice_of_aedisjoint hΩ hΩ_fib_disj hu₁ hu₂
    exact ⟨hΩ, isLocallyFiniteMeasure_sublatticePairMeasure_one d₁ d₂, hparseval,
      dense_fourier_sublatticePairMeasure_one hΩ hae_pair hparseval⟩
  · exact tilesSpaceBy_one_of_hasSpectralPairMeasure

/-- **Pedersen's Sublattice Spectral Pair Theorem.**
When $\det A \neq 0$, a set $\Omega \subseteq \mathbb{R}^{d_1 + d_2}$ tiles space by
translations along $\mathcal{T} = A(\mathbb{Z}^{d_1} \times \{0\})$ if and only if
$(\Omega, A^{\mathsf{T}}(\delta_{\mathbb{Z}^{d_1}} \times \mathfrak{m}_{d_2}))$
is a spectral pair. -/
theorem tilesSpaceBy_sublatticeTileSet_iff_hasSpectralPairMeasure (d₁ d₂ : ℕ)
    {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ} (hA : A.det ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) :
    TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ A) ↔
      HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ A) := by
  let L := A.toEuclideanCLE hA
  have hL_pt : ∀ y, Matrix.toEuclideanCLM (𝕜 := ℝ) A y = L y := fun y ↦ by
    rw [← Matrix.coe_toEuclideanCLE A hA]; rfl
  have hL_img : Matrix.toEuclideanCLM (𝕜 := ℝ) A '' (L.symm '' Ω) = Ω := by
    simp only [hL_pt]; ext x; simp
  have hL_img' : L '' (L.symm '' Ω) = Ω := by ext x; simp
  have htile_img : sublatticeTileSet d₁ d₂ A = L '' sublatticeTileSet d₁ d₂ 1 := by
    rw [sublatticeTileSet_eq_image, ← Matrix.coe_toEuclideanCLE A hA]; rfl
  have : IsLocallyFiniteMeasure (sublatticePairMeasure d₁ d₂ 1) :=
    isLocallyFiniteMeasure_sublatticePairMeasure_one d₁ d₂
  calc TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ A)
      ↔ TilesSpaceBy (L '' (L.symm '' Ω)) (L '' sublatticeTileSet d₁ d₂ 1) := by
        rw [hL_img', htile_img]
    _ ↔ TilesSpaceBy (L.symm '' Ω) (sublatticeTileSet d₁ d₂ 1) :=
        tilesSpaceBy_image_continuousLinearEquiv_iff L _ _
    _ ↔ HasSpectralPairMeasure (L.symm '' Ω) (sublatticePairMeasure d₁ d₂ 1) :=
        tilesSpaceBy_one_iff_hasSpectralPairMeasure d₁ d₂ (L.symm '' Ω)
    _ ↔ HasSpectralPairMeasure
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' (L.symm '' Ω))
          (matrixTransposeActionMeasure A (sublatticePairMeasure d₁ d₂ 1)) :=
        (hasSpectralPairMeasure_image_matrix_iff hA (L.symm '' Ω)).symm
    _ ↔ HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ A) := by
        rw [hL_img, ← sublatticePairMeasure_eq_matrixTransposeActionMeasure_one]

end SublatticeCharacterization

/-! ### 2. Infinite-volume open cylinder witnesses -/

section SublatticeWitness

/-- The canonical open cylinder $(0, 1)^{d_1} \times \mathbb{R}^{d_2}$ in
$\mathbb{R}^{d_1 + d_2}$. -/
@[expose] def sublatticeCylinderWitness (d₁ d₂ : ℕ) :
    Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  {x | ∀ i : Fin d₁, (splitEuclideanEquiv d₁ d₂ x).1 i ∈ Set.Ioo (0 : ℝ) 1}

lemma sublatticeCylinderWitness_def (d₁ d₂ : ℕ) :
    sublatticeCylinderWitness d₁ d₂ =
      {x | ∀ i : Fin d₁, (splitEuclideanEquiv d₁ d₂ x).1 i ∈ Set.Ioo (0 : ℝ) 1} := rfl

@[simp] lemma mem_sublatticeCylinderWitness_iff {d₁ d₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin (d₁ + d₂))} :
    x ∈ sublatticeCylinderWitness d₁ d₂ ↔
      ∀ i : Fin d₁, (splitEuclideanEquiv d₁ d₂ x).1 i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- `sublatticeCylinderWitness d₁ d₂` is open in $\mathbb{R}^{d_1 + d_2}$. -/
theorem isOpen_sublatticeCylinderWitness (d₁ d₂ : ℕ) :
    IsOpen (sublatticeCylinderWitness d₁ d₂) := by
  have hpi : IsOpen (Set.pi Set.univ fun _ : Fin d₁ ↦ Set.Ioo (0 : ℝ) 1) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hpre : sublatticeCylinderWitness d₁ d₂ =
      (fun u : Fin d₁ → ℝ ↦ u) ∘ (fun x ↦ ⇑(splitEuclideanEquiv d₁ d₂ x).1) ⁻¹'
        (Set.pi Set.univ fun _ : Fin d₁ ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [sublatticeCylinderWitness_def]
  rw [hpre]
  refine hpi.preimage (continuous_pi fun i ↦ ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_fst.comp (splitEuclideanEquiv d₁ d₂).continuous)

/-- `sublatticeCylinderWitness d₁ d₂` is Borel measurable. -/
theorem measurableSet_sublatticeCylinderWitness (d₁ d₂ : ℕ) :
    MeasurableSet (sublatticeCylinderWitness d₁ d₂) :=
  (isOpen_sublatticeCylinderWitness d₁ d₂).measurableSet

private def openUnitCube (d₁ : ℕ) : Set (EuclideanSpace ℝ (Fin d₁)) :=
  (fun u : EuclideanSpace ℝ (Fin d₁) ↦ fun i : Fin d₁ ↦ u i) ⁻¹'
    Set.pi Set.univ fun _ : Fin d₁ ↦ Set.Ioo (0 : ℝ) 1

private lemma measurableSet_openUnitCube (d₁ : ℕ) : MeasurableSet (openUnitCube d₁) :=
  (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.preimage
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable

private lemma openUnitCube_ae_eq_unitCubeIco (d₁ : ℕ) :
    openUnitCube d₁ =ᵐ[volume] unitCubeIco d₁ := by
  have hsub1 : openUnitCube d₁ \ unitCubeIco d₁ = ∅ := by
    ext u
    simp only [openUnitCube, Set.mem_sdiff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, mem_unitCubeIco_iff, Set.mem_Ioo, Set.mem_Ico,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu1, hu2⟩
    exact hu2 fun i ↦ ⟨(hu1 i).1.le, (hu1 i).2⟩
  let projLM : Fin d₁ → EuclideanSpace ℝ (Fin d₁) →ₗ[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d₁) →L[ℝ] ℝ)
  have hsub2 : unitCubeIco d₁ \ openUnitCube d₁ ⊆
      ⋃ i : Fin d₁, ((LinearMap.ker (projLM i) :
        Submodule ℝ (EuclideanSpace ℝ (Fin d₁))) : Set (EuclideanSpace ℝ (Fin d₁))) := by
    intro u hu
    rw [Set.mem_sdiff, mem_unitCubeIco_iff] at hu
    rcases hu with ⟨hu1, hnot⟩
    rw [openUnitCube, Set.mem_preimage, Set.mem_pi] at hnot
    push Not at hnot
    obtain ⟨i, _, hi⟩ := hnot
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change u i = 0
    exact le_antisymm (not_lt.mp fun hpos ↦ hi ⟨hpos, (hu1 i).2⟩) (hu1 i).1
  refine ae_eq_set.mpr ⟨?_, measure_mono_null hsub2 (measure_iUnion_null fun i ↦ ?_)⟩
  · rw [hsub1, measure_empty]
  · refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker (projLM i) :=
      htop ▸ Submodule.mem_top
    change EuclideanSpace.single i (1 : ℝ) i = 0 at hmem
    simp at hmem

/-- `sublatticeCylinderWitness d₁ d₂` tiles $\mathbb{R}^{d_1 + d_2}$ by
`sublatticeTileSet d₁ d₂ 1`. -/
theorem tilesSpaceBy_sublatticeCylinderWitness (d₁ d₂ : ℕ) :
    TilesSpaceBy (sublatticeCylinderWitness d₁ d₂) (sublatticeTileSet d₁ d₂ 1) := by
  rw [tilesSpaceBy_one_iff_ae_fiber (measurableSet_sublatticeCylinderWitness d₁ d₂)]
  refine ae_of_all volume fun y ↦ ?_
  have hslice : sublatticeFiberSlice d₁ d₂ (sublatticeCylinderWitness d₁ d₂) y =
      openUnitCube d₁ := by
    ext u; simp [openUnitCube, sublatticeCylinderWitness_def]
  rw [hslice]
  exact (isTranslationalTileWith_unitCubeIco d₁).congr_ae_left (measurableSet_openUnitCube d₁)
    (openUnitCube_ae_eq_unitCubeIco d₁).symm

/-- `(sublatticeCylinderWitness d₁ d₂, sublatticePairMeasure d₁ d₂ 1)` is a spectral pair. -/
theorem hasSpectralPairMeasure_sublatticeCylinderWitness (d₁ d₂ : ℕ) :
    HasSpectralPairMeasure (sublatticeCylinderWitness d₁ d₂) (sublatticePairMeasure d₁ d₂ 1) :=
  (tilesSpaceBy_one_iff_hasSpectralPairMeasure d₁ d₂ _).mp
    (tilesSpaceBy_sublatticeCylinderWitness d₁ d₂)

/-- `sublatticeCylinderWitness d₁ d₂` is an unbounded spectral set. -/
theorem isUnboundedSpectralSet_sublatticeCylinderWitness (d₁ d₂ : ℕ) :
    IsUnboundedSpectralSet (sublatticeCylinderWitness d₁ d₂) :=
  ⟨_, hasSpectralPairMeasure_sublatticeCylinderWitness d₁ d₂⟩

/-- Whenever `d₂ ≠ 0`, `sublatticeCylinderWitness d₁ d₂` has infinite Lebesgue measure. -/
theorem volume_sublatticeCylinderWitness_eq_top (d₁ d₂ : ℕ) [NeZero d₂] :
    volume (sublatticeCylinderWitness d₁ d₂) = ⊤ := by
  let e := splitEuclideanEquiv d₁ d₂
  have hpre : e.symm ⁻¹' sublatticeCylinderWitness d₁ d₂ = openUnitCube d₁ ×ˢ Set.univ := by
    ext ⟨u, v⟩; simp [openUnitCube, sublatticeCylinderWitness_def, e]
  have hU₁_vol : volume (openUnitCube d₁) = 1 := by
    rw [measure_congr (openUnitCube_ae_eq_unitCubeIco d₁), volume_unitCubeIco]
  have hU₂_vol : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin d₂)))) = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    let j₀ : Fin d₂ := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d₂)⟩
    let N : ℕ := Nat.ceil (r : ℝ)
    let s : Finset ℤ := Finset.Ico 0 N
    let p : ℤ → Fin d₂ → ℤ := fun n ↦ Pi.single j₀ n
    let T : ℤ → Set (EuclideanSpace ℝ (Fin d₂)) :=
      fun n ↦ zLatticeVec (p n) +ᵥ unitCubeIco d₂
    have hdisj : (s : Set ℤ).Pairwise (AEDisjoint volume on T) := by
      intro n₁ _ n₂ _ hne
      have hp_ne : p n₁ ≠ p n₂ := fun heq ↦ by
        have h1 := congrFun heq j₀
        simp only [p, Pi.single_eq_same] at h1
        exact hne h1
      exact (isTranslationalTileWith_unitCubeIco d₂).measure_inter_eq_zero
        ⟨p n₁, rfl⟩ ⟨p n₂, rfl⟩ fun heq ↦ hp_ne (zLatticeVec_injective d₂ heq)
    have hmeas : ∀ n ∈ s, MeasurableSet (T n) := fun n _ ↦
      MeasurableSet.const_vadd (measurableSet_unitCubeIco d₂) _
    have hsum_le : (∑ n ∈ s, volume (T n)) ≤
        volume (Set.univ : Set (EuclideanSpace ℝ (Fin d₂))) := by
      rw [← measure_biUnion_finset₀ hdisj fun n hn ↦ (hmeas n hn).nullMeasurableSet]
      exact measure_mono (Set.subset_univ _)
    have hsum_eq : (∑ n ∈ s, volume (T n)) = (N : ℝ≥0∞) := by
      have h1 : ∀ n ∈ s, volume (T n) = (1 : ℝ≥0∞) := fun n _ ↦ by
        simp [T, measure_vadd, volume_unitCubeIco]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Int.card_Ico, sub_zero,
        Int.toNat_natCast, nsmul_eq_mul, mul_one]
    have hrN : (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
      have hr_le : (r : ℝ) ≤ (N : ℝ) := Nat.le_ceil (r : ℝ)
      exact_mod_cast hr_le
    exact hrN.trans (hsum_eq ▸ hsum_le)
  rw [← (measurePreserving_splitEuclideanEquiv_symm d₁ d₂).measure_preimage
    (measurableSet_sublatticeCylinderWitness d₁ d₂).nullMeasurableSet, hpre, Measure.prod_prod,
    hU₁_vol, hU₂_vol, one_mul]

/-- The scaled identity matrix $2 I_{d}$ is invertible for every $d \in \mathbb{N}$. -/
theorem det_two_smul_one_ne_zero (d : ℕ) :
    ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_ne_zero d (by norm_num)

/-- Whenever `d₂ ≠ 0`, $2 I_{d_1 + d_2} \neq I_{d_1 + d_2}$. -/
theorem two_smul_one_ne_one (d₁ d₂ : ℕ) [NeZero d₂] :
    (2 : ℝ) • (1 : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) ≠ 1 := by
  intro heq
  let j₀ : Fin (d₁ + d₂) := Fin.natAdd d₁ ⟨0, Nat.pos_of_ne_zero (NeZero.ne d₂)⟩
  have h := congrArg (fun M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ ↦ M j₀ j₀) heq
  simp at h

/-- Non-identity invertible matrix witness: for $A = 2 I_{d_1 + d_2}$ and `d₂ ≠ 0`,
$A \neq I$, $\det A \neq 0$, and $A((0, 1)^{d_1} \times \mathbb{R}^{d_2})$ is an open
infinite-volume set that both tiles space by `sublatticeTileSet d₁ d₂ A` and forms a
spectral pair with `sublatticePairMeasure d₁ d₂ A`. -/
theorem exists_nonId_matrix_sublattice_witness (d₁ d₂ : ℕ) [NeZero d₂] :
    ∃ (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))),
      A.det ≠ 0 ∧ A ≠ 1 ∧ IsOpen Ω ∧ volume Ω = ⊤ ∧
      TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ A) ∧
      HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ A) := by
  let A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ := (2 : ℝ) • 1
  have hA : A.det ≠ 0 := det_two_smul_one_ne_zero (d₁ + d₂)
  let L := A.toEuclideanCLE hA
  let Ω := Matrix.toEuclideanCLM (𝕜 := ℝ) A '' sublatticeCylinderWitness d₁ d₂
  have hΩ_L : Ω = L '' sublatticeCylinderWitness d₁ d₂ := by
    dsimp only [Ω]; rw [← Matrix.coe_toEuclideanCLE A hA]; rfl
  have hΩ_eq : Ω = L.symm ⁻¹' sublatticeCylinderWitness d₁ d₂ := by
    rw [hΩ_L]
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, L.symm_apply_apply]; exact hy,
      fun hx ↦ ⟨L.symm x, hx, L.apply_symm_apply x⟩⟩
  have hOpen : IsOpen Ω :=
    hΩ_eq ▸ (isOpen_sublatticeCylinderWitness d₁ d₂).preimage L.symm.continuous
  have hVol : volume Ω = ⊤ := by
    rw [hΩ_L, Measure.addHaar_image_continuousLinearEquiv,
      volume_sublatticeCylinderWitness_eq_top d₁ d₂]
    have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin (d₁ + d₂)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d₁ + d₂))) ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
  have hTile : TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ A) := by
    rw [hΩ_L, sublatticeTileSet_eq_image, ← Matrix.coe_toEuclideanCLE A hA]
    exact (tilesSpaceBy_image_continuousLinearEquiv_iff L _ _).mpr
      (tilesSpaceBy_sublatticeCylinderWitness d₁ d₂)
  have hSpec : HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ A) :=
    (tilesSpaceBy_sublatticeTileSet_iff_hasSpectralPairMeasure d₁ d₂ hA Ω).mp hTile
  exact ⟨A, Ω, hA, two_smul_one_ne_one d₁ d₂, hOpen, hVol, hTile, hSpec⟩

end SublatticeWitness

end MeasureTheory

module

public import PaperLib.MeasureTheory.Geometric.RestrictedProjectionCovering

import PaperLib.Analysis.HarmonicAnalysis.ConeDecoupling
import PaperLib.Analysis.NonlinearKineticDecoupling.DecouplingBound
import PaperLib.Analysis.HarmonicAnalysis.FlatDecoupling
import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
import PaperLib.MeasureTheory.Geometric.FrostmanMollifierDuality
import PaperLib.MeasureTheory.Geometric.RestrictedProjectionPackets
import PaperLib.MeasureTheory.Geometric.RestrictedProjectionShells

/-!
# Quantitative High--Low Decoupling Measure Bound for Restricted Cone Projections

This module proves the quantitative high--low frequency decomposition and $\ell^2(L^6)$ cone
decoupling Lebesgue measure bound for the bad projection covering set `badProjCoveringSet` along
the circular cone curve $\gamma(\theta) = \frac{1}{\sqrt{2}}(\cos\theta, \sin\theta, 1)$ in
$\mathbb{R}^3$, unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.MeasureTheory.badProjCoveringSet_kovCone_Icc_pi_measure_le`: quantitative Lebesgue
  measure decay bound for `badProjCoveringSet γ μ t k lam ∩ Set.Icc 0 Real.pi` for any
  $s$-Frostman probability measure $\mu$ supported in $\overline{B}(0, 1)$ with $0 < t < s < 1$.
- `PaperLib.MeasureTheory.badProjCoveringSet_kovCone_measure_le`: full-circle quantitative Lebesgue
  measure decay bound for `badProjCoveringSet γ μ t k lam` obtained by combining the $[0, \pi]$
  bound with the half-turn linear isometry $(x_0, x_1, x_2) \mapsto (-x_0, -x_1, x_2)$.
-/

public section

open Filter Set SchwartzMap
open scoped ENNReal NNReal Topology MeasureTheory FourierTransform RealInnerProductSpace

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Elementary Geometry, Integrability, and Interpolation Helpers -/

private lemma norm_kovCone_eq_one
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    (θ : ℝ) : ‖γ θ‖ = 1 := by
  have hsq : ‖γ θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    obtain ⟨h0, h1, h2⟩ := hγ θ
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ / √2) ^ 2 + (Real.sin θ / √2) ^ 2 + (1 / √2) ^ 2
        = ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 + 1) / (√2) ^ 2 := by ring
      _ = (1 + 1) / 2 := by rw [hcs, hsq2]
      _ = 1 := by norm_num
  nlinarith [norm_nonneg (γ θ)]

private lemma schwartz_integrable_of_isFiniteMeasure
    {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) μ := by
  refine Integrable.of_bound f.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 f) (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.norm_map] using SchwartzMap.le_seminorm ℝ 0 0 f x

private lemma integral_finset_sum_complex
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
          Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert b t hb iht =>
          intro ht
          simp_rw [Finset.sum_insert hb]
          exact (ht b (Finset.mem_insert_self b t)).add
            (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      exact this s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tsupport_fourier_sum_smul_subset
    {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ i ∈ s, tsupport (𝓕 (g i : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆ S) :
    tsupport (𝓕 ((∑ i ∈ s, c i • g i : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ)) ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_zero]
    change tsupport (0 : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ S
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsum_eq :
        𝓕 (((c a • g a + ∑ i ∈ s, c i • g i : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ)) =
          (fun ξ ↦ c a • 𝓕 (g a : EuclideanSpace ℝ (Fin n) → ℂ) ξ) +
          𝓕 (((∑ i ∈ s, c i • g i : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
            EuclideanSpace ℝ (Fin n) → ℂ)) := by
      ext ξ
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
        map_add, map_smul, SchwartzMap.fourierTransformCLM_apply,
        SchwartzMap.fourierTransformCLM_apply, add_apply, smul_apply, Pi.add_apply,
        SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    rw [hsum_eq]
    refine (tsupport_add _ _).trans (Set.union_subset ?_ ?_)
    · exact (tsupport_smul_subset_right (fun _ ↦ c a) _).trans
        (hS a (Finset.mem_insert_self a s))
    · exact ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)

private lemma eLpNorm_six_sq_le_linfty_l2
    (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, ‖g x‖ ≤ M) :
    (eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ 2 ≤
      M ^ ((4 : ℝ) / 3) *
        ((eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2) ^ ((1 : ℝ) / 3) := by
  have h2_fin : eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ≠ ⊤ :=
    (g.eLpNorm_lt_top 2 volume).ne
  have hlint6 : eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume ^ (6 : ℝ) =
      ∫⁻ x, ‖g x‖ₑ ^ (6 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      g.continuous.aestronglyMeasurable]
    have h6r : (6 : ℝ≥0∞).toReal = 6 := by norm_num
    rw [h6r, ← ENNReal.rpow_mul]; norm_num
  have hlint2 : eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ^ (2 : ℝ) =
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      g.continuous.aestronglyMeasurable]
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2r, ← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ x, ‖g x‖ₑ ^ (6 : ℝ) ≤ (ENNReal.ofReal M) ^ (4 : ℝ) * ‖g x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    have hgx : ‖g x‖ₑ ≤ ENNReal.ofReal M := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound x)
    have h6 : ‖g x‖ₑ ^ (6 : ℝ) = ‖g x‖ₑ ^ 6 := by norm_cast
    have h4 : (ENNReal.ofReal M) ^ (4 : ℝ) = (ENNReal.ofReal M) ^ 4 := by norm_cast
    have h2 : ‖g x‖ₑ ^ (2 : ℝ) = ‖g x‖ₑ ^ 2 := by norm_cast
    rw [h6, h4, h2, show ‖g x‖ₑ ^ 6 = ‖g x‖ₑ ^ 4 * ‖g x‖ₑ ^ 2 by ring]
    exact mul_le_mul_left (pow_le_pow_left hgx 4) _
  have hle_enn : eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume ^ (6 : ℝ) ≤
      (ENNReal.ofReal M) ^ (4 : ℝ) * eLpNorm (g : EuclideanSpace ℝ (Fin 3) →
        ℂ) 2 volume ^ (2 : ℝ) := by
    rw [hlint6, hlint2, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    exact lintegral_mono hpt
  have hle_real : (eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (6 : ℝ) ≤
      M ^ (4 : ℝ) * (eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ (2 : ℝ) := by
    have hrhs_ne : (ENNReal.ofReal M) ^ (4 : ℝ) *
        eLpNorm (g : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h2_fin)
    have h := ENNReal.toReal_mono hrhs_ne hle_enn
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hM] at h
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) hle_real (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, show (6 : ℝ) * (1 / 3) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, Real.mul_rpow (Real.rpow_nonneg hM _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul hM, show (4 : ℝ) * (1 / 3) = 4 / 3 by norm_num,
    show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hrpow
  exact hrpow

/-! ### Maximal Separated Nets and Sector Fiber Counting -/

private lemma card_separated_Icc_le
    {a b Δ : ℝ} (hΔ : 0 < Δ)
    {Θ : Finset ℝ} (hΘ_sub : ∀ θ ∈ Θ, θ ∈ Set.Icc a b)
    (hΘ_sep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → Δ ≤ |θ₁ - θ₂|) :
    Θ.card ≤ Nat.floor ((b - a) / Δ) + 1 := by
  let f : ℝ → ℕ := fun θ ↦ Nat.floor ((θ - a) / Δ)
  have hf_maps : Set.MapsTo f (Θ : Set ℝ) (Finset.range (Nat.floor ((b - a) / Δ) + 1)) := by
    intro θ hθ
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hΘ_sub θ hθ).2]) hΔ.le)
  have hf_inj : Set.InjOn f (Θ : Set ℝ) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    by_contra hne
    have hsep := hΘ_sep θ₁ hθ₁ θ₂ hθ₂ hne
    have h1_lo : (f θ₁ : ℝ) ≤ (θ₁ - a) / Δ :=
      Nat.floor_le (div_nonneg (by linarith [(hΘ_sub θ₁ hθ₁).1]) hΔ.le)
    have h1_hi : (θ₁ - a) / Δ < (f θ₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (f θ₂ : ℝ) ≤ (θ₂ - a) / Δ :=
      Nat.floor_le (div_nonneg (by linarith [(hΘ_sub θ₂ hθ₂).1]) hΔ.le)
    have h2_hi : (θ₂ - a) / Δ < (f θ₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at h1_lo h1_hi
    have hdiff : |(θ₁ - a) / Δ - (θ₂ - a) / Δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show (θ₁ - a) / Δ - (θ₂ - a) / Δ = (θ₁ - θ₂) / Δ by ring,
      abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hdiff
    linarith
  simpa using Finset.card_le_card_of_injOn f hf_maps hf_inj

private lemma exists_maximal_separated_finset_Icc
    {E : Set ℝ} (hE : E ⊆ Set.Icc (0 : ℝ) Real.pi) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ Θ : Finset ℝ, (↑Θ ⊆ E) ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → Δ ≤ |θ₁ - θ₂|) ∧
      E ⊆ ⋃ θ ∈ Θ, Set.Icc (θ - Δ) (θ + Δ) := by
  classical
  let M : ℕ := Nat.floor (Real.pi / Δ) + 1
  let P : ℕ → Prop := fun n ↦ ∃ Θ : Finset ℝ, (↑Θ ⊆ E) ∧
    (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → Δ ≤ |θ₁ - θ₂|) ∧ Θ.card = n
  let S : Finset ℕ := (Finset.range (M + 1)).filter P
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⟨∅, by simp, by simp, rfl⟩⟩⟩
  let n₀ : ℕ := S.max' hS_ne
  obtain ⟨Θ, hΘ_sub, hΘ_sep, hΘ_card⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  refine ⟨Θ, hΘ_sub, hΘ_sep, fun θ hθ ↦ ?_⟩
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_Icc, not_exists, not_and, not_le] at hnot
  have hsep_new : ∀ φ ∈ Θ, Δ ≤ |θ - φ| := fun φ hφ ↦ by
    rcases lt_or_ge θ (φ - Δ) with hlt | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · have hgt := hnot φ hφ hge
      rw [abs_of_pos (by linarith)]; linarith
  have hθ_not_mem : θ ∉ Θ := fun hmem ↦ by
    have := hsep_new θ hmem; simp only [sub_self, abs_zero] at this; linarith
  let Θ' : Finset ℝ := insert θ Θ
  have hΘ'_sub : (↑Θ' : Set ℝ) ⊆ E := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hθ
    · exact hΘ_sub hx'
  have hΘ'_sep : ∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ', θ₁ ≠ θ₂ → Δ ≤ |θ₁ - θ₂| := by
    intro θ₁ h1 θ₂ h2 hne
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · exact hsep_new θ₂ h2'
    · rw [abs_sub_comm]; exact hsep_new θ₁ h1'
    · exact hΘ_sep θ₁ h1' θ₂ h2' hne
  have hcard_le : Θ'.card ≤ M := by
    simpa only [sub_zero] using card_separated_Icc_le hΔ (fun x hx ↦ hE (hΘ'_sub hx)) hΘ'_sep
  have hcard_eq : Θ'.card = n₀ + 1 := by rw [Finset.card_insert_of_notMem hθ_not_mem, hΘ_card]
  have hle := Finset.le_max' S (n₀ + 1) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_eq ▸ hcard_le)),
     ⟨Θ', hΘ'_sub, hΘ'_sep, hcard_eq⟩⟩)
  omega

private lemma volume_le_of_separated_cover
    {E : Set ℝ} {Θ : Finset ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hcov : E ⊆ ⋃ θ ∈ Θ, Set.Icc (θ - Δ) (θ + Δ)) :
    volume E ≤ ENNReal.ofReal (2 * Δ * (Θ.card : ℝ)) := by
  calc volume E ≤ volume (⋃ θ ∈ Θ, Set.Icc (θ - Δ) (θ + Δ)) := measure_mono hcov
    _ ≤ ∑ θ ∈ Θ, volume (Set.Icc (θ - Δ) (θ + Δ)) := measure_biUnion_finset_le _ _
    _ = ∑ _θ ∈ Θ, ENNReal.ofReal (2 * Δ) := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal (2 * Δ * (Θ.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]

private noncomputable def sectorIdx (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) : Fin N :=
  ⟨min (N - 1) (Nat.floor ((kovConeSlope θ + 1) * (N : ℝ) / 2)),
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) Nat.one_pos)⟩

private lemma abs_kovConeSlope_sub_coneSlopeCenter_le
    {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    |kovConeSlope θ - coneSlopeCenter N (sectorIdx N hN θ)| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs_abs : |kovConeSlope θ| ≤ 1 := abs_kovConeSlope_le_one hθ0 hθπ
  have hs_lo : -1 ≤ kovConeSlope θ := (abs_le.mp hs_abs).1
  have hs_hi : kovConeSlope θ ≤ 1 := (abs_le.mp hs_abs).2
  set u : ℝ := (kovConeSlope θ + 1) * (N : ℝ) / 2
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hNpos.le) (by norm_num)
  have hu_le : u ≤ (N : ℝ) := by
    have : (kovConeSlope θ + 1) * (N : ℝ) ≤ 2 * (N : ℝ) := by nlinarith
    dsimp only [u]; linarith
  rw [coneSlopeCenter_def]
  change |kovConeSlope θ - (-1 + (2 * ((min (N - 1) (Nat.floor u) : ℕ) : ℝ) + 1) / (N : ℝ))| ≤
    1 / (N : ℝ)
  have hmul : ∀ m : ℕ,
      kovConeSlope θ - (-1 + (2 * (m : ℝ) + 1) / (N : ℝ)) =
        (2 * u - (2 * (m : ℝ) + 1)) / (N : ℝ) := fun m ↦ by
    dsimp only [u]; field_simp [hNpos.ne']; ring
  rw [hmul, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rcases le_or_gt (Nat.floor u) (N - 1) with hle | hgt
  · rw [min_eq_right hle]
    have hfl_lo := Nat.floor_le hu_nn
    have hfl_hi := Nat.lt_floor_add_one u
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [min_eq_left hgt.le]
    have hN_le_fl : N ≤ Nat.floor u := by omega
    have hu_eq : u = (N : ℝ) := le_antisymm hu_le
      ((by exact_mod_cast hN_le_fl : (N : ℝ) ≤ (Nat.floor u : ℝ)).trans (Nat.floor_le hu_nn))
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub hN
    rw [hu_eq, hcast, show 2 * (N : ℝ) - (2 * ((N : ℝ) - 1) + 1) = 1 by ring]; norm_num

private lemma card_fiber_le_sqrt_scale
    {ρ : ℝ} (hρ_min : kovConeMinScale ≤ ρ)
    {N : ℕ} (hN_ge : Real.sqrt ρ / 2 ≤ (N : ℝ)) (hN1 : 1 ≤ N)
    {Θ : Finset ℝ} (hΘ_Icc : ∀ θ ∈ Θ, θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hΘ_sep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → kovConeSepConst / ρ ≤ |θ₁ - θ₂|)
    (i : Fin N) :
    ((Θ.filter fun θ ↦ sectorIdx N hN1 θ = i).card : ℝ) ≤
      (8 / kovConeSepConst + 1) * Real.sqrt ρ := by
  have h16 : (16 : ℝ) ≤ ρ := by
    rw [kovConeMinScale_def] at hρ_min; exact (le_max_left _ _).trans hρ_min
  have hρ_pos : 0 < ρ := by linarith
  have hsqrt_ge : 4 ≤ Real.sqrt ρ := by
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt h16]
  have hsqrt_pos : 0 < Real.sqrt ρ := by linarith
  have hsep_pos : 0 < kovConeSepConst := kovConeSepConst_pos
  have hΔ_pos : 0 < kovConeSepConst / ρ := div_pos hsep_pos hρ_pos
  set Θi := Θ.filter fun θ ↦ sectorIdx N hN1 θ = i
  by_cases hne : Θi.Nonempty
  · let a := Θi.min' hne
    let b := Θi.max' hne
    have ha_mem := Finset.min'_mem Θi hne
    have hb_mem := Finset.max'_mem Θi hne
    have hab : a ≤ b := Finset.min'_le Θi b hb_mem
    have ha_Θ := (Finset.mem_filter.mp ha_mem).1
    have hb_Θ := (Finset.mem_filter.mp hb_mem).1
    have hba_le : b - a ≤ 4 / (N : ℝ) := by
      have hsl_a := abs_kovConeSlope_sub_coneSlopeCenter_le hN1 (hΘ_Icc a ha_Θ).1 (hΘ_Icc a ha_Θ).2
      have hsl_b := abs_kovConeSlope_sub_coneSlopeCenter_le hN1 (hΘ_Icc b hb_Θ).1 (hΘ_Icc b hb_Θ).2
      rw [(Finset.mem_filter.mp ha_mem).2] at hsl_a
      rw [(Finset.mem_filter.mp hb_mem).2] at hsl_b
      have hsub := kovConeSlope_sub_ge (hΘ_Icc a ha_Θ).1 hab (hΘ_Icc b hb_Θ).2
      have h1 := (abs_le.mp hsl_a).2
      have h2 := (abs_le.mp hsl_b).1
      have heq1 : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
      have heq2 : 2 * (2 / (N : ℝ)) = 4 / (N : ℝ) := by ring
      linarith
    have hcard_nat := card_separated_Icc_le (a := a) (b := b) hΔ_pos
      (fun θ hθ ↦ ⟨Finset.min'_le Θi θ hθ, Finset.le_max' Θi θ hθ⟩)
      (fun θ₁ h1 θ₂ h2 hne' ↦ hΘ_sep θ₁ (Finset.mem_filter.mp h1).1
        θ₂ (Finset.mem_filter.mp h2).1 hne')
    have hcard_real : (Θi.card : ℝ) ≤ (b - a) / (kovConeSepConst / ρ) + 1 := by
      have h1 : (Θi.card : ℝ) ≤ (Nat.floor ((b - a) / (kovConeSepConst / ρ)) : ℝ) + 1 := by
        exact_mod_cast hcard_nat
      linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hΔ_pos.le)]
    have hratio : (b - a) / (kovConeSepConst / ρ) ≤ (8 / kovConeSepConst) * Real.sqrt ρ := by
      have hstep1 := div_le_div_of_nonneg_right hba_le hΔ_pos.le
      have hstep2 : (4 / (N : ℝ)) / (kovConeSepConst / ρ) ≤
          (4 / (Real.sqrt ρ / 2)) / (kovConeSepConst / ρ) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hN_ge) hΔ_pos.le
      have hstep3 : (4 / (Real.sqrt ρ / 2)) / (kovConeSepConst / ρ) =
          (8 / kovConeSepConst) * Real.sqrt ρ := by
        have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ_pos.le
        field_simp [hsqrt_pos.ne', hsep_pos.ne', hρ_pos.ne']
        nlinarith [hsq]
      linarith
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

/-! ### Packet Integral Lower Bound and Single-Shell Decoupling Estimate -/

private lemma measurableSet_dyadicStrips
    (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) (δ : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 3) |
      ∃ n ∈ A, |inner ℝ v x - (n : ℝ) * δ| < 2 * δ} := by
  have hEq : {x : EuclideanSpace ℝ (Fin 3) | ∃ n ∈ A, |inner ℝ v x - (n : ℝ) * δ| < 2 * δ} =
      ⋃ n ∈ (A : Set ℤ),
        {x : EuclideanSpace ℝ (Fin 3) | |inner ℝ v x - (n : ℝ) * δ| < 2 * δ} := by
    ext x; simp
  rw [hEq]
  refine MeasurableSet.biUnion (Finset.countable_toSet A) fun n _ ↦ ?_
  exact (isOpen_lt
    (continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const))
    continuous_const).measurableSet

private lemma norm_integral_slabPacket_ge_of_mem
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsProbabilityMeasure μ]
    (hsupp : μ (Metric.closedBall 0 1)ᶜ = 0)
    {θ : ℝ} {A : Finset ℤ} {δ lam : ℝ} (hδ : 0 < δ)
    (hlam : ENNReal.ofReal lam ≤
      μ {x | ∃ n ∈ A, |inner ℝ (γ θ) x - (n : ℝ) * δ| < 2 * δ}) :
    lam ≤ ‖∫ x, slabPacket (γ θ) A δ x ∂μ‖ := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∃ n ∈ A, |inner ℝ (γ θ) x - (n : ℝ) * δ| < 2 * δ}
  let S₀ : Set (EuclideanSpace ℝ (Fin 3)) := S ∩ Metric.closedBall 0 1
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_dyadicStrips (γ θ) A δ).inter Metric.isClosed_closedBall.measurableSet
  have hμS_le : μ S ≤ μ S₀ := by
    have hsub : S ⊆ S₀ ∪ (Metric.closedBall 0 1)ᶜ := fun x hx ↦ by
      by_cases hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr hx1
    calc μ S ≤ μ (S₀ ∪ (Metric.closedBall 0 1)ᶜ) := measure_mono hsub
      _ ≤ μ S₀ + μ (Metric.closedBall 0 1)ᶜ := measure_union_le _ _
      _ = μ S₀ := by rw [hsupp, add_zero]
  have hlam_le_toReal : lam ≤ (μ S₀).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ S₀)).mp (hlam.trans hμS_le)
  have hf_int := schwartz_integrable_of_isFiniteMeasure (μ := μ) (slabPacket (γ θ) A δ)
  have hpt : ∀ x, S₀.indicator (fun _ ↦ (1 : ℝ)) x ≤ (slabPacket (γ θ) A δ x).re := fun x ↦ by
    by_cases hx : x ∈ S₀
    · rw [Set.indicator_of_mem hx]
      obtain ⟨⟨n, hn, hdist⟩, hball⟩ := hx
      exact one_le_re_slabPacket_of_mem hδ
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hball) hn hdist
    · rw [Set.indicator_of_notMem hx]
      exact (slabPacket_real_nonneg (γ θ) A δ x).1
  have hint_le : (μ S₀).toReal ≤ ∫ x, (slabPacket (γ θ) A δ x).re ∂μ := by
    have h1 := integral_mono ((integrable_const (1 : ℝ)).indicator hS₀_meas)
      (Complex.reCLM.integrable_comp hf_int) hpt
    rw [integral_indicator_const _ hS₀_meas, smul_eq_mul, mul_one] at h1
    simpa [Measure.real_def] using h1
  have hre_eq : (∫ x, slabPacket (γ θ) A δ x ∂μ).re = ∫ x, (slabPacket (γ θ) A δ x).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hf_int).symm
  calc lam ≤ (μ S₀).toReal := hlam_le_toReal
    _ ≤ (∫ x, slabPacket (γ θ) A δ x ∂μ).re := hre_eq ▸ hint_le
    _ ≤ ‖∫ x, slabPacket (γ θ) A δ x ∂μ‖ := Complex.re_le_norm _

private lemma sector_eLpNorm_six_sq_le
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {t : ℝ} {k : ℕ} {ρ C_inf C_2 : ℝ}
    (hρ : 0 < ρ) (hρ_lb : 2 * slabFreqRadius3 ≤ ρ)
    (hC_inf : 0 < C_inf) (hC_2 : 0 < C_2)
    (hinf : ∀ (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ' ρ' : ℝ},
      0 < δ' → (hρ' : 0 < ρ') → ∀ x,
        ‖schwartzFreqMult (lpUpperShellCutoff ρ' hρ') (slabPacket v A δ') x‖ ≤ C_inf)
    (hL2 : ∀ {v : EuclideanSpace ℝ (Fin 3)}, ‖v‖ = 1 →
      ∀ (A : Finset ℤ) {δ' ρ' : ℝ}, 0 < δ' → (hρ' : 0 < ρ') →
        eLpNorm (schwartzFreqMult (lpUpperShellCutoff ρ' hρ') (slabPacket v A δ') :
            EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ≤
          ENNReal.ofReal (C_2 * Real.sqrt ((A.card : ℝ) * δ')))
    (A : ℝ → Finset ℤ) (c : ℝ → ℂ) (hc : ∀ θ, ‖c θ‖ = 1)
    {Θi : Finset ℝ}
    (hΘi_Icc : ∀ θ ∈ Θi, θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hΘi_sep : ∀ θ₁ ∈ Θi, ∀ θ₂ ∈ Θi, θ₁ ≠ θ₂ → kovConeSepConst / ρ ≤ |θ₁ - θ₂|)
    (hΘi_card : ∀ θ ∈ Θi, ((A θ).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t)) :
    let δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    let Fi : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
      ∑ θ ∈ Θi, c θ • schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket (γ θ) (A θ) δ)
    (eLpNorm (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ 2 ≤
      C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
        (Θi.card : ℝ) ^ ((5 : ℝ) / 3) * δ ^ ((1 - t) / 3) := by
  intro δ Fi
  have hδ : 0 < δ := by positivity
  let f : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
    fun θ ↦ schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket (γ θ) (A θ) δ)
  let g : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := fun θ ↦ c θ • f θ
  have hFi_inf : ∀ x, ‖Fi x‖ ≤ C_inf * (Θi.card : ℝ) := fun x ↦ by
    have hsum_apply : Fi x = ∑ θ ∈ Θi, c θ * f θ x := by
      change (∑ θ ∈ Θi, g θ) x = _
      rw [sum_apply]
      exact Finset.sum_congr rfl fun θ _ ↦ by simp [g, smul_eq_mul]
    rw [hsum_apply]
    calc ‖∑ θ ∈ Θi, c θ * f θ x‖
        ≤ ∑ θ ∈ Θi, ‖c θ * f θ x‖ := norm_sum_le _ _
      _ ≤ ∑ _θ ∈ Θi, C_inf := Finset.sum_le_sum fun θ _ ↦ by
          rw [norm_mul, hc θ, one_mul]; exact hinf (γ θ) (A θ) hδ hρ x
      _ = C_inf * (Θi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hov : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      (Θi.filter fun θ ↦ (𝓕 (g θ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ ≠ 0).card ≤ 1 := by
    intro ξ
    refine Finset.card_le_one.mpr fun θ₁ h1 θ₂ h2 ↦ ?_
    obtain ⟨h1_mem, h1_ne⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2_mem, h2_ne⟩ := Finset.mem_filter.mp h2
    by_contra hne
    have hdisj := disjoint_tsupport_fourier_upperShell_of_sep hγ
      (hΘi_Icc θ₁ h1_mem).1 (hΘi_Icc θ₁ h1_mem).2
      (hΘi_Icc θ₂ h2_mem).1 (hΘi_Icc θ₂ h2_mem).2
      hρ hρ_lb hδ (hΘi_sep θ₁ h1_mem θ₂ h2_mem hne) (A θ₁) (A θ₂)
    have hmem : ∀ θ, (𝓕 (g θ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ ≠ 0 →
        ξ ∈ tsupport (𝓕 (f θ : EuclideanSpace ℝ (Fin 3) → ℂ)) := fun θ hne_θ ↦ by
      refine subset_tsupport _ ?_
      rw [Function.mem_support, ← SchwartzMap.fourier_coe]
      intro hzero
      apply hne_θ
      change (𝓕 (c θ • f θ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ = 0
      rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_smul,
        SchwartzMap.fourierTransformCLM_apply, smul_apply, hzero, smul_zero]
    exact Set.disjoint_left.mp hdisj (hmem θ₁ h1_ne) (hmem θ₂ h2_ne)
  have hdec2 := (eLpNorm_sum_two_le_of_bounded_overlap Θi g hov).toReal_le
    (by norm_num) (by positivity)
  rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
    Nat.cast_one, Real.sqrt_one, one_mul] at hdec2
  have hFi_coe : (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) =
      ∑ θ ∈ Θi, (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) := by
    ext x; change (∑ θ ∈ Θi, g θ) x = _; rw [sum_apply, Finset.sum_apply]
  have hAδ_le : ∀ θ ∈ Θi, ((A θ).card : ℝ) * δ ≤ δ ^ (1 - t) := fun θ hθ ↦ by
    have hδ_eq : δ = (2 : ℝ) ^ (-(k : ℝ)) := by dsimp only [δ]; rw [← Real.rpow_intCast]; simp
    calc ((A θ).card : ℝ) * δ ≤ (2 : ℝ) ^ ((k : ℝ) * t) * (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [← hδ_eq]; exact mul_le_mul_of_nonneg_right (hΘi_card θ hθ) hδ.le
      _ = ((2 : ℝ) ^ (-(k : ℝ))) ^ (1 - t) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = δ ^ (1 - t) := by rw [← hδ_eq]
  have hFi_l2_sq : (eLpNorm (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2 ≤
      C_2 ^ 2 * (Θi.card : ℝ) * δ ^ (1 - t) := by
    have hsq1 : (eLpNorm (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2 ≤
        ∑ θ ∈ Θi, (eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2 := by
      rw [hFi_coe]
      have hpow := pow_le_pow_left₀ ENNReal.toReal_nonneg hdec2 2
      have hsum_nn : 0 ≤ ∑ θ ∈ Θi,
          (eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hrhs_sq :
          ((∑ θ ∈ Θi, (eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2)) ^ 2 =
          ∑ θ ∈ Θi, (eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]; norm_num
      linarith
    have hterm : ∀ θ ∈ Θi,
        (eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2 ≤
          C_2 ^ 2 * δ ^ (1 - t) := fun θ hθ ↦ by
      have hg_eq : eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume =
          eLpNorm (f θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume := by
        change eLpNorm (c θ • (f θ : EuclideanSpace ℝ (Fin 3) → ℂ)) 2 volume = _
        rw [eLpNorm_const_smul, ← ofReal_norm, hc θ, ENNReal.ofReal_one, one_mul]
      rw [hg_eq]
      have hbd_real := ENNReal.toReal_le_of_le_ofReal (by positivity)
        (hL2 (norm_kovCone_eq_one hγ θ) (A θ) hδ hρ)
      calc (eLpNorm (f θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2
          ≤ (C_2 * Real.sqrt (((A θ).card : ℝ) * δ)) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hbd_real 2
        _ = C_2 ^ 2 * (((A θ).card : ℝ) * δ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ C_2 ^ 2 * δ ^ (1 - t) := mul_le_mul_of_nonneg_left (hAδ_le θ hθ) (sq_nonneg C_2)
    calc (eLpNorm (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2
        ≤ ∑ θ ∈ Θi, (eLpNorm (g θ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2 := hsq1
      _ ≤ ∑ _θ ∈ Θi, (C_2 ^ 2 * δ ^ (1 - t)) := Finset.sum_le_sum hterm
      _ = C_2 ^ 2 * (Θi.card : ℝ) * δ ^ (1 - t) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc (eLpNorm (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ 2
      ≤ (C_inf * (Θi.card : ℝ)) ^ ((4 : ℝ) / 3) *
          ((eLpNorm (Fi : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume).toReal ^ 2) ^ ((1 : ℝ) / 3) :=
        eLpNorm_six_sq_le_linfty_l2 Fi (by positivity) hFi_inf
    _ ≤ (C_inf * (Θi.card : ℝ)) ^ ((4 : ℝ) / 3) *
          (C_2 ^ 2 * (Θi.card : ℝ) * δ ^ (1 - t)) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sq_nonneg _) hFi_l2_sq (by norm_num))
          (Real.rpow_nonneg (by positivity) _)
    _ = C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
          (Θi.card : ℝ) ^ ((5 : ℝ) / 3) * δ ^ ((1 - t) / 3) := by
        have hΘ_nn : (0 : ℝ) ≤ (Θi.card : ℝ) := Nat.cast_nonneg _
        rw [Real.mul_rpow hC_inf.le hΘ_nn,
          Real.mul_rpow (mul_nonneg (sq_nonneg C_2) hΘ_nn) (Real.rpow_nonneg hδ.le _),
          Real.mul_rpow (sq_nonneg C_2) hΘ_nn, ← Real.rpow_natCast C_2 2,
          ← Real.rpow_mul hC_2.le, ← Real.rpow_mul hδ.le,
          show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num,
          show (1 - t) * ((1 : ℝ) / 3) = (1 - t) / 3 by ring]
        have h53 : (Θi.card : ℝ) ^ ((4 : ℝ) / 3) * (Θi.card : ℝ) ^ ((1 : ℝ) / 3) =
            (Θi.card : ℝ) ^ ((5 : ℝ) / 3) := by
          by_cases h0 : (Θi.card : ℝ) = 0
          · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
              Real.zero_rpow (by norm_num), mul_zero]
          · rw [← Real.rpow_add (lt_of_le_of_ne hΘ_nn (Ne.symm h0))]; norm_num
        rw [show C_inf ^ ((4 : ℝ) / 3) * (Θi.card : ℝ) ^ ((4 : ℝ) / 3) *
            (C_2 ^ ((2 : ℝ) / 3) * (Θi.card : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((1 - t) / 3)) =
          C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
            ((Θi.card : ℝ) ^ ((4 : ℝ) / 3) * (Θi.card : ℝ) ^ ((1 : ℝ) / 3)) *
            δ ^ ((1 - t) / 3) by ring, h53]

private lemma single_shell_measure_bound
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {s t : ℝ} (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
    {C_F : ℝ≥0∞} {ε C_inf C_2 C_fm C_dec : ℝ}
    (hε : 0 < ε) (hC_inf : 0 < C_inf) (hC_2 : 0 < C_2) (hC_fm : 0 < C_fm) (hC_dec : 0 < C_dec)
    (hinf : ∀ (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ' ρ' : ℝ},
      0 < δ' → (hρ' : 0 < ρ') → ∀ x,
        ‖schwartzFreqMult (lpUpperShellCutoff ρ' hρ') (slabPacket v A δ') x‖ ≤ C_inf)
    (hL2 : ∀ {v : EuclideanSpace ℝ (Fin 3)}, ‖v‖ = 1 →
      ∀ (A : Finset ℤ) {δ' ρ' : ℝ}, 0 < δ' → (hρ' : 0 < ρ') →
        eLpNorm (schwartzFreqMult (lpUpperShellCutoff ρ' hρ') (slabPacket v A δ') :
            EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ≤
          ENNReal.ofReal (C_2 * Real.sqrt ((A.card : ℝ) * δ')))
    (hfm : ∀ {ρ' : ℝ}, 1 ≤ ρ' → ∀ F : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      tsupport (𝓕 (F : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆ Metric.closedBall 0 (4 * ρ') →
      ‖∫ x, F x ∂μ‖ ≤
        C_fm * (C_F.toReal + 1) ^ ((1 : ℝ) / 6) * ρ' ^ ((3 - s) / 6) *
          (eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal)
    (hdec : ∀ (N : ℕ), 1 ≤ N →
      ∀ f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (∀ i : Fin N, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆
          coneSectorNbhd (coneSlopeCenter N i) (2 / (N : ℝ)) (((N : ℝ) ^ 2)⁻¹)
            kovConeAperture) →
        HypersurfaceDecouplingBound Finset.univ f 6 2 (C_dec * (N : ℝ) ^ (2 * ε)))
    {k J : ℕ} (hJ : 1 ≤ J) {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ_min : kovConeMinScale ≤ ρ)
    (A : ℝ → Finset ℤ)
    {Ej : Set ℝ} (hEj_sub : Ej ⊆ Set.Icc (0 : ℝ) Real.pi)
    (hEj_card : ∀ θ ∈ Ej, ((A θ).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t))
    (hEj_int : ∀ θ ∈ Ej,
      lam / (4 * (J : ℝ)) ≤
        ‖∫ x, schwartzFreqMult (lpUpperShellCutoff ρ
          (lt_of_lt_of_le (by linarith [one_le_kovConeMinScale]) hρ_min))
          (slabPacket (γ θ) (A θ) ((2 : ℝ) ^ (-(k : ℤ)))) x ∂μ‖) :
    volume Ej ≤
      ENNReal.ofReal
        ((32 * kovConeSepConst * C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) *
            C_2 ^ ((2 : ℝ) / 3) * (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) *
            (C_F.toReal + 1) ^ ((1 : ℝ) / 3)) *
          lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * ρ ^ ((1 - s) / 3 + 2 * ε) *
          ((2 : ℝ) ^ (-(k : ℤ))) ^ ((1 - t) / 3)) := by
  have h16 : (16 : ℝ) ≤ ρ := by
    rw [kovConeMinScale_def] at hρ_min; exact (le_max_left _ _).trans hρ_min
  have hρ_one : 1 ≤ ρ := one_le_kovConeMinScale.trans hρ_min
  have hρ : 0 < ρ := by linarith
  have hρ_lb : 2 * slabFreqRadius3 ≤ ρ := by
    rw [kovConeMinScale_def] at hρ_min
    have h20 : 20 * slabFreqRadius3 ≤ ρ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hρ_min)
    linarith [slabFreqRadius3_pos]
  have hsep_pos := kovConeSepConst_pos
  set δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hδ : 0 < δ := by positivity
  set Δ : ℝ := kovConeSepConst / ρ
  have hΔ_pos : 0 < Δ := div_pos hsep_pos hρ
  obtain ⟨Θ, hΘ_sub, hΘ_sep, hΘ_cov⟩ := exists_maximal_separated_finset_Icc hEj_sub hΔ_pos
  refine (volume_le_of_separated_cover hΔ_pos hΘ_cov).trans (ENNReal.ofReal_le_ofReal ?_)
  set K_shell : ℝ :=
    32 * kovConeSepConst * C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) *
      C_2 ^ ((2 : ℝ) / 3) * (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) *
      (C_F.toReal + 1) ^ ((1 : ℝ) / 3)
  by_cases hΘ_empty : Θ.card = 0
  · rw [hΘ_empty, Nat.cast_zero, mul_zero]; dsimp only [K_shell]; positivity
  have hΘ_pos : (0 : ℝ) < (Θ.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΘ_empty
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  let N : ℕ := Nat.floor (Real.sqrt ρ)
  have hsqrt_ge4 : 4 ≤ Real.sqrt ρ := by
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt h16]
  have hN_ge : Real.sqrt ρ / 2 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt ρ)]
  have hN_le : (N : ℝ) ≤ Real.sqrt ρ := Nat.floor_le (Real.sqrt_nonneg ρ)
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h1
  let f : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
    fun θ ↦ schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket (γ θ) (A θ) δ)
  let z : ℝ → ℂ := fun θ ↦ ∫ x, f θ x ∂μ
  let c : ℝ → ℂ := fun θ ↦ if z θ = 0 then 1 else star (z θ) / (‖z θ‖ : ℂ)
  have hc_norm : ∀ θ, ‖c θ‖ = 1 := fun θ ↦ by
    dsimp only [c]
    split_ifs with hz
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_pos_iff.mpr hz).ne']
  have hcz : ∀ θ, c θ * z θ = (‖z θ‖ : ℂ) := fun θ ↦ by
    dsimp only [c]
    split_ifs with hz
    · simp [hz]
    · have hnorm_ne : (‖z θ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
      have hstar : star (z θ) * z θ = ((‖z θ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq, mul_comm] using Complex.mul_conj (z θ)
      calc star (z θ) / (‖z θ‖ : ℂ) * z θ = (star (z θ) * z θ) / (‖z θ‖ : ℂ) := by ring
        _ = ((‖z θ‖ ^ 2 : ℝ) : ℂ) / (‖z θ‖ : ℂ) := by rw [hstar]
        _ = (‖z θ‖ : ℂ) := by push_cast; field_simp [hnorm_ne]
  let Θi : Fin N → Finset ℝ := fun i ↦ Θ.filter fun θ ↦ sectorIdx N hN1 θ = i
  let Fi : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := fun i ↦ ∑ θ ∈ Θi i, c θ • f θ
  let F : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := ∑ i : Fin N, Fi i
  have hF_eq : F = ∑ θ ∈ Θ, c θ • f θ :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hF_lb : (Θ.card : ℝ) * (lam / (4 * (J : ℝ))) ≤ ‖∫ x, F x ∂μ‖ := by
    have hF_pt : (F : EuclideanSpace ℝ (Fin 3) → ℂ) = fun x ↦ ∑ θ ∈ Θ, c θ * f θ x := by
      ext x; rw [hF_eq, sum_apply]
      exact Finset.sum_congr rfl fun θ _ ↦ by simp [smul_eq_mul]
    have hint_eq : ∫ x, F x ∂μ = ((∑ θ ∈ Θ, ‖z θ‖ : ℝ) : ℂ) := by
      rw [hF_pt, integral_finset_sum_complex Θ (fun θ _ ↦
        (schwartz_integrable_of_isFiniteMeasure (f θ)).const_mul (c θ))]
      push_cast
      exact Finset.sum_congr rfl fun θ _ ↦ by rw [integral_const_mul, hcz θ]
    rw [hint_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc (Θ.card : ℝ) * (lam / (4 * (J : ℝ))) = ∑ _θ ∈ Θ, (lam / (4 * (J : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ θ ∈ Θ, ‖z θ‖ := Finset.sum_le_sum fun θ hθ ↦ hEj_int θ (hΘ_sub hθ)
  have hF_supp : tsupport (𝓕 (F : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆ Metric.closedBall 0 (4 * ρ) := by
    rw [hF_eq]
    refine tsupport_fourier_sum_smul_subset Θ c f fun θ _ ↦
      (tsupport_fourier_schwartzFreqMult_subset _ _).trans
        (Set.inter_subset_left.trans (tsupport_lpUpperShellCutoff_subset_closedBall hρ))
  have hFi_dec : HypersurfaceDecouplingBound Finset.univ Fi 6 2 (C_dec * (N : ℝ) ^ (2 * ε)) := by
    refine hypersurfaceDecouplingBound_freqAffine (kovConeScaledEquiv hρ).symm 0 Fi
      (by norm_num) (hdec N hN1 _ fun i ↦ ?_)
    have hmap : sepSchFreqAff (kovConeScaledEquiv hρ).symm 0 (Fi i) =
        ∑ θ ∈ Θi i, c θ • sepSchFreqAff (kovConeScaledEquiv hρ).symm 0 (f θ) := by
      dsimp only [Fi]; rw [map_sum]
      exact Finset.sum_congr rfl fun θ _ ↦ map_smul _ _ _
    rw [hmap]
    refine tsupport_fourier_sum_smul_subset (Θi i) c _ fun θ hθ ↦ ?_
    have hθ_Icc := hEj_sub (hΘ_sub (Finset.mem_filter.mp hθ).1)
    have hslope := abs_kovConeSlope_sub_coneSlopeCenter_le hN1 hθ_Icc.1 hθ_Icc.2
    rw [(Finset.mem_filter.mp hθ).2] at hslope
    exact tsupport_fourier_freqAff_upperShell_subset_coneSectorNbhd hγ hρ hρ_min hδ hN1 hN_le
      i hθ_Icc.1 hθ_Icc.2 hslope (A θ)
  have hF_dec_real : (eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ≤
      C_dec * ρ ^ ε *
        (∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by
    have h1 := hFi_dec.toReal_le (by norm_num) (by positivity)
    rw [show ENNReal.ofReal (6 : ℝ) = (6 : ℝ≥0∞) by norm_num] at h1
    have hF_coe : (F : EuclideanSpace ℝ (Fin 3) → ℂ) =
        ∑ i : Fin N, (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) := by
      ext x; change (∑ i : Fin N, Fi i) x = _; rw [sum_apply, Finset.sum_apply]
    rw [hF_coe]
    have hN_pow : (N : ℝ) ^ (2 * ε) ≤ ρ ^ ε := by
      calc (N : ℝ) ^ (2 * ε) ≤ (Real.sqrt ρ) ^ (2 * ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by positivity)
        _ = ρ ^ ε := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]; congr 1; ring
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN_pow hC_dec.le)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) _))
  have hchain : (Θ.card : ℝ) * (lam / (4 * (J : ℝ))) ≤
      C_fm * (C_F.toReal + 1) ^ ((1 : ℝ) / 6) * ρ ^ ((3 - s) / 6) * (C_dec * ρ ^ ε) *
        (∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by
    have h1 := hF_lb.trans (hfm hρ_one F hF_supp)
    have h2 := mul_le_mul_of_nonneg_left hF_dec_real
      (show 0 ≤ C_fm * (C_F.toReal + 1) ^ ((1 : ℝ) / 6) * ρ ^ ((3 - s) / 6) by positivity)
    linarith
  have hsum_Fi_sq :
      ∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ) ≤
        C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) * (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) *
          ρ ^ ((1 : ℝ) / 3) * (Θ.card : ℝ) * δ ^ ((1 - t) / 3) := by
    have hterm : ∀ i : Fin N,
        (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ) ≤
          (C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
            (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * ρ ^ ((1 : ℝ) / 3) * δ ^ ((1 - t) / 3)) *
            ((Θi i).card : ℝ) := fun i ↦ by
      have h6i := sector_eLpNorm_six_sq_le hγ hρ hρ_lb hC_inf hC_2 hinf hL2 A c hc_norm
        (Θi := Θi i)
        (fun θ hθ ↦ hEj_sub (hΘ_sub (Finset.mem_filter.mp hθ).1))
        (fun θ₁ h1 θ₂ h2 hne ↦ hΘ_sep θ₁ (Finset.mem_filter.mp h1).1
          θ₂ (Finset.mem_filter.mp h2).1 hne)
        (fun θ hθ ↦ hEj_card θ (hΘ_sub (Finset.mem_filter.mp hθ).1))
      have hcard_i := card_fiber_le_sqrt_scale hρ_min hN_ge hN1
        (fun θ hθ ↦ hEj_sub (hΘ_sub hθ)) hΘ_sep i
      have h53 : ((Θi i).card : ℝ) ^ ((5 : ℝ) / 3) ≤
          ((8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * ρ ^ ((1 : ℝ) / 3)) * ((Θi i).card : ℝ) := by
        by_cases h0 : (Θi i).card = 0
        · rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
        · have hpos : (0 : ℝ) < ((Θi i).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          rw [show (5 : ℝ) / 3 = (2 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
          refine mul_le_mul_of_nonneg_right ?_ hpos.le
          calc ((Θi i).card : ℝ) ^ ((2 : ℝ) / 3)
              ≤ ((8 / kovConeSepConst + 1) * Real.sqrt ρ) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow hpos.le hcard_i (by norm_num)
            _ = (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * ρ ^ ((1 : ℝ) / 3) := by
                rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hρ.le]; norm_num
      rw [show (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ) =
        (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ 2 by norm_cast]
      calc (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ 2
          ≤ C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
              ((Θi i).card : ℝ) ^ ((5 : ℝ) / 3) * δ ^ ((1 - t) / 3) := h6i
        _ ≤ C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
              (((8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * ρ ^ ((1 : ℝ) / 3)) *
                ((Θi i).card : ℝ)) * δ ^ ((1 - t) / 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h53 (by positivity))
              (Real.rpow_nonneg hδ.le _)
        _ = _ := by ring
    have hcard_sum : ∑ i : Fin N, ((Θi i).card : ℝ) = (Θ.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm
    calc _ ≤ ∑ i : Fin N, _ := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ * ∑ i : Fin N, ((Θi i).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hcard_sum]; ring
  have hsq_chain : ((Θ.card : ℝ) * (lam / (4 * (J : ℝ)))) ^ 2 ≤
      C_fm ^ 2 * C_dec ^ 2 * (C_F.toReal + 1) ^ ((1 : ℝ) / 3) *
        ρ ^ ((3 - s) / 3 + 2 * ε) *
        (∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) →
          ℂ) 6 volume).toReal ^ (2 : ℝ)) := by
    have hpow := pow_le_pow_left₀ (by positivity) hchain 2
    have hsum_nn : 0 ≤ ∑ i : Fin N,
        (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hCF_sq : ((C_F.toReal + 1) ^ ((1 : ℝ) / 6)) ^ 2 = (C_F.toReal + 1) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hρ_sq : (ρ ^ ((3 - s) / 6) * ρ ^ ε) ^ 2 = ρ ^ ((3 - s) / 3 + 2 * ε) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; congr 1; ring
    have hsum_sq :
        ((∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2)) ^ 2 =
        ∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]; norm_num
    calc _ ≤ _ := hpow
      _ = C_fm ^ 2 * C_dec ^ 2 * ((C_F.toReal + 1) ^ ((1 : ℝ) / 6)) ^ 2 *
            (ρ ^ ((3 - s) / 6) * ρ ^ ε) ^ 2 *
            ((∑ i : Fin N, (eLpNorm (Fi i : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal ^
              (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = _ := by rw [hCF_sq, hρ_sq, hsum_sq]
  have hcombined : ((Θ.card : ℝ) * (lam / (4 * (J : ℝ)))) ^ 2 ≤
      (C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
        (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * (C_F.toReal + 1) ^ ((1 : ℝ) / 3)) *
        ρ * ρ ^ ((1 - s) / 3 + 2 * ε) * (Θ.card : ℝ) * δ ^ ((1 - t) / 3) := by
    have hρ_comb : ρ ^ ((3 - s) / 3 + 2 * ε) * ρ ^ ((1 : ℝ) / 3) =
        ρ * ρ ^ ((1 - s) / 3 + 2 * ε) := by
      rw [← Real.rpow_add hρ,
        show (3 - s) / 3 + 2 * ε + 1 / 3 = 1 + ((1 - s) / 3 + 2 * ε) by ring,
        Real.rpow_add hρ, Real.rpow_one]
    calc _ ≤ _ := hsq_chain.trans (mul_le_mul_of_nonneg_left hsum_Fi_sq (by positivity))
      _ = (C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
            (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * (C_F.toReal + 1) ^ ((1 : ℝ) / 3)) *
            (ρ ^ ((3 - s) / 3 + 2 * ε) * ρ ^ ((1 : ℝ) / 3)) *
            (Θ.card : ℝ) * δ ^ ((1 - t) / 3) := by ring
      _ = _ := by rw [hρ_comb]; ring
  have hcancel : (Θ.card : ℝ) * (lam ^ 2 / (16 * (J : ℝ) ^ 2)) ≤
      (C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
        (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * (C_F.toReal + 1) ^ ((1 : ℝ) / 3)) *
        ρ * ρ ^ ((1 - s) / 3 + 2 * ε) * δ ^ ((1 - t) / 3) :=
    le_of_mul_le_mul_left (by
      have hlhs : (Θ.card : ℝ) * ((Θ.card : ℝ) * (lam ^ 2 / (16 * (J : ℝ) ^ 2))) =
          ((Θ.card : ℝ) * (lam / (4 * (J : ℝ)))) ^ 2 := by ring
      linarith) hΘ_pos
  have hfinal := mul_le_mul_of_nonneg_left hcancel
    (show 0 ≤ 2 * kovConeSepConst * 16 * (J : ℝ) ^ 2 / (ρ * lam ^ 2) by positivity)
  have hlam_inv2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
  have hlhs_eq : (2 * kovConeSepConst * 16 * (J : ℝ) ^ 2 / (ρ * lam ^ 2)) *
      ((Θ.card : ℝ) * (lam ^ 2 / (16 * (J : ℝ) ^ 2))) = 2 * Δ * (Θ.card : ℝ) := by
    dsimp only [Δ]; field_simp [hρ.ne', hlam.ne', hJ_pos.ne']
  have hrhs_eq : (2 * kovConeSepConst * 16 * (J : ℝ) ^ 2 / (ρ * lam ^ 2)) *
      ((C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) * C_2 ^ ((2 : ℝ) / 3) *
        (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) * (C_F.toReal + 1) ^ ((1 : ℝ) / 3)) *
        ρ * ρ ^ ((1 - s) / 3 + 2 * ε) * δ ^ ((1 - t) / 3)) =
      K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * ρ ^ ((1 - s) / 3 + 2 * ε) * δ ^ ((1 - t) / 3) := by
    dsimp only [K_shell]; rw [hlam_inv2]; field_simp [hρ.ne', hlam.ne']; ring
  linarith

private lemma geom_sum_dyadic_rpow_le
    {R α : ℝ} (hR : 0 < R) (hα : 0 < α) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j : Fin J, ((2 : ℝ) ^ (j : ℕ) * R) ^ α ≤
      ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ (J - 1) * R) ^ α := by
  set r : ℝ := (2 : ℝ) ^ α
  have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) hα
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ m * R) ^ α = r ^ m * R ^ α := fun m ↦ by
    rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast (2 : ℝ) m,
      ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) α,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsum_le : ∑ j : Fin J, r ^ (j : ℕ) ≤ (r / (r - 1)) * r ^ (J - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ r ^ n) J, geom_sum_eq hr_gt.ne',
      show r ^ J = r * r ^ (J - 1) by
        conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ, mul_comm]]
    calc (r * r ^ (J - 1) - 1) / (r - 1) ≤ (r * r ^ (J - 1)) / (r - 1) :=
          div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr_gt).le
      _ = (r / (r - 1)) * r ^ (J - 1) := by ring
  calc ∑ j : Fin J, ((2 : ℝ) ^ (j : ℕ) * R) ^ α
      = (∑ j : Fin J, r ^ (j : ℕ)) * R ^ α := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ ≤ ((r / (r - 1)) * r ^ (J - 1)) * R ^ α :=
        mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hR.le _)
    _ = (r / (r - 1)) * ((2 : ℝ) ^ (J - 1) * R) ^ α := by rw [mul_assoc, ← hterm]

/-! ### Main Quantitative Measure Bounds -/

/-- Quantitative high--low decoupling Lebesgue measure bound for `badProjCoveringSet` on `[0, π]`
along the circular cone curve `γ(θ) = (cos θ, sin θ, 1) / √2`, for any `s`-Frostman probability
measure `μ` supported in `closedBall 0 1` with `0 < t < s < 1`. -/
theorem badProjCoveringSet_kovCone_Icc_pi_measure_le
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {s t : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s < 1)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
    {C_F : ℝ≥0∞} (hCF_top : C_F ≠ ⊤)
    (hsupp : μ (Metric.closedBall 0 1)ᶜ = 0)
    (hμ : IsFrostmanMeasure μ s C_F ⊤) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (lam : ℝ),
      1 ≤ k → 0 < lam → lam ≤ 1 →
      volume (badProjCoveringSet γ μ t k lam ∩ Set.Icc (0 : ℝ) Real.pi) ≤
        ENNReal.ofReal (C * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ (-(k : ℤ))) ^ η) := by
  have hs0 : 0 < s := ht0.trans hts
  let ε : ℝ := (s - t) / 12
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let η : ℝ := min ((s - t) / 6) (2 * (1 - t))
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  let α : ℝ := (1 - s) / 3 + 2 * ε
  have hα : 0 < α := by dsimp only [α, ε]; linarith
  obtain ⟨C_low, hC_low, hlow⟩ := exists_norm_schwartzFreqMult_slabPacket_low_le
  obtain ⟨C_inf, hC_inf, hinf⟩ := exists_norm_slabPacket_upperShell_le
  obtain ⟨C_2, hC_2, hL2⟩ := exists_eLpNorm_two_slabPacket_upperShell_le
  obtain ⟨C_fm, hC_fm, hfm_all⟩ := exists_frostman_mollifier_integral_le
  obtain ⟨C_dec, hC_dec, hdec⟩ := bourgainDemeter_cone_l2_decoupling_six hε one_le_kovConeAperture
  have hfm : ∀ {ρ' : ℝ}, 1 ≤ ρ' → ∀ F : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      tsupport (𝓕 (F : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆ Metric.closedBall 0 (4 * ρ') →
      ‖∫ x, F x ∂μ‖ ≤
        C_fm * (C_F.toReal + 1) ^ ((1 : ℝ) / 6) * ρ' ^ ((3 - s) / 6) *
          (eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal :=
    fun {ρ'} hρ' F hF ↦ hfm_all hs0 hs1 μ hCF_top hμ hρ' F hF
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, slabFreqRadius1 + slabFreqRadius3 ≤ (2 : ℝ) ^ J₀ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (slabFreqRadius1 + slabFreqRadius3)
    exact ⟨m, hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)⟩
  let C_lo : ℝ := Real.pi * (2 * C_low * kovConeMinScale) ^ 2
  let K_shell : ℝ :=
    32 * kovConeSepConst * C_fm ^ 2 * C_dec ^ 2 * C_inf ^ ((4 : ℝ) / 3) *
      C_2 ^ ((2 : ℝ) / 3) * (8 / kovConeSepConst + 1) ^ ((2 : ℝ) / 3) *
      (C_F.toReal + 1) ^ ((1 : ℝ) / 3)
  let C_hi : ℝ :=
    K_shell * ((J₀ : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) *
      (slabFreqRadius1 + slabFreqRadius3) ^ α
  have hr_gt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hC_pos : 0 < max C_lo C_hi := lt_of_lt_of_le
    (by have := Real.pi_pos; have := one_le_kovConeMinScale; dsimp only [C_lo]; positivity)
    (le_max_left _ _)
  refine ⟨max C_lo C_hi, η, hC_pos, hη, fun k lam _hk hlam _hlam1 ↦ ?_⟩
  set δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hδ : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]; rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hδ_eq_rpow : δ = (2 : ℝ) ^ (-(k : ℝ)) := by dsimp only [δ]; rw [← Real.rpow_intCast]; simp
  set E₀ : Set ℝ := badProjCoveringSet γ μ t k lam ∩ Set.Icc (0 : ℝ) Real.pi
  let R : ℝ := lam / (2 * C_low) * δ ^ (-(1 - t))
  by_cases hR_lt : R < kovConeMinScale
  · have hlam_lt : lam < 2 * C_low * kovConeMinScale * δ ^ (1 - t) := by
      have h1 : lam / (2 * C_low) * (δ ^ (1 - t))⁻¹ < kovConeMinScale := by
        simpa only [R, Real.rpow_neg hδ.le] using hR_lt
      have hpos : 0 < δ ^ (1 - t) := Real.rpow_pos_of_pos hδ _
      have h2C : 0 < 2 * C_low := by positivity
      have h2 : lam / (2 * C_low) < kovConeMinScale * δ ^ (1 - t) := by
        calc lam / (2 * C_low) = (lam / (2 * C_low) * (δ ^ (1 - t))⁻¹) * δ ^ (1 - t) := by
              field_simp [hpos.ne']
          _ < _ := mul_lt_mul_of_pos_right h1 hpos
      calc lam = (lam / (2 * C_low)) * (2 * C_low) := by field_simp [h2C.ne']
        _ < _ := mul_lt_mul_of_pos_right h2 h2C
        _ = _ := by ring
    have h1_le : 1 ≤ (2 * C_low * kovConeMinScale) ^ 2 * lam ^ (-2 : ℝ) * δ ^ η := by
      have hlam_sq : lam ^ 2 ≤ (2 * C_low * kovConeMinScale) ^ 2 * δ ^ (2 * (1 - t)) := by
        have hpow := pow_le_pow_left₀ hlam.le hlam_lt.le 2
        have hδ_sq : (δ ^ (1 - t)) ^ 2 = δ ^ (2 * (1 - t)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; congr 1; ring
        calc lam ^ 2 ≤ (2 * C_low * kovConeMinScale * δ ^ (1 - t)) ^ 2 := hpow
          _ = (2 * C_low * kovConeMinScale) ^ 2 * (δ ^ (1 - t)) ^ 2 := by ring
          _ = (2 * C_low * kovConeMinScale) ^ 2 * δ ^ (2 * (1 - t)) := by rw [hδ_sq]
      have hlam_inv2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
      have hmul := mul_le_mul_of_nonneg_left hlam_sq (inv_nonneg.mpr (sq_nonneg lam))
      rw [inv_mul_cancel₀ (sq_pos_of_pos hlam).ne'] at hmul
      calc (1 : ℝ) ≤ (2 * C_low * kovConeMinScale) ^ 2 * lam ^ (-2 : ℝ) * δ ^ (2 * (1 - t)) := by
            rw [hlam_inv2]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one (min_le_right _ _)) (by positivity)
    have hk_sq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hpi_le : Real.pi ≤ max C_lo C_hi * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ η := by
      calc Real.pi = Real.pi * 1 := (mul_one _).symm
        _ ≤ Real.pi * ((2 * C_low * kovConeMinScale) ^ 2 * lam ^ (-2 : ℝ) * δ ^ η) :=
            mul_le_mul_of_nonneg_left h1_le Real.pi_pos.le
        _ = C_lo * lam ^ (-2 : ℝ) * 1 * δ ^ η := by dsimp only [C_lo]; ring
        _ ≤ C_lo * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ η :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_sq (by positivity)) (Real.rpow_nonneg hδ.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
            (Real.rpow_nonneg hδ.le _)
    calc volume E₀ ≤ volume (Set.Icc (0 : ℝ) Real.pi) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal Real.pi := by rw [Real.volume_Icc, sub_zero]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hpi_le
  · push Not at hR_lt
    have hR_min : kovConeMinScale ≤ R := hR_lt
    have hR_one : 1 ≤ R := one_le_kovConeMinScale.trans hR_min
    have hR_pos : 0 < R := by linarith
    have hR_16 : 16 * slabFreqRadius3 ≤ R := by
      rw [kovConeMinScale_def] at hR_min
      have h20 : 20 * slabFreqRadius3 ≤ R :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hR_min)
      linarith [slabFreqRadius3_pos]
    have hexJ : ∃ m : ℕ, slabFreqRadius1 / δ + slabFreqRadius3 ≤ (2 : ℝ) ^ m * R := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((slabFreqRadius1 / δ + slabFreqRadius3) / R)
      exact ⟨m, (div_le_iff₀ hR_pos).mp
        (hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le))⟩
    classical
    let J : ℕ := Nat.find hexJ
    have hJ_spec : slabFreqRadius1 / δ + slabFreqRadius3 ≤ (2 : ℝ) ^ J * R := Nat.find_spec hexJ
    let A : ℝ → Finset ℤ := fun θ ↦
      if h : θ ∈ E₀ then Classical.choose (mem_badProjCoveringSet_iff.mp h.1).2 else ∅
    have hA_card : ∀ θ ∈ E₀, ((A θ).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * t) := fun θ hθ ↦ by
      simp only [A, hθ, ↓reduceDIte]
      exact (Classical.choose_spec (mem_badProjCoveringSet_iff.mp hθ.1).2).2.1
    have hA_mass : ∀ θ ∈ E₀, ENNReal.ofReal lam ≤
        μ {x | ∃ n ∈ A θ, |inner ℝ (γ θ) x - (n : ℝ) * δ| < 2 * δ} := fun θ hθ ↦ by
      simp only [A, hθ, ↓reduceDIte]
      exact (Classical.choose_spec (mem_badProjCoveringSet_iff.mp hθ.1).2).2.2
    have hhigh : ∀ θ ∈ E₀,
        lam / 4 ≤ ∑ j : Fin J,
          ‖∫ x, schwartzFreqMult
            (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (mul_pos (by positivity) hR_pos))
            (slabPacket (γ θ) (A θ) δ) x ∂μ‖ := fun θ hθ ↦ by
      have htot := norm_integral_slabPacket_ge_of_mem hsupp hδ (hA_mass θ hθ)
      have hdyad := norm_integral_slabPacket_le_low_add_upper (μ := μ) hγ θ (A θ) hδ hR_16 J hJ_spec
      have hlow_pt : ∀ x,
          ‖schwartzFreqMult (lpLowCutoff R hR_pos) (slabPacket (γ θ) (A θ) δ) x‖ ≤ lam / 2 :=
            fun x ↦ by
        have h1 := hlow (norm_kovCone_eq_one hγ θ) (A θ) hδ hR_one (by norm_num : (0 : ℝ) ≤ 1)
          (lpLowCutoff R hR_pos) (tsupport_lpLowCutoff_subset hR_pos)
          (norm_lpLowCutoff_le_one hR_pos) x
        have hAδ : ((A θ).card : ℝ) * δ ≤ δ ^ (1 - t) := by
          calc ((A θ).card : ℝ) * δ ≤ (2 : ℝ) ^ ((k : ℝ) * t) * (2 : ℝ) ^ (-(k : ℝ)) := by
                rw [← hδ_eq_rpow]; exact mul_le_mul_of_nonneg_right (hA_card θ hθ) hδ.le
            _ = ((2 : ℝ) ^ (-(k : ℝ))) ^ (1 - t) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
            _ = δ ^ (1 - t) := by rw [← hδ_eq_rpow]
        have hCR : C_low * 1 * R * δ ^ (1 - t) = lam / 2 := by
          dsimp only [R]
          have hinv : δ ^ (-(1 - t)) * δ ^ (1 - t) = 1 := by
            rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
          calc C_low * 1 * (lam / (2 * C_low) * δ ^ (-(1 - t))) * δ ^ (1 - t)
              = (C_low * (lam / (2 * C_low))) * (δ ^ (-(1 - t)) * δ ^ (1 - t)) := by ring
            _ = lam / 2 := by rw [hinv, mul_one]; field_simp [hC_low.ne']
        calc _ ≤ C_low * 1 * R * (((A θ).card : ℝ) * δ) := h1
          _ ≤ C_low * 1 * R * δ ^ (1 - t) := mul_le_mul_of_nonneg_left hAδ (by positivity)
          _ = lam / 2 := hCR
      have hlow_int :
          ‖∫ x, schwartzFreqMult (lpLowCutoff R hR_pos) (slabPacket (γ θ) (A θ) δ) x ∂μ‖ ≤
            lam / 2 := by
        calc _ ≤ ∫ x, ‖schwartzFreqMult (lpLowCutoff R hR_pos) (slabPacket (γ θ) (A θ) δ) x‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _x, (lam / 2) ∂μ :=
              integral_mono (schwartz_integrable_of_isFiniteMeasure _).norm (integrable_const _)
                hlow_pt
          _ = lam / 2 := by simp
      linarith
    by_cases hJ0 : J = 0
    · have hE₀_empty : E₀ = ∅ := by
        ext θ
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hθ
        have h := hhigh θ hθ
        rw [Finset.sum_eq_zero (fun j _ ↦ absurd j.isLt (by omega))] at h
        linarith
      rw [hE₀_empty, measure_empty]
      exact zero_le
    have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
    have hJm1_lt : (2 : ℝ) ^ (J - 1) * R < slabFreqRadius1 / δ + slabFreqRadius3 :=
      lt_of_not_ge (Nat.find_min hexJ (Nat.sub_lt hJ1 Nat.one_pos))
    have hJm1_le : (2 : ℝ) ^ (J - 1) * R ≤ (slabFreqRadius1 + slabFreqRadius3) * δ⁻¹ := by
      have h1_le_inv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ_le_one
      have hr3_pos := slabFreqRadius3_pos
      have hdiv : slabFreqRadius1 / δ = slabFreqRadius1 * δ⁻¹ := div_eq_mul_inv _ _
      nlinarith
    have hJ_le : (J : ℝ) ≤ ((J₀ : ℝ) + 1) * ((k : ℝ) + 1) := by
      have hδ_inv : δ⁻¹ = (2 : ℝ) ^ k := by dsimp only [δ]; rw [zpow_neg, zpow_natCast, inv_inv]
      have hpow_lt : (2 : ℝ) ^ (J - 1) < (2 : ℝ) ^ (k + J₀) := by
        calc (2 : ℝ) ^ (J - 1) ≤ (2 : ℝ) ^ (J - 1) * R :=
              le_mul_of_one_le_right (by positivity) hR_one
          _ < slabFreqRadius1 / δ + slabFreqRadius3 := hJm1_lt
          _ ≤ (slabFreqRadius1 + slabFreqRadius3) * δ⁻¹ := by
              have h1_le_inv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ_le_one
              have hr3_pos := slabFreqRadius3_pos
              rw [div_eq_mul_inv]; nlinarith
          _ ≤ (2 : ℝ) ^ J₀ * (2 : ℝ) ^ k := by
              rw [hδ_inv]; exact mul_le_mul_of_nonneg_right hJ₀ (by positivity)
          _ = (2 : ℝ) ^ (k + J₀) := by rw [pow_add, mul_comm]
      have hnat_lt : J - 1 < k + J₀ := by
        by_contra hge
        push Not at hge
        linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge]
      have hJ_real : (J : ℝ) ≤ (k : ℝ) + (J₀ : ℝ) := by exact_mod_cast (by omega : J ≤ k + J₀)
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) J₀]
    let Ej : Fin J → Set ℝ := fun j ↦
      {θ ∈ E₀ | lam / (4 * (J : ℝ)) ≤
        ‖∫ x, schwartzFreqMult
          (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (mul_pos (by positivity) hR_pos))
          (slabPacket (γ θ) (A θ) δ) x ∂μ‖}
    have hE₀_sub : E₀ ⊆ ⋃ j : Fin J, Ej j := by
      intro θ hθ
      by_contra hnot
      simp only [Set.mem_iUnion, Ej, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
      have hsum_lt : ∑ j : Fin J,
          ‖∫ x, schwartzFreqMult
            (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (mul_pos (by positivity) hR_pos))
            (slabPacket (γ θ) (A θ) δ) x ∂μ‖ < lam / 4 := by
        calc _ < ∑ _j : Fin J, (lam / (4 * (J : ℝ))) :=
              Finset.sum_lt_sum_of_nonempty
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ1⟩⟩) fun j _ ↦ hnot j hθ
          _ = lam / 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hJ_pos.ne']
      linarith [hhigh θ hθ]
    have hEj_vol : ∀ j : Fin J,
        volume (Ej j) ≤
          ENNReal.ofReal (K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 *
            ((2 : ℝ) ^ (j : ℕ) * R) ^ α * δ ^ ((1 - t) / 3)) := fun j ↦
      single_shell_measure_bound hγ μ hε hC_inf hC_2 hC_fm hC_dec
        hinf hL2 hfm hdec hJ1 hlam
        (hR_min.trans (le_mul_of_one_le_left hR_pos.le (one_le_pow₀ (by norm_num)))) A
        (fun _ hθ ↦ hθ.1.2) (fun θ hθ ↦ hA_card θ hθ.1) (fun _ hθ ↦ hθ.2)
    have hK_nn : 0 ≤ K_shell := by have := kovConeSepConst_pos; dsimp only [K_shell]; positivity
    have hsum_bound :
        ∑ j : Fin J,
          (K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 *
            ((2 : ℝ) ^ (j : ℕ) * R) ^ α * δ ^ ((1 - t) / 3)) ≤
          max C_lo C_hi * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ η := by
      have hsub_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr hr_gt
      have hJm1_rpow : ((2 : ℝ) ^ (J - 1) * R) ^ α ≤
          (slabFreqRadius1 + slabFreqRadius3) ^ α * δ ^ (-α) := by
        have h1 := Real.rpow_le_rpow (by positivity) hJm1_le hα.le
        rw [Real.mul_rpow (by linarith [slabFreqRadius1_pos, slabFreqRadius3_pos])
          (inv_nonneg.mpr hδ.le), Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le] at h1
        exact h1
      have hδ_exp : δ ^ (-α) * δ ^ ((1 - t) / 3) ≤ δ ^ η := by
        rw [← Real.rpow_add hδ, show -α + (1 - t) / 3 = (s - t) / 6 by dsimp only [α, ε]; ring]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one (min_le_left _ _)
      have hJ_sq : (J : ℝ) ^ 2 ≤ ((J₀ : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ hJ_pos.le hJ_le 2
      have hpref_nn : 0 ≤ K_shell * ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) *
          (slabFreqRadius1 + slabFreqRadius3) ^ α * lam ^ (-2 : ℝ) := by
        have := slabFreqRadius1_pos; have := slabFreqRadius3_pos; positivity
      calc _ = (K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * δ ^ ((1 - t) / 3)) *
              ∑ j : Fin J, ((2 : ℝ) ^ (j : ℕ) * R) ^ α := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * δ ^ ((1 - t) / 3)) *
              (((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ (J - 1) * R) ^ α) :=
            mul_le_mul_of_nonneg_left (geom_sum_dyadic_rpow_le hR_pos hα hJ1) (by positivity)
        _ ≤ (K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * δ ^ ((1 - t) / 3)) *
              (((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) *
                ((slabFreqRadius1 + slabFreqRadius3) ^ α * δ ^ (-α))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hJm1_rpow (by positivity)) (by positivity)
        _ = (K_shell * ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) *
              (slabFreqRadius1 + slabFreqRadius3) ^ α) *
              lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * (δ ^ (-α) * δ ^ ((1 - t) / 3)) := by ring
        _ ≤ (K_shell * ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) *
              (slabFreqRadius1 + slabFreqRadius3) ^ α) *
              lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 * δ ^ η :=
            mul_le_mul_of_nonneg_left hδ_exp (by positivity)
        _ ≤ (K_shell * ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) *
              (slabFreqRadius1 + slabFreqRadius3) ^ α) *
              lam ^ (-2 : ℝ) * (((J₀ : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2) * δ ^ η :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hJ_sq hpref_nn) (Real.rpow_nonneg hδ.le _)
        _ = C_hi * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ η := by dsimp only [C_hi]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
            (Real.rpow_nonneg hδ.le _)
    calc volume E₀ ≤ volume (⋃ j : Fin J, Ej j) := measure_mono hE₀_sub
      _ ≤ ∑ j : Fin J, volume (Ej j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin J, ENNReal.ofReal (K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 *
            ((2 : ℝ) ^ (j : ℕ) * R) ^ α * δ ^ ((1 - t) / 3)) :=
          Finset.sum_le_sum fun j _ ↦ hEj_vol j
      _ = ENNReal.ofReal (∑ j : Fin J, K_shell * lam ^ (-2 : ℝ) * (J : ℝ) ^ 2 *
            ((2 : ℝ) ^ (j : ℕ) * R) ^ α * δ ^ ((1 - t) / 3)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]; intro _ _; positivity
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum_bound

/-! ### Half-Turn Symmetry and Full-Circle Extension -/

private noncomputable def halfTurnIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![-x 0, -x 1, x 2]
  invFun x := WithLp.toLp 2 ![-x 0, -x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 ![-x 0, -x 1, x 2]‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 ![-x 0, -x 1, x 2]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-x 0, -x 1, x 2]), norm_nonneg x]

private lemma halfTurnIsometry_kovCone
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    (θ : ℝ) : halfTurnIsometry (γ θ) = γ (θ + Real.pi) := by
  obtain ⟨h0, h1, h2⟩ := hγ θ
  obtain ⟨h0', h1', h2'⟩ := hγ (θ + Real.pi)
  ext i; fin_cases i
  · change -γ θ 0 = γ (θ + Real.pi) 0; rw [h0, h0', Real.cos_add_pi]; ring
  · change -γ θ 1 = γ (θ + Real.pi) 1; rw [h1, h1', Real.sin_add_pi]; ring
  · change γ θ 2 = γ (θ + Real.pi) 2; rw [h2, h2']

private lemma isFrostmanMeasure_map_halfTurn
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {s : ℝ} {C_F : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s C_F ⊤) :
    IsFrostmanMeasure (μ.map halfTurnIsometry) s C_F ⊤ := by
  rw [isFrostmanMeasure_iff] at hμ ⊢
  refine ⟨hμ.1, hμ.2.1, fun x r hr ↦ ?_⟩
  rw [Measure.map_apply halfTurnIsometry.continuous.measurable
    Metric.isClosed_closedEBall.measurableSet]
  have hpre : halfTurnIsometry ⁻¹' Metric.closedEBall x r =
      Metric.closedEBall (halfTurnIsometry.symm x) r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedEBall]
    rw [← halfTurnIsometry.edist_map y (halfTurnIsometry.symm x),
      halfTurnIsometry.apply_symm_apply]
  rw [hpre]
  exact hμ.2.2 (halfTurnIsometry.symm x) r hr

/-- Quantitative high--low decoupling Lebesgue measure bound for `badProjCoveringSet` on the full
circle `[0, 2π)` along the circular cone curve `γ(θ) = (cos θ, sin θ, 1) / √2`, for any
`s`-Frostman probability measure `μ` supported in `closedBall 0 1` with `0 < t < s < 1`. -/
theorem badProjCoveringSet_kovCone_measure_le
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {s t : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s < 1)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
    {C_F : ℝ≥0∞} (hCF_top : C_F ≠ ⊤)
    (hsupp : μ (Metric.closedBall 0 1)ᶜ = 0)
    (hμ : IsFrostmanMeasure μ s C_F ⊤) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (lam : ℝ),
      1 ≤ k → 0 < lam → lam ≤ 1 →
      volume (badProjCoveringSet γ μ t k lam) ≤
        ENNReal.ofReal (C * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ (-(k : ℤ))) ^ η) := by
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) := μ.map halfTurnIsometry
  have hmeas : Measurable halfTurnIsometry := halfTurnIsometry.continuous.measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr ‹_›
  have hν_supp : ν (Metric.closedBall 0 1)ᶜ = 0 := by
    dsimp only [ν]
    rw [Measure.map_apply hmeas Metric.isClosed_closedBall.measurableSet.compl]
    have hpre : halfTurnIsometry ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ =
        (Metric.closedBall 0 1)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        halfTurnIsometry.norm_map]
    rw [hpre]; exact hsupp
  obtain ⟨C₁, η₁, hC₁, hη₁, hbd₁⟩ :=
    badProjCoveringSet_kovCone_Icc_pi_measure_le hγ ht0 hts hs1 μ hCF_top hsupp hμ
  obtain ⟨C₂, η₂, hC₂, hη₂, hbd₂⟩ :=
    badProjCoveringSet_kovCone_Icc_pi_measure_le hγ ht0 hts hs1 ν hCF_top hν_supp
      (isFrostmanMeasure_map_halfTurn hμ)
  refine ⟨C₁ + C₂, min η₁ η₂, by positivity, lt_min hη₁ hη₂, fun k lam hk hlam hlam1 ↦ ?_⟩
  set δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hδ : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]; rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsub : badProjCoveringSet γ μ t k lam ⊆
      (badProjCoveringSet γ μ t k lam ∩ Set.Icc (0 : ℝ) Real.pi) ∪
      ((· + Real.pi) '' (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi)) := by
    intro θ hθ
    obtain ⟨hθ_Ico, A, hA_bound, hA_card, hA_mass⟩ := mem_badProjCoveringSet_iff.mp hθ
    rcases le_or_gt θ Real.pi with hle | hgt
    · exact Or.inl ⟨hθ, ⟨hθ_Ico.1, hle⟩⟩
    · refine Or.inr ⟨θ - Real.pi, ⟨?_, ⟨by linarith, by linarith [hθ_Ico.2]⟩⟩, sub_add_cancel θ _⟩
      rw [mem_badProjCoveringSet_iff]
      refine ⟨⟨by linarith, by linarith [hθ_Ico.2, Real.pi_pos]⟩, A, hA_bound, hA_card, ?_⟩
      dsimp only [ν]
      rw [Measure.map_apply hmeas (measurableSet_dyadicStrips (γ (θ - Real.pi)) A δ)]
      have hpre : halfTurnIsometry ⁻¹'
          {x | ∃ n ∈ A, |inner ℝ (γ (θ - Real.pi)) x - (n : ℝ) * δ| < 2 * δ} =
          {x | ∃ n ∈ A, |inner ℝ (γ θ) x - (n : ℝ) * δ| < 2 * δ} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
        have hinner : inner ℝ (γ (θ - Real.pi)) (halfTurnIsometry x) = inner ℝ (γ θ) x := by
          have h1 := halfTurnIsometry.inner_map_map (γ (θ - Real.pi)) (halfTurnIsometry x)
          have h2 : halfTurnIsometry (halfTurnIsometry x) = x := halfTurnIsometry.left_inv x
          have h3 : halfTurnIsometry (γ (θ - Real.pi)) = γ θ := by
            simpa [sub_add_cancel] using halfTurnIsometry_kovCone hγ (θ - Real.pi)
          rw [← h1, h2, h3]
        rw [hinner]
      rw [hpre]; exact hA_mass
  have hshift :
      volume ((· + Real.pi) '' (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi)) =
        volume (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi) := by
    simpa [Set.image_add_right] using
      measure_preimage_add_right volume (-Real.pi)
        (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi)
  calc volume (badProjCoveringSet γ μ t k lam)
      ≤ volume ((badProjCoveringSet γ μ t k lam ∩ Set.Icc (0 : ℝ) Real.pi) ∪
          ((· + Real.pi) '' (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi))) :=
        measure_mono hsub
    _ ≤ volume (badProjCoveringSet γ μ t k lam ∩ Set.Icc (0 : ℝ) Real.pi) +
          volume ((· + Real.pi) '' (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi)) :=
        measure_union_le _ _
    _ = volume (badProjCoveringSet γ μ t k lam ∩ Set.Icc (0 : ℝ) Real.pi) +
          volume (badProjCoveringSet γ ν t k lam ∩ Set.Icc (0 : ℝ) Real.pi) := by rw [hshift]
    _ ≤ ENNReal.ofReal (C₁ * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ η₁) +
          ENNReal.ofReal (C₂ * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ η₂) :=
        add_le_add (hbd₁ k lam hk hlam hlam1) (hbd₂ k lam hk hlam hlam1)
    _ ≤ ENNReal.ofReal (C₁ * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ min η₁ η₂) +
          ENNReal.ofReal (C₂ * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ min η₁ η₂) :=
        add_le_add
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one (min_le_left _ _)) (by positivity)))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one (min_le_right _ _)) (by positivity)))
    _ = ENNReal.ofReal ((C₁ + C₂) * lam ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ 2 * δ ^ min η₁ η₂) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end PaperLib.MeasureTheory

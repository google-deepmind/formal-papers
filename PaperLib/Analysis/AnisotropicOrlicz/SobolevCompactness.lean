module

public import PaperLib.Analysis.AnisotropicOrlicz.SobolevInterval
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Anisotropic Orlicz–Sobolev Subspaces and Uniform Compactness

Closed periodic (`AnisoOrliczSobolevPeriodic`) and zero-mean periodic
(`AnisoOrliczSobolevPeriodicZero`) subspaces of `W^{1,φ}([0, T], E)`, equivalence of the full
Sobolev norm with the derivative Luxemburg norm on `AnisoOrliczSobolevPeriodicZero`, Arzelà–Ascoli
uniform sequential compactness of norm-bounded sequences in `W^{1,φ}([0, T], E)` for superlinear
$G$-functions (and in particular for `realGConj G`), and concrete nontriviality witnesses.

## Main declarations

* `MeasureTheory.AnisoOrliczSobolevPeriodic`, `MeasureTheory.mem_anisoOrliczSobolevPeriodic_iff`,
  `MeasureTheory.isClosed_anisoOrliczSobolevPeriodic`.
* `MeasureTheory.AnisoOrliczSobolevPeriodicZero`,
  `MeasureTheory.mem_anisoOrliczSobolevPeriodicZero_iff`,
  `MeasureTheory.isClosed_anisoOrliczSobolevPeriodicZero`.
* `MeasureTheory.anisoOrliczSobolevPeriodicZero_norm_equiv`.
* `MeasureTheory.anisoOrliczSobolev_tendsto_uniform_subseq`,
  `MeasureTheory.anisoOrliczSobolev_tendsto_uniform_subseq_conj`.
* `MeasureTheory.nontrivial_anisoOrliczSobolevPeriodicZero_quadratic`,
  `MeasureTheory.nontrivial_anisoOrliczSobolevPeriodic_const`.

## References

* Stefania M. Demaria, Fernando D. Mazzone, *Existence of periodic solutions for Hamiltonian
  inclusion systems using Clarke duality*, arXiv:2608.19289 (2026) (source licensed under CC BY
  4.0).
-/

open Bornology BoundedContinuousFunction Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

public noncomputable section

section PeriodicSubspaces

/-- The closed subspace `W^{1,φ}_T` of periodic paths `u ∈ W^{1,φ}([0, T], E)` satisfying
`u 0 = u T`. -/
def AnisoOrliczSobolevPeriodic (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) [Fact (IsRealGFunction φ)] (T : ℝ) :
    Submodule ℝ (AnisoOrliczSobolev E φ T) where
  carrier := {u | u 0 = u T}
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    rw [AnisoOrliczSobolev.coeFn_add, Pi.add_apply, Pi.add_apply, hu, hv]
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    rw [AnisoOrliczSobolev.coeFn_smul, Pi.smul_apply, Pi.smul_apply, hu]

/-- The closed subspace `\widetilde{W}^{1,φ}_T` of zero-mean periodic paths
`u ∈ W^{1,φ}([0, T], E)` satisfying `u 0 = u T` and `intervalMean T u = 0`. -/
def AnisoOrliczSobolevPeriodicZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) [Fact (IsRealGFunction φ)] (T : ℝ) :
    Submodule ℝ (AnisoOrliczSobolev E φ T) where
  carrier := {u | u 0 = u T ∧ intervalMean T u = 0}
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    refine ⟨?_, ?_⟩
    · rw [AnisoOrliczSobolev.coeFn_add, Pi.add_apply, Pi.add_apply, hu.1, hv.1]
    · rw [AnisoOrliczSobolev.coeFn_add,
        intervalMean_add u.intervalIntegrable v.intervalIntegrable, hu.2, hv.2, add_zero]
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    refine ⟨?_, ?_⟩
    · rw [AnisoOrliczSobolev.coeFn_smul, Pi.smul_apply, Pi.smul_apply, hu.1]
    · rw [AnisoOrliczSobolev.coeFn_smul, intervalMean_smul, hu.2, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {T : ℝ}

@[simp, grind =] theorem mem_anisoOrliczSobolevPeriodic_iff {u : AnisoOrliczSobolev E φ T} :
    u ∈ AnisoOrliczSobolevPeriodic E φ T ↔ u 0 = u T := by rfl

private lemma continuous_evalAt (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Continuous (fun u : AnisoOrliczSobolev E φ T ↦ u t) := by
  obtain ⟨C, _, hle⟩ := AnisoOrliczSobolev.norm_apply_le (E := E) (φ := φ) hT
  let L : AnisoOrliczSobolev E φ T →ₗ[ℝ] E :=
    { toFun := fun u ↦ u t
      map_add' := fun u v ↦ by rw [AnisoOrliczSobolev.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by rw [AnisoOrliczSobolev.coeFn_smul, Pi.smul_apply]; rfl }
  exact (L.mkContinuous C fun u ↦ hle u ht).continuous

/-- `AnisoOrliczSobolevPeriodic E φ T` is a closed subspace of `AnisoOrliczSobolev E φ T`. -/
theorem isClosed_anisoOrliczSobolevPeriodic :
    IsClosed (AnisoOrliczSobolevPeriodic E φ T : Set (AnisoOrliczSobolev E φ T)) := by
  by_cases hT : 0 < T
  · exact isClosed_eq (continuous_evalAt hT (Set.left_mem_Icc.2 hT.le))
      (continuous_evalAt hT (Set.right_mem_Icc.2 hT.le))
  · have huniv :
        (AnisoOrliczSobolevPeriodic E φ T : Set (AnisoOrliczSobolev E φ T)) = Set.univ := by
      ext u
      simp only [SetLike.mem_coe, mem_anisoOrliczSobolevPeriodic_iff, Set.mem_univ, iff_true]
      rcases lt_or_eq_of_le (not_lt.1 hT) with hT_neg | rfl
      · simp [AnisoOrliczSobolev.coeFn_apply, not_le.2 hT_neg]
      · rfl
    rw [huniv]
    exact isClosed_univ

@[simp, grind =] theorem mem_anisoOrliczSobolevPeriodicZero_iff {u : AnisoOrliczSobolev E φ T} :
    u ∈ AnisoOrliczSobolevPeriodicZero E φ T ↔ u 0 = u T ∧ intervalMean T u = 0 := by rfl

/-- `AnisoOrliczSobolevPeriodicZero E φ T` is a closed subspace of `AnisoOrliczSobolev E φ T`. -/
theorem isClosed_anisoOrliczSobolevPeriodicZero :
    IsClosed (AnisoOrliczSobolevPeriodicZero E φ T : Set (AnisoOrliczSobolev E φ T)) := by
  have hmean_closed : IsClosed {u : AnisoOrliczSobolev E φ T | intervalMean T u = 0} := by
    by_cases hT : 0 < T
    · obtain ⟨C, _, hle⟩ := AnisoOrliczSobolev.norm_apply_le (E := E) (φ := φ) hT
      let L : AnisoOrliczSobolev E φ T →ₗ[ℝ] E :=
        { toFun := fun u ↦ intervalMean T u
          map_add' := fun u v ↦ by
            rw [AnisoOrliczSobolev.coeFn_add]
            exact intervalMean_add u.intervalIntegrable v.intervalIntegrable
          map_smul' := fun c u ↦ by
            rw [AnisoOrliczSobolev.coeFn_smul, RingHom.id_apply]
            exact intervalMean_smul T c u }
      have hbd : ∀ u : AnisoOrliczSobolev E φ T, ‖L u‖ ≤ C * ‖u‖ := by
        intro u
        change ‖intervalMean T u‖ ≤ C * ‖u‖
        rw [intervalMean_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT),
          intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
        have hu_norm_int : IntegrableOn (fun s ↦ ‖u s‖) (Set.Ioo 0 T) :=
          (u.continuous.norm.intervalIntegrable 0 T).1.mono_set Set.Ioo_subset_Ioc_self
        calc T⁻¹ * ‖∫ s in Set.Ioo 0 T, u s‖
            ≤ T⁻¹ * ∫ s in Set.Ioo 0 T, ‖u s‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hT.le)
          _ ≤ T⁻¹ * ∫ _ in Set.Ioo 0 T, C * ‖u‖ := by
              refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
                hu_norm_int (integrableOn_const (hs := by simp))
                measurableSet_Ioo fun s hs ↦ hle u (Set.Ioo_subset_Icc_self hs))
                (inv_nonneg.2 hT.le)
          _ = C * ‖u‖ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hT.le]
              field_simp [hT.ne']
      exact isClosed_singleton.preimage (L.mkContinuous C hbd).continuous
    · have huniv : {u : AnisoOrliczSobolev E φ T | intervalMean T u = 0} = Set.univ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases lt_or_eq_of_le (not_lt.1 hT) with hT_neg | rfl
        · have hu0 : (u : ℝ → E) = 0 := by
            ext t
            simp [AnisoOrliczSobolev.coeFn_apply, not_le.2 hT_neg]
          rw [hu0, intervalMean_zero]
        · simp [intervalMean_apply]
      rw [huniv]
      exact isClosed_univ
  exact isClosed_anisoOrliczSobolevPeriodic.inter hmean_closed

end PeriodicSubspaces

section NormEquivalenceAndCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {T : ℝ}

/-- **Norm equivalence on zero-mean periodic paths**: on `AnisoOrliczSobolevPeriodicZero E φ T`
(`0 < T`), the gradient Luxemburg norm `‖u.derivOrlicz‖` is equivalent to the full Sobolev norm
`‖u‖`. -/
theorem anisoOrliczSobolevPeriodicZero_norm_equiv (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ u ∈ AnisoOrliczSobolevPeriodicZero E φ T,
      ‖u.derivOrlicz‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C * ‖u.derivOrlicz‖ := by
  obtain ⟨C_PW, hCPW, hpw⟩ := aniso_poincare_wirtinger_norm_le hφ.out
  obtain ⟨δ, hδ, M, hM⟩ := hφ.out.exists_bdd_nhds_zero
  set K₀ : ℝ := δ⁻¹ * (max M 0 * T + 1)
  refine ⟨1 + K₀ * (C_PW * max T 1), by positivity, fun u hu ↦ ?_⟩
  rw [AnisoOrliczSobolev.norm_eq_of_pos hT]
  refine ⟨le_add_of_nonneg_left (anisoLuxemburgNorm_nonneg _ _ _), ?_⟩
  have hosc_eq : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ C_PW * max T 1 * ‖u.derivOrlicz‖ := by
    intro t ht
    have h := hpw T hT u u.derivOrlicz (AnisoOrliczSpace.memAnisoOrlicz u.derivOrlicz)
      (fun s hs ↦ u.ftc_apply hs) t ht
    rwa [intervalOscillation_eq_of_intervalMean_eq_zero hu.2] at h
  have hu_norm_le :
      anisoLuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) ≤
        K₀ * (C_PW * max T 1 * ‖u.derivOrlicz‖) := by
    set R : ℝ := C_PW * max T 1 * ‖u.derivOrlicz‖
    have hR : 0 ≤ R := mul_nonneg (by positivity) (norm_nonneg _)
    rcases eq_or_lt_of_le hR with hR0 | hR_pos
    · have hae : (fun t ↦ u t) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          norm_le_zero_iff.1 ((hosc_eq t (Set.Ioo_subset_Icc_self ht)).trans_eq hR0.symm)
      rw [anisoLuxemburgNorm_congr_ae hae, anisoLuxemburgNorm_zero hφ.out.map_zero, ← hR0,
        mul_zero]
    · set lam : ℝ := K₀ * R
      have hlam_pos : 0 < lam := by positivity
      set s : ℝ := (max M 0 * T + 1)⁻¹
      have hs_pos : 0 < s := by positivity
      have hs_le_one : s ≤ 1 := (inv_le_one₀ (by positivity)).2 (by nlinarith [le_max_right M 0])
      have hmod : anisoModular φ (fun t ↦ lam⁻¹ • u t) (volume.restrict (Set.Ioo 0 T)) ≤ 1 := by
        rw [anisoModular_apply]
        have hpt : ∀ t ∈ Set.Ioo 0 T,
            ENNReal.ofReal (φ (lam⁻¹ • u t)) ≤ ENNReal.ofReal (s * max M 0) := by
          intro t ht
          have hn : ‖(R * δ⁻¹)⁻¹ • u t‖ ≤ δ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              inv_mul_le_iff₀ (by positivity)]
            linarith [hosc_eq t (Set.Ioo_subset_Icc_self ht),
              show R * δ⁻¹ * δ = R by field_simp [hδ.ne']]
          have hrew : lam⁻¹ • u t = s • ((R * δ⁻¹)⁻¹ • u t) := by
            rw [smul_smul]; congr 1; dsimp [lam, K₀, s]; field_simp [hδ.ne', hR_pos.ne']
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hrew]
          exact (hφ.out.smul_le_of_le_one hs_pos.le hs_le_one _).trans
            (mul_le_mul_of_nonneg_left ((hM _ hn).trans (le_max_left M 0)) hs_pos.le)
        calc ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (φ (lam⁻¹ • u t))
            ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (s * max M 0) :=
              setLIntegral_mono' measurableSet_Ioo hpt
          _ = ENNReal.ofReal (s * max M 0) * volume (Set.Ioo 0 T) := setLIntegral_const _ _
          _ = ENNReal.ofReal (s * (max M 0 * T)) := by
              rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ ≤ 1 := ENNReal.ofReal_le_one.2 (by
              dsimp [s]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith)
      have he : anisoELuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) ≤
          ENNReal.ofReal lam :=
        (anisoELuxemburgNorm_le_ofReal_iff hφ.out
          (u.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
          hlam_pos).2 hmod
      rw [anisoLuxemburgNorm_apply]
      simpa [hlam_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  calc anisoLuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) + ‖u.derivOrlicz‖
      ≤ K₀ * (C_PW * max T 1 * ‖u.derivOrlicz‖) + ‖u.derivOrlicz‖ :=
        add_le_add_left hu_norm_le _
    _ = (1 + K₀ * (C_PW * max T 1)) * ‖u.derivOrlicz‖ := by ring

/-- **Arzelà–Ascoli uniform sequential compactness** in `W^{1,φ}([0, T], E)`: when `φ` is
superlinear, every norm-bounded sequence in `AnisoOrliczSobolev E φ T` (`0 < T`) admits a
subsequence converging uniformly on `[0, T]` to a continuous path `g : C(Set.Icc 0 T, E)`. -/
theorem anisoOrliczSobolev_tendsto_uniform_subseq (hT : 0 < T)
    (hsuper : Tendsto (fun x ↦ φ x / ‖x‖) (cobounded E) atTop)
    {u : ℕ → AnisoOrliczSobolev E φ T} {B : ℝ} (hbdd : ∀ k, ‖u k‖ ≤ B) :
    ∃ (g : C(Set.Icc 0 T, E)) (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N, ∀ t (ht : t ∈ Set.Icc 0 T),
        ‖u (ns k) t - g ⟨t, ht⟩‖ < ε := by
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.1 isCompact_Icc
  let f : ℕ → (Set.Icc 0 T) →ᵇ E := fun k ↦ BoundedContinuousFunction.mkOfCompact (u k).toCont
  obtain ⟨C₀, hC₀, hval_le⟩ := AnisoOrliczSobolev.norm_apply_le (E := E) (φ := φ) hT
  have hrange_bdd : ∀ (g₀ : (Set.Icc 0 T) →ᵇ E) (t : Set.Icc 0 T),
      g₀ ∈ Set.range f → g₀ t ∈ Metric.closedBall (0 : E) (C₀ * max B 0) := by
    rintro _ t ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(u k).toCont t‖ ≤ C₀ * max B 0
    rw [← AnisoOrliczSobolev.apply_eq_toCont (u k) t.property]
    exact (hval_le (u k) t.property).trans
      (mul_le_mul_of_nonneg_left ((hbdd k).trans (le_max_left B 0)) hC₀.le)
  have hequi : Equicontinuous ((↑) : Set.range f → Set.Icc 0 T → E) := by
    refine (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_).equicontinuous
    set B₁ : ℝ := max B 1
    have hB₁ : 0 < B₁ := by positivity
    set M : ℝ := 2 * B₁ / ε
    have hM_pos : 0 < M := by positivity
    obtain ⟨R₀, _, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
      (hsuper (Ioi_mem_atTop M))
    set R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by positivity
    have hlin_bound : ∀ x : E, ‖x‖ ≤ R + M⁻¹ * φ x := by
      intro x
      rcases le_or_gt ‖x‖ R with hx | hx
      · linarith [mul_nonneg (inv_nonneg.2 hM_pos.le) (hφ.out.nonneg x)]
      · have hx_not : x ∉ Metric.closedBall (0 : E) R₀ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith [le_max_left R₀ 0]
        have hx_pos : 0 < ‖x‖ := hR_pos.trans hx
        have hdiv : M ≤ φ x / ‖x‖ := (hR₀ hx_not).le
        have hmul : M * ‖x‖ ≤ φ x := (le_div_iff₀ hx_pos).1 hdiv
        have hinv : ‖x‖ ≤ M⁻¹ * φ x := by
          rw [inv_mul_eq_div, le_div_iff₀ hM_pos]; linarith [mul_comm M ‖x‖]
        linarith
    refine ⟨ε / (2 * B₁ * R + 1), by positivity, ?_⟩
    rintro s₀ t₀ ht₀ ⟨_, k, rfl⟩
    rw [dist_eq_norm]
    change ‖(u k).toCont s₀ - (u k).toCont t₀‖ < ε
    rw [← AnisoOrliczSobolev.apply_eq_toCont (u k) s₀.property,
      ← AnisoOrliczSobolev.apply_eq_toCont (u k) t₀.property]
    have hftc_diff : ∀ a b : Set.Icc 0 T, (a : ℝ) ≤ (b : ℝ) →
        ‖u k b - u k a‖ ≤ B₁ * R * ((b : ℝ) - (a : ℝ)) + B₁ * M⁻¹ := by
      intro a b hab
      have hsub : Set.uIcc (a : ℝ) (b : ℝ) ⊆ Set.uIcc 0 T :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hT.le]; exact a.property)
          (by rw [uIcc_of_le hT.le]; exact b.property)
      have hint_ab : IntervalIntegrable (fun r ↦ (u k).derivOrlicz r) volume a b :=
        ((u k).intervalIntegrable_deriv hT.le).mono_set hsub
      have hdiff_eq : u k b - u k a = ∫ r in (a : ℝ)..(b : ℝ), (u k).derivOrlicz r := by
        rw [(u k).ftc_apply b.property, (u k).ftc_apply a.property, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals
            (((u k).intervalIntegrable_deriv hT.le).mono_set
              (uIcc_subset_uIcc left_mem_uIcc
                  (by rw [uIcc_of_le hT.le]; exact a.property))) hint_ab,
          add_sub_cancel_left]
      have hder_norm_le : ‖(u k).derivOrlicz‖ ≤ B₁ := by
        have h1 : ‖(u k).derivOrlicz‖ ≤ ‖u k‖ := by
          rw [AnisoOrliczSobolev.norm_eq_of_pos hT]
          exact le_add_of_nonneg_left (anisoLuxemburgNorm_nonneg _ _ _)
        exact h1.trans ((hbdd k).trans (le_max_left B 1))
      have hmod_le : anisoModular φ (fun r ↦ B₁⁻¹ • (u k).derivOrlicz r)
          (volume.restrict (Set.Ioo 0 T)) ≤ 1 := by
        have hle1 : anisoELuxemburgNorm φ (fun r ↦ (u k).derivOrlicz r)
            (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal B₁ := by
          have h_eq : anisoELuxemburgNorm φ (fun r ↦ (u k).derivOrlicz r)
              (volume.restrict (Set.Ioo 0 T)) = ENNReal.ofReal ‖(u k).derivOrlicz‖ := by
            rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply,
              ENNReal.ofReal_toReal
                (AnisoOrliczSpace.memAnisoOrlicz _).anisoELuxemburgNorm_lt_top.ne]
          rw [h_eq]
          exact ENNReal.ofReal_le_ofReal hder_norm_le
        exact (anisoELuxemburgNorm_le_ofReal_iff hφ.out
          (AnisoOrliczSpace.aestronglyMeasurable _) hB₁).1 hle1
      have hφ_int_0T :
          IntegrableOn (fun r ↦ φ (B₁⁻¹ • (u k).derivOrlicz r)) (Set.Ioo 0 T) := by
        refine ⟨hφ.out.continuous.comp_aestronglyMeasurable
          ((AnisoOrliczSpace.aestronglyMeasurable _).const_smul _), ?_⟩
        change ∫⁻ r in Set.Ioo 0 T, ‖φ (B₁⁻¹ • (u k).derivOrlicz r)‖ₑ < ⊤
        have hc : ∫⁻ r in Set.Ioo 0 T, ‖φ (B₁⁻¹ • (u k).derivOrlicz r)‖ₑ =
            ∫⁻ r in Set.Ioo 0 T, ENNReal.ofReal (φ (B₁⁻¹ • (u k).derivOrlicz r)) :=
          lintegral_congr fun r ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ.out.nonneg _)]
        rw [hc, ← anisoModular_apply]
        exact hmod_le.trans_lt ENNReal.one_lt_top
      have hφ_int_val : ∫ r in Set.Ioo 0 T, φ (B₁⁻¹ • (u k).derivOrlicz r) ≤ 1 := by
        rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hφ_int_0T
            (Eventually.of_forall fun r ↦ hφ.out.nonneg _), ENNReal.ofReal_one,
          ← anisoModular_apply]
        exact hmod_le
      have hIoo_sub : Set.Ioo (a : ℝ) (b : ℝ) ⊆ Set.Ioo 0 T :=
        Set.Ioo_subset_Ioo a.property.1 b.property.2
      rw [hdiff_eq, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      calc ‖∫ r in Set.Ioo (a : ℝ) (b : ℝ), (u k).derivOrlicz r‖
          ≤ ∫ r in Set.Ioo (a : ℝ) (b : ℝ), ‖(u k).derivOrlicz r‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Set.Ioo (a : ℝ) (b : ℝ),
              (B₁ * R + (B₁ * M⁻¹) * φ (B₁⁻¹ • (u k).derivOrlicz r)) := by
            refine setIntegral_mono_on (hint_ab.norm.1.mono_set Set.Ioo_subset_Ioc_self)
              ((integrableOn_const (hs := by simp)).add
                ((hφ_int_0T.mono_set hIoo_sub).const_mul _)) measurableSet_Ioo fun r _ ↦ ?_
            have hpt := hlin_bound (B₁⁻¹ • (u k).derivOrlicz r)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB₁)] at hpt
            have hmul := mul_le_mul_of_nonneg_left hpt hB₁.le
            have hc : B₁ * (B₁⁻¹ * ‖(u k).derivOrlicz r‖) = ‖(u k).derivOrlicz r‖ := by
              field_simp [hB₁.ne']
            linarith
        _ = B₁ * R * ((b : ℝ) - (a : ℝ)) +
              (B₁ * M⁻¹) * ∫ r in Set.Ioo (a : ℝ) (b : ℝ), φ (B₁⁻¹ • (u k).derivOrlicz r) := by
            rw [integral_add (integrableOn_const (hs := by simp))
              ((hφ_int_0T.mono_set hIoo_sub).const_mul _),
              setIntegral_const, integral_const_mul, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
            ring
        _ ≤ B₁ * R * ((b : ℝ) - (a : ℝ)) +
              (B₁ * M⁻¹) * ∫ r in Set.Ioo 0 T, φ (B₁⁻¹ • (u k).derivOrlicz r) := by
            refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
            exact setIntegral_mono_set hφ_int_0T (Eventually.of_forall fun _ ↦ hφ.out.nonneg _)
              hIoo_sub.eventuallySubset
        _ ≤ B₁ * R * ((b : ℝ) - (a : ℝ)) + B₁ * M⁻¹ := by
            nlinarith [show 0 ≤ B₁ * M⁻¹ by positivity]
    have hBM : B₁ * M⁻¹ = ε / 2 := by
      dsimp [M]; field_simp [hB₁.ne', hε.ne']
    have hdist_lt : |(s₀ : ℝ) - (t₀ : ℝ)| < ε / (2 * B₁ * R + 1) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ht₀
    have hBR_lt : B₁ * R * |(s₀ : ℝ) - (t₀ : ℝ)| < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hdist_lt
      nlinarith [abs_nonneg ((s₀ : ℝ) - (t₀ : ℝ))]
    rcases le_total (s₀ : ℝ) (t₀ : ℝ) with hst | hts
    · have h1 := hftc_diff s₀ t₀ hst
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)] at hBR_lt
      rw [norm_sub_rev]
      linarith
    · have h1 := hftc_diff t₀ s₀ hts
      rw [abs_of_nonneg (sub_nonneg.2 hts)] at hBR_lt
      linarith
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) (C₀ * max B 0))
      (isCompact_closedBall (0 : E) (C₀ * max B 0)) (Set.range f) hrange_bdd hequi
  obtain ⟨g₀, _, ns, hns, hlim⟩ := hcomp.isSeqCompact fun k ↦ subset_closure (Set.mem_range_self k)
  refine ⟨g₀.toContinuousMap, ns, hns, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨N, fun k hk t ht ↦ ?_⟩
  have hdist : dist (f (ns k)) g₀ < ε := hN k hk
  have hpt : dist ((f (ns k)) (⟨t, ht⟩ : Set.Icc 0 T)) (g₀ (⟨t, ht⟩ : Set.Icc 0 T)) ≤
      dist (f (ns k)) g₀ :=
    BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc 0 T)
  rw [dist_eq_norm] at hpt
  have hlt : ‖(u (ns k)).toCont ⟨t, ht⟩ - g₀ ⟨t, ht⟩‖ < ε := hpt.trans_lt hdist
  rwa [← AnisoOrliczSobolev.apply_eq_toCont (u (ns k)) ht] at hlt

/-- **Arzelà–Ascoli uniform sequential compactness for conjugate $G$-functions**: whenever `G` is
a finite-valued Trudinger $G$-function whose conjugate `gConj G` is finite everywhere, `realGConj G`
is automatically superlinear, so every norm-bounded sequence in
`AnisoOrliczSobolev E (realGConj G) T` (`0 < T`) admits a subsequence converging uniformly on
`[0, T]`. -/
theorem anisoOrliczSobolev_tendsto_uniform_subseq_conj {G : E → ℝ} (hG : IsRealGFunction G)
    (hG_fin : ∀ y, gConj (fun x ↦ (G x : EReal)) y ≠ ⊤)
    [Fact (IsRealGFunction (realGConj G))] (hT : 0 < T)
    {u : ℕ → AnisoOrliczSobolev E (realGConj G) T} {B : ℝ} (hbdd : ∀ k, ‖u k‖ ≤ B) :
    ∃ (g : C(Set.Icc 0 T, E)) (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N, ∀ t (ht : t ∈ Set.Icc 0 T),
        ‖u (ns k) t - g ⟨t, ht⟩‖ < ε := by
  have hsuper : Tendsto (fun x ↦ realGConj G x / ‖x‖) (cobounded E) atTop := by
    refine (IsRealGFunction.gConj_ne_top_iff_superlinear Fact.out).1 fun y ↦ ?_
    have hcoe : (fun z ↦ (realGConj G z : EReal)) = gConj (fun x ↦ (G x : EReal)) := by
      ext z
      exact EReal.coe_toReal (hG_fin z) (hG.isGFunction.gConj.ne_bot z)
    rw [hcoe, congrFun hG.isGFunction.gConj_gConj y]
    exact EReal.coe_ne_top (G y)
  exact anisoOrliczSobolev_tendsto_uniform_subseq hT hsuper hbdd

end NormEquivalenceAndCompactness

section Witnesses

/-- **Nontriviality witness 1**: on `ℝ` with `φ(x) = x^2` and `T = 2π`, the zero-mean periodic
subspace `AnisoOrliczSobolevPeriodicZero ℝ (fun x ↦ x ^ 2) (2 * Real.pi)` contains the nonzero
path `t ↦ sin t`. -/
theorem nontrivial_anisoOrliczSobolevPeriodicZero_quadratic :
    ∃ (hφ : IsRealGFunction (fun x : ℝ ↦ x ^ 2)),
      let : Fact (IsRealGFunction (fun x : ℝ ↦ x ^ 2)) := ⟨hφ⟩
      ∃ u ∈ AnisoOrliczSobolevPeriodicZero ℝ (fun x : ℝ ↦ x ^ 2) (2 * Real.pi), u ≠ 0 := by
  have hφ : IsRealGFunction (fun x : ℝ ↦ x ^ 2) := by
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        have ha2 : a - a ^ 2 = a * b := by linear_combination -a * hab
        have hb2 : b - b ^ 2 = a * b := by linear_combination -b * hab
        linear_combination x ^ 2 * ha2 + y ^ 2 * hb2
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    exact isRealGFunction_of_convexOn (E := ℝ) (φ := fun x : ℝ ↦ x ^ 2) hconv
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_norm_cobounded_atTop (E := ℝ))).congr fun x ↦ by simp [Real.norm_eq_abs])
      (by norm_num : (0 : ℝ) ^ 2 = 0) (fun x : ℝ ↦ neg_sq x)
  refine ⟨hφ, ?_⟩
  let : Fact (IsRealGFunction (fun x : ℝ ↦ x ^ 2)) := ⟨hφ⟩
  have hT : 0 < 2 * Real.pi := by positivity
  let g_cos : ℝ → ℝ := (Set.Ioo 0 (2 * Real.pi)).indicator Real.cos
  have hg_cos_mem : MemAnisoOrlicz (fun x : ℝ ↦ x ^ 2) g_cos
      (volume.restrict (Set.Ioo 0 (2 * Real.pi))) := by
    refine memAnisoOrlicz_of_bdd_support (A := Set.Ioo 0 (2 * Real.pi))
      ((Real.continuous_cos.aestronglyMeasurable.indicator measurableSet_Ioo).mono_measure
        Measure.restrict_le_self)
      measurableSet_Ioo (by simp [ENNReal.mul_eq_top]) (M := 1) (fun t ↦ ?_)
      (fun t ht ↦ indicator_of_notMem ht _)
    dsimp [g_cos]
    by_cases ht : t ∈ Set.Ioo 0 (2 * Real.pi)
    · rw [indicator_of_mem ht]; exact Real.abs_cos_le_one t
    · rw [indicator_of_notMem ht, abs_zero]; exact zero_le_one
  have hae_cos : g_cos =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] Real.cos :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ indicator_of_mem ht Real.cos
  have hcos_mem : MemAnisoOrlicz (fun x : ℝ ↦ x ^ 2) Real.cos
      (volume.restrict (Set.Ioo 0 (2 * Real.pi))) :=
    memAnisoOrlicz_iff.2 ⟨Real.continuous_cos.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self, by
        rw [← anisoELuxemburgNorm_congr_ae hae_cos]
        exact hg_cos_mem.anisoELuxemburgNorm_lt_top⟩
  let d : AnisoOrliczSpace ℝ (fun x : ℝ ↦ x ^ 2) (volume.restrict (Set.Ioo 0 (2 * Real.pi))) :=
    hcos_mem.toAnisoOrliczSpace Real.cos
  let u : AnisoOrliczSobolev ℝ (fun x : ℝ ↦ x ^ 2) (2 * Real.pi) :=
    { toCont := ⟨fun t : Set.Icc 0 (2 * Real.pi) ↦ Real.sin (t : ℝ),
        Real.continuous_sin.comp continuous_subtypeVal⟩
      derivOrlicz := d
      ftc := fun t ↦ by
        have hae : (fun s ↦ d s) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] Real.cos :=
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _
        have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), d s = ∫ s in (0 : ℝ)..(t : ℝ), Real.cos s := by
          rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le
              t.property.1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        rw [hint_eq, integral_cos, Real.sin_zero, sub_zero]
        change Real.sin (t : ℝ) = Real.sin 0 + Real.sin (t : ℝ)
        rw [Real.sin_zero, zero_add] }
  refine ⟨u, mem_anisoOrliczSobolevPeriodicZero_iff.2 ⟨?_, ?_⟩, fun hu0 ↦ ?_⟩
  · rw [AnisoOrliczSobolev.apply_eq_toCont u (Set.left_mem_Icc.2 hT.le),
      AnisoOrliczSobolev.apply_eq_toCont u (Set.right_mem_Icc.2 hT.le)]
    change Real.sin 0 = Real.sin (2 * Real.pi)
    rw [Real.sin_zero, Real.sin_two_pi]
  · rw [intervalMean_apply, intervalIntegral.integral_congr (f := fun s ↦ (u : ℝ → ℝ) s)
        (g := fun s ↦ Real.sin s) (fun s hs ↦
      AnisoOrliczSobolev.apply_eq_toCont u (uIcc_of_le hT.le ▸ hs)),
      integral_sin, Real.cos_two_pi, Real.cos_zero]
    simp
  · have hval : u (Real.pi / 2) =
        (0 : AnisoOrliczSobolev ℝ (fun x : ℝ ↦ x ^ 2) (2 * Real.pi)) (Real.pi / 2) := by
      rw [hu0]
    have hmem : Real.pi / 2 ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [AnisoOrliczSobolev.apply_eq_toCont u hmem, AnisoOrliczSobolev.coeFn_zero] at hval
    change Real.sin (Real.pi / 2) = (0 : ℝ) at hval
    rw [Real.sin_pi_div_two] at hval
    norm_num at hval

/-- **Nontriviality witness 2**: for any finite-valued Trudinger $G$-function `φ`, `0 < T`, and
nonzero `c : E`, the periodic subspace `AnisoOrliczSobolevPeriodic E φ T` contains the nonzero
constant path `t ↦ c`. -/
theorem nontrivial_anisoOrliczSobolevPeriodic_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) {c : E} (hc : c ≠ 0) :
    ∃ u ∈ AnisoOrliczSobolevPeriodic E φ T, u ≠ 0 := by
  let u : AnisoOrliczSobolev E φ T :=
    { toCont := ⟨fun _ ↦ c, continuous_const⟩
      derivOrlicz := 0
      ftc := fun t ↦ by
        have hae : (fun s ↦ ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s)) =ᵐ[
            volume.restrict (Set.Ioo 0 T)] 0 := AnisoOrliczSpace.coeFn_zero
        rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
        have hint0 : ∫ s in Set.Ioo 0 (t : ℝ),
            ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s) = 0 :=
          setIntegral_eq_zero_of_ae_eq_zero
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        change c = c + ∫ s in Set.Ioo 0 (t : ℝ),
          ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s)
        rw [hint0, add_zero] }
  refine ⟨u, mem_anisoOrliczSobolevPeriodic_iff.2 ?_, fun hu0 ↦ ?_⟩
  · rw [AnisoOrliczSobolev.apply_eq_toCont u (Set.left_mem_Icc.2 hT.le),
      AnisoOrliczSobolev.apply_eq_toCont u (Set.right_mem_Icc.2 hT.le)]
    rfl
  · have h0 : u 0 = (0 : AnisoOrliczSobolev E φ T) 0 := by rw [hu0]
    rw [AnisoOrliczSobolev.apply_eq_toCont u (Set.left_mem_Icc.2 hT.le),
      AnisoOrliczSobolev.coeFn_zero] at h0
    exact hc h0

end Witnesses

end

end MeasureTheory

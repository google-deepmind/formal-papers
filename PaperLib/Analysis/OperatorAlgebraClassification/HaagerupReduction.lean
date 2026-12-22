module

public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupTower
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.MeasureTheory.Function.BoundedBorel.Exponential

/-!
# Haagerup's Reduction Theorem from Tomita–Takesaki Modular Data

Given a von Neumann algebra `N` on a Hilbert space `K` with cyclic separating vector `Ω` and
Tomita–Takesaki modular data `(H_mod, J, U_mod)`, proves Haagerup's reduction theorem:

1. **Trace on $M_n$ (`HaagerupTrace`):** Using entire-function analytic continuation on the KMS
   perturbation identity `crossedJ_star_omega_eq_of_mem_haagerupSubalg`, proves that the vector
   state `haagerupTrace Ω n` (realized by the separating unit vector `haagerupTraceVec Ω n`) is
   a faithful normal tracial state on `haagerupSubalg ... n`.
2. **Density (`HaagerupDensity`):** Using the Haar spectral measure of $\lambda(2^{-n})$ on $S^1$,
   Stone–Weierstrass, and dominated convergence, proves WOT convergence
   `haagerupExp ... n (crossedRep ... x) → crossedRep ... x` for every $x \in N$ and deduces
   `⨆ n, haagerupSubalg ... n = crossedVNA ...`.
3. **Bundled theorem (`haagerup_reduction_of_tomita_data`):** Packages the separable crossed
   product `N_tilde`, embedding `ι : N →⋆ₐ[ℂ] N_tilde`, WOT-continuous ucp expectation
   `E₀ : N_tilde →CP N`, increasing finite subalgebras `N_seq n ≤ N_tilde` with separating
   tracial unit vectors `Ω_n`, and ucp conditional expectations `E_seq n : N_tilde →CP N_seq n`
   satisfying WOT convergence `E_seq n (ι x) → ι x`.

## Main declarations
- `VonNeumannAlgebra.haagerupTraceVec`, `VonNeumannAlgebra.haagerupTrace`,
  `VonNeumannAlgebra.haagerupTraceVec_isSeparating`, `VonNeumannAlgebra.haagerupTrace_faithful`,
  `VonNeumannAlgebra.haagerupTrace_mul_comm`
- `VonNeumannAlgebra.tendsto_haagerupExp_crossedRep_inner`,
  `VonNeumannAlgebra.iSup_haagerupSubalg_eq`
- `VonNeumannAlgebra.instStarOrderedRing`, `VonNeumannAlgebra.crossedEmb`,
  `VonNeumannAlgebra.crossedCompressCP`, `VonNeumannAlgebra.haagerupExpCP`,
  `VonNeumannAlgebra.haagerup_reduction_of_tomita_data`
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace ENNReal Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

/-! ### Section 1: Faithful Normal Tracial States `haagerupTrace` on `M_n` -/

section HaagerupTrace

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Piecewise-linear cutoff supported in `[ε, 2 - ε]`, equal to `1` on `[2ε, 2 - 2ε]`. -/
noncomputable def haagerupBump (ε s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - ε) / ε) ((2 - ε - s) / ε)))

private theorem haagerupBump_continuous (ε : ℝ) : Continuous (haagerupBump ε) := by
  unfold haagerupBump; fun_prop

private theorem haagerupBump_bounds {ε : ℝ} (s : ℝ) :
    0 ≤ haagerupBump ε s ∧ haagerupBump ε s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem haagerupBump_support {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : haagerupBump ε s ≠ 0) :
    ε ≤ s ∧ s ≤ 2 - ε := by
  unfold haagerupBump at hs
  have hpos : 0 < min 1 (min ((s - ε) / ε) ((2 - ε - s) / ε)) := by
    by_contra hle; push Not at hle; exact hs (max_eq_left hle)
  have h1 := (div_pos_iff_of_pos_right hε).mp
    (lt_of_lt_of_le hpos ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 := (div_pos_iff_of_pos_right hε).mp
    (lt_of_lt_of_le hpos ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨by linarith, by linarith⟩

private theorem haagerupBump_eq_one {ε : ℝ} (hε : 0 < ε) {s : ℝ}
    (hs1 : 2 * ε ≤ s) (hs2 : s ≤ 2 - 2 * ε) : haagerupBump ε s = 1 := by
  unfold haagerupBump
  rw [min_eq_left (le_min ((one_le_div hε).mpr (by linarith)) ((one_le_div hε).mpr (by linarith))),
    max_eq_right zero_le_one]

/-- Clamped modular log $L_\varepsilon(s) = \log((2 - \mathrm{clamp}_\varepsilon(s)) /
\mathrm{clamp}_\varepsilon(s))$, continuous on $\mathbb{R}$. -/
noncomputable def clampedModLog (ε s : ℝ) : ℝ :=
  Real.log ((2 - max ε (min (2 - ε) s)) / max ε (min (2 - ε) s))

private theorem clampedModLog_continuous {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Continuous (clampedModLog ε) := by
  have hc : Continuous (fun s : ℝ ↦ max ε (min (2 - ε) s)) := by fun_prop
  refine Real.continuousOn_log.comp_continuous ((continuous_const.sub hc).div hc fun s ↦
    (lt_of_lt_of_le hε0 (le_max_left _ _)).ne') fun s ↦ ?_
  have hlo : 0 < max ε (min (2 - ε) s) := lt_of_lt_of_le hε0 (le_max_left _ _)
  have hhi : max ε (min (2 - ε) s) ≤ 2 - ε := max_le (by linarith) (min_le_left _ _)
  exact (div_pos (by linarith) hlo).ne'

private theorem entire_eq_zero_of_eq_zero_real {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Set.univ) (hR : ∀ t : ℝ, F t = 0) (z : ℂ) : F z = 0 := by
  refine hF.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (0 : ℂ)) ?_ (Set.mem_univ z)
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  exact ⟨((r / 2 : ℝ) : ℂ), hball ⟨by simp [Metric.mem_ball, abs_of_pos hr]; linarith,
    by simp [hr.ne']⟩, hR (r / 2)⟩

private theorem map_exp_K (𝕂 : Type*) [RCLike 𝕂] {𝔸 𝔹 F : Type*} [NormedRing 𝔸]
    [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] [NormedRing 𝔹] [NormedAlgebra 𝕂 𝔹]
    [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹] (f : F) (hf : Continuous f) (x : 𝔸) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := 𝕂) f hf x
    ((NormedSpace.expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top _ _)

private theorem exp_ofReal_smul_cfc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (g : ℝ → ℝ) (hg : Continuous g)
    (c : ℝ) : NormedSpace.exp ((c : ℂ) • cfc g T) = cfc (fun s : ℝ ↦ Real.exp (c * g s)) T := by
  change NormedSpace.exp (c • cfc g T) = _
  let gC : C(spectrum ℝ T, ℝ) := ⟨fun x ↦ g x.val, hg.comp continuous_subtypeVal⟩
  have h1 : c • cfc g T = cfcHom (R := ℝ) hT (c • gC) := by
    rw [map_smul, cfcHom_eq_cfc_extend (g := (0 : ℝ → ℝ))]; congr 1
    exact cfc_congr fun x hx ↦ (Subtype.val_injective.extend_apply gC (0 : ℝ → ℝ) ⟨x, hx⟩).symm
  rw [h1, ← map_exp_K ℝ (cfcHom (R := ℝ) hT) (cfcHom_continuous hT),
    cfcHom_eq_cfc_extend (g := (0 : ℝ → ℝ))]
  refine cfc_congr fun x hx ↦ ?_
  rw [Subtype.val_injective.extend_apply _ (0 : ℝ → ℝ) ⟨x, hx⟩]
  let ev : C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] ℝ :=
    { toFun := fun f ↦ f ⟨x, hx⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hev : Continuous ev := AddMonoidHomClass.continuous_of_bound ev 1 fun f ↦ by
    rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
  rw [show (NormedSpace.exp (c • gC)) ⟨x, hx⟩ = ev (NormedSpace.exp (c • gC)) from rfl,
    map_exp_K ℝ ev hev, Real.exp_eq_exp_ℝ]; rfl

private theorem analyticOnNhd_exp_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ NormedSpace.exp (z • A)) Set.univ := fun z _ ↦
  AnalyticAt.comp (g := NormedSpace.exp) (f := fun w : ℂ ↦ w • A)
    (NormedSpace.exp_analytic (𝕂 := ℂ) (z • A)) ((analyticAt_id (𝕜 := ℂ)).smul analyticAt_const)

private theorem haagerupH_left_inv (n : ℕ) :
    NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * haagerupH (K := K) n = 1 := by
  rw [haagerupH_def, ← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
    show (((2⁻¹ : ℝ) : ℂ) + ((-(2⁻¹ : ℝ) : ℝ) : ℂ)) = 0 by push_cast; ring, zero_smul,
    NormedSpace.exp_zero]

private theorem haagerupH_right_inv (n : ℕ) :
    haagerupH (K := K) n * NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) = 1 := by
  rw [haagerupH_def, ← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
    show (((-(2⁻¹ : ℝ) : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ)) = 0 by push_cast; ring, zero_smul,
    NormedSpace.exp_zero]

section TraceCore

variable {N : VonNeumannAlgebra K} {Ω : K}
  {H_mod : K →L[ℂ] K} {J : K → K} {U_mod : ℝ → (K →L[ℂ] K)}
  {hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1}
  {hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)}
  (hH_sa : IsSelfAdjoint H_mod) (hH_nn : 0 ≤ H_mod) (hH_le : H_mod ≤ (2 : ℝ) • 1)
  (hH_inj : ∀ v : K, H_mod v = 0 → v = 0)
  (h2H_inj : ∀ v : K, ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) v = 0 → v = 0)
  (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
  (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : K, J (J x) = x)
  (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
  (hU_Ω : ∀ t : ℝ, U_mod t Ω = Ω) (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
  (hU_H : ∀ t : ℝ, U_mod t * H_mod = H_mod * U_mod t)
  (hS_N : ∀ x : K →L[ℂ] K, x ∈ N →
    cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (x Ω) =
      cfc Real.sqrt H_mod (J ((star x) Ω)))
  (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
  (hU_spec : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (f : ℝ → ℝ), Continuous f →
    (∀ s : ℝ, f s ≠ 0 → ε ≤ s ∧ s ≤ 2 - ε) → ∀ t : ℝ,
    U_mod t * cfc f H_mod =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • cfc (clampedModLog ε) H_mod) * cfc f H_mod)

include hH_sa hH_nn hH_le hH_inj h2H_inj hJ_smul hJ_invol hU_zero hU_add hU_Ω hU_J hU_H hS_N
  hU_N hU_spec in
/-- Core KMS-perturbation identity on $M_n$:
$\tilde{J}(x^* \tilde{\Omega}) = h_n^{-1} x h_n \tilde{\Omega}$ for $x \in M_n$. -/
theorem crossedJ_star_omega_eq_of_mem_haagerupSubalg (n : ℕ)
    {x : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hx : x ∈ haagerupSubalg N U_mod hU_unitary hU_star n) :
    crossedJ U_mod J hJ_inner hU_unitary ((star x) (crossedOmega Ω)) =
      (NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * x * haagerupH (K := K) n)
        (crossedOmega Ω) := by
  rcases (mem_haagerupSubalg_iff hU_zero hU_add n).mp hx with ⟨hxM, hxV⟩
  set H' : HaagerupSpace K →L[ℂ] HaagerupSpace K := lp.ampliation DyadicG 2 H_mod
  have hH'_sa : IsSelfAdjoint H' := by
    rw [IsSelfAdjoint, lp.star_ampliation, hH_sa.star_eq]
  have hspec_H' : ∀ s ∈ spectrum ℝ H', 0 ≤ s ∧ s ≤ 2 := fun s hs ↦ by
    have hsH : s ∈ spectrum ℝ H_mod :=
      AlgHom.spectrum_apply_subset
        ((lp.ampliationStarAlgHom DyadicG ℂ K).toAlgHom.restrictScalars ℝ) H_mod
        (by change s ∈ spectrum ℝ (lp.ampliationStarAlgHom DyadicG ℂ K H_mod)
            rwa [lp.ampliationStarAlgHom_apply])
    have h2mem : 2 - s ∈ spectrum ℝ ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
        show (2 - s) • (1 : K →L[ℂ] K) - ((2 : ℝ) • 1 - H_mod) = -(s • 1 - H_mod) by
          rw [sub_smul]; abel, IsUnit.neg_iff]
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hsH
    exact ⟨spectrum_nonneg_of_nonneg hH_nn hsH,
      by linarith [spectrum_nonneg_of_nonneg (sub_nonneg.mpr hH_le) h2mem]⟩
  have hU_conj_x (t : ℝ) :
      lp.ampliation DyadicG 2 (U_mod t) * x * lp.ampliation DyadicG 2 (U_mod (-t)) =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • haagerupA (K := K) n) * x *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n) := by
    set Epos := NormedSpace.exp ((Complex.I * (t : ℂ)) • haagerupA (K := K) n)
    set Eneg := NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n)
    have hE1 : Epos * Eneg = 1 := by
      rw [← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
        show Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 by ring, zero_smul,
        NormedSpace.exp_zero]
    have hVt : Eneg * lp.ampliation DyadicG 2 (U_mod t) * x *
        (Epos * lp.ampliation DyadicG 2 (U_mod (-t))) = x := by
      have h0 := hxV t; rw [haagerupV_def, haagerupV_def] at h0
      rwa [show NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • haagerupA (K := K) n) = Epos by
        congr 2; push_cast; ring] at h0
    calc lp.ampliation DyadicG 2 (U_mod t) * x * lp.ampliation DyadicG 2 (U_mod (-t))
        = (Epos * Eneg) * lp.ampliation DyadicG 2 (U_mod t) * x *
            lp.ampliation DyadicG 2 (U_mod (-t)) * (Epos * Eneg) := by rw [hE1, one_mul, mul_one]
      _ = Epos * (Eneg * lp.ampliation DyadicG 2 (U_mod t) * x *
            (lp.ampliation DyadicG 2 (U_mod (-t)) * Epos)) * Eneg := by simp only [mul_assoc]
      _ = Epos * x * Eneg := by
          rw [(exp_smul_comm (haagerupA_comm_ampliation n (U_mod (-t))) _).eq, hVt]
  have hU_omega (t : ℝ) :
      lp.ampliation DyadicG 2 (U_mod t) (crossedOmega Ω) = crossedOmega Ω := by
    ext g
    simp only [lp.ampliation_apply_apply, crossedOmega_def, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp [hU_Ω]
  have hcutoff (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
      cfc (haagerupBump ε) H' (cfc Real.sqrt ((2 : ℝ) • 1 - H') (x (crossedOmega Ω))) =
        cfc (haagerupBump ε) H' (cfc Real.sqrt H'
          ((NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * x * haagerupH (K := K) n)
            (crossedOmega Ω))) := by
    set B_ε := cfc (clampedModLog ε) H'; set P_ε := cfc (haagerupBump ε) H'
    have hP_sa : IsSelfAdjoint P_ε := cfc_predicate _ _
    have hsq_sa : IsSelfAdjoint (cfc Real.sqrt H') := cfc_predicate _ _
    have hUP (t : ℝ) :
        lp.ampliation DyadicG 2 (U_mod t) * P_ε =
          NormedSpace.exp ((Complex.I * (t : ℂ)) • B_ε) * P_ε := by
      have h1 := congrArg (lp.ampliationStarAlgHom DyadicG ℂ K) (hU_spec ε hε0 (by linarith)
        (haagerupBump ε) (haagerupBump_continuous ε) (fun s hs ↦ haagerupBump_support hε0 hs) t)
      have hcontL : Continuous (lp.ampliationStarAlgHom DyadicG ℂ K) := by
        simpa [funext (lp.ampliationStarAlgHom_apply (ι := DyadicG) (𝕜 := ℂ) (X := K))] using
          (lp.ampliation DyadicG 2 (𝕜 := ℂ) (X := K) (Y := K)).continuous
      rw [map_mul, map_mul, map_exp_K ℂ (lp.ampliationStarAlgHom DyadicG ℂ K) hcontL, map_smul]
        at h1
      simpa only [P_ε, B_ε, H', lp.ampliationStarAlgHom_apply,
        ampliation_cfc_real _ hH_sa (haagerupBump_continuous ε).continuousOn,
        ampliation_cfc_real _ hH_sa (clampedModLog_continuous hε0 (by linarith)).continuousOn]
        using h1
    have hhalf : cfc Real.sqrt H' * P_ε * NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • B_ε) =
        P_ε * cfc Real.sqrt ((2 : ℝ) • 1 - H') := by
      have hE : NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • B_ε) =
          cfc (fun s : ℝ ↦ Real.exp (2⁻¹ * clampedModLog ε s)) H' :=
        exp_ofReal_smul_cfc (T := H') hH'_sa (clampedModLog ε)
          (clampedModLog_continuous hε0 (by linarith)) (2⁻¹ : ℝ)
      rw [hE]; dsimp only [P_ε]
      have h2sub : cfc Real.sqrt ((2 : ℝ) • 1 - H') = cfc (fun s : ℝ ↦ Real.sqrt (2 - s)) H' := by
        rw [show (2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H' =
            cfc (fun s : ℝ ↦ 2 - s) H' by
          rw [cfc_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun s : ℝ ↦ s) H'
              continuousOn_const continuousOn_id, cfc_const (2 : ℝ) H',
            cfc_id' ℝ H', Algebra.algebraMap_eq_smul_one],
          ← cfc_comp (g := Real.sqrt) (f := fun s : ℝ ↦ 2 - s) H'
            (hg := Real.continuous_sqrt.continuousOn)
            (hf := (continuous_const.sub continuous_id).continuousOn)]; rfl
      rw [h2sub, ← cfc_mul Real.sqrt (haagerupBump ε) H' Real.continuous_sqrt.continuousOn
        (haagerupBump_continuous ε).continuousOn,
        ← cfc_mul (fun x ↦ Real.sqrt x * haagerupBump ε x)
          (fun s ↦ Real.exp (2⁻¹ * clampedModLog ε s)) H'
          (Real.continuous_sqrt.mul (haagerupBump_continuous ε)).continuousOn
          (Real.continuous_exp.comp (continuous_const.mul
            (clampedModLog_continuous hε0 (by linarith)))).continuousOn,
        ← cfc_mul (haagerupBump ε) (fun s ↦ Real.sqrt (2 - s)) H'
          (haagerupBump_continuous ε).continuousOn
          (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn]
      refine cfc_congr fun s _ ↦ ?_
      by_cases h0 : haagerupBump ε s = 0
      · simp [h0]
      · obtain ⟨hs1, hs2⟩ := haagerupBump_support hε0 h0
        have hpos1 : 0 < s := lt_of_lt_of_le hε0 hs1; have hpos2 : 0 < 2 - s := by linarith
        rw [show Real.exp (2⁻¹ * clampedModLog ε s) = Real.sqrt ((2 - s) / s) by
            rw [clampedModLog, min_eq_right hs2, max_eq_right hs1, Real.sqrt_eq_rpow,
              Real.rpow_def_of_pos (div_pos hpos2 hpos1), one_div, mul_comm],
          Real.sqrt_div hpos2.le]
        have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'; field_simp
    have hcommSq : Commute (cfc Real.sqrt H') P_ε := by
      dsimp only [P_ε]
      rw [Commute, SemiconjBy, ← cfc_mul Real.sqrt (haagerupBump ε) H'
        Real.continuous_sqrt.continuousOn (haagerupBump_continuous ε).continuousOn,
        ← cfc_mul (haagerupBump ε) Real.sqrt H' (haagerupBump_continuous ε).continuousOn
        Real.continuous_sqrt.continuousOn]
      exact cfc_congr fun _ _ ↦ mul_comm _ _
    apply ext_inner_left ℂ; intro η
    let ξ : HaagerupSpace K := (P_ε * cfc Real.sqrt H') η
    let F1 : ℂ → ℂ := fun z ↦
      ⟪ξ, (NormedSpace.exp ((Complex.I * z) • B_ε) * x) (crossedOmega Ω)⟫_ℂ
    let F2 : ℂ → ℂ := fun z ↦ ⟪ξ, (NormedSpace.exp ((Complex.I * z) • haagerupA (K := K) n) * x *
      NormedSpace.exp ((-Complex.I * z) • haagerupA (K := K) n)) (crossedOmega Ω)⟫_ℂ
    have hF_an : AnalyticOnNhd ℂ (fun z ↦ F1 z - F2 z) Set.univ := by
      have hexpA (c : ℂ) (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
          AnalyticOnNhd ℂ (fun z : ℂ ↦ NormedSpace.exp ((c * z) • A)) Set.univ :=
        fun z _ ↦ (analyticOnNhd_exp_smul A (c * z) trivial).comp
          (analyticAt_const.mul analyticAt_id)
      have hev := ((innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ (HaagerupSpace K)
        (crossedOmega Ω))).analyticOnNhd Set.univ
      have hmR := ((ContinuousLinearMap.mul ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K)).flip
        x).analyticOnNhd Set.univ
      have hF1 : AnalyticOnNhd ℂ F1 Set.univ :=
        fun z _ ↦ (hev _ trivial).comp ((hmR _ trivial).comp (hexpA Complex.I B_ε z trivial))
      have hF2 : AnalyticOnNhd ℂ F2 Set.univ :=
        fun z _ ↦ (hev _ trivial).comp (((hmR _ trivial).comp
          (hexpA Complex.I (haagerupA (K := K) n) z trivial)).mul
          (hexpA (-Complex.I) (haagerupA (K := K) n) z trivial))
      exact hF1.sub hF2
    have hF_real (t : ℝ) : F1 t - F2 t = 0 := by
      dsimp only [F1, F2]
      have hcommP : Commute P_ε (NormedSpace.exp ((Complex.I * (t : ℂ)) • B_ε)) :=
        exp_smul_comm (by
          dsimp only [P_ε, B_ε]
          rw [Commute, SemiconjBy, ← cfc_mul (haagerupBump ε) (clampedModLog ε) H'
            (haagerupBump_continuous ε).continuousOn
            (clampedModLog_continuous hε0 (by linarith)).continuousOn,
            ← cfc_mul (clampedModLog ε) (haagerupBump ε) H'
            (clampedModLog_continuous hε0 (by linarith)).continuousOn
            (haagerupBump_continuous ε).continuousOn]
          exact cfc_congr fun _ _ ↦ mul_comm _ _) _
      have hcommP2 : Commute P_ε (lp.ampliation DyadicG 2 (U_mod t)) := by
        have h1 := congrArg (lp.ampliationStarAlgHom DyadicG ℂ K)
          (Commute.cfc_real (hU_H t).symm (haagerupBump ε)).eq
        rw [map_mul, map_mul] at h1
        simp only [lp.ampliationStarAlgHom_apply] at h1
        rwa [ampliation_cfc_real _ hH_sa (haagerupBump_continuous ε).continuousOn] at h1
      have hL : ⟪ξ, (NormedSpace.exp ((Complex.I * (t : ℂ)) • B_ε) * x) (crossedOmega Ω)⟫_ℂ =
          ⟪ξ, (lp.ampliation DyadicG 2 (U_mod t) * x * lp.ampliation DyadicG 2 (U_mod (-t)))
            (crossedOmega Ω)⟫_ℂ := by
        calc ⟪ξ, (NormedSpace.exp ((Complex.I * (t : ℂ)) • B_ε) * x) (crossedOmega Ω)⟫_ℂ
            = ⟪cfc Real.sqrt H' η,
                (P_ε * NormedSpace.exp ((Complex.I * (t : ℂ)) • B_ε) * x) (crossedOmega Ω)⟫_ℂ := by
              dsimp only [ξ]; rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
                ← ContinuousLinearMap.star_eq_adjoint, hP_sa.star_eq]; simp only [mul_apply_eq_comp]
          _ = ⟪cfc Real.sqrt H' η,
                (P_ε * lp.ampliation DyadicG 2 (U_mod t) * x) (crossedOmega Ω)⟫_ℂ := by
              rw [hcommP.eq, ← hUP t, hcommP2.eq]
          _ = ⟪ξ, (lp.ampliation DyadicG 2 (U_mod t) * x * lp.ampliation DyadicG 2 (U_mod (-t)))
                (crossedOmega Ω)⟫_ℂ := by
              dsimp only [ξ]; simp only [mul_apply_eq_comp, hU_omega]
              rw [← ContinuousLinearMap.adjoint_inner_left P_ε,
                ← ContinuousLinearMap.star_eq_adjoint, hP_sa.star_eq]
      rw [hL, hU_conj_x t, sub_self]
    have hF_half := entire_eq_zero_of_eq_zero_real hF_an hF_real (-(Complex.I / (2 : ℂ)))
    dsimp only [F1, F2] at hF_half
    rw [show Complex.I * (-(Complex.I / (2 : ℂ))) = ((2⁻¹ : ℝ) : ℂ) by
        rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; push_cast; ring,
      show -Complex.I * (-(Complex.I / (2 : ℂ))) = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) by
        rw [neg_mul_neg, ← mul_div_assoc, Complex.I_mul_I]; push_cast; ring,
      sub_eq_zero] at hF_half
    have hstar_Ps : star (P_ε * cfc Real.sqrt H') = P_ε * cfc Real.sqrt H' := by
      rw [star_mul, hP_sa.star_eq, hsq_sa.star_eq, hcommSq.eq]
    have hLHS : ⟪η, P_ε (cfc Real.sqrt ((2 : ℝ) • 1 - H') (x (crossedOmega Ω)))⟫_ℂ =
        ⟪ξ, (NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • B_ε) * x) (crossedOmega Ω)⟫_ℂ := by
      change ⟪η, (P_ε * cfc Real.sqrt ((2 : ℝ) • 1 - H')) (x (crossedOmega Ω))⟫_ℂ = _
      rw [← hhalf, hcommSq.eq]
      change ⟪η, (P_ε * cfc Real.sqrt H') ((NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • B_ε) * x)
        (crossedOmega Ω))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstar_Ps]
    have hRHS : ⟪η, P_ε (cfc Real.sqrt H'
        ((NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * x * haagerupH (K := K) n)
          (crossedOmega Ω)))⟫_ℂ =
        ⟪ξ, (NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * x *
          NormedSpace.exp (((-(2⁻¹ : ℝ) : ℝ) : ℂ) • haagerupA (K := K) n))
          (crossedOmega Ω)⟫_ℂ := by
      rw [haagerupH_def]; dsimp only [ξ]; change ⟪η, (P_ε * cfc Real.sqrt H') _⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstar_Ps]
    rw [hLHS, hRHS, hF_half]
  set d : HaagerupSpace K :=
    crossedJ U_mod J hJ_inner hU_unitary ((star x) (crossedOmega Ω)) -
      (NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * x * haagerupH (K := K) n)
        (crossedOmega Ω)
  have hPd0 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
      cfc (haagerupBump ε) H' (cfc Real.sqrt H' d) = 0 := by
    have hkms := crossed_kms N Ω H_mod J U_mod hH_sa hJ_smul hJ_inner hJ_invol hU_unitary hU_star
      hU_zero hU_add hU_Ω hU_J hU_H hS_N hU_N hxM
    dsimp only [d]; rw [map_sub, map_sub, ← hkms, hcutoff ε hε0 hε1, sub_self]
  have h2HHd : ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H') (H' d) = 0 := by
    change (((2 : ℝ) • 1 - H') * H') d = 0
    have hR : ((2 : ℝ) • 1 - H') * H' = cfc (fun s : ℝ ↦ (2 - s) * s) H' := by
      rw [cfc_mul (f := fun s : ℝ ↦ 2 - s) (g := fun s : ℝ ↦ s) H'
          (continuous_const.sub continuous_id).continuousOn continuousOn_id,
        cfc_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun s : ℝ ↦ s) H'
          continuousOn_const continuousOn_id,
        cfc_const (2 : ℝ) H', cfc_id' ℝ H', Algebra.algebraMap_eq_smul_one]
    rw [hR, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    let ε : ℝ := min (1 / 4) (δ / (4 * (‖d‖ + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hfac : cfc (fun s : ℝ ↦ haagerupBump ε s * ((2 - s) * s)) H' =
        cfc (fun s : ℝ ↦ (2 - s) * Real.sqrt s) H' * cfc (haagerupBump ε) H' *
          cfc Real.sqrt H' := by
      rw [← cfc_mul (f := fun s : ℝ ↦ (2 - s) * Real.sqrt s) (g := haagerupBump ε) H'
          ((continuous_const.sub continuous_id).mul Real.continuous_sqrt).continuousOn
          (haagerupBump_continuous ε).continuousOn,
        ← cfc_mul (f := fun s : ℝ ↦ (2 - s) * Real.sqrt s * haagerupBump ε s) (g := Real.sqrt) H'
          (((continuous_const.sub continuous_id).mul Real.continuous_sqrt).mul
            (haagerupBump_continuous ε)).continuousOn Real.continuous_sqrt.continuousOn]
      refine cfc_congr fun s hs ↦ ?_
      calc haagerupBump ε s * ((2 - s) * s)
          = haagerupBump ε s * ((2 - s) * (Real.sqrt s * Real.sqrt s)) := by
            rw [Real.mul_self_sqrt (hspec_H' s hs).1]
        _ = (2 - s) * Real.sqrt s * haagerupBump ε s * Real.sqrt s := by ring
    have hkill : (cfc (fun s : ℝ ↦ (2 - s) * s) H' -
        cfc (fun s : ℝ ↦ haagerupBump ε s * ((2 - s) * s)) H') d =
        cfc (fun s : ℝ ↦ (2 - s) * s) H' d := by
      rw [sub_apply, hfac, mul_apply_eq_comp, mul_apply_eq_comp, hPd0 ε hε0 hε1, map_zero, sub_zero]
    rw [← hkill, ← cfc_sub (f := fun s : ℝ ↦ (2 - s) * s)
      (g := fun s : ℝ ↦ haagerupBump ε s * ((2 - s) * s)) H'
      ((continuous_const.sub continuous_id).mul continuous_id).continuousOn
      ((haagerupBump_continuous ε).mul
        ((continuous_const.sub continuous_id).mul continuous_id)).continuousOn]
    have hnorm : ‖cfc (fun s : ℝ ↦ (2 - s) * s - haagerupBump ε s * ((2 - s) * s)) H'‖ ≤
        4 * ε := by
      refine norm_cfc_le (by positivity) fun s hs ↦ ?_
      obtain ⟨hs0, hs2⟩ := hspec_H' s hs; have hbm := haagerupBump_bounds (ε := ε) s
      rw [show (2 - s) * s - haagerupBump ε s * ((2 - s) * s) =
        (1 - haagerupBump ε s) * ((2 - s) * s) by ring, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith [hbm.2]), abs_of_nonneg (by nlinarith)]
      by_cases hmid : 2 * ε ≤ s ∧ s ≤ 2 - 2 * ε
      · rw [haagerupBump_eq_one hε0 hmid.1 hmid.2, sub_self, zero_mul]; positivity
      · have hle : (2 - s) * s ≤ 4 * ε := by
          rcases not_and_or.mp hmid with hlt | hgt <;> (push Not at *; nlinarith)
        nlinarith [hbm.1, hbm.2]
    have h4ε : 4 * ε ≤ δ / (‖d‖ + 1) := by
      have h1 : ε ≤ δ / (4 * (‖d‖ + 1)) := min_le_right _ _
      have h2 : 4 * (δ / (4 * (‖d‖ + 1))) = δ / (‖d‖ + 1) := by field_simp
      linarith
    calc ‖cfc _ H' d‖ ≤ (4 * ε) * ‖d‖ :=
          (ContinuousLinearMap.le_opNorm _ d).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg d))
      _ ≤ (δ / (‖d‖ + 1)) * ‖d‖ := mul_le_mul_of_nonneg_right h4ε (norm_nonneg d)
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖d‖ + 1)]; nlinarith
  have hHd : H' d = 0 := by
    ext g
    have hg := congrArg (fun v : HaagerupSpace K ↦ v g) h2HHd
    simp only [H', sub_apply, smul_apply, one_apply_eq_self, lp.ampliation_apply_apply,
      FunLike.coe_zero, Pi.zero_apply] at hg
    dsimp only [H']; rw [lp.ampliation_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    exact h2H_inj (H_mod (d g)) (by simpa [sub_apply, smul_apply] using hg)
  have hd0 : d = 0 := by
    ext g; exact hH_inj (d g) (by
      simpa [H', lp.ampliation_apply_apply] using congrArg (fun v : HaagerupSpace K ↦ v g) hHd)
  exact sub_eq_zero.mp hd0

/-- Normalized separating tracial vector $\Omega_n = \|h_n \tilde{\Omega}\|^{-1} h_n \tilde{\Omega}$
for the $n$-th finite subalgebra $M_n$. -/
noncomputable def haagerupTraceVec (Ω : K) (n : ℕ) : HaagerupSpace K :=
  ((‖haagerupH (K := K) n (crossedOmega Ω)‖⁻¹ : ℝ) : ℂ) •
    haagerupH (K := K) n (crossedOmega Ω)

/-- Haagerup's normalized vector state $\tau_n(y) = \|h_n \tilde{\Omega}\|^{-2}
\langle h_n \tilde{\Omega}, y (h_n \tilde{\Omega}) \rangle$. -/
noncomputable def haagerupTrace (Ω : K) (n : ℕ)
    (y : HaagerupSpace K →L[ℂ] HaagerupSpace K) : ℂ :=
  ((‖haagerupH (K := K) n (crossedOmega Ω)‖ ^ 2 : ℝ) : ℂ)⁻¹ *
    ⟪haagerupH (K := K) n (crossedOmega Ω), y (haagerupH (K := K) n (crossedOmega Ω))⟫_ℂ

/-- `haagerupH n (crossedOmega Ω)` is nonzero whenever `Ω ≠ 0`. -/
theorem haagerupH_crossedOmega_ne_zero (hΩ : Ω ≠ 0) (n : ℕ) :
    haagerupH (K := K) n (crossedOmega Ω) ≠ 0 := by
  intro h0
  have hΩ0 : crossedOmega Ω = 0 := by
    have := congrArg (NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) :
      HaagerupSpace K →L[ℂ] HaagerupSpace K) h0
    rw [map_zero, ← mul_apply_eq_comp, haagerupH_left_inv, one_apply_eq_self] at this; exact this
  have h00 := congrArg (fun v : HaagerupSpace K ↦ v 0) hΩ0
  simp only [crossedOmega_def, lp.single_apply, Pi.single_eq_same, FunLike.coe_zero,
    Pi.zero_apply] at h00
  exact hΩ h00

/-- `haagerupTraceVec Ω n` is a unit vector whenever `Ω ≠ 0`. -/
theorem norm_haagerupTraceVec (hΩ : Ω ≠ 0) (n : ℕ) : ‖haagerupTraceVec Ω n‖ = 1 := by
  rw [haagerupTraceVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (haagerupH_crossedOmega_ne_zero hΩ n))]

/-- `haagerupTrace Ω n` is the vector functional associated to `haagerupTraceVec Ω n`. -/
theorem haagerupTrace_eq_inner (Ω : K) (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    haagerupTrace Ω n y = ⟪haagerupTraceVec Ω n, y (haagerupTraceVec Ω n)⟫_ℂ := by
  rw [haagerupTraceVec, map_smul, inner_smul_left, inner_smul_right, haagerupTrace,
    Complex.conj_ofReal, ← mul_assoc]
  congr 1; push_cast; rw [sq, mul_inv]

/-- `haagerupTraceVec Ω n` is separating for `crossedVNA` whenever `crossedOmega Ω` is. -/
theorem haagerupTraceVec_isSeparating (hΩ : Ω ≠ 0)
    (hsep : (crossedVNA N U_mod hU_unitary hU_star).IsSeparatingVector (crossedOmega Ω)) (n : ℕ) :
    (crossedVNA N U_mod hU_unitary hU_star).IsSeparatingVector (haagerupTraceVec Ω n) := by
  intro y hy hy0
  rw [haagerupTraceVec, map_smul, smul_eq_zero] at hy0
  have hne : ((‖haagerupH (K := K) n (crossedOmega Ω)‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (haagerupH_crossedOmega_ne_zero hΩ n))
  have hyh : (y * haagerupH (K := K) n) (crossedOmega Ω) = 0 := by
    simpa only [mul_apply_eq_comp] using hy0.resolve_left hne
  have hyh0 : y * haagerupH (K := K) n = 0 :=
    hsep ((crossedVNA N U_mod hU_unitary hU_star).mul_mem hy
      (exp_smul_mem_vna (haagerupA_mem_crossedVNA (N := N) n) _)) hyh
  calc y = (y * haagerupH (K := K) n) * NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA n) := by
        rw [mul_assoc, haagerupH_right_inv, mul_one]
    _ = 0 := by rw [hyh0, zero_mul]

/-- `haagerupTrace Ω n` is normalized (`haagerupTrace Ω n 1 = 1`) whenever `Ω ≠ 0`. -/
theorem haagerupTrace_one (hΩ : Ω ≠ 0) (n : ℕ) : haagerupTrace Ω n 1 = 1 := by
  rw [haagerupTrace_eq_inner, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    norm_haagerupTraceVec hΩ n]; simp

/-- `haagerupTrace Ω n` is nonnegative on positive operators. -/
theorem haagerupTrace_nonneg (Ω : K) (n : ℕ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : 0 ≤ y) : 0 ≤ haagerupTrace Ω n y := by
  rw [haagerupTrace_eq_inner]
  have hy_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hy
  set Ωn := haagerupTraceVec Ω n
  have hsym : ⟪y Ωn, Ωn⟫_ℂ = ⟪Ωn, y Ωn⟫_ℂ := hy_pos.1 Ωn Ωn
  have hre : 0 ≤ (⟪Ωn, y Ωn⟫_ℂ).re := by rw [← hsym]; exact hy_pos.2 Ωn
  have him : (⟪Ωn, y Ωn⟫_ℂ).im = 0 := by
    have heq : (starRingEnd ℂ) ⟪Ωn, y Ωn⟫_ℂ = ⟪Ωn, y Ωn⟫_ℂ := by rw [inner_conj_symm]; exact hsym
    have h := congrArg Complex.im heq; simp only [Complex.conj_im] at h; linarith
  exact Complex.le_def.mpr ⟨hre, by simpa using him.symm⟩

/-- `haagerupTrace Ω n` is faithful on positive elements of `crossedVNA`. -/
theorem haagerupTrace_faithful (hΩ : Ω ≠ 0)
    (hsep : (crossedVNA N U_mod hU_unitary hU_star).IsSeparatingVector (crossedOmega Ω))
    (n : ℕ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hyM : y ∈ crossedVNA N U_mod hU_unitary hU_star) (hy : 0 ≤ y)
    (h0 : haagerupTrace Ω n y = 0) : y = 0 := by
  rw [haagerupTrace_eq_inner] at h0
  have hsq : cfc Real.sqrt y * cfc Real.sqrt y = y := by
    rw [← cfc_mul Real.sqrt Real.sqrt y Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    exact (cfc_congr fun s hs ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hy hs)).trans
      (cfc_id' ℝ y)
  have hsq_sa : IsSelfAdjoint (cfc Real.sqrt y) := cfc_predicate _ _
  have hnorm0 : ‖cfc Real.sqrt y (haagerupTraceVec Ω n)‖ ^ 2 = 0 := by
    have h1 : (((‖cfc Real.sqrt y (haagerupTraceVec Ω n)‖ : ℝ) : ℂ) ^ 2) = 0 := by
      rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hsq_sa.star_eq, ← mul_apply_eq_comp, hsq, h0]
    exact_mod_cast h1
  exact haagerupTraceVec_isSeparating hΩ hsep n hyM <| by
    rw [← hsq, mul_apply_eq_comp, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), map_zero]

include hH_sa hH_nn hH_le hH_inj h2H_inj hJ_smul hJ_inner hJ_invol hU_zero hU_add hU_Ω hU_J hU_H
  hS_N hU_N hU_spec in
/-- Traciality of `haagerupTrace Ω n` on the fixed-point subalgebra $M_n$. -/
theorem haagerupTrace_mul_comm (n : ℕ) {x y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hx : x ∈ haagerupSubalg N U_mod hU_unitary hU_star n)
    (hy : y ∈ haagerupSubalg N U_mod hU_unitary hU_star n) :
    haagerupTrace Ω n (x * y) = haagerupTrace Ω n (y * x) := by
  have hJ_key {z : HaagerupSpace K →L[ℂ] HaagerupSpace K}
      (hz : z ∈ haagerupSubalg N U_mod hU_unitary hU_star n) :
      crossedJ U_mod J hJ_inner hU_unitary ((star z) (haagerupH n (crossedOmega Ω))) =
        z (haagerupH n (crossedOmega Ω)) := by
    have hhz : haagerupH (K := K) n * z ∈ haagerupSubalg N U_mod hU_unitary hU_star n :=
      (haagerupSubalg N U_mod hU_unitary hU_star n).mul_mem
        (haagerupH_mem_haagerupSubalg hU_zero hU_add n) hz
    have hcore := crossedJ_star_omega_eq_of_mem_haagerupSubalg hH_sa hH_nn hH_le hH_inj h2H_inj
      hJ_smul hJ_inner hJ_invol hU_zero hU_add hU_Ω hU_J hU_H hS_N hU_N hU_spec n hhz
    rw [star_mul, (haagerupH_isSelfAdjoint (K := K) n).star_eq,
      show NormedSpace.exp (((2⁻¹ : ℝ) : ℂ) • haagerupA (K := K) n) * (haagerupH n * z) *
        haagerupH n = z * haagerupH n by
        rw [← mul_assoc _ (haagerupH n) z, haagerupH_left_inv, one_mul]] at hcore
    simpa only [mul_apply_eq_comp] using hcore
  dsimp only [haagerupTrace]; congr 1
  set Ωn := haagerupH (K := K) n (crossedOmega Ω)
  calc ⟪Ωn, (x * y) Ωn⟫_ℂ = ⟪(star x) Ωn, y Ωn⟫_ℂ := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪crossedJ U_mod J hJ_inner hU_unitary (y Ωn),
          crossedJ U_mod J hJ_inner hU_unitary ((star x) Ωn)⟫_ℂ :=
        (crossedJ_inner U_mod J hJ_inner hU_unitary _ _).symm
    _ = ⟪(star y) Ωn, x Ωn⟫_ℂ := by
        have hy' := hJ_key (star_mem hy); rw [star_star] at hy'; rw [hy', hJ_key hx]
    _ = ⟪Ωn, (y * x) Ωn⟫_ℂ := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]

end TraceCore

end HaagerupTrace

/-! ### Section 2: WOT Convergence $E_n(\pi(x)) \to \pi(x)$ and $\bigsqcup_n M_n = \tilde{N}$ -/

section HaagerupDensity

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} {U_mod : ℝ → (K →L[ℂ] K)}
  {hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1}
  {hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)}

/-- Every dyadic shift unitary `lpShift g` belongs to the base stage `haagerupSubalg ... 0`. -/
theorem lpShift_mem_haagerupSubalg_zero (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (g : DyadicG) :
    lpShift (K := K) g ∈ haagerupSubalg N U_mod hU_unitary hU_star 0 := by
  rw [mem_haagerupSubalg_iff hU_zero hU_add]
  refine ⟨lpShift_mem_crossedVNA N U_mod hU_unitary hU_star g, fun t ↦ ?_⟩
  have hc : Commute (haagerupV U_mod 0 t) (lpShift (K := K) g) :=
    Commute.mul_left (exp_smul_comm (haagerupA_comm_lpShift 0 g) _).symm
      (lpShift_commute_ampliation g (U_mod t)).symm
  rw [hc.eq, mul_assoc, ← haagerupV_add hU_add, add_neg_cancel, haagerupV_zero hU_zero, mul_one]

private theorem tendsto_comm_unitaryRep_crossedRep_single
    (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (x : K →L[ℂ] K) (g : DyadicG) (v : K) (f : C(UnitCircle, ℂ)) :
    Tendsto (fun n : ℕ ↦ ‖(unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) f *
        crossedRep U_mod hU_unitary hU_star x -
      crossedRep U_mod hU_unitary hU_star x *
        unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) f)
      (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)‖) atTop (𝓝 0) := by
  set y := crossedRep U_mod hU_unitary hU_star x
  set ξ : HaagerupSpace K := lp.single (E := fun _ : DyadicG ↦ K) 2 g v
  let S : Submodule ℂ C(UnitCircle, ℂ) := Submodule.span ℂ (Set.range zpowCircle)
  have hzpow (k : ℤ) : Tendsto (fun n : ℕ ↦
      ‖(unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) (zpowCircle k) * y -
        y * unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) (zpowCircle k))
        ξ‖) atTop (𝓝 0) := by
    simp_rw [unitaryRep_lpShift_zpow]
    set xg : K →L[ℂ] K := U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)
    have hnorm_eq (n : ℕ) :
        ‖(lpShift (K := K) (k • dyadicUnit n) * y - y * lpShift (K := K) (k • dyadicUnit n)) ξ‖ =
          ‖(U_mod (-(k * (2 : ℝ)⁻¹ ^ n)) * xg * U_mod (k * (2 : ℝ)⁻¹ ^ n) - xg) v‖ := by
      have hconj := lpShift_mul_crossedRep_mul_lpShift U_mod hU_unitary hU_star hU_add
        (-(k • dyadicUnit n)) x
      have hSinv : lpShift (K := K) (-(k • dyadicUnit n)) * lpShift (k • dyadicUnit n) = 1 := by
        rw [← lpShift_add, neg_add_cancel, lpShift_zero]
      have h1 : ‖(lpShift (K := K) (k • dyadicUnit n) * y -
            y * lpShift (K := K) (k • dyadicUnit n)) ξ‖ =
          ‖(y - lpShift (K := K) (-(k • dyadicUnit n)) * y *
            lpShift (K := K) (k • dyadicUnit n)) ξ‖ := by
        rw [← norm_eq_of_unitary_apply (hU := (Unitary.mem_iff.mp
          (lpShift_mem_unitary (K := K) (-(k • dyadicUnit n)))).1)]
        rw [← mul_apply_eq_comp, mul_sub, ← mul_assoc, hSinv, one_mul, ← mul_assoc]
      rw [h1, show lpShift (K := K) (-(k • dyadicUnit n)) * y * lpShift (k • dyadicUnit n) =
          crossedRep U_mod hU_unitary hU_star
            (U_mod (dyadicToReal (-(k • dyadicUnit n))) * x *
              U_mod (-dyadicToReal (-(k • dyadicUnit n)))) by
        simpa [y, neg_neg] using hconj]
      rw [sub_apply, show y ξ - crossedRep U_mod hU_unitary hU_star _ ξ =
        lp.single (E := fun _ : DyadicG ↦ K) 2 g ((xg -
          U_mod (-(k * (2 : ℝ)⁻¹ ^ n)) * xg * U_mod (k * (2 : ℝ)⁻¹ ^ n)) v) by
        ext h
        rw [FunLike.coe_sub, Pi.sub_apply, crossedRep_apply, crossedRep_apply,
          lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs with hh
        · subst hh
          have ht : dyadicToReal (-(k • dyadicUnit n)) = -(k * (2 : ℝ)⁻¹ ^ n) := by
            rw [map_neg, dyadicToReal_zsmul_dyadicUnit]
          rw [ht, neg_neg, sub_apply]; congr 1
          have hL : U_mod (-dyadicToReal h) * U_mod (-(k * (2 : ℝ)⁻¹ ^ n)) =
              U_mod (-(k * (2 : ℝ)⁻¹ ^ n)) * U_mod (-dyadicToReal h) := by
            rw [← hU_add, ← hU_add, add_comm]
          have hR : U_mod (k * (2 : ℝ)⁻¹ ^ n) * U_mod (dyadicToReal h) =
              U_mod (dyadicToReal h) * U_mod (k * (2 : ℝ)⁻¹ ^ n) := by
            rw [← hU_add, ← hU_add, add_comm]
          dsimp only [xg]
          rw [← mul_assoc (U_mod (-dyadicToReal h)), ← mul_assoc (U_mod (-dyadicToReal h)), hL,
            mul_assoc _ (U_mod (k * (2 : ℝ)⁻¹ ^ n)), hR]; simp only [mul_assoc]
        · simp]
      rw [lp.norm_single (by norm_num), sub_apply, sub_apply, norm_sub_rev]
    simp_rw [hnorm_eq]
    have htn : Tendsto (fun n : ℕ ↦ (k : ℝ) * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    have hU1 : Tendsto (fun n : ℕ ↦ ‖U_mod ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) v - v‖) atTop (𝓝 0) := by
      have h := ((hU_cont v).continuousAt.tendsto.comp htn).sub (tendsto_const_nhds (x := v))
      simpa [hU_zero, one_apply_eq_self] using h.norm
    have hU2 : Tendsto (fun n : ℕ ↦ ‖U_mod (-((k : ℝ) * (2 : ℝ)⁻¹ ^ n)) (xg v) - xg v‖)
        atTop (𝓝 0) := by
      have h := ((hU_cont (xg v)).continuousAt.tendsto.comp htn.neg).sub
        (tendsto_const_nhds (x := xg v))
      simpa [neg_zero, hU_zero, one_apply_eq_self] using h.norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using ((tendsto_const_nhds (x := ‖xg‖)).mul hU1).add hU2)
    set t := (k : ℝ) * (2 : ℝ)⁻¹ ^ n
    have hsplit : (U_mod (-t) * xg * U_mod t - xg) v =
        U_mod (-t) (xg (U_mod t v - v)) + (U_mod (-t) (xg v) - xg v) := by
      simp [sub_apply, mul_apply_eq_comp, map_sub]
    rw [hsplit]
    calc ‖U_mod (-t) (xg (U_mod t v - v)) + (U_mod (-t) (xg v) - xg v)‖
        ≤ ‖U_mod (-t) (xg (U_mod t v - v))‖ + ‖U_mod (-t) (xg v) - xg v‖ := norm_add_le _ _
      _ = ‖xg (U_mod t v - v)‖ + ‖U_mod (-t) (xg v) - xg v‖ := by
          rw [norm_eq_of_unitary_apply (hU_unitary (-t)).2]
      _ ≤ ‖xg‖ * ‖U_mod t v - v‖ + ‖U_mod (-t) (xg v) - xg v‖ := by
          gcongr; exact xg.le_opNorm _
      _ ≤ ‖xg‖ * ‖U_mod ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹) v - v‖ +
            ‖U_mod (-((k : ℝ) * ((2 : ℝ) ^ n)⁻¹)) (xg v) - xg v‖ := by
          simp [t, inv_pow]
  have hS_lim (p : C(UnitCircle, ℂ)) (hp : p ∈ S) :
      Tendsto (fun n : ℕ ↦ ‖(unitaryRep (lpShift (K := K) (dyadicUnit n))
        (lpShift_mem_unitary _) p * y - y * unitaryRep (lpShift (K := K) (dyadicUnit n))
        (lpShift_mem_unitary _) p) ξ‖) atTop (𝓝 0) := by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_) (fun c a _ ha ↦ ?_) hp
    · rintro _ ⟨k, rfl⟩; exact hzpow k
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using ha.add hb)
      rw [map_add, add_mul, mul_add, show _ + _ - (_ + _) =
        (unitaryRep _ _ a * y - y * unitaryRep _ _ a) +
          (unitaryRep _ _ b * y - y * unitaryRep _ _ b) by abel, add_apply]
      exact norm_add_le _ _
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (tendsto_const_nhds (x := ‖c‖)).mul ha)
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_apply, norm_smul]; exact le_rfl
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨p, hpS, hp_dist⟩ := Metric.mem_closure_iff.mp (dense_span_zpowCircle f)
    (ε / (4 * (‖y‖ * ‖ξ‖ + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hS_lim p hpS) (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set πn := unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _)
  have hπn (h : C(UnitCircle, ℂ)) : ‖πn h‖ ≤ ‖h‖ := NonUnitalStarAlgHom.norm_apply_le _ h
  have hsplit : (πn f * y - y * πn f) ξ =
      (πn (f - p) * y) ξ + (πn p * y - y * πn p) ξ - (y * πn (f - p)) ξ := by
    simp only [map_sub, sub_mul, mul_sub, sub_apply]; abel
  have h1 : ‖(πn (f - p) * y) ξ‖ ≤ ‖f - p‖ * (‖y‖ * ‖ξ‖) := by
    rw [mul_apply_eq_comp]
    calc ‖πn (f - p) (y ξ)‖ ≤ ‖πn (f - p)‖ * ‖y ξ‖ := (πn (f - p)).le_opNorm _
      _ ≤ ‖f - p‖ * (‖y‖ * ‖ξ‖) :=
          mul_le_mul (hπn _) (y.le_opNorm ξ) (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖(y * πn (f - p)) ξ‖ ≤ ‖f - p‖ * (‖y‖ * ‖ξ‖) := by
    rw [mul_apply_eq_comp]
    calc ‖y (πn (f - p) ξ)‖ ≤ ‖y‖ * ‖πn (f - p) ξ‖ := y.le_opNorm _
      _ ≤ ‖y‖ * (‖πn (f - p)‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left ((πn (f - p)).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖y‖ * (‖f - p‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hπn _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖f - p‖ * (‖y‖ * ‖ξ‖) := by ring
  have h3 : ‖(πn p * y - y * πn p) ξ‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ n hn
  have hfp : ‖f - p‖ < ε / (4 * (‖y‖ * ‖ξ‖ + 1)) := by simpa [dist_eq_norm] using hp_dist
  have h4 : 2 * (‖f - p‖ * (‖y‖ * ‖ξ‖)) < ε / 2 := by
    have hpos : 0 < ‖y‖ * ‖ξ‖ + 1 := by positivity
    have hle : ‖y‖ * ‖ξ‖ ≤ ‖y‖ * ‖ξ‖ + 1 := by linarith
    have hm := mul_lt_mul_of_pos_left hfp (by norm_num : (0 : ℝ) < 2)
    have hbd : 2 * (ε / (4 * (‖y‖ * ‖ξ‖ + 1))) * (‖y‖ * ‖ξ‖ + 1) = ε / 2 := by
      field_simp; norm_num
    nlinarith [norm_nonneg (f - p)]
  rw [hsplit]
  linarith [norm_sub_le ((πn (f - p) * y) ξ + (πn p * y - y * πn p) ξ) ((y * πn (f - p)) ξ),
    norm_add_le ((πn (f - p) * y) ξ) ((πn p * y - y * πn p) ξ)]

private theorem tendsto_comm_exp_haagerupB_crossedRep_single
    (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (x : K →L[ℂ] K) (s : ℝ) (g : DyadicG) (v : K) :
    Tendsto (fun n : ℕ ↦ ‖(NormedSpace.exp ((-Complex.I * (s : ℂ)) • haagerupB (K := K) n) *
        crossedRep U_mod hU_unitary hU_star x -
      crossedRep U_mod hU_unitary hU_star x *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • haagerupB (K := K) n))
      (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)‖) atTop (𝓝 0) := by
  set y := crossedRep U_mod hU_unitary hU_star x
  set ξ : HaagerupSpace K := lp.single (E := fun _ : DyadicG ↦ K) 2 g v
  set w : K := (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) v
  have hyξ : y ξ = lp.single (E := fun _ : DyadicG ↦ K) 2 g w := by
    ext h; rw [crossedRep_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
      Pi.single_apply]
    by_cases hh : h = g
    · subst hh; simp [w]
    · simp [hh]
  let fs : BoundedBorelFunction UnitCircle :=
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • circleArgSym)
  have hfs_apply (z : UnitCircle) : fs z =
      Complex.exp ((-Complex.I * (s : ℂ)) * ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ)) := by
    simp [fs]
  rw [Metric.tendsto_atTop]; intro ε hε
  set C : ℝ := ‖w‖ + ‖y‖ * ‖v‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_l2_approxExpCircle s)
    ((ε / (4 * C)) ^ 2) (by positivity)
  have hm_bd : ∫ z, ‖fs z - approxExpCircle s m z‖ ^ 2 ∂circleHaar < (ε / (4 * C)) ^ 2 := by
    have h0 := hm m le_rfl
    simp_rw [hfs_apply]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h0
    exact h0
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_comm_unitaryRep_crossedRep_single (hU_unitary := hU_unitary) (hU_star := hU_star)
      hU_zero hU_add hU_cont x g v (approxExpCircle s m))
    (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set u := lpShift (K := K) (dyadicUnit n)
  have hu : u ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := lpShift_mem_unitary _
  set P := ProjValMeasure.ofRepresentation (unitaryRep u hu)
  have hexp_eq :
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • haagerupB (K := K) n) = P.integral fs := by
    rw [ProjValMeasure.integral_ofRepresentation, haagerupB_def, unitaryLog_def]; dsimp only [fs]
    rw [← map_smul, ← unitaryBorel_exp]; rfl
  have hchi_eq : unitaryRep u hu (approxExpCircle s m) =
      P.integral (BoundedBorelFunction.ofContinuousMap (approxExpCircle s m)) := by
    rw [ProjValMeasure.integral_ofRepresentation,
      StarAlgHom.representationBorelOperator_ofContinuousMap]
  have hl2_vec (z0 : K) :
      ‖(P.integral fs - P.integral (BoundedBorelFunction.ofContinuousMap (approxExpCircle s m)))
        (lp.single (E := fun _ : DyadicG ↦ K) 2 g z0)‖ ≤ ‖z0‖ * (ε / (4 * C)) := by
    rw [← map_sub]
    have hsq := ProjValMeasure.norm_sq_integral_apply P
      (fs - BoundedBorelFunction.ofContinuousMap (approxExpCircle s m))
      (lp.single (E := fun _ : DyadicG ↦ K) 2 g z0)
    rw [projValMeasure_diag_lpShift_single n g z0, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at hsq
    simp_rw [sub_apply, BoundedBorelFunction.ofContinuousMap_apply] at hsq
    have hle : ‖P.integral (fs - BoundedBorelFunction.ofContinuousMap (approxExpCircle s m))
        (lp.single (E := fun _ : DyadicG ↦ K) 2 g z0)‖ ^ 2 ≤ (‖z0‖ * (ε / (4 * C))) ^ 2 := by
      rw [hsq, mul_pow]
      exact mul_le_mul_of_nonneg_left hm_bd.le (sq_nonneg _)
    nlinarith [norm_nonneg (P.integral (fs - BoundedBorelFunction.ofContinuousMap
      (approxExpCircle s m)) (lp.single (E := fun _ : DyadicG ↦ K) 2 g z0)),
      mul_nonneg (norm_nonneg z0) (by positivity : 0 ≤ ε / (4 * C))]
  set Tn := P.integral fs
  set Cn := P.integral (BoundedBorelFunction.ofContinuousMap (approxExpCircle s m))
  have hsplit : (Tn * y - y * Tn) ξ =
      (Tn - Cn) (y ξ) + (Cn * y - y * Cn) ξ - y ((Tn - Cn) ξ) := by
    simp only [sub_apply, mul_apply_eq_comp, map_sub]; abel
  have h1 : ‖(Tn - Cn) (y ξ)‖ ≤ ‖w‖ * (ε / (4 * C)) := by rw [hyξ]; exact hl2_vec w
  have h2 : ‖y ((Tn - Cn) ξ)‖ ≤ ‖y‖ * (‖v‖ * (ε / (4 * C))) :=
    (y.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hl2_vec v) (norm_nonneg y))
  have h3 : ‖(Cn * y - y * Cn) ξ‖ < ε / 2 := by
    have h0 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
    simpa only [Cn, ← hchi_eq, u, y, ξ] using h0
  have h4 : (‖w‖ + ‖y‖ * ‖v‖) * (ε / (4 * C)) < ε / 2 := by
    have hlt : ‖w‖ + ‖y‖ * ‖v‖ < C := by dsimp only [C]; linarith
    have hm1 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < ε / (4 * C))
    have hbd : C * (ε / (4 * C)) = ε / 4 := by field_simp
    linarith
  rw [hexp_eq, hsplit]
  linarith [norm_sub_le ((Tn - Cn) (y ξ) + (Cn * y - y * Cn) ξ) (y ((Tn - Cn) ξ)),
    norm_add_le ((Tn - Cn) (y ξ)) ((Cn * y - y * Cn) ξ)]

/-- WOT convergence $E_n(\pi(x)) \to \pi(x)$ as $n \to \infty$ for every $x \in \mathcal{B}(K)$. -/
theorem tendsto_haagerupExp_crossedRep_inner (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (x : K →L[ℂ] K) (ξ η : HaagerupSpace K) :
    Tendsto (fun n : ℕ ↦ ⟪ξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
        (crossedRep U_mod hU_unitary hU_star x) η⟫_ℂ)
      atTop (𝓝 ⟪ξ, crossedRep U_mod hU_unitary hU_star x η⟫_ℂ) := by
  set y := crossedRep U_mod hU_unitary hU_star x
  have hsingle (g : DyadicG) (v : K) :
      Tendsto (fun n : ℕ ↦ ⟪lp.single (E := fun _ : DyadicG ↦ K) 2 g v,
          haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ)
        atTop (𝓝 ⟪lp.single (E := fun _ : DyadicG ↦ K) 2 g v, y η⟫_ℂ) := by
    set ξ₀ : HaagerupSpace K := lp.single (E := fun _ : DyadicG ↦ K) 2 g v
    have hchg (n : ℕ) :
        ⟪ξ₀, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ =
          ∫ s in Set.Ioc (0 : ℝ) 1,
            ⟪ξ₀, (haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n * s) * y *
              haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n * s))) η⟫_ℂ := by
      rw [haagerupExp_inner, ← intervalIntegral.integral_of_le zero_le_one]
      have hc := intervalIntegral.integral_comp_mul_left
        (f := fun t ↦ ⟪ξ₀, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ)
        (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)⁻¹ ^ n) (by positivity)
      rw [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hc
      exact hc.symm
    simp_rw [hchg]
    have hpt (s : ℝ) : Tendsto (fun n : ℕ ↦
        ⟪ξ₀, (haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n * s) * y *
          haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n * s))) η⟫_ℂ)
        atTop (𝓝 ⟪ξ₀, y η⟫_ℂ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcomm_U (n : ℕ) (t : ℝ) :
          haagerupV U_mod n t = lp.ampliation DyadicG 2 (U_mod t) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n) := by
        rw [haagerupV_def]
        exact (exp_smul_comm (haagerupA_comm_ampliation n (U_mod t)) _).eq.symm
      have hEb (n : ℕ) (r : ℝ) :
          NormedSpace.exp ((-Complex.I * (((2 : ℝ)⁻¹ ^ n * r : ℝ) : ℂ)) • haagerupA (K := K) n) =
            NormedSpace.exp ((-Complex.I * (r : ℂ)) • haagerupB (K := K) n) := by
        rw [haagerupA_def, smul_smul]; congr 2
        calc (-Complex.I * (((2 : ℝ)⁻¹ ^ n * r : ℝ) : ℂ)) * (((2 : ℝ) ^ n : ℝ) : ℂ)
            = -Complex.I * (r : ℂ) * ((((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n : ℝ) : ℂ)) := by
              push_cast; ring
          _ = -Complex.I * (r : ℂ) := by
              rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, Complex.ofReal_one, mul_one]
      have hEn_unit (n : ℕ) (r : ℝ) :
          NormedSpace.exp ((-Complex.I * (r : ℂ)) • haagerupB (K := K) n) *
            NormedSpace.exp ((-Complex.I * ((-r : ℝ) : ℂ)) • haagerupB (K := K) n) = 1 := by
        rw [← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
          show -Complex.I * (r : ℂ) + -Complex.I * ((-r : ℝ) : ℂ) = 0 by push_cast; ring,
          zero_smul, NormedSpace.exp_zero]
      have hEn_star (n : ℕ) (r : ℝ) :
          star (NormedSpace.exp ((-Complex.I * (r : ℂ)) • haagerupB (K := K) n)) =
            NormedSpace.exp ((-Complex.I * ((-r : ℝ) : ℂ)) • haagerupB (K := K) n) := by
        rw [star_exp_smul_sa (haagerupB_isSelfAdjoint (K := K) n)]; congr 1; simp
      have htn : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * s) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).mul tendsto_const_nhds
      have hUξ : Tendsto
          (fun n : ℕ ↦ ‖lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ n * s))) ξ₀ - ξ₀‖)
          atTop (𝓝 0) := by
        have h := ((ampliation_U_cont hU_unitary hU_cont ξ₀).continuousAt.tendsto.comp
          htn.neg).sub (tendsto_const_nhds (x := ξ₀))
        simpa [neg_zero, hU_zero, lp.ampliation_one] using h.norm
      have hUη : Tendsto
          (fun n : ℕ ↦ ‖lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ n * s))) η - η‖)
          atTop (𝓝 0) := by
        have h := ((ampliation_U_cont hU_unitary hU_cont η).continuousAt.tendsto.comp
          htn.neg).sub (tendsto_const_nhds (x := η))
        simpa [neg_zero, hU_zero, lp.ampliation_one] using h.norm
      have hcomm := tendsto_comm_exp_haagerupB_crossedRep_single (hU_unitary := hU_unitary)
        (hU_star := hU_star) hU_zero hU_add hU_cont (star x) (-s) g v
      have hbound_lim : Tendsto (fun n : ℕ ↦
          ‖y‖ * ‖lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ n * s))) ξ₀ - ξ₀‖ * ‖η‖ +
            ‖y‖ * ‖ξ₀‖ * ‖lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ n * s))) η - η‖ +
            ‖(NormedSpace.exp ((-Complex.I * ((-s : ℝ) : ℂ)) • haagerupB (K := K) n) *
                crossedRep U_mod hU_unitary hU_star (star x) -
              crossedRep U_mod hU_unitary hU_star (star x) *
                NormedSpace.exp ((-Complex.I * ((-s : ℝ) : ℂ)) • haagerupB (K := K) n)) ξ₀‖ *
              ‖η‖) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul hUξ).mul tendsto_const_nhds).add
          ((tendsto_const_nhds.mul tendsto_const_nhds).mul hUη)).add
          (hcomm.mul tendsto_const_nhds)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound_lim
      set t := (2 : ℝ)⁻¹ ^ n * s
      set Ep := NormedSpace.exp ((-Complex.I * (s : ℂ)) • haagerupB (K := K) n)
      set Em := NormedSpace.exp ((-Complex.I * ((-s : ℝ) : ℂ)) • haagerupB (K := K) n)
      set D := lp.ampliation DyadicG 2 (U_mod (-t))
      have hU_norm (z : HaagerupSpace K) : ‖D z‖ = ‖z‖ := by
        refine norm_eq_of_unitary_apply (hU := ?_) z
        have hDstar : star D = lp.ampliation DyadicG 2 (U_mod t) := by
          rw [lp.star_ampliation, hU_star, neg_neg]
        rw [hDstar, ← lp.ampliation_mul, ← hU_star, (hU_unitary t).1, lp.ampliation_one]
      have hEp_norm (z : HaagerupSpace K) : ‖Ep z‖ = ‖z‖ :=
        norm_eq_of_unitary_apply (hU := by
          dsimp only [Ep]
          rw [hEn_star, ← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _),
            ← add_smul, show -Complex.I * ((-s : ℝ) : ℂ) + -Complex.I * (s : ℂ) = 0 by
              push_cast; ring, zero_smul, NormedSpace.exp_zero]) z
      have hEm_norm (z : HaagerupSpace K) : ‖Em z‖ = ‖z‖ :=
        norm_eq_of_unitary_apply (hU := by rw [hEn_star, neg_neg, hEn_unit n s]) z
      have hEyE (z : HaagerupSpace K) : ‖(Ep * y * Em) z‖ ≤ ‖y‖ * ‖z‖ := by
        simp only [mul_apply_eq_comp, hEp_norm]
        exact (y.le_opNorm _).trans (by rw [hEm_norm])
      have hrew : ⟪ξ₀, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ =
          ⟪D ξ₀, (Ep * y * Em) (D η)⟫_ℂ := by
        have hneg_t : (-t : ℝ) = (2 : ℝ)⁻¹ ^ n * (-s) := by dsimp only [t]; ring
        have hVm : haagerupV U_mod n (-t) = Em * D := by
          rw [haagerupV_def]; dsimp only [Em, D]; rw [hneg_t, hEb n (-s), ← hneg_t]
        rw [hcomm_U n t, hEb n s, hVm]
        have hDstar : star (lp.ampliation DyadicG 2 (U_mod t)) = D := by
          rw [lp.star_ampliation, hU_star]
        calc ⟪ξ₀, (lp.ampliation DyadicG 2 (U_mod t) * Ep * y * (Em * D)) η⟫_ℂ
            = ⟪D ξ₀, (Ep * y * (Em * D)) η⟫_ℂ := by
              rw [mul_assoc (lp.ampliation DyadicG 2 (U_mod t)),
                mul_assoc (lp.ampliation DyadicG 2 (U_mod t)),
                mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
                ← ContinuousLinearMap.star_eq_adjoint, hDstar]
          _ = ⟪D ξ₀, (Ep * y * Em) (D η)⟫_ℂ := by simp only [mul_apply_eq_comp, mul_assoc]
      have hdiff : ⟪D ξ₀, (Ep * y * Em) (D η)⟫_ℂ - ⟪ξ₀, y η⟫_ℂ =
          ⟪D ξ₀ - ξ₀, (Ep * y * Em) (D η)⟫_ℂ +
            ⟪ξ₀, (Ep * y * Em) (D η - η)⟫_ℂ +
            ⟪ξ₀, (Ep * y * Em - y) η⟫_ℂ := by
        simp only [inner_sub_left, map_sub, inner_sub_right, sub_apply]; ring
      have hterm3 : ‖⟪ξ₀, (Ep * y * Em - y) η⟫_ℂ‖ ≤
          ‖(Em * crossedRep U_mod hU_unitary hU_star (star x) -
            crossedRep U_mod hU_unitary hU_star (star x) * Em) ξ₀‖ * ‖η‖ := by
        have hst_y : star y = crossedRep U_mod hU_unitary hU_star (star x) := (map_star _ _).symm
        have hEq : Ep * y * Em - y = (Ep * y - y * Ep) * Em := by
          rw [sub_mul, mul_assoc y Ep Em, hEn_unit n s, mul_one]
        rw [hEq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul, star_mul, hEn_star, hst_y,
          show (crossedRep U_mod hU_unitary hU_star (star x) * Em -
            Em * crossedRep U_mod hU_unitary hU_star (star x)) ξ₀ =
            -((Em * crossedRep U_mod hU_unitary hU_star (star x) -
              crossedRep U_mod hU_unitary hU_star (star x) * Em) ξ₀) by
              simp only [sub_apply, neg_sub]]
        calc ‖⟪-((Em * crossedRep U_mod hU_unitary hU_star (star x) -
              crossedRep U_mod hU_unitary hU_star (star x) * Em) ξ₀), Em η⟫_ℂ‖
            ≤ ‖-((Em * crossedRep U_mod hU_unitary hU_star (star x) -
                crossedRep U_mod hU_unitary hU_star (star x) * Em) ξ₀)‖ * ‖Em η‖ :=
              norm_inner_le_norm _ _
          _ = ‖(Em * crossedRep U_mod hU_unitary hU_star (star x) -
                crossedRep U_mod hU_unitary hU_star (star x) * Em) ξ₀‖ * ‖η‖ := by
              rw [norm_neg, hEm_norm]
      have hterm1 : ‖⟪D ξ₀ - ξ₀, (Ep * y * Em) (D η)⟫_ℂ‖ ≤ ‖y‖ * ‖D ξ₀ - ξ₀‖ * ‖η‖ := by
        calc ‖⟪D ξ₀ - ξ₀, (Ep * y * Em) (D η)⟫_ℂ‖
            ≤ ‖D ξ₀ - ξ₀‖ * ‖(Ep * y * Em) (D η)‖ := norm_inner_le_norm _ _
          _ ≤ ‖D ξ₀ - ξ₀‖ * (‖y‖ * ‖D η‖) :=
              mul_le_mul_of_nonneg_left (hEyE _) (norm_nonneg _)
          _ = ‖y‖ * ‖D ξ₀ - ξ₀‖ * ‖η‖ := by rw [hU_norm]; ring
      have hterm2 : ‖⟪ξ₀, (Ep * y * Em) (D η - η)⟫_ℂ‖ ≤ ‖y‖ * ‖ξ₀‖ * ‖D η - η‖ := by
        calc ‖⟪ξ₀, (Ep * y * Em) (D η - η)⟫_ℂ‖
            ≤ ‖ξ₀‖ * ‖(Ep * y * Em) (D η - η)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ₀‖ * (‖y‖ * ‖D η - η‖) :=
              mul_le_mul_of_nonneg_left (hEyE _) (norm_nonneg _)
          _ = ‖y‖ * ‖ξ₀‖ * ‖D η - η‖ := by ring
      rw [hrew, hdiff]
      linarith [norm_add_le (⟪D ξ₀ - ξ₀, (Ep * y * Em) (D η)⟫_ℂ + ⟪ξ₀, (Ep * y * Em) (D η - η)⟫_ℂ)
          ⟪ξ₀, (Ep * y * Em - y) η⟫_ℂ,
        norm_add_le ⟪D ξ₀ - ξ₀, (Ep * y * Em) (D η)⟫_ℂ ⟪ξ₀, (Ep * y * Em) (D η - η)⟫_ℂ]
    have hdc := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (bound := fun _ ↦ ‖ξ₀‖ * (‖y‖ * ‖η‖))
      (F := fun n s ↦ ⟪ξ₀, (haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n * s) * y *
        haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n * s))) η⟫_ℂ)
      (f := fun _ ↦ ⟪ξ₀, y η⟫_ℂ)
      (fun n ↦ (by
        have hc : Continuous (fun t ↦
            ⟪ξ₀, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ) := by
          simp_rw [show ∀ t, ⟪ξ₀, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ =
              ⟪haagerupV U_mod n (-t) ξ₀, y (haagerupV U_mod n (-t) η)⟫_ℂ from fun t ↦ by
            simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star]]
          exact ((haagerupV_cont hU_unitary hU_cont n ξ₀).comp continuous_neg).inner
            (y.continuous.comp ((haagerupV_cont hU_unitary hU_cont n η).comp continuous_neg))
        exact (hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun s ↦ by
        have hv (r : ℝ) (z : HaagerupSpace K) : ‖haagerupV U_mod n r z‖ = ‖z‖ :=
          norm_eq_of_unitary_apply (Unitary.mem_iff.mp
            (haagerupV_unitary hU_star hU_zero hU_add n r)).1 z
        calc ‖⟪ξ₀, (haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n * s) * y *
              haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n * s))) η⟫_ℂ‖
            ≤ ‖ξ₀‖ * ‖(haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n * s) * y *
                haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n * s))) η‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ₀‖ * (‖y‖ * ‖η‖) := mul_le_mul_of_nonneg_left (by
              simp only [mul_apply_eq_comp, hv]; exact (y.le_opNorm _).trans (by rw [hv]))
              (norm_nonneg _))
      (ae_of_all _ fun s ↦ hpt s)
    simpa [Real.volume_Ioc] using hdc
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F, hF⟩ := exists_finset_sum_single_norm_lt ξ
    (by positivity : 0 < ε / (4 * (‖y‖ * ‖η‖ + 1)))
  set sξ : HaagerupSpace K := ∑ g ∈ F, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)
  have hsξ_lim : Tendsto (fun n : ℕ ↦
      ⟪sξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ)
      atTop (𝓝 ⟪sξ, y η⟫_ℂ) := by
    simp_rw [sξ, sum_inner]; classical
    refine Finset.induction_on F (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]; exact (hsingle a (ξ a)).add ih
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsξ_lim (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, show ⟪ξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ -
      ⟪ξ, y η⟫_ℂ =
    ⟪ξ - sξ, (haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y - y) η⟫_ℂ +
      (⟪sξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ - ⟪sξ, y η⟫_ℂ) by
    simp only [inner_sub_left, sub_apply, inner_sub_right]; ring]
  have hEn_bd : ‖(haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y - y) η‖ ≤
      2 * (‖y‖ * ‖η‖) := by
    rw [sub_apply]
    have h1 := ((haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y).le_opNorm η).trans
      (mul_le_mul_of_nonneg_right (norm_haagerupExp_le n y) (norm_nonneg η))
    linarith [norm_sub_le (haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η) (y η),
      y.le_opNorm η]
  have h1 : ‖⟪ξ - sξ, (haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y - y) η⟫_ℂ‖ <
      ε / 2 := by
    have hle := (norm_inner_le_norm (𝕜 := ℂ) (ξ - sξ) _).trans
      (mul_le_mul_of_nonneg_left hEn_bd (norm_nonneg _))
    have hpos : 0 < ‖y‖ * ‖η‖ + 1 := by positivity
    have hbd : 2 * (ε / (4 * (‖y‖ * ‖η‖ + 1))) * (‖y‖ * ‖η‖ + 1) = ε / 2 := by
      field_simp; norm_num
    nlinarith [norm_nonneg (ξ - sξ)]
  have h2 : ‖⟪sξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ -
      ⟪sξ, y η⟫_ℂ‖ < ε / 2 := by simpa [dist_eq_norm] using hN₀ n hn
  linarith [norm_add_le
    ⟪ξ - sξ, (haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y - y) η⟫_ℂ
    (⟪sξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ - ⟪sξ, y η⟫_ℂ)]

/-- Weak-operator density of the Haagerup tower: $\bigsqcup_n M_n = \tilde{N}$. -/
theorem iSup_haagerupSubalg_eq (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    (⨆ n : ℕ, haagerupSubalg N U_mod hU_unitary hU_star n) =
      crossedVNA N U_mod hU_unitary hU_star := by
  refine le_antisymm (iSup_le fun n ↦ haagerupSubalg_le_crossedVNA n) ?_
  set S_sup := ⨆ n : ℕ, haagerupSubalg N U_mod hU_unitary hU_star n
  rw [← S_sup.commutant_commutant, crossedVNA_def]
  refine VonNeumannAlgebra.adjoin_le_iff.mpr fun T hT ↦ ?_
  rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]; intro B hB
  rcases hT with ⟨x, hxN, rfl⟩ | ⟨g, rfl⟩
  · ext1 η; apply ext_inner_left ℂ; intro ξ
    have hcomm (n : ℕ) :
        ⟪ξ, (haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
            (crossedRep U_mod hU_unitary hU_star x) * B) η⟫_ℂ =
          ⟪ξ, (B * haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
            (crossedRep U_mod hU_unitary hU_star x)) η⟫_ℂ := by
      have hmem : haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
          (crossedRep U_mod hU_unitary hU_star x) ∈ S_sup :=
        le_iSup (haagerupSubalg N U_mod hU_unitary hU_star) n
          (haagerupExp_mem_haagerupSubalg hU_N n
            (crossedRep_mem_crossedVNA N U_mod hU_unitary hU_star hxN))
      rw [(VonNeumannAlgebra.mem_commutant_iff.mp hB) _ hmem]
    have hL : Tendsto (fun n : ℕ ↦
        ⟪ξ, (haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
          (crossedRep U_mod hU_unitary hU_star x) * B) η⟫_ℂ)
        atTop (𝓝 ⟪ξ, (crossedRep U_mod hU_unitary hU_star x * B) η⟫_ℂ) := by
      simpa only [mul_apply_eq_comp] using
        tendsto_haagerupExp_crossedRep_inner hU_zero hU_add hU_cont x ξ (B η)
    have hR : Tendsto (fun n : ℕ ↦
        ⟪ξ, (B * haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
          (crossedRep U_mod hU_unitary hU_star x)) η⟫_ℂ)
        atTop (𝓝 ⟪ξ, (B * crossedRep U_mod hU_unitary hU_star x) η⟫_ℂ) := by
      simpa only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left B] using
        tendsto_haagerupExp_crossedRep_inner hU_zero hU_add hU_cont x
          (ContinuousLinearMap.adjoint B ξ) η
    exact (tendsto_nhds_unique (hL.congr hcomm) hR).symm
  · exact ((VonNeumannAlgebra.mem_commutant_iff.mp hB) _
      (le_iSup (haagerupSubalg N U_mod hU_unitary hU_star) 0
        (lpShift_mem_haagerupSubalg_zero hU_zero hU_add g))).symm

end HaagerupDensity

/-! ### Section 3: Bundled Maps and Haagerup's Reduction Theorem -/

section HaagerupMain

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every concrete von Neumann algebra is a `StarOrderedRing` with the inherited operator order. -/
instance instStarOrderedRing (M : VonNeumannAlgebra K) : StarOrderedRing M :=
  Subtype.starOrderedRing (𝕜 := ℂ) M

section BundledMaps

variable (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
  (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
  (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))

/-- Unital $*$-embedding $\iota : N \to \tilde{N}$ into the dyadic crossed product. -/
noncomputable def crossedEmb : N →⋆ₐ[ℂ] crossedVNA N U_mod hU_unitary hU_star where
  toFun x := ⟨crossedRep U_mod hU_unitary hU_star x.val,
    crossedRep_mem_crossedVNA N U_mod hU_unitary hU_star x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)
  map_star' x := Subtype.ext (map_star _ x.val)

/-- Underlying operator of `crossedEmb ... x` is `crossedRep ... x.1`. -/
@[simp] theorem crossedEmb_apply (x : N) :
    (crossedEmb N U_mod hU_unitary hU_star x).val = crossedRep U_mod hU_unitary hU_star x.val := rfl

private theorem lpCompress₀_bimodule (hU_zero : U_mod 0 = 1) (a b : K →L[ℂ] K)
    (T : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    lpCompress₀ K (crossedRep U_mod hU_unitary hU_star a * T *
      crossedRep U_mod hU_unitary hU_star b) = a * lpCompress₀ K T * b := by
  ext v
  rw [lpCompress₀_apply, mul_apply_eq_comp, mul_apply_eq_comp, crossedRep_apply,
    show crossedRep U_mod hU_unitary hU_star b (lp.single (E := fun _ : DyadicG ↦ K) 2 0 v) =
      lp.single (E := fun _ : DyadicG ↦ K) 2 0 (b v) by
    ext g; rw [crossedRep_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
      Pi.single_apply]
    by_cases hg : g = 0
    · subst hg; simp [hU_zero]
    · simp [hg]]
  simp [hU_zero, lpCompress₀_apply, mul_apply_eq_comp]

/-- WOT-continuous ucp conditional expectation $E_0 : \tilde{N} \to N$ via $g = 0$ compression. -/
noncomputable def crossedCompressCP (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    crossedVNA N U_mod hU_unitary hU_star →CP N where
  toLinearMap :=
    { toFun := fun T ↦ ⟨lpCompress₀ K T.val,
        lpCompress₀_mem_of_mem_crossedVNA N U_mod hU_unitary hU_star hU_zero hU_add hU_N T.property⟩
      map_add' := fun S T ↦ Subtype.ext (map_add (lpCompress₀ K) S.val T.val)
      map_smul' := fun c T ↦ Subtype.ext (map_smul (lpCompress₀ K) c T.val) }
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
    let ι := crossedEmb N U_mod hU_unitary hU_star
    have hM_nn : (0 : HaagerupSpace K →L[ℂ] HaagerupSpace K) ≤
        ∑ i : Fin k, ∑ j : Fin k, star (ι (x i)).val * (M i j).val * (ι (x j)).val := by
      have h0 := Subtype.coe_le_coe.mpr
        (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun i ↦ ι (x i))
      simpa only [ZeroMemClass.coe_zero,
        show ∀ (f : Fin k → crossedVNA N U_mod hU_unitary hU_star),
          (∑ i : Fin k, f i).val = ∑ i : Fin k, (f i).val from fun f ↦
            map_sum (crossedVNA N U_mod hU_unitary hU_star).toStarSubalgebra.subtype f Finset.univ,
        MulMemClass.coe_mul, StarMemClass.coe_star] using h0
    have hpull :
        (∑ i : Fin k, ∑ j : Fin k, star (x i).val * lpCompress₀ K (M i j).val * (x j).val) =
        lpCompress₀ K
          (∑ i : Fin k, ∑ j : Fin k, star (ι (x i)).val * (M i j).val * (ι (x j)).val) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ι]; rw [crossedEmb_apply, crossedEmb_apply, ← map_star]
      exact (lpCompress₀_bimodule U_mod hU_unitary hU_star hU_zero
        (star (x i).val) (x j).val (M i j).val).symm
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]
    simp only [
      show ∀ (f : Fin k → N), (∑ i : Fin k, f i).val = ∑ i : Fin k, (f i).val from fun f ↦
        map_sum N.toStarSubalgebra.subtype f Finset.univ,
      MulMemClass.coe_mul, StarMemClass.coe_star, CStarMatrix.map_apply]
    change (0 : K →L[ℂ] K) ≤
      ∑ i : Fin k, ∑ j : Fin k, star (x i).val * lpCompress₀ K (M i j).val * (x j).val
    rw [hpull, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff'] at hM_nn
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 v; apply ext_inner_left ℂ; intro u
      rw [ContinuousLinearMap.adjoint_inner_right, lpCompress₀_apply, lpCompress₀_apply,
        ← lp.inner_single_right, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hM_nn.1.star_eq, lp.inner_single_left]
    · rw [lpCompress₀_apply, ← lp.inner_single_right]
      exact hM_nn.2 _

/-- Underlying operator of `crossedCompressCP ... T` is `lpCompress₀ K T.1`. -/
@[simp] theorem crossedCompressCP_apply (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (T : crossedVNA N U_mod hU_unitary hU_star) :
    (crossedCompressCP N U_mod hU_unitary hU_star hU_zero hU_add hU_N T).val =
      lpCompress₀ K T.val := rfl

/-- `crossedCompressCP` is unital. -/
theorem crossedCompressCP_one (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    crossedCompressCP N U_mod hU_unitary hU_star hU_zero hU_add hU_N 1 = 1 :=
  Subtype.ext <| by rw [crossedCompressCP_apply]; exact lpCompress₀_one (K := K)

/-- `crossedCompressCP` is a left inverse to `crossedEmb`. -/
theorem crossedCompressCP_crossedEmb (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) (x : N) :
    crossedCompressCP N U_mod hU_unitary hU_star hU_zero hU_add hU_N
        (crossedEmb N U_mod hU_unitary hU_star x) = x :=
  Subtype.ext <| by
    rw [crossedCompressCP_apply, crossedEmb_apply]
    exact lpCompress₀_crossedRep U_mod hU_unitary hU_star hU_zero x.val

/-- Matrix-coefficient formula for `crossedCompressCP` in terms of `crossedOmega`. -/
theorem crossedCompressCP_inner (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (u v : K) (T : crossedVNA N U_mod hU_unitary hU_star) :
    ⟪u, (crossedCompressCP N U_mod hU_unitary hU_star hU_zero hU_add hU_N T).val v⟫_ℂ =
      ⟪crossedOmega u, T.val (crossedOmega v)⟫_ℂ := by
  rw [crossedCompressCP_apply, lpCompress₀_apply, crossedOmega_def, crossedOmega_def,
    lp.inner_single_left]

/-- `haagerupExp ... n` is additive. -/
theorem haagerupExp_add (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v)) (n : ℕ)
    (S T : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n (S + T) =
      haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n S +
        haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n T := by
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [add_apply, inner_add_right, haagerupExp_inner, haagerupExp_inner, haagerupExp_inner]
  have hi (Z : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
      IntervalIntegrable (fun t ↦ ⟪ξ, (haagerupV U_mod n t * Z * haagerupV U_mod n (-t)) η⟫_ℂ)
        volume 0 ((2 : ℝ)⁻¹ ^ n) := by
    have hc : Continuous (fun t ↦
        ⟪ξ, (haagerupV U_mod n t * Z * haagerupV U_mod n (-t)) η⟫_ℂ) := by
      simp_rw [show ∀ t, ⟪ξ, (haagerupV U_mod n t * Z * haagerupV U_mod n (-t)) η⟫_ℂ =
          ⟪haagerupV U_mod n (-t) ξ, Z (haagerupV U_mod n (-t) η)⟫_ℂ from fun t ↦ by
        simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star]]
      exact ((haagerupV_cont hU_unitary hU_cont n ξ).comp continuous_neg).inner
        (Z.continuous.comp ((haagerupV_cont hU_unitary hU_cont n η).comp continuous_neg))
    exact hc.intervalIntegrable _ _
  simp_rw [mul_add, add_mul, add_apply, inner_add_right]
  rw [intervalIntegral.integral_add (hi S) (hi T), mul_add]

/-- `haagerupExp ... n` is `ℂ`-homogeneous. -/
theorem haagerupExp_smul (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v)) (n : ℕ)
    (c : ℂ) (T : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n (c • T) =
      c • haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n T := by
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [smul_apply, inner_smul_right, haagerupExp_inner, haagerupExp_inner]
  simp_rw [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right,
    intervalIntegral.integral_const_mul]; ring

/-- Bundled ucp conditional expectation $E_n : \tilde{N} \to M_n$. -/
noncomputable def haagerupExpCP (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) (n : ℕ) :
    crossedVNA N U_mod hU_unitary hU_star →CP
      haagerupSubalg N U_mod hU_unitary hU_star n where
  toLinearMap :=
    { toFun := fun T ↦ ⟨haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n T.val,
        haagerupExp_mem_haagerupSubalg hU_N n T.property⟩
      map_add' := fun S T ↦ Subtype.ext (haagerupExp_add U_mod hU_unitary hU_star hU_zero hU_add
        hU_cont n S.val T.val)
      map_smul' := fun c T ↦ Subtype.ext (haagerupExp_smul U_mod hU_unitary hU_star hU_zero hU_add
        hU_cont n c T.val) }
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
    let E := haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n
    have hE_zero : E 0 = 0 := by
      ext1 η; apply ext_inner_left ℂ; intro ξ; rw [haagerupExp_inner]; simp
    have hE_sum (s : Finset (Fin k)) (f : Fin k → (HaagerupSpace K →L[ℂ] HaagerupSpace K)) :
        E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
      classical
      refine Finset.induction_on s hE_zero fun a t ha ih ↦ by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact haagerupExp_add U_mod hU_unitary hU_star hU_zero hU_add hU_cont n _ _
    have hM_nn : (0 : HaagerupSpace K →L[ℂ] HaagerupSpace K) ≤
        ∑ i : Fin k, ∑ j : Fin k, star (x i).val * (M i j).val * (x j).val := by
      have h0 := Subtype.coe_le_coe.mpr (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun i ↦
        (⟨(x i).val, haagerupSubalg_le_crossedVNA n (x i).property⟩ :
          crossedVNA N U_mod hU_unitary hU_star))
      simpa only [ZeroMemClass.coe_zero,
        show ∀ (f : Fin k → crossedVNA N U_mod hU_unitary hU_star),
          (∑ i : Fin k, f i).val = ∑ i : Fin k, (f i).val from fun f ↦
            map_sum (crossedVNA N U_mod hU_unitary hU_star).toStarSubalgebra.subtype f Finset.univ,
        MulMemClass.coe_mul, StarMemClass.coe_star] using h0
    have hpull : (∑ i : Fin k, ∑ j : Fin k, star (x i).val * E (M i j).val * (x j).val) =
        E (∑ i : Fin k, ∑ j : Fin k, star (x i).val * (M i j).val * (x j).val) := by
      rw [hE_sum Finset.univ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hE_sum Finset.univ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (haagerupExp_bimodule (N := N) n (star_mem (x i).property) (x j).property _).symm
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]
    simp only [show ∀ (f : Fin k → haagerupSubalg N U_mod hU_unitary hU_star n),
        (∑ i : Fin k, f i).val = ∑ i : Fin k, (f i).val from fun f ↦
          map_sum (haagerupSubalg N U_mod hU_unitary hU_star n).toStarSubalgebra.subtype f
            Finset.univ,
      MulMemClass.coe_mul, StarMemClass.coe_star, CStarMatrix.map_apply]
    change (0 : HaagerupSpace K →L[ℂ] HaagerupSpace K) ≤
      ∑ i : Fin k, ∑ j : Fin k, star (x i).val * E (M i j).val * (x j).val
    rw [hpull]
    exact haagerupExp_nonneg n hM_nn

/-- Underlying operator of `haagerupExpCP ... n T` is `haagerupExp ... n T.1`. -/
@[simp] theorem haagerupExpCP_apply (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) (n : ℕ)
    (T : crossedVNA N U_mod hU_unitary hU_star) :
    (haagerupExpCP N U_mod hU_unitary hU_star hU_zero hU_add hU_cont hU_N n T).val =
      haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n T.val := rfl

end BundledMaps

/-- **Haagerup's Reduction Theorem from Tomita–Takesaki Modular Data.**

Given a von Neumann algebra `N` on a separable Hilbert space `K` with a cyclic separating unit
vector `Ω` and Tomita–Takesaki modular data `(H_mod, J, U_mod)`, constructs:
- the separable crossed product `N_tilde = crossedVNA N U_mod ...` on `HaagerupSpace K` with
  separating unit vector `Ω_tilde = crossedOmega Ω`;
- the unital $*$-embedding `ι : N →⋆ₐ[ℂ] N_tilde` and WOT-continuous ucp conditional expectation
  `E₀ : N_tilde →CP N` with `E₀ 1 = 1` and `E₀ (ι x) = x`;
- an increasing sequence `N_seq n ≤ N_tilde` with `⨆ n, N_seq n = N_tilde`, separating tracial
  unit vectors `Ω_seq n` for `N_seq n` (so `a ↦ ⟪Ω_seq n, a.1 (Ω_seq n)⟫_ℂ` is a faithful normal
  tracial state on `N_seq n`), and faithful ucp conditional expectations
  `E_seq n : N_tilde →CP N_seq n` such that `E_seq n (ι x) → ι x` in the weak operator topology
  for every `x : N`. -/
theorem haagerup_reduction_of_tomita_data [SeparableSpace K]
    (N : VonNeumannAlgebra K) (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (H_mod : K →L[ℂ] K) (J : K → K) (U_mod : ℝ → (K →L[ℂ] K))
    (hH_sa : IsSelfAdjoint H_mod) (hH_nn : 0 ≤ H_mod) (hH_le : H_mod ≤ (2 : ℝ) • 1)
    (hH_inj : ∀ v : K, H_mod v = 0 → v = 0)
    (h2H_inj : ∀ v : K, ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) v = 0 → v = 0)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x) (hJ_Ω : J Ω = Ω)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (hU_Ω : ∀ t : ℝ, U_mod t Ω = Ω) (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hU_H : ∀ t : ℝ, U_mod t * H_mod = H_mod * U_mod t)
    (hS_N : ∀ x : K →L[ℂ] K, x ∈ N →
      cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (x Ω) =
        cfc Real.sqrt H_mod (J ((star x) Ω)))
    (hJ_N : ∀ x : K →L[ℂ] K, x ∈ N →
      ∃ y : K →L[ℂ] K, y ∈ N.commutant ∧ ∀ ξ : K, y ξ = J (x (J ξ)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (hU_spec : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (f : ℝ → ℝ), Continuous f →
      (∀ s : ℝ, f s ≠ 0 → ε ≤ s ∧ s ≤ 2 - ε) → ∀ t : ℝ,
      U_mod t * cfc f H_mod =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • cfc (clampedModLog ε) H_mod) * cfc f H_mod) :
    let N_tilde := crossedVNA N U_mod hU_unitary hU_star
    let ι := crossedEmb N U_mod hU_unitary hU_star
    let E₀ := crossedCompressCP N U_mod hU_unitary hU_star hU_zero hU_add hU_N
    let N_seq := haagerupSubalg N U_mod hU_unitary hU_star
    let E_seq := haagerupExpCP N U_mod hU_unitary hU_star hU_zero hU_add hU_cont hU_N
    SeparableSpace (HaagerupSpace K) ∧
      ‖crossedOmega Ω‖ = 1 ∧
      N_tilde.IsSeparatingVector (crossedOmega Ω) ∧
      E₀ 1 = 1 ∧
      (∀ x : N, E₀ (ι x) = x) ∧
      (∀ (u v : K) (T : N_tilde),
        ⟪u, (E₀ T).val v⟫_ℂ = ⟪crossedOmega u, T.val (crossedOmega v)⟫_ℂ) ∧
      Monotone N_seq ∧
      (∀ n, N_seq n ≤ N_tilde) ∧
      (⨆ n, N_seq n) = N_tilde ∧
      (∀ n, ‖haagerupTraceVec Ω n‖ = 1) ∧
      (∀ n, (N_seq n).IsSeparatingVector (haagerupTraceVec Ω n)) ∧
      (∀ (n : ℕ) (a b : N_seq n),
        ⟪haagerupTraceVec Ω n, (a.val * b.val) (haagerupTraceVec Ω n)⟫_ℂ =
          ⟪haagerupTraceVec Ω n, (b.val * a.val) (haagerupTraceVec Ω n)⟫_ℂ) ∧
      (∀ n, E_seq n 1 = 1) ∧
      (∀ (n : ℕ) (T : N_tilde), ‖(E_seq n T).val‖ ≤ ‖T.val‖) ∧
      (∀ (n : ℕ) (a : N_seq n),
        E_seq n ⟨a.val, haagerupSubalg_le_crossedVNA n a.property⟩ = a) ∧
      (∀ (n : ℕ) (T : N_tilde), 0 ≤ T → E_seq n T = 0 → T = 0) ∧
      (∀ (x : N) (ξ η : HaagerupSpace K),
        Tendsto (fun n ↦ ⟪ξ, (E_seq n (ι x)).val η⟫_ℂ) atTop (𝓝 ⟪ξ, (ι x).val η⟫_ℂ)) := by
  have hΩ_ne : Ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hΩ_norm; norm_num at hΩ_norm
  have hsep : (crossedVNA N U_mod hU_unitary hU_star).IsSeparatingVector (crossedOmega Ω) :=
    crossedOmega_isSeparating N Ω hΩ_cyc U_mod J hJ_add hJ_smul hJ_inner hJ_invol hJ_Ω
      hU_unitary hU_star hU_zero hU_add hU_J hJ_N hU_N
  refine ⟨lp.separableSpace (by norm_num),
    by rw [norm_crossedOmega, hΩ_norm],
    hsep,
    crossedCompressCP_one N U_mod hU_unitary hU_star hU_zero hU_add hU_N,
    crossedCompressCP_crossedEmb N U_mod hU_unitary hU_star hU_zero hU_add hU_N,
    crossedCompressCP_inner N U_mod hU_unitary hU_star hU_zero hU_add hU_N,
    haagerupSubalg_mono hU_zero hU_add,
    fun n ↦ haagerupSubalg_le_crossedVNA n,
    iSup_haagerupSubalg_eq hU_zero hU_add hU_cont hU_N,
    fun n ↦ norm_haagerupTraceVec hΩ_ne n,
    fun n y hy hy0 ↦ haagerupTraceVec_isSeparating hΩ_ne hsep n
      (haagerupSubalg_le_crossedVNA n hy) hy0,
    fun n a b ↦ by
      rw [← haagerupTrace_eq_inner, ← haagerupTrace_eq_inner]
      exact haagerupTrace_mul_comm hH_sa hH_nn hH_le hH_inj h2H_inj hJ_smul hJ_inner hJ_invol
        hU_zero hU_add hU_Ω hU_J hU_H hS_N hU_N hU_spec n a.property b.property,
    fun n ↦ Subtype.ext <| by rw [haagerupExpCP_apply]; exact haagerupExp_one n,
    fun n T ↦ by rw [haagerupExpCP_apply]; exact norm_haagerupExp_le n T.val,
    fun n a ↦ Subtype.ext <| by rw [haagerupExpCP_apply]; exact haagerupExp_id_of_mem n a.property,
    fun n T hT h0 ↦ Subtype.ext <| by
      have h0' : haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n T.val = 0 := by
        simpa only [haagerupExpCP_apply, ZeroMemClass.coe_zero] using congrArg Subtype.val h0
      exact haagerupExp_faithful n hT h0',
    fun x ξ η ↦ by
      simpa only [haagerupExpCP_apply, crossedEmb_apply] using
        tendsto_haagerupExp_crossedRep_inner hU_zero hU_add hU_cont x.val ξ η⟩

end HaagerupMain

end VonNeumannAlgebra

module

public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Bessel-Potential Sobolev Spaces $H^s_{\mathrm{loc}}(\Omega, \mathbb{C})$

This module develops the general theory of local Bessel-potential Sobolev spaces
$H^s_{\mathrm{loc}}(\Omega, \mathbb{C})$ on open subsets $\Omega$ of a finite-dimensional real
inner product space $E$ (specializing directly to `EuclideanSpace ℝ (Fin n)`), built on top of
`TauCeti`'s `TemperedDistribution.toDistribution`, `Distribution.cutoffTempered`, and
`Distribution.sobolevSingularSupport`.

## Main declarations

* `TestFunction.exists_cutoff_chain`: nested smooth cutoff chains on an open set `Ω`.
* `TemperedDistribution.toDistribution_smulLeftCLM`: `toDistribution Ω` intertwines real temperate
  multiplication on an arbitrary open set `Ω`.
* `Distribution.cutoffRealSchwartzCLM`: continuous `ℝ`-linear cutoff map `𝓢(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ)`
  for a fixed real test function `φ ∈ 𝓓(Ω, ℝ)`, with support and product-rule lemmas.
* `Distribution.toDistribution_cutoffTempered_ofReal`,
  `Distribution.dsupport_cutoffTempered_subset`: restriction and support bounds for
  `Distribution.cutoffTempered`.
* `Distribution.complexDelta`, `Distribution.cutoffTempered_complexDelta`: complex-valued Dirac
  distribution on `Ω` and its cutoff formula.
* `TemperedDistribution.HasFourierSobolevRep`,
  `TemperedDistribution.memSobolev_iff_hasFourierSobolevRep`,
  `TemperedDistribution.hasFourierSobolevRep_iff_exists_fun`,
  `TemperedDistribution.fourierSobolevNorm`: Fourier-side characterization and norm bridge for
  `H^s(E, F)`.
* `TemperedDistribution.exists_memSobolev_of_isCompact_dsupport`: compactly supported tempered
  distributions belong to `H^s` for some real `s`.
* `TemperedDistribution.memSobolev_delta`, `TemperedDistribution.memSobolev_delta_iff`: sharp
  global Sobolev threshold for the tempered Dirac distribution.
* `Distribution.MemLocalSobolev`: local Bessel-potential Sobolev regularity `H^s_{\mathrm{loc}}(Ω)`
  with bridges to `sobolevSingularSupport` and `IsLocallySobolevAt`, vector-space, monotonicity,
  derivative, smooth-multiplier, localization, global-to-local, `H^\infty_{\mathrm{loc}} \Rightarrow
  C^\infty`, and Dirac threshold APIs.
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal Real SchwartzMap Topology

/-! ### Section 1: Open-domain cutoffs and compatibility for `toDistribution` / `cutoffTempered` -/

namespace TestFunction

section CutoffChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nested smooth cutoff chains.** For every compact subset `K ⊆ Ω` and length `m : ℕ`, there is
a chain `χ 0, …, χ m ∈ 𝓓(Ω, ℝ)` taking values in `[0, 1]` such that `χ 0 = 1` near `K` and each
`χ (i + 1)` equals `1` on a neighborhood of `tsupport (χ i)`. -/
theorem exists_cutoff_chain {Ω : Opens E} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ χ : Fin (m + 1) → 𝓓(Ω, ℝ),
      (∀ i x, χ i x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ 0 x = 1) ∧
      (∀ i : Fin m, ∀ᶠ x in 𝓝ˢ (tsupport (χ i.castSucc)), χ i.succ x = 1) := by
  induction m with
  | zero =>
    obtain ⟨χ₀, hχ₀1, hχ₀01⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hK hKΩ
    exact ⟨fun _ ↦ χ₀, fun _ ↦ hχ₀01, hχ₀1, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨χ, h01, h0, hstep⟩ := ih
    let last : 𝓓(Ω, ℝ) := χ (Fin.last m)
    obtain ⟨χ_next, hnext1, hnext01⟩ :=
      TestFunction.exists_eventually_eq_one (n := ⊤) last.hasCompactSupport last.tsupport_subset
    refine ⟨Fin.snoc χ χ_next, fun i x ↦ ?_, ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hnext01 x
      · simpa using h01 j x
    · simpa [Fin.snoc_castSucc] using h0
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [last, Fin.snoc_castSucc, Fin.snoc_last] using hnext1
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hstep j

end CutoffChain

end TestFunction

namespace TemperedDistribution

section ToDistributionOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [ContinuousConstSMul ℂ F]

/-- `TemperedDistribution.toDistribution` intertwines real temperate multiplication on any open
set `Ω`. -/
theorem toDistribution_smulLeftCLM (Ω : Opens E) {g : E → ℝ} (hg : g.HasTemperateGrowth)
    (u : 𝓢'(E, F)) :
    toDistribution Ω (TemperedDistribution.smulLeftCLM F (fun x ↦ (g x : ℂ)) u) =
      Distribution.smulLeftCLM Ω F ⊤ g (toDistribution Ω u) := by
  ext φ
  rw [toDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Distribution.smulLeftCLM_apply_apply, toDistribution_apply]
  congr 1; ext x
  have hgC : (fun x ↦ (g x : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp hg
  simp [SchwartzMap.smulLeftCLM_apply_apply hgC,
    TestFunction.smulLeftCLM_apply_apply (hg.1.of_le (by simp))]

end ToDistributionOn

end TemperedDistribution

namespace Distribution

section CutoffToTempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- Every iterated derivative of a test function is globally bounded. -/
private lemma exists_bound_iteratedFDeriv (φ : 𝓓(Ω, ℝ)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((φ.contDiff.continuous_iteratedFDeriv
    (mod_cast le_top)).norm).bddAbove_range_of_hasCompactSupport
    ((φ.hasCompactSupport.iteratedFDeriv j).comp_left norm_zero)
  exact ⟨max 0 B, le_max_left _ _, fun x ↦ (hB (mem_range_self x)).trans (le_max_right _ _)⟩

/-- Continuous `ℝ`-linear cutoff multiplication `ψ ↦ φ * ψ` from `𝓢(E, ℝ)` to `𝓓(Ω, ℝ)` for a
real test function `φ ∈ 𝓓(Ω, ℝ)`. -/
def cutoffRealSchwartzCLM (φ : 𝓓(Ω, ℝ)) : 𝓢(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  let K : Compacts E := ⟨tsupport (φ : E → ℝ), φ.hasCompactSupport⟩
  let P : 𝓢(E, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K}(E, ℝ) :=
    { toFun ψ :=
        ⟨fun x ↦ φ x * ψ x, φ.contDiff.mul (ψ.smooth ⊤),
          fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
      map_add' ψ₁ ψ₂ := ContDiffMapSupportedIn.ext fun x ↦ by
        change φ x * (ψ₁ x + ψ₂ x) = φ x * ψ₁ x + φ x * ψ₂ x; ring
      map_smul' c ψ := ContDiffMapSupportedIn.ext fun x ↦ by
        change φ x * (c * ψ x) = c * (φ x * ψ x); ring }
  let L : 𝓢(E, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(E, ℝ) :=
    { toLinearMap := P
      cont := by
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ E ℝ)
          (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) P (.of_real fun i ↦ ?_)
        choose B hB_nonneg hB using exists_bound_iteratedFDeriv φ
        let C : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
        let s : Finset (ℕ × ℕ) := (Finset.range (i + 1)).image (fun j ↦ (0, j))
        refine ⟨s, C, fun ψ ↦ ((P ψ).seminorm_le_iff ℝ (by positivity) i).2 fun _ x _ ↦ ?_⟩
        have hfun : (P ψ : E → ℝ) = fun y ↦ φ y • ψ y := funext fun _ ↦ rfl
        rw [hfun]
        have hφi : ContDiff ℝ (i : WithTop ℕ∞) (φ : E → ℝ) :=
          φ.contDiff.of_le (by exact_mod_cast le_top)
        have hψi : ContDiff ℝ (i : WithTop ℕ∞) (ψ : E → ℝ) :=
          (ψ.smooth ⊤).of_le (by exact_mod_cast le_top)
        refine (norm_iteratedFDeriv_smul_le (n := i) hφi hψi x le_rfl).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hij_mem : (0, i - j) ∈ s :=
          Finset.mem_image.mpr ⟨i - j, Finset.mem_range.mpr (by omega), rfl⟩
        have hψ_le : ‖iteratedFDeriv ℝ (i - j) (ψ : E → ℝ) x‖ ≤
            (s.sup (schwartzSeminormFamily ℝ E ℝ)) ψ :=
          (by simpa using ψ.le_seminorm ℝ 0 (i - j) x :
            ‖iteratedFDeriv ℝ (i - j) (ψ : E → ℝ) x‖ ≤
              schwartzSeminormFamily ℝ E ℝ (0, i - j) ψ).trans
            (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ E ℝ) hij_mem) ψ)
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ *
                ‖iteratedFDeriv ℝ (i - j) (ψ : E → ℝ) x‖
            ≤ (i.choose j : ℝ) * B j * (s.sup (schwartzSeminormFamily ℝ E ℝ)) ψ := by
              gcongr
              · exact mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
              · exact hB j x }
  (TestFunction.ofSupportedInCLM ℝ (K := K) φ.tsupport_subset).comp L

@[simp, grind =]
theorem cutoffRealSchwartzCLM_apply (φ : 𝓓(Ω, ℝ)) (ψ : 𝓢(E, ℝ)) (x : E) :
    cutoffRealSchwartzCLM φ ψ x = φ x * ψ x :=
  rfl

/-- The support of `cutoffRealSchwartzCLM φ ψ` lies in `tsupport φ ∩ tsupport ψ`. -/
theorem tsupport_cutoffRealSchwartzCLM_subset (φ : 𝓓(Ω, ℝ)) (ψ : 𝓢(E, ℝ)) :
    tsupport (cutoffRealSchwartzCLM φ ψ : E → ℝ) ⊆ tsupport φ ∩ tsupport ψ :=
  subset_inter tsupport_mul_subset_left tsupport_mul_subset_right

/-- Product rule for `cutoffRealSchwartzCLM` and directional derivatives. -/
theorem cutoffRealSchwartzCLM_lineDerivOp (φ : 𝓓(Ω, ℝ)) (v : E) (ψ : 𝓢(E, ℝ)) :
    ∂_{v} (cutoffRealSchwartzCLM φ ψ) =
      cutoffRealSchwartzCLM (∂_{v} φ) ψ + cutoffRealSchwartzCLM φ (∂_{v} ψ) := by
  ext x
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, add_apply,
    cutoffRealSchwartzCLM_apply, cutoffRealSchwartzCLM_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : (cutoffRealSchwartzCLM φ ψ : E → ℝ) = (φ : E → ℝ) * (ψ : E → ℝ) := rfl
  rw [hfun,
    ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
      ((ψ.smooth ⊤).differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

/-- Restricting `u.cutoffTempered (TestFunction.postcompCLM Complex.ofRealCLM φ)` back to
`𝓓'(Ω, ℂ)` recovers `φ • u` for any open set `Ω`. -/
@[simp]
theorem toDistribution_cutoffTempered_ofReal (φ : 𝓓(Ω, ℝ)) (u : 𝓓'(Ω, ℂ)) :
    TemperedDistribution.toDistribution Ω
        (u.cutoffTempered (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)) =
      Distribution.smulLeftCLM Ω ℂ ⊤ φ u := by
  ext ψ
  rw [TemperedDistribution.toDistribution_apply,
    cutoffTempered_apply u _ (χ := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (TestFunction.smulLeftCLM Ω ℝ ⊤ φ ψ)) fun x ↦ by
        simp [TestFunction.smulLeftCLM_apply_apply φ.contDiff],
    complexPairing_postcompCLM_ofRealCLM, Distribution.smulLeftCLM_apply_apply]

/-- The tempered distributional support of `u.cutoffTempered φ` is contained in `tsupport φ`
(hence is compact). -/
theorem dsupport_cutoffTempered_subset (φ : 𝓓(Ω, ℂ)) (u : 𝓓'(Ω, ℂ)) :
    dsupport (u.cutoffTempered φ) ⊆ tsupport φ := by
  have hvan : IsVanishingOn (u.cutoffTempered φ) (tsupport φ)ᶜ := by
    intro η hη
    rw [cutoffTempered_apply u φ (χ := 0) fun x ↦ ?_, map_zero]
    by_cases hx : x ∈ tsupport φ
    · have hxη : x ∉ tsupport η := fun h ↦ hη h hx
      simp [image_eq_zero_of_notMem_tsupport hxη]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h := (hvan.disjoint_dsupport (isClosed_tsupport (φ : E → ℂ)).isOpen_compl).subset_compl_left
  rwa [compl_compl] at h

/-- The complex-valued Dirac distribution at `x` on an open set `Ω ⊆ E`. -/
def complexDelta (Ω : Opens E) (x : E) : 𝓓'(Ω, ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.delta x : 𝓓'(Ω, ℝ))

/-- Definitional unfolding of `Distribution.complexDelta`. -/
theorem complexDelta_def (Ω : Opens E) (x : E) :
    complexDelta Ω x = Distribution.mapCLM Complex.ofRealCLM (Distribution.delta x : 𝓓'(Ω, ℝ)) :=
  rfl

@[simp, grind =]
theorem complexDelta_apply (Ω : Opens E) (x : E) (φ : 𝓓(Ω, ℝ)) :
    complexDelta Ω x φ = (φ x : ℂ) :=
  rfl

/-- Cutting off `complexDelta Ω x` by `φ ∈ 𝓓(Ω, ℂ)` produces `φ x • δ_x` in `𝓢'(E, ℂ)`. -/
@[simp]
theorem cutoffTempered_complexDelta (φ : 𝓓(Ω, ℂ)) (x : E) :
    (complexDelta Ω x).cutoffTempered φ = φ x • TemperedDistribution.delta x := by
  ext η
  rw [cutoffTempered_def, complexPairing_apply, complexDelta_apply, complexDelta_apply]
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (φ x * η x)]
  ring

end CutoffToTempered

end Distribution

/-! ### Section 2: Fourier-side $H^s$ characterization, compact support, and Dirac threshold -/

namespace TemperedDistribution

section FourierSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Fourier-side characterization of `H^s(E, F)`: there exists `G ∈ L²(E, F)` representing
`(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 u`. -/
def HasFourierSobolevRep (s : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∃ G : Lp F 2 (volume : Measure E),
    smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) = G

/-- Definitional unfolding of `TemperedDistribution.HasFourierSobolevRep`. -/
theorem hasFourierSobolevRep_def (s : ℝ) (u : 𝓢'(E, F)) :
    HasFourierSobolevRep s u ↔
      ∃ G : Lp F 2 (volume : Measure E),
        smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) = G :=
  Iff.rfl

/-- `MemSobolev s 2` is equivalent to `HasFourierSobolevRep s`. -/
@[grind =]
theorem memSobolev_iff_hasFourierSobolevRep {s : ℝ} {u : 𝓢'(E, F)} :
    u.MemSobolev s 2 ↔ HasFourierSobolevRep s u :=
  memSobolev_iff_exists_smulLeftCLM_fourier

/-- Pointwise-function characterization of `HasFourierSobolevRep`: `𝓕 u` is represented against
Schwartz functions by a locally `L²` function `g : E → F` whose weighted product
`ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ` belongs to `L²(E, F)`. -/
theorem hasFourierSobolevRep_iff_exists_fun {s : ℝ} {u : 𝓢'(E, F)} :
    HasFourierSobolevRep s u ↔
      ∃ g : E → F,
        (∀ K : Set E, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
        (∀ φ : 𝓢(E, ℂ), (𝓕 u) φ = ∫ ξ, φ ξ • g ξ) ∧
        MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume := by
  have hw_pos : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hw_neg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) • G ξ, ?_, ?_, ?_⟩
    · intro K hK
      have hwc : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
          Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne'
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hwc.continuousOn
      have hG_K : MemLp (G : E → F) 2 (volume.restrict K) := (Lp.memLp G).restrict K
      refine hG_K.of_le_mul (c := max 0 M)
        (hwc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable G).restrict)
        ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun ξ hξ ↦ ?_))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_right _ _)) (norm_nonneg _)
    · intro φ
      have hmul : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
        ext ξ
        rw [Pi.mul_apply, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
        simp [neg_div]
      have hFu : 𝓕 u = smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) G := by
        rw [← hG, smulLeftCLM_smulLeftCLM_apply hw_pos hw_neg, hmul, smulLeftCLM_const, one_smul]
      rw [hFu, Lp.smulLeftCLM_toTemperedDistribution_apply hw_neg]
      simp only [Complex.coe_smul]
    · refine (Lp.memLp G).ae_eq (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_smul, ← Real.rpow_add (by positivity)]
      simp [neg_div]
  · rintro ⟨g, -, hrep, hmem⟩
    refine ⟨hmem.toLp _, ?_⟩
    ext φ
    rw [smulLeftCLM_apply_apply, hrep, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul, mul_comm, mul_smul,
      Complex.coe_smul]

/-- The Fourier-side `H^s` norm of a tempered distribution `u`: equals `‖G‖_{L²}` when
`(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 u = G ∈ L²`, and `0` outside `H^s`. -/
def fourierSobolevNorm (s : ℝ) (u : 𝓢'(E, F)) : ℝ := by
  classical
  exact if h : HasFourierSobolevRep s u then ‖h.choose‖ else 0

/-- Definitional unfolding of `TemperedDistribution.fourierSobolevNorm`. -/
theorem fourierSobolevNorm_def (s : ℝ) (u : 𝓢'(E, F)) :
    fourierSobolevNorm s u =
      @dite ℝ (HasFourierSobolevRep s u) (Classical.propDecidable _)
        (fun h ↦ ‖h.choose‖) (fun _ ↦ 0) :=
  rfl

/-- `fourierSobolevNorm` is always nonnegative. -/
theorem fourierSobolevNorm_nonneg (s : ℝ) (u : 𝓢'(E, F)) : 0 ≤ fourierSobolevNorm s u := by
  classical
  unfold fourierSobolevNorm
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- Outside `H^s`, the totalized `fourierSobolevNorm` takes the default value `0`. -/
theorem fourierSobolevNorm_of_not_hasFourierSobolevRep {s : ℝ} {u : 𝓢'(E, F)}
    (hu : ¬ HasFourierSobolevRep s u) : fourierSobolevNorm s u = 0 := by
  classical
  simp [fourierSobolevNorm, hu]

/-- If `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 u = G ∈ L²`, then `fourierSobolevNorm s u = ‖G‖`. -/
theorem fourierSobolevNorm_eq_norm_of_smulLeftCLM_fourier_eq {s : ℝ} {u : 𝓢'(E, F)}
    {G : Lp F 2 (volume : Measure E)}
    (hG : smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) = G) :
    fourierSobolevNorm s u = ‖G‖ := by
  classical
  have h : HasFourierSobolevRep s u := ⟨G, hG⟩
  rw [fourierSobolevNorm, dite_eq_left h]
  congr 1
  exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := 2)) (by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [← h.choose_spec, hG])

/-- Bridge between `fourierSobolevNorm` and Mathlib's bundled `BesselPotentialSpace` norm. -/
theorem fourierSobolevNorm_eq_norm_toBesselPotentialSpace {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemSobolev s 2) :
    fourierSobolevNorm s u = ‖hu.toBesselPotentialSpace‖ := by
  obtain ⟨G, hG⟩ := memSobolev_iff_hasFourierSobolevRep.mp hu
  rw [fourierSobolevNorm_eq_norm_of_smulLeftCLM_fourier_eq hG]
  exact (BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq
    (u := hu.toBesselPotentialSpace) (by simpa only [MemSobolev.toBesselPotentialSpace_toDistr]
      using hG)).symm

/-- If `g` represents `𝓕 u` and `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ∈ L²`, then `fourierSobolevNorm s u`
equals the `L²` norm of `(1 + ‖ξ‖ ^ 2) ^ (s / 2) • g`. -/
theorem fourierSobolevNorm_eq_eLpNorm_of_fourier_eq {s : ℝ} {u : 𝓢'(E, F)} {g : E → F}
    (hrep : ∀ φ : 𝓢(E, ℂ), (𝓕 u) φ = ∫ ξ, φ ξ • g ξ)
    (hmem : MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume) :
    fourierSobolevNorm s u =
      (eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume).toReal := by
  have hw_pos : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hG : smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u) =
      hmem.toLp _ := by
    ext φ
    rw [smulLeftCLM_apply_apply, hrep, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul, mul_comm, mul_smul,
      Complex.coe_smul]
  rw [fourierSobolevNorm_eq_norm_of_smulLeftCLM_fourier_eq hG, Lp.norm_def,
    eLpNorm_congr_ae hmem.coeFn_toLp]

end FourierSobolev

section CompactSupportAndSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Compactly supported tempered distributions have finite Sobolev order.** Every `u ∈ 𝓢'(E, ℂ)`
with compact `dsupport u` belongs to `H^s(E, ℂ)` for some `s : ℝ`. -/
theorem exists_memSobolev_of_isCompact_dsupport {u : 𝓢'(E, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) :
    ∃ s : ℝ, u.MemSobolev s 2 := by
  have hK : IsCompact (Distribution.dsupport (toDistribution (⊤ : Opens E) u)) :=
    hu.of_isClosed_subset Distribution.isClosed_dsupport (dsupport_toDistribution_subset u)
  obtain ⟨χ, hχ1, -⟩ :=
    TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤) hK (subset_univ _)
  let χC : 𝓓((⊤ : Opens E), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ
  have hu_eq : u = (toDistribution (⊤ : Opens E) u).cutoffTempered χC := by
    apply toDistribution_injective (E := E) (F := ℂ)
    rw [Distribution.toDistribution_cutoffTempered_ofReal]
    ext φ
    rw [Distribution.smulLeftCLM_apply_apply]
    refine Distribution.map_eq_map_of_eventuallyEq (toDistribution (⊤ : Opens E) u) ?_
    filter_upwards [hχ1] with x hx
    simp [TestFunction.smulLeftCLM_apply_apply χ.contDiff, hx]
  rw [hu_eq]
  exact Distribution.exists_memSobolev_cutoffTempered (toDistribution (⊤ : Opens E) u) χC

/-- Fourier representation of the tempered Dirac distribution `delta x`. -/
private lemma fourier_delta_apply (x : E) (η : 𝓢(E, ℂ)) :
    𝓕 (delta x) η = ∫ ξ, η ξ * Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I) := by
  rw [fourier_apply, delta_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- `delta x ∈ H^s(E, ℂ)` whenever `2 * s < -dim E`. -/
theorem memSobolev_delta {s : ℝ} (hs : 2 * s < -(finrank ℝ E : ℝ)) (x : E) :
    (delta x : 𝓢'(E, ℂ)).MemSobolev s 2 := by
  let g : E → ℂ := fun ξ ↦ Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by fun_prop
  have hwt_cont : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').smul hg_cont
  rw [memSobolev_iff_hasFourierSobolevRep, hasFourierSobolevRep_iff_exists_fun]
  refine ⟨g, fun K hK ↦ ?_, fun η ↦ by simpa only [smul_eq_mul] using fourier_delta_apply x η, ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact (memLp_top_of_bound hg_cont.aestronglyMeasurable 1 (.of_forall fun ξ ↦ by
      dsimp only [g]
      rw [Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top
  · rw [memLp_two_iff_integrable_sq_norm hwt_cont.aestronglyMeasurable]
    have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := -2 * s)
      (by linarith)
    refine hint.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.rpow_div_two_sq (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    congr 1
    ring

/-- **Dirac delta Sobolev threshold.** On a nontrivial finite-dimensional real inner product space
`E`, `delta x ∈ H^s(E, ℂ)` if and only if `2 * s < -dim E`. -/
theorem memSobolev_delta_iff [Nontrivial E] (s : ℝ) (x : E) :
    (delta x : 𝓢'(E, ℂ)).MemSobolev s 2 ↔ 2 * s < -(finrank ℝ E : ℝ) := by
  refine ⟨fun hmem ↦ ?_, fun hs ↦ memSobolev_delta hs x⟩
  by_contra hnot
  push Not at hnot
  let g : E → ℂ := fun ξ ↦ Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by fun_prop
  have hwt_cont : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').smul hg_cont
  obtain ⟨G, hG⟩ := memSobolev_iff_hasFourierSobolevRep.mp hmem
  have hw_pos : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hae : (G : E → ℂ) =ᵐ[volume] fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq G hwt_cont.locallyIntegrable fun η ↦ ?_
    rw [← hG, smulLeftCLM_apply_apply, fourier_delta_apply]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul, smul_eq_mul, Complex.real_smul]
    ring
  have hL2 : MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume :=
    (Lp.memLp G).ae_eq hae
  have hint : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(-2 * s) / 2)) volume := by
    refine ((memLp_two_iff_integrable_sq_norm hwt_cont.aestronglyMeasurable).1 hL2).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.rpow_div_two_sq (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    congr 1
    ring
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  exact TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (V := E) volume
    (r := -2 * s) (by linarith) isOpen_univ (fun _ _ _ _ ↦ mem_univ _) (mem_univ ξ₀) hξ₀
    (integrableOn_univ.mpr hint)

end CompactSupportAndSmooth

end TemperedDistribution

/-! ### Section 3: Local Bessel-potential Sobolev spaces `Distribution.MemLocalSobolev` -/

namespace Distribution

section LocalSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A complex distribution `u ∈ 𝓓'(Ω, ℂ)` belongs to the **local Bessel-potential Sobolev space**
`H^s_{\mathrm{loc}}(Ω, ℂ)` if `φ • u`, extended by zero to a tempered distribution via
`Distribution.cutoffTempered`, belongs to `H^s(E, ℂ)` for every smooth compactly supported test
function `φ ∈ 𝓓(Ω, ℂ)`. -/
def MemLocalSobolev (Ω : Opens E) (s : ℝ) (u : 𝓓'(Ω, ℂ)) : Prop :=
  ∀ φ : 𝓓(Ω, ℂ), (u.cutoffTempered φ).MemSobolev s 2

/-- Unfolding characterization of `Distribution.MemLocalSobolev`. -/
@[grind =]
theorem memLocalSobolev_iff {Ω : Opens E} {s : ℝ} {u : 𝓓'(Ω, ℂ)} :
    MemLocalSobolev Ω s u ↔ ∀ φ : 𝓓(Ω, ℂ), (u.cutoffTempered φ).MemSobolev s 2 :=
  Iff.rfl

/-- `MemLocalSobolev Ω s u` holds if and only if the `H^s` singular support of `u` is empty. -/
theorem memLocalSobolev_iff_sobolevSingularSupport_eq_empty {Ω : Opens E} {s : ℝ}
    {u : 𝓓'(Ω, ℂ)} :
    MemLocalSobolev Ω s u ↔ u.sobolevSingularSupport s = ∅ :=
  sobolevSingularSupport_eq_empty_iff_forall_memSobolev_cutoffTempered.symm

/-- `MemLocalSobolev Ω s u` holds if and only if `u` is locally `H^s` at every point of `Ω`. -/
theorem memLocalSobolev_iff_forall_isLocallySobolevAt {Ω : Opens E} {s : ℝ} {u : 𝓓'(Ω, ℂ)} :
    MemLocalSobolev Ω s u ↔ ∀ x ∈ Ω, u.IsLocallySobolevAt s x := by
  rw [memLocalSobolev_iff_sobolevSingularSupport_eq_empty, Set.eq_empty_iff_forall_notMem]
  simp [mem_sobolevSingularSupport_iff]

/-- `MemLocalSobolev Ω s u` holds if and only if `φ • u ∈ H^s(E, ℂ)` for every real test function
`φ ∈ 𝓓(Ω, ℝ)`. -/
theorem memLocalSobolev_iff_forall_real {Ω : Opens E} {s : ℝ} {u : 𝓓'(Ω, ℂ)} :
    MemLocalSobolev Ω s u ↔
      ∀ φ : 𝓓(Ω, ℝ),
        (u.cutoffTempered (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)).MemSobolev
          s 2 := by
  constructor
  · intro hu φ
    exact hu (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
  · intro hu φ
    have hsplit : φ =
        TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) +
        Complex.I • TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ) := by
      ext x
      simp only [add_apply, smul_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
        Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hsplit, cutoffTempered_add_cutoff, cutoffTempered_smul_cutoff]
    exact (hu _).add ((hu _).smul Complex.I)

variable {Ω : Opens E}

/-- The zero distribution lies in `H^s_{\mathrm{loc}}(Ω, ℂ)` for every `s`. -/
@[simp]
theorem MemLocalSobolev.zero (Ω : Opens E) (s : ℝ) : MemLocalSobolev Ω s (0 : 𝓓'(Ω, ℂ)) :=
  fun φ ↦ by simpa only [cutoffTempered_zero] using TemperedDistribution.memSobolev_fun_zero E ℂ s 2

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under addition. -/
theorem MemLocalSobolev.add {s : ℝ} {u v : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u)
    (hv : MemLocalSobolev Ω s v) : MemLocalSobolev Ω s (u + v) :=
  fun φ ↦ by simpa only [cutoffTempered_add] using (hu φ).add (hv φ)

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under negation. -/
theorem MemLocalSobolev.neg {s : ℝ} {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s (-u) := fun φ ↦ by
  rw [← neg_one_smul ℂ u, cutoffTempered_smul]
  exact (hu φ).smul (-1)

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under subtraction. -/
theorem MemLocalSobolev.sub {s : ℝ} {u v : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u)
    (hv : MemLocalSobolev Ω s v) : MemLocalSobolev Ω s (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under complex scalar multiplication. -/
theorem MemLocalSobolev.smul {s : ℝ} (c : ℂ) {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s (c • u) :=
  fun φ ↦ by simpa only [cutoffTempered_smul] using (hu φ).smul c

/-- `H^s_{\mathrm{loc}}(Ω, ℂ)` is closed under finite sums. -/
theorem MemLocalSobolev.sum {ι : Type*} {t : Finset ι} {s : ℝ} {u : ι → 𝓓'(Ω, ℂ)}
    (hu : ∀ i ∈ t, MemLocalSobolev Ω s (u i)) : MemLocalSobolev Ω s (∑ i ∈ t, u i) :=
  fun φ ↦ by
    simpa only [cutoffTempered_sum] using TemperedDistribution.MemSobolev.sum fun i hi ↦ hu i hi φ

/-- Monotonicity in the Sobolev order: `H^s_{\mathrm{loc}}(Ω) ⊆ H^{s'}_{\mathrm{loc}}(Ω)` for
`s' ≤ s`. -/
theorem MemLocalSobolev.mono {s s' : ℝ} (h : s' ≤ s) {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s' u :=
  fun φ ↦ (hu φ).mono h

/-- Directional differentiation maps `H^s_{\mathrm{loc}}(Ω)` to `H^{s - 1}_{\mathrm{loc}}(Ω)`. -/
theorem MemLocalSobolev.lineDerivOp {s : ℝ} {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) (v : E) :
    MemLocalSobolev Ω (s - 1) (∂_{v} u) := fun φ ↦ by
  have h : (∂_{v} u).cutoffTempered φ =
      ∂_{v} (u.cutoffTempered φ) - u.cutoffTempered (∂_{v} φ) :=
    eq_sub_of_add_eq' (lineDerivOp_cutoffTempered u φ v).symm
  rw [h]
  exact (hu φ).lineDerivOp.sub ((hu (∂_{v} φ)).mono (by linarith))

/-- Multiplication by a globally smooth real function preserves `H^s_{\mathrm{loc}}(Ω)`. -/
theorem MemLocalSobolev.smulLeftCLM {s : ℝ} {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {u : 𝓓'(Ω, ℂ)} (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω s (Distribution.smulLeftCLM Ω ℂ ⊤ g u) := fun φ ↦ by
  rw [cutoffTempered_smulLeftCLM hg]
  exact hu (TestFunction.smulLeftCLM Ω ℂ ⊤ g φ)

/-- Every function smooth on `Ω` defines a distribution in `H^s_{\mathrm{loc}}(Ω)` for all `s`. -/
theorem MemLocalSobolev.ofFun_of_contDiffOn {f : E → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω)
    (s : ℝ) : MemLocalSobolev Ω s (Distribution.ofFun Ω f volume ⊤) :=
  memLocalSobolev_iff_sobolevSingularSupport_eq_empty.2
    (sobolevSingularSupport_ofFun_eq_empty s hf)

/-- Every globally smooth function defines a distribution in `H^s_{\mathrm{loc}}(Ω)` for all `s`. -/
theorem MemLocalSobolev.ofFun_of_contDiff {f : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℝ) :
    MemLocalSobolev Ω s (Distribution.ofFun Ω f volume ⊤) :=
  MemLocalSobolev.ofFun_of_contDiffOn hf.contDiffOn s

/-- Global Sobolev membership implies local Sobolev membership on every open set `Ω`. -/
theorem _root_.TemperedDistribution.MemSobolev.memLocalSobolev_toDistribution {s : ℝ}
    {u : 𝓢'(E, ℂ)} (hu : u.MemSobolev s 2) (Ω : Opens E) :
    MemLocalSobolev Ω s (TemperedDistribution.toDistribution Ω u) :=
  memLocalSobolev_iff_sobolevSingularSupport_eq_empty.2
    hu.sobolevSingularSupport_toDistribution_eq_empty

/-- **Partition-of-unity localization criterion for `H^s_{\mathrm{loc}}(Ω)`.** If every point
`x ∈ Ω` admits a cutoff `ψ ∈ 𝓓(Ω, ℂ)` with `ψ x ≠ 0` and `ψ • u ∈ H^s(E, ℂ)`, then
`u ∈ H^s_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem memLocalSobolev_of_forall_mem_exists_cutoff {s : ℝ} {u : 𝓓'(Ω, ℂ)}
    (h : ∀ x ∈ Ω, ∃ ψ : 𝓓(Ω, ℂ), ψ x ≠ 0 ∧ (u.cutoffTempered ψ).MemSobolev s 2) :
    MemLocalSobolev Ω s u :=
  memLocalSobolev_iff_forall_isLocallySobolevAt.2 fun x hx ↦
    isLocallySobolevAt_iff_exists_memSobolev_cutoffTempered.2 (h x hx)

/-- **Local Sobolev embedding `H^∞_{\mathrm{loc}}(Ω) ⊆ C^∞(Ω)`.** Every distribution lying in
`H^s_{\mathrm{loc}}(Ω, ℂ)` for all `s : ℝ` is represented by a function smooth on `Ω`. -/
theorem exists_contDiffOn_of_forall_memLocalSobolev {u : 𝓓'(Ω, ℂ)}
    (hu : ∀ s : ℝ, MemLocalSobolev Ω s u) :
    ∃ f : E → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧ u = Distribution.ofFun Ω f volume ⊤ := by
  refine singularSupport_eq_empty_iff.1 (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_)
  have hxΩ : x ∈ Ω := singularSupport_subset u hx
  obtain ⟨χ, V, hV, hxV, hV1, -⟩ :=
    TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω.isOpen.mem_nhds hxΩ) hxΩ
  obtain ⟨g, hg, hug⟩ :=
    TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev fun s ↦ hu s χ
  refine ((notMem_singularSupport_iff hxΩ).2 ⟨V, hV, hxV, g, hg.contDiffOn, fun φ hφ ↦ ?_⟩) hx
  let ψ : 𝓢(E, ℂ) := (TestFunction.toSchwartzMapCLM ℝ φ).postcompCLM Complex.ofRealCLM
  have hφχ (y : E) : TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ y = χ y * ψ y := by
    by_cases hy : y ∈ tsupport φ
    · simp [ψ, hV1 (hφ hy)]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hy]
  rw [← complexPairing_postcompCLM_ofRealCLM, ← cutoffTempered_apply u χ hφχ, hug]
  simp [ψ, Complex.real_smul]

/-- **Dirac delta local Sobolev membership.** For `2 * s < -dim E`, `complexDelta Ω x` lies in
`H^s_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem memLocalSobolev_delta {s : ℝ} (hs : 2 * s < -(finrank ℝ E : ℝ)) (x : E) :
    MemLocalSobolev Ω s (complexDelta Ω x) :=
  memLocalSobolev_iff_sobolevSingularSupport_eq_empty.2
    (sobolevSingularSupport_delta_eq_empty (by linarith) x)

/-- **Dirac delta local Sobolev non-membership.** On a nontrivial finite-dimensional real inner
product space `E`, for `x ∈ Ω` and `-(dim E) ≤ 2 * s` (in particular for `2 * s > -dim E`),
`complexDelta Ω x` does not belong to `H^s_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem not_memLocalSobolev_delta [Nontrivial E] {s : ℝ} (hs : -(finrank ℝ E : ℝ) ≤ 2 * s)
    {x : E} (hx : x ∈ Ω) : ¬ MemLocalSobolev Ω s (complexDelta Ω x) := by
  rw [memLocalSobolev_iff_sobolevSingularSupport_eq_empty, complexDelta_def,
    sobolevSingularSupport_delta (by linarith) hx]
  exact (Set.singleton_nonempty x).ne_empty

/-- Sharp characterization of local Sobolev regularity of `complexDelta Ω x` for `x ∈ Ω`. -/
theorem memLocalSobolev_delta_iff [Nontrivial E] {x : E} (hx : x ∈ Ω) (s : ℝ) :
    MemLocalSobolev Ω s (complexDelta Ω x) ↔ 2 * s < -(finrank ℝ E : ℝ) :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦ not_memLocalSobolev_delta hge hx h,
    fun h ↦ memLocalSobolev_delta h x⟩

end LocalSobolev

end Distribution


module

public import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth Local Multipliers, Singular Support Properties, and Surface Measure Examples

Smooth local complex multipliers on test functions `𝓓(Ω, F)` and complex distributions `𝓓'(Ω, ℂ)`
(generalizing `TauCeti`'s real-valued `smulLeftCLMOfContDiffOn`), singular support behavior under
conjugation, smooth local and global multipliers, and open restriction, plus zero-dimensional and
subspace surface measure examples built on
`TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport`.

## Main declarations

* `TestFunction.smulLeftOnCLM`, `Distribution.smulLeftOnCLM`: smooth local multipliers on test
  functions `𝓓(Ω, F)` (over a general normed `ℝ`-algebra `𝕜`) and complex distributions `𝓓'(Ω, ℂ)`.
* `Distribution.singularSupport_conj`, `Distribution.singularSupport_smulLeftOnCLM_subset`,
  `Distribution.singularSupport_smulLeftCLM_subset`,
  `Distribution.mem_singularSupport_smulLeftOnCLM_iff`,
  `Distribution.mem_singularSupport_smulLeftCLM_iff`, `Distribution.singularSupport_restrictCLM`:
  conjugation, smooth multiplier, and open restriction properties of singular support.
* `Distribution.singularSupport_eq_empty_of_subsingleton`,
  `Distribution.singularSupport_delta_of_subsingleton`,
  `Distribution.singularSupport_ofFun_one_map_subtype_top`,
  `Distribution.singularSupport_ofFun_one_map_subtype_of_ne_top`,
  `Distribution.waveFrontSet_nonempty_ofFun_one_map_subtype`,
  `Distribution.waveFrontSet_ssubset_singularSupport_prod_compl_zero_ofFun_one_map_subtype`:
  zero-dimensional and subspace surface measure singular support and wavefront examples.

## References

* Victor G. Zakharov, *Matrix method of polynomial solutions to constant coefficient PDE's*,
  arXiv:2111.07316 (2021) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open Complex Filter Function MeasureTheory Set TopologicalSpace TestFunction
open scoped Distributions Topology ContDiff CompactConvergenceCLM

namespace TestFunction
section SmoothMultiplierOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E}

/-- Multiplication `φ ↦ g • φ` on `𝓓(Ω, F)` by a function `g : E → 𝕜` smooth on `Ω`. -/
def smulLeftOnCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {g : E → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) : 𝓓(Ω, F) →L[𝕜] 𝓓(Ω, F) :=
  TestFunction.limitCLM 𝕜
    (fun φ ↦ ⟨fun x ↦ g x • φ x,
      ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] F →L[𝕜] F).bilinearRestrictScalars ℝ ℝ
        ).contDiff_of_tsupport_subset_right hg φ.contDiff.contDiffOn Ω.isOpen φ.tsupport_subset,
      φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩)
    (fun K hKΩ ↦
      let hcut := K.isCompact.exists_contDiff_cutoff Ω.isOpen hKΩ
      ofSupportedInCLM 𝕜 hKΩ ∘L ContDiffMapSupportedIn.bilinLeftCLM
        (ContinuousLinearMap.lsmul 𝕜 𝕜).flip (hg.contDiff_smul_of_tsupport_subset Ω.isOpen
          hcut.choose_spec.1.contDiffOn hcut.choose_spec.2.2.2.2))
    (fun K hKΩ f ↦ by
      ext x; change g x • f x = _
      simp only [ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM, coe_ofSupportedIn,
        ContDiffMapSupportedIn.bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply]
      by_cases hx : x ∈ K
      · rw [interior_subset ((K.isCompact.exists_contDiff_cutoff Ω.isOpen hKΩ).choose_spec.2.2.1
          hx), one_smul]
      · simp [f.zero_on_compl hx])

/-- Pointwise evaluation of `TestFunction.smulLeftOnCLM hg φ` at `x` equals `g x • φ x`. -/
@[simp, grind =] theorem smulLeftOnCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {g : E → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, F)) (x : E) :
    TestFunction.smulLeftOnCLM hg φ x = g x • φ x := by rfl
end SmoothMultiplierOn
end TestFunction

namespace Distribution
/-! ### Smooth Local Multipliers on Open Domains -/

section SmoothMultiplierOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E}

/-- Multiplication `T ↦ g T` of `T : 𝓓'(Ω, ℂ)` by `g : E → ℂ` smooth on `Ω`. -/
def smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) : 𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ) :=
  (TestFunction.smulLeftOnCLM (𝕜 := ℝ) (F := ℝ) (reCLM.contDiff.comp_contDiffOn hg)
    ).precompCompactConvergenceCLM ℂ +
  (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).postcompCompactConvergenceCLM _ ∘L
    (TestFunction.smulLeftOnCLM (𝕜 := ℝ) (F := ℝ) (imCLM.contDiff.comp_contDiffOn hg)
      ).precompCompactConvergenceCLM ℂ

/-- Complex pairing of `smulLeftOnCLM hg T` against `ψ` equals `T.complexPairing` on `g * ψ`. -/
theorem complexPairing_smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) (T : 𝓓'(Ω, ℂ))
    (ψ ψ' : 𝓓(Ω, ℂ)) (hψ' : ∀ x, ψ' x = g x * ψ x) :
    (smulLeftOnCLM hg T).complexPairing ψ = T.complexPairing ψ' := by
  rw [show ψ' = TestFunction.smulLeftOnCLM hg ψ by ext x; exact hψ' x]
  have hre : postcompCLM (𝕜 := ℝ) reCLM (TestFunction.smulLeftOnCLM hg ψ) =
      TestFunction.smulLeftOnCLM (reCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) reCLM ψ) -
      TestFunction.smulLeftOnCLM (imCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) imCLM ψ) := by
    ext x; exact mul_re (g x) (ψ x)
  have him : postcompCLM (𝕜 := ℝ) imCLM (TestFunction.smulLeftOnCLM hg ψ) =
      TestFunction.smulLeftOnCLM (reCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) imCLM ψ) +
      TestFunction.smulLeftOnCLM (imCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) reCLM ψ) := by
    ext x; exact mul_im (g x) (ψ x)
  have happ (φ : 𝓓(Ω, ℝ)) : smulLeftOnCLM hg T φ =
      T (TestFunction.smulLeftOnCLM (reCLM.contDiff.comp_contDiffOn hg) φ) +
        Complex.I * T (TestFunction.smulLeftOnCLM (imCLM.contDiff.comp_contDiffOn hg) φ) := rfl
  simp only [complexPairing_apply, happ, hre, him, map_sub, map_add]
  ring_nf; rw [Complex.I_sq]; ring

/-- Evaluation of `smulLeftOnCLM hg T` on a real test function `φ` via `T.complexPairing`. -/
theorem smulLeftOnCLM_def {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) (T : 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω, ℝ)) (ψ : 𝓓(Ω, ℂ)) (hψ : ∀ x, ψ x = g x * φ x) :
    smulLeftOnCLM hg T φ = T.complexPairing ψ := by
  rw [← complexPairing_postcompCLM_ofRealCLM (smulLeftOnCLM hg T) φ]
  exact complexPairing_smulLeftOnCLM hg T _ ψ hψ

/-- When `g : E → ℝ` is globally smooth, `smulLeftOnCLM` agrees with `Distribution.smulLeftCLM`. -/
theorem smulLeftOnCLM_ofReal_eq_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (T : 𝓓'(Ω, ℂ)) :
    smulLeftOnCLM ((ofRealCLM.contDiff.comp hg).contDiffOn) T = smulLeftCLM Ω ℂ ⊤ g T := by
  ext φ; rw [smulLeftOnCLM_def _ T φ
    (postcompCLM (𝕜 := ℝ) ofRealCLM (TestFunction.smulLeftCLM Ω ℝ ⊤ g φ))
      (fun _ ↦ by simp [TestFunction.smulLeftCLM_apply hg]),
    complexPairing_postcompCLM_ofRealCLM, smulLeftCLM_apply_apply]
end SmoothMultiplierOn

/-! ### Conjugation, Multiplier, and Restriction Properties of Singular Support -/

section SingularSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- Complex conjugation preserves the singular support. -/
@[simp] theorem singularSupport_conj (T : 𝓓'(Ω, ℂ)) :
    (mapCLM conjCLE.toContinuousLinearMap T).singularSupport = T.singularSupport :=
  (singularSupport_mapCLM_subset _ T).antisymm <| by
    simpa [mapCLM_conj_mapCLM_conj] using
      singularSupport_mapCLM_subset conjCLE.toContinuousLinearMap
        (mapCLM conjCLE.toContinuousLinearMap T)

/-- Multiplying `T` by `g` smooth on `Ω` restricts `singularSupport` to
`tsupport g ∩ T.singularSupport`. -/
theorem singularSupport_smulLeftOnCLM_subset (T : 𝓓'(Ω, ℂ)) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) :
    (smulLeftOnCLM hg T).singularSupport ⊆ tsupport g ∩ T.singularSupport := by
  intro x hx
  obtain ⟨hxΩ, hns⟩ := mem_singularSupport_iff.1 hx
  refine ⟨by_contra fun hxnot ↦ hns ⟨(Ω : Set E) \ tsupport g,
    Ω.isOpen.sdiff (isClosed_tsupport g), ⟨hxΩ, hxnot⟩, 0, contDiffOn_const, fun φ hφ ↦ ?_⟩,
    mem_singularSupport_iff.2 ⟨hxΩ, fun ⟨U, hUo, hxU, f, hf, hT⟩ ↦ ?_⟩⟩
  · have h0 : smulLeftOnCLM hg T φ = T.complexPairing 0 := smulLeftOnCLM_def hg T φ 0 fun y ↦ by
      by_cases hy : y ∈ tsupport φ <;>
        [simp [image_eq_zero_of_notMem_tsupport (hφ hy).2];
          simp [image_eq_zero_of_notMem_tsupport hy]]
    simp [h0]
  · let U' : Set E := U ∩ Ω
    have hU'o : IsOpen U' := hUo.inter Ω.isOpen
    have hf' : ContDiffOn ℝ ∞ f U' := hf.mono inter_subset_left
    refine hns ⟨U', hU'o, ⟨hxU, hxΩ⟩, fun y ↦ g y * f y,
      (hg.mono inter_subset_right).mul hf', fun φ hφ ↦ ?_⟩
    let ψ : 𝓓(Ω, ℂ) := TestFunction.smulLeftOnCLM hg (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
    have hψU : tsupport ψ ⊆ U' := (closure_mono (s := support (ψ : E → ℂ))
      (t := support (φ : E → ℝ)) fun y hy h0 ↦ hy (by simp [ψ, h0])).trans hφ
    rw [smulLeftOnCLM_def hg T φ ψ (fun _ ↦ rfl),
      complexPairing_eq_integral (hf'.continuousOn.locallyIntegrableOn hU'o.measurableSet)
        (fun η hη ↦ hT η (hη.trans inter_subset_left)) hψU]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp only [ψ, TestFunction.smulLeftOnCLM_apply, postcompCLM_apply, Function.comp_apply,
        ofRealCLM_apply, Complex.real_smul, smul_eq_mul]; ring)

/-- Multiplying by globally smooth `g : E → ℝ` restricts `singularSupport` to
`tsupport g ∩ T.singularSupport`. -/
theorem singularSupport_smulLeftCLM_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Distribution Ω F ⊤) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM Ω F ⊤ g T).singularSupport ⊆ tsupport g ∩ T.singularSupport := by
  intro x hx
  obtain ⟨hxΩ, hns⟩ := mem_singularSupport_iff.1 hx
  refine ⟨by_contra fun hxnot ↦ hns ⟨(tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl, hxnot,
    0, contDiffOn_const, fun φ hφ ↦ ?_⟩,
    mem_singularSupport_iff.2 ⟨hxΩ, fun ⟨U, hUo, hxU, f, hf, hT⟩ ↦ ?_⟩⟩
  · have h0 : TestFunction.smulLeftCLM Ω ℝ ⊤ g φ = 0 := by
      ext y; rw [TestFunction.smulLeftCLM_apply_apply hg, smul_eq_mul]
      by_cases hy : y ∈ tsupport φ
      · simp [image_eq_zero_of_notMem_tsupport (hφ hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [smulLeftCLM_apply_apply, h0, map_zero]; simp
  · refine hns ⟨U, hUo, hxU, fun y ↦ g y • f y, hg.contDiffOn.smul hf, fun φ hφ ↦ ?_⟩
    rw [smulLeftCLM_apply_apply,
      hT _ ((TestFunction.tsupport_smulLeftCLM_subset_right g φ).trans hφ)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [TestFunction.smulLeftCLM_apply_apply hg, smul_eq_mul, mul_comm, mul_smul])

/-- At a point where a smooth complex multiplier `g` does not vanish, `smulLeftOnCLM hg` preserves
membership in the singular support. -/
theorem mem_singularSupport_smulLeftOnCLM_iff {T : 𝓓'(Ω, ℂ)} {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {x : E} (hgx : g x ≠ 0) :
    x ∈ (smulLeftOnCLM hg T).singularSupport ↔ x ∈ T.singularSupport := by
  refine ⟨fun hx ↦ (singularSupport_smulLeftOnCLM_subset T hg hx).2, fun hx ↦ ?_⟩
  obtain ⟨hxΩ, hns⟩ := mem_singularSupport_iff.1 hx
  refine mem_singularSupport_iff.2 ⟨hxΩ, fun ⟨U, hUo, hxU, f, hf, hrep⟩ ↦ ?_⟩
  let V : Set E := (U ∩ Ω) ∩ g ⁻¹' ({0}ᶜ : Set ℂ)
  have hVo : IsOpen V :=
    (hg.continuousOn.mono inter_subset_right).isOpen_inter_preimage (hUo.inter Ω.isOpen)
      isOpen_compl_singleton
  have hVU : V ⊆ U := inter_subset_left.trans inter_subset_left
  have hVΩ : V ⊆ Ω := inter_subset_left.trans inter_subset_right
  have hg_inv : ContDiffOn ℝ ∞ (fun y ↦ (g y)⁻¹) V := (hg.mono hVΩ).inv fun _ hy ↦ hy.2
  refine hns ⟨V, hVo, ⟨⟨hxU, hxΩ⟩, hgx⟩, fun y ↦ (g y)⁻¹ * f y,
    hg_inv.mul (hf.mono hVU), fun φ hφV ↦ ?_⟩
  let V' : Opens E := ⟨V, hVo⟩
  let φV : 𝓓(V', ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
  let ψV : 𝓓(V', ℂ) :=
    TestFunction.smulLeftOnCLM hg_inv (postcompCLM (𝕜 := ℝ) ofRealCLM φV)
  let ψ : 𝓓(Ω, ℂ) :=
    ⟨ψV, ψV.contDiff, ψV.hasCompactSupport, ψV.tsupport_subset.trans hVΩ⟩
  have hmul (y : E) : (postcompCLM (𝕜 := ℝ) ofRealCLM φ) y = g y * ψ y := by
    by_cases hy : y ∈ V
    · simp [ψ, ψV, φV, mul_inv_cancel_left₀ hy.2]
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφV h)
      simp [ψ, ψV, φV, h0]
  rw [← complexPairing_postcompCLM_ofRealCLM T φ,
    ← complexPairing_smulLeftOnCLM hg T ψ _ hmul,
    complexPairing_eq_integral (hf.continuousOn.locallyIntegrableOn hUo.measurableSet)
      hrep (ψV.tsupport_subset.trans hVU)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change (g y)⁻¹ * (φ y : ℂ) * f y = (φ y : ℂ) * ((g y)⁻¹ * f y)
  ring

/-- At a point where a globally smooth real multiplier `g` does not vanish, `smulLeftCLM`
preserves membership in the singular support. -/
theorem mem_singularSupport_smulLeftCLM_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Distribution Ω F ⊤} {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {x : E} (hgx : g x ≠ 0) :
    x ∈ (smulLeftCLM Ω F ⊤ g T).singularSupport ↔ x ∈ T.singularSupport := by
  refine ⟨fun hx ↦ (singularSupport_smulLeftCLM_subset T hg hx).2, fun hx ↦ ?_⟩
  obtain ⟨hxΩ, hns⟩ := mem_singularSupport_iff.1 hx
  refine mem_singularSupport_iff.2 ⟨hxΩ, fun ⟨U, hUo, hxU, f, hf, hrep⟩ ↦ ?_⟩
  let V : Set E := (U ∩ Ω) ∩ g ⁻¹' ({0}ᶜ : Set ℝ)
  have hVo : IsOpen V :=
    (hg.continuous.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (hUo.inter Ω.isOpen) isOpen_compl_singleton
  have hVU : V ⊆ U := inter_subset_left.trans inter_subset_left
  have hVΩ : V ⊆ Ω := inter_subset_left.trans inter_subset_right
  have hg_inv : ContDiffOn ℝ ∞ (fun y ↦ (g y)⁻¹) V := hg.contDiffOn.inv fun _ hy ↦ hy.2
  refine hns ⟨V, hVo, ⟨⟨hxU, hxΩ⟩, hgx⟩, fun y ↦ (g y)⁻¹ • f y,
    hg_inv.smul (hf.mono hVU), fun φ hφV ↦ ?_⟩
  let V' : Opens E := ⟨V, hVo⟩
  let φV : 𝓓(V', ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
  let ψV : 𝓓(V', ℝ) := TestFunction.smulLeftCLMOfContDiffOn hg_inv φV
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨ψV, ψV.contDiff, ψV.hasCompactSupport, ψV.tsupport_subset.trans hVΩ⟩
  have hmul : TestFunction.smulLeftCLM Ω ℝ ⊤ g ψ = φ := by
    ext y; rw [TestFunction.smulLeftCLM_apply_apply hg]
    by_cases hy : y ∈ V
    · simp [ψ, ψV, φV, TestFunction.smulLeftCLMOfContDiffOn_apply, mul_inv_cancel_left₀ hy.2]
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφV h)
      simp [ψ, ψV, φV, TestFunction.smulLeftCLMOfContDiffOn_apply, h0]
  rw [show T φ = smulLeftCLM Ω F ⊤ g T ψ by rw [smulLeftCLM_apply_apply, hmul],
    hrep ψ (ψV.tsupport_subset.trans hVU)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only
    change ψV y • f y = φ y • ((g y)⁻¹ • f y)
    rw [TestFunction.smulLeftCLMOfContDiffOn_apply, smul_eq_mul, mul_comm, mul_smul]; rfl)

/-- Open restriction `T|_{Ω'}` for `Ω' ≤ Ω` satisfies `singsupp(T|_{Ω'}) = singsupp(T) ∩ Ω'`. -/
theorem singularSupport_restrictCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω' : Opens E} (h : Ω' ≤ Ω) (T : Distribution Ω F ⊤) :
    (restrictCLM T : Distribution Ω' F ⊤).singularSupport = T.singularSupport ∩ Ω' := by
  ext x; simp only [mem_singularSupport_iff, mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hxΩ', hns⟩
    refine ⟨⟨h hxΩ', fun ⟨U, hUo, hxU, f, hf, hT⟩ ↦ hns ⟨U ∩ Ω', hUo.inter Ω'.isOpen,
      ⟨hxU, hxΩ'⟩, f, hf.mono inter_subset_left, fun φ hφ ↦ ?_⟩⟩, hxΩ'⟩
    rw [restrictCLM_apply, hT _ ((closure_mono fun _ hy ↦ by simpa [h] using hy).trans
      (hφ.trans inter_subset_left))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [h])
  · rintro ⟨⟨_, hns⟩, hxΩ'⟩
    refine ⟨hxΩ', fun ⟨U, hUo, hxU, f, hf, hT⟩ ↦ hns ⟨U ∩ Ω', hUo.inter Ω'.isOpen,
      ⟨hxU, hxΩ'⟩, f, hf.mono inter_subset_left, fun φ hφ ↦ ?_⟩⟩
    let φ' : 𝓓(Ω', ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ.trans inter_subset_right⟩
    rw [show φ = (TestFunction.monoCLM ℝ φ' : 𝓓(Ω, ℝ)) by ext y; simp [φ', h],
      ← restrictCLM_apply, hT φ' (hφ.trans inter_subset_left)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [h])

/-! ### Examples: Zero-Dimensional Point Masses and Subspace Surface Measures -/

/-- On a subsingleton (zero-dimensional) space `E`, every distribution has empty singular
support. -/
theorem singularSupport_eq_empty_of_subsingleton [Subsingleton E] (T : 𝓓'(Ω, ℂ)) :
    T.singularSupport = ∅ := by
  rw [singularSupport_eq_empty_iff_waveFrontSet_eq_empty]
  exact eq_empty_iff_forall_notMem.2 fun ⟨_, ξ⟩ h ↦
    (mem_waveFrontSet_iff.1 h).2.1 (Subsingleton.elim ξ 0)

/-- On a subsingleton space `E`, the complex Dirac point mass at `x₀` has empty singular
support. -/
theorem singularSupport_delta_of_subsingleton [Subsingleton E] (x₀ : E) :
    (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))).singularSupport = ∅ :=
  singularSupport_eq_empty_of_subsingleton _

/-- The surface measure of the whole space `V = ⊤` has empty singular support. -/
theorem singularSupport_ofFun_one_map_subtype_top :
    (ofFun Ω (1 : E → ℂ)
      (volume.map ((↑) : (⊤ : Submodule ℝ E) → E)) ⊤).singularSupport = ∅ := by
  rw [← fst_image_waveFrontSet, waveFrontSet_ofFun_one_map_subtype]
  have h : (((⊤ : Submodule ℝ E)ᗮ : Submodule ℝ E) : Set E) \ {0} = ∅ := by
    simp [Submodule.top_orthogonal_eq_bot]
  rw [h, prod_empty, image_empty]

/-- For a proper subspace `V ≠ ⊤`, the surface measure along `V` has singular support
`Ω ∩ V`. -/
theorem singularSupport_ofFun_one_map_subtype_of_ne_top {V : Submodule ℝ E} (hV : V ≠ ⊤) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).singularSupport =
      (Ω : Set E) ∩ V := by
  rw [← fst_image_waveFrontSet, waveFrontSet_ofFun_one_map_subtype]
  have hbot : Vᗮ ≠ ⊥ := fun h ↦ hV <| by
    rw [← V.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top]
  obtain ⟨ξ, hξV, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  ext x
  simp only [mem_image, mem_prod, mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, mem_singleton_iff,
    Prod.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨ξ, hx, hξV, hξ0⟩⟩

/-- For a proper subspace `V ≠ ⊤` meeting `Ω`, the wave front set of the surface measure along
`V` is nonempty. -/
theorem waveFrontSet_nonempty_ofFun_one_map_subtype {V : Submodule ℝ E} (hV : V ≠ ⊤)
    (hΩV : ((Ω : Set E) ∩ V).Nonempty) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).waveFrontSet.Nonempty := by
  rw [waveFrontSet_ofFun_one_map_subtype]
  have hbot : Vᗮ ≠ ⊥ := fun h ↦ hV <| by
    rw [← V.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top]
  obtain ⟨x, hx⟩ := hΩV
  obtain ⟨ξ, hξV, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨(x, ξ), hx, hξV, hξ0⟩

/-- For a nontrivial proper subspace `V` meeting `Ω`, the wave front set of the surface measure
along `V` is a proper subset of `singsupp ×ˢ {0}ᶜ`. -/
theorem waveFrontSet_ssubset_singularSupport_prod_compl_zero_ofFun_one_map_subtype
    {V : Submodule ℝ E} (hV_pos : 0 < Module.finrank ℝ V) (hV_top : V ≠ ⊤)
    (hΩV : ((Ω : Set E) ∩ V).Nonempty) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).waveFrontSet ⊂
      (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).singularSupport ×ˢ
        ({0}ᶜ : Set E) := by
  rw [waveFrontSet_ofFun_one_map_subtype, singularSupport_ofFun_one_map_subtype_of_ne_top hV_top]
  refine ⟨prod_mono subset_rfl fun _ h ↦ h.2, fun hsub ↦ ?_⟩
  obtain ⟨x, hx⟩ := hΩV
  have hV_ne_bot : V ≠ ⊥ := fun h ↦ by subst h; simp at hV_pos
  obtain ⟨ξ, hξV, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
  have hmem : (x, ξ) ∈ ((Ω : Set E) ∩ V) ×ˢ ((Vᗮ : Set E) \ {0}) := hsub ⟨hx, hξ0⟩
  exact hξ0 (inner_self_eq_zero.1 (hmem.2.1 ξ hξV))
end SingularSupport
end Distribution

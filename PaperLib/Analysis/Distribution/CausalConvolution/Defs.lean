module

public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TestFunction.Translation

import TauCeti.Analysis.Distribution.Support

/-!
# Carrier, Linear Structure, and Regular Embeddings of $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$

This module defines Laurent Schwartz's space $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$
(`Distribution.LeftSupported`) of complex-valued classical distributions on $\mathbb{R}$ with
left-bounded distributional support, together with its real and complex module structures, Dirac
point masses $\delta_c$, translation operators $S_\tau$, canonical embeddings of left-supported
locally integrable functions and smooth compactly supported test functions, and the causal support
and local integrability properties of whole-line Lebesgue convolution on left-supported functions.

## Main declarations

* `TestFunction.translateCLM`: continuous `ℝ`-linear translation `φ ↦ (x ↦ φ (x - h))` on
  `𝓓((⊤ : Opens ℝ), ℝ)`.
* `Distribution.dsupport_ofFun_subset_Ici_iff`: for locally integrable `f : ℝ → ℂ`,
  `dsupport (ofFun ⊤ f volume ⊤) ⊆ Ici a ↔ f =ᵐ[volume.restrict (Iio a)] 0`.
* `Distribution.LeftSupported`: Schwartz's space $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ of
  complex-valued distributions on `ℝ` with left-bounded support, equipped with `AddCommGroup`,
  `Module ℝ`, `Module ℂ`, `IsScalarTower ℝ ℂ`, `SMulCommClass ℝ ℂ`, `One`, and `Nontrivial`
  instances, plus the `ℂ`-linear inclusion `Distribution.LeftSupported.toDistributionLM`.
* `Distribution.LeftSupported.delta`, `Distribution.LeftSupported.shift`: Dirac point masses
  `delta c` (with `1 = delta 0`) and `ℂ`-linear translation operators `shift τ` satisfying
  `shift_zero`, `shift_add`, and `shift_delta`.
* `Distribution.LeftSupported.ofLocallyIntegrable`, `Distribution.LeftSupported.ofTestFunction`:
  canonical embeddings of left-supported locally integrable functions `f : ℝ → ℂ` and real test
  functions `ρ : 𝓓((⊤ : Opens ℝ), ℝ)`, with almost-everywhere congruence, injectivity
  (`ofLocallyIntegrable_eq_zero_iff`), linearity, and shift compatibility
  (`shift_ofLocallyIntegrable`).
* `Distribution.ae_eq_zero_convolution_of_ae_eq_zero_Iio`,
  `Distribution.locallyIntegrable_convolution_of_ae_eq_zero_Iio`: causal support propagation to
  `Iio (a + b)` and local integrability for whole-line convolutions of left-supported locally
  integrable functions.

## References

* Ceren Özden, Arran Fernandez, *Unique axiomatisation of fractional integral operators on the
  real line*, arXiv:2608.00021 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactConvergenceCLM ContDiff Convolution Distributions Topology

/-! ### Continuous linear translation of real test functions on `ℝ` -/

namespace TestFunction

/-- Continuous `ℝ`-linear translation `φ ↦ (x ↦ φ (x - h))` on `𝓓((⊤ : Opens ℝ), ℝ)`. -/
def translateCLM (h : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
  let toFun : 𝓓((⊤ : Opens ℝ), ℝ) → 𝓓((⊤ : Opens ℝ), ℝ) :=
    fun φ ↦ TauCeti.translateTestFunction (h := h) (mapsTo_univ _ _) φ
  TestFunction.limitCLM ℝ toFun
    (fun K _ ↦
      let K' : Compacts ℝ := ⟨(· + h) '' (K : Set ℝ), K.isCompact.image (continuous_add_const h)⟩
      let hK' : (K' : Set ℝ) ⊆ ((⊤ : Opens ℝ) : Set ℝ) := subset_univ _
      let P : 𝓓^{⊤}_{K}(ℝ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K'}(ℝ, ℝ) :=
        { toFun f := ⟨fun x ↦ f (x - h), f.contDiff.comp (contDiff_id.sub contDiff_const),
            fun x hx ↦ f.zero_on_compl fun hmem ↦ hx ⟨x - h, hmem, sub_add_cancel x h⟩⟩
          map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
          map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
      let PCLM : 𝓓^{⊤}_{K}(ℝ, ℝ) →L[ℝ] 𝓓^{⊤}_{K'}(ℝ, ℝ) :=
        { toLinearMap := P
          cont := by
            refine WithSeminorms.continuous_of_isBounded
              (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K)
              (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K') P (.of_real fun i ↦ ?_)
            refine ⟨{i}, 1, fun f ↦ ?_⟩
            rw [Finset.sup_singleton, one_mul]
            refine ((P f).seminorm_le_iff ℝ (apply_nonneg _ _) i).2 fun hi x _ ↦ ?_
            have hderiv : iteratedFDeriv ℝ i (P f : ℝ → ℝ) x =
                iteratedFDeriv ℝ i (f : ℝ → ℝ) (x - h) :=
              iteratedFDeriv_comp_sub (f := (f : ℝ → ℝ)) i h x
            rw [hderiv]
            exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ hi }
      (ofSupportedInCLM ℝ hK').comp PCLM)
    (fun K _ f ↦ by
      ext x
      change TauCeti.translateTestFunction (h := h) (mapsTo_univ _ _)
          (ofSupportedIn (subset_univ _) f) x =
        ofSupportedIn (subset_univ _) _ x
      rw [TauCeti.translateTestFunction_apply]
      rfl)

/-- Definitional characterization of `TestFunction.translateCLM` on test functions. -/
theorem translateCLM_def (h : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    translateCLM h φ = TauCeti.translateTestFunction (h := h) (mapsTo_univ _ _) φ := by
  ext x
  change TauCeti.translateTestFunction (h := h) (mapsTo_univ _ _) φ x = _
  rfl

@[simp, grind =]
theorem translateCLM_apply (h : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    translateCLM h φ x = φ (x - h) := by
  rw [translateCLM_def, TauCeti.translateTestFunction_apply]

@[simp]
theorem translateCLM_zero (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : translateCLM 0 φ = φ := by
  ext x; simp

/-- Translation of test functions is additive in the shift parameter. -/
theorem translateCLM_add (h₁ h₂ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    translateCLM (h₁ + h₂) φ = translateCLM h₁ (translateCLM h₂ φ) := by
  ext x
  simp only [translateCLM_apply]
  congr 1
  ring

end TestFunction

namespace Distribution

/-! ### Support characterization of regular distributions on `ℝ` -/

/-- For a locally integrable function `f : ℝ → ℂ`, the regular distribution `ofFun ⊤ f volume ⊤`
has distributional support contained in `Ici a` if and only if `f` vanishes almost everywhere on
`Iio a`. -/
theorem dsupport_ofFun_subset_Ici_iff {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) (a : ℝ) :
    dsupport (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) ⊆ Ici a ↔
      f =ᵐ[volume.restrict (Iio a)] 0 := by
  rw [← compl_Iio, subset_compl_iff_disjoint_left,
    ← isVanishingOn_iff_disjoint_dsupport _ isOpen_Iio]
  have hfu : LocallyIntegrableOn f ((⊤ : Opens ℝ) : Set ℝ) volume := hf.locallyIntegrableOn univ
  constructor
  · intro hvan
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
    refine isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn (Iio a)) fun g hg hgc hgsupp ↦ ?_
    let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg, hgc, subset_univ _⟩
    have h0 : Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ φ = 0 := hvan φ hgsupp
    rwa [Distribution.ofFun_apply hfu] at h0
  · intro hzero φ hφ
    rw [Distribution.ofFun_apply hfu]
    have hcompl0 : ∀ x ∉ Iio a, φ x • f x = 0 := fun x hx ↦ by
      have hx' : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ hx (hφ hm)
      simp [image_eq_zero_of_notMem_tsupport hx']
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hzero] with x hx
    simp [hx]

/-!
### Carrier, linear structure, shift, and embeddings of $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$
-/

/-- Schwartz's space $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ of complex-valued classical
distributions on `ℝ` whose distributional support is bounded on the left. -/
structure LeftSupported where
  /-- The underlying classical complex-valued distribution on `ℝ`. -/
  toDistribution : 𝓓'((⊤ : Opens ℝ), ℂ)
  /-- Existence of a left bound `a : ℝ` such that `dsupport toDistribution ⊆ Ici a`. -/
  exists_dsupport_subset_Ici : ∃ a : ℝ, dsupport toDistribution ⊆ Ici a

namespace LeftSupported

/-- Elements of `LeftSupported` act directly on real test functions
`𝓓((⊤ : Opens ℝ), ℝ)`. -/
instance instFunLike : FunLike LeftSupported 𝓓((⊤ : Opens ℝ), ℝ) ℂ where
  coe T := ⇑T.toDistribution
  coe_injective T S h := by
    cases T
    cases S
    congr
    exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_mk (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (h : ∃ a : ℝ, dsupport T ⊆ Ici a) :
    ⇑(mk T h) = ⇑T := rfl

@[simp, grind =]
theorem toDistribution_apply (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    T.toDistribution φ = T φ := rfl

/-- The forgetful map `LeftSupported.toDistribution` is injective. -/
theorem toDistribution_injective : Injective toDistribution := fun T S h ↦ by
  cases T; cases S; cases h; rfl

@[ext]
theorem ext {T S : LeftSupported} (h : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), T φ = S φ) : T = S :=
  DFunLike.ext T S h

/-- The zero distribution has empty support, hence belongs to `LeftSupported`. -/
instance instZero : Zero LeftSupported where
  zero :=
    ⟨0, 0, by
      rw [(dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl]
      exact empty_subset _⟩

@[simp, grind =]
theorem toDistribution_zero : (0 : LeftSupported).toDistribution = 0 := rfl

@[simp, grind =]
theorem zero_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (0 : LeftSupported) φ = 0 := rfl

/-- Pointwise addition of left-supported distributions. -/
instance instAdd : Add LeftSupported where
  add T S :=
    ⟨T.toDistribution + S.toDistribution, by
      obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
      obtain ⟨b, hb⟩ := S.exists_dsupport_subset_Ici
      refine ⟨min a b, (dsupport_add_subset ⇑T.toDistribution ⇑S.toDistribution).trans ?_⟩
      exact union_subset (ha.trans (Ici_subset_Ici.mpr (min_le_left a b)))
        (hb.trans (Ici_subset_Ici.mpr (min_le_right a b)))⟩

@[simp, grind =]
theorem toDistribution_add (T S : LeftSupported) :
    (T + S).toDistribution = T.toDistribution + S.toDistribution := rfl

@[simp, grind =]
theorem add_apply (T S : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (T + S) φ = T φ + S φ := rfl

/-- Negation of a left-supported distribution. -/
instance instNeg : Neg LeftSupported where
  neg T :=
    ⟨-T.toDistribution, by
      obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
      refine ⟨a, (dsupport_subset_dsupport fun s _ hvan φ hφ ↦ ?_).trans ha⟩
      simp [hvan φ hφ]⟩

@[simp, grind =]
theorem toDistribution_neg (T : LeftSupported) :
    (-T).toDistribution = -T.toDistribution := rfl

@[simp, grind =]
theorem neg_apply (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (-T) φ = -T φ := rfl

/-- Subtraction of left-supported distributions. -/
instance instSub : Sub LeftSupported where
  sub T S := T + -S

@[simp, grind =]
theorem toDistribution_sub (T S : LeftSupported) :
    (T - S).toDistribution = T.toDistribution - S.toDistribution :=
  sub_eq_add_neg _ _ |>.symm

@[simp, grind =]
theorem sub_apply (T S : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (T - S) φ = T φ - S φ :=
  sub_eq_add_neg _ _ |>.symm

/-- Natural-number scalar multiplication on `LeftSupported`. -/
instance instSMulNat : SMul ℕ LeftSupported where
  smul n T := ⟨n • T.toDistribution,
    let ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
    ⟨a, (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by simp [hvan φ hφ]).trans ha⟩⟩

/-- Integer scalar multiplication on `LeftSupported`. -/
instance instSMulInt : SMul ℤ LeftSupported where
  smul n T := ⟨n • T.toDistribution,
    let ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
    ⟨a, (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by simp [hvan φ hφ]).trans ha⟩⟩

/-- Real scalar multiplication on `LeftSupported`. -/
instance instSMulReal : SMul ℝ LeftSupported where
  smul r T := ⟨r • T.toDistribution,
    let ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
    ⟨a, (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by simp [hvan φ hφ]).trans ha⟩⟩

/-- Complex scalar multiplication on `LeftSupported`. -/
instance instSMulComplex : SMul ℂ LeftSupported where
  smul c T := ⟨c • T.toDistribution,
    let ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
    ⟨a, (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by simp [hvan φ hφ]).trans ha⟩⟩

@[simp, grind =]
theorem toDistribution_smul_real (r : ℝ) (T : LeftSupported) :
    (r • T).toDistribution = r • T.toDistribution := rfl

@[simp, grind =]
theorem toDistribution_smul (c : ℂ) (T : LeftSupported) :
    (c • T).toDistribution = c • T.toDistribution := rfl

@[simp, grind =]
theorem smul_real_apply (r : ℝ) (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (r • T) φ = r • T φ := rfl

@[simp, grind =]
theorem smul_apply (c : ℂ) (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (c • T) φ = c * T φ := rfl

/-- Additive commutative group structure on `LeftSupported`. -/
instance instAddCommGroup : AddCommGroup LeftSupported :=
  toDistribution_injective.addCommGroup toDistribution rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ sub_eq_add_neg _ _ |>.symm) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `LeftSupported`. -/
instance instModuleReal : Module ℝ LeftSupported :=
  toDistribution_injective.module ℝ
    { toFun := toDistribution, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Complex module structure on `LeftSupported`. -/
instance instModuleComplex : Module ℂ LeftSupported :=
  toDistribution_injective.module ℂ
    { toFun := toDistribution, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Compatibility of `ℝ`- and `ℂ`-scalar multiplication on `LeftSupported`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ LeftSupported where
  smul_assoc r c T := by ext φ; simp [Complex.real_smul, mul_assoc]

/-- Commutativity of `ℝ`- and `ℂ`-scalar actions on `LeftSupported`. -/
instance instSMulCommClass : SMulCommClass ℝ ℂ LeftSupported where
  smul_comm r c T := by ext φ; simp [Complex.real_smul, mul_left_comm]

/-- Canonical `ℂ`-linear inclusion of `LeftSupported` into `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
def toDistributionLM : LeftSupported →ₗ[ℂ] 𝓓'((⊤ : Opens ℝ), ℂ) where
  toFun := toDistribution
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `LeftSupported.toDistributionLM`. -/
theorem toDistributionLM_def : ⇑toDistributionLM = toDistribution := by rfl

@[simp, grind =]
theorem toDistributionLM_apply (T : LeftSupported) : toDistributionLM T = T.toDistribution := by
  rfl

/-! ### Dirac point masses and multiplicative identity -/

/-- The complex-valued Dirac point mass $\delta_c \in \mathcal{D}'_+(\mathbb{R}, \mathbb{C})$
concentrated at `c : ℝ`. -/
def delta (c : ℝ) : LeftSupported where
  toDistribution := Distribution.mapCLM Complex.ofRealCLM (Distribution.delta c)
  exists_dsupport_subset_Ici := by
    refine ⟨c, ?_⟩
    have hsub : dsupport (Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta c : 𝓓'((⊤ : Opens ℝ), ℝ))) ⊆ {c} :=
      dsupport_apply_apply_subset Complex.ofRealCLM.toAddMonoidHom
    exact hsub.trans (singleton_subset_iff.mpr self_mem_Ici)

/-- Definitional characterization of `LeftSupported.delta`. -/
theorem delta_def (c : ℝ) :
    (delta c).toDistribution = Distribution.mapCLM Complex.ofRealCLM (Distribution.delta c) := by
  rfl

@[simp, grind =]
theorem delta_apply (c : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : delta c φ = (φ c : ℂ) := by rfl

/-- The distributional support of `delta c` is the singleton `{c}`. -/
@[simp]
theorem dsupport_delta (c : ℝ) : dsupport (delta c).toDistribution = {c} := by
  apply subset_antisymm
  · exact dsupport_apply_apply_subset Complex.ofRealCLM.toAddMonoidHom
  · rw [singleton_subset_iff, mem_dsupport_iff_forall_exists_ne]
    intro s hcs hs
    obtain ⟨u, hus, huc, hud, -, hu1⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hs.mem_nhds hcs)
    exact ⟨⟨u, hud, huc, subset_univ _⟩, hus, by simp [hu1]⟩

/-- The multiplicative identity of `LeftSupported` is the Dirac mass `delta 0` at the origin. -/
instance instOne : One LeftSupported where
  one := delta 0

/-- Definitional unfolding of `(1 : LeftSupported)`. -/
theorem one_def : (1 : LeftSupported) = delta 0 := rfl

@[simp, grind =]
theorem one_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (1 : LeftSupported) φ = (φ 0 : ℂ) := by rfl

/-- Underlying distribution of `(1 : LeftSupported)`. -/
theorem toDistribution_one : (1 : LeftSupported).toDistribution = (delta 0).toDistribution := rfl

/-- The identity distribution `1 = delta 0` in `LeftSupported` is nonzero. -/
theorem one_ne_zero : (1 : LeftSupported) ≠ 0 := by
  intro h
  obtain ⟨u, -, huc, hud, -, hu1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_univ.mem_nhds (mem_univ (0 : ℝ)))
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨u, hud, huc, subset_univ _⟩
  have h1 : (1 : LeftSupported) φ = (0 : LeftSupported) φ := congrArg (fun T ↦ T φ) h
  simp [φ, hu1] at h1

/-- `LeftSupported` is nontrivial. -/
instance instNontrivial : Nontrivial LeftSupported := ⟨⟨1, 0, one_ne_zero⟩⟩

/-! ### Translation / shift operator on `LeftSupported` -/

private theorem dsupport_precomp_translateCLM_subset {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {a : ℝ}
    (hT : dsupport T ⊆ Ici a) (τ : ℝ) :
    dsupport ((TestFunction.translateCLM (-τ)).precompCompactConvergenceCLM ℂ T) ⊆ Ici (a + τ) := by
  rw [← compl_Iio, subset_compl_iff_disjoint_left,
    ← isVanishingOn_iff_disjoint_dsupport _ isOpen_Iio]
  intro φ hφ
  change T (TestFunction.translateCLM (-τ) φ) = 0
  refine map_eq_zero_of_disjoint_dsupport T ?_
  refine Disjoint.mono_right hT (disjoint_left.mpr fun x hx hxa ↦ ?_)
  have hx' : x + τ ∈ tsupport (φ : ℝ → ℝ) := by
    have hfun : (TestFunction.translateCLM (-τ) φ : ℝ → ℝ) = fun y ↦ φ (y - -τ) :=
      funext fun y ↦ TestFunction.translateCLM_apply (-τ) φ y
    rw [hfun, TauCeti.tsupport_comp_sub_right] at hx
    simpa [sub_neg_eq_add] using hx
  have hlt : x + τ < a + τ := hφ hx'
  linarith [mem_Ici.mp hxa]

/-- The `ℂ`-linear translation operator $S_\tau$ on `LeftSupported` acting by
`(shift τ T) φ = T (x ↦ φ (x + τ))`, corresponding on functions to `f ↦ (x ↦ f (x - τ))`. -/
def shift (τ : ℝ) : LeftSupported →ₗ[ℂ] LeftSupported where
  toFun T :=
    { toDistribution := (TestFunction.translateCLM (-τ)).precompCompactConvergenceCLM ℂ
        T.toDistribution
      exists_dsupport_subset_Ici :=
        let ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
        ⟨a + τ, dsupport_precomp_translateCLM_subset ha τ⟩ }
  map_add' _ _ := by ext φ; rfl
  map_smul' _ _ := by ext φ; rfl

/-- Definitional characterization of `LeftSupported.shift` on underlying distributions. -/
theorem shift_def (τ : ℝ) (T : LeftSupported) :
    (shift τ T).toDistribution =
      (TestFunction.translateCLM (-τ)).precompCompactConvergenceCLM ℂ T.toDistribution := by rfl

@[simp, grind =]
theorem shift_apply (τ : ℝ) (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    shift τ T φ = T (TauCeti.translateTestFunction (h := -τ) (mapsTo_univ _ _) φ) := by
  change T (TestFunction.translateCLM (-τ) φ) = _
  rw [TestFunction.translateCLM_def]

/-- Evaluation of `shift τ T` via `TestFunction.translateCLM (-τ)`. -/
theorem shift_apply_eq_translateCLM (τ : ℝ) (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    shift τ T φ = T (TestFunction.translateCLM (-τ) φ) := by rfl

/-- If `dsupport T.toDistribution ⊆ Ici a`, then
`dsupport (shift τ T).toDistribution ⊆ Ici (a + τ)`. -/
theorem dsupport_shift_subset_Ici {T : LeftSupported} {a : ℝ}
    (hT : dsupport T.toDistribution ⊆ Ici a) (τ : ℝ) :
    dsupport (shift τ T).toDistribution ⊆ Ici (a + τ) :=
  dsupport_precomp_translateCLM_subset hT τ

@[simp]
theorem shift_zero (T : LeftSupported) : shift 0 T = T := by
  apply ext
  intro φ
  rw [shift_apply_eq_translateCLM, neg_zero, TestFunction.translateCLM_zero]

/-- Composition law `shift (τ₁ + τ₂) T = shift τ₁ (shift τ₂ T)` for shifts on `LeftSupported`. -/
theorem shift_add (τ₁ τ₂ : ℝ) (T : LeftSupported) :
    shift (τ₁ + τ₂) T = shift τ₁ (shift τ₂ T) := by
  apply ext
  intro φ
  simp only [shift_apply_eq_translateCLM]
  congr 1
  simpa [neg_add, add_comm] using TestFunction.translateCLM_add (-τ₂) (-τ₁) φ

@[simp]
theorem shift_delta (τ c : ℝ) : shift τ (delta c) = delta (c + τ) := by
  apply ext
  intro φ
  simp [sub_neg_eq_add]

/-! ### Regular left-supported distributions and test-function embeddings -/

/-- Canonical embedding of a locally integrable complex-valued function `f : ℝ → ℂ` vanishing
almost everywhere below some point `a : ℝ` into `LeftSupported`. -/
def ofLocallyIntegrable (f : ℝ → ℂ) (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) : LeftSupported where
  toDistribution := Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤
  exists_dsupport_subset_Ici :=
    let ⟨a, ha'⟩ := ha
    ⟨a, (dsupport_ofFun_subset_Ici_iff hf a).mpr ha'⟩

/-- Definitional unfolding of `LeftSupported.ofLocallyIntegrable`. -/
theorem ofLocallyIntegrable_def (f : ℝ → ℂ) (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) :
    (ofLocallyIntegrable f hf ha).toDistribution = Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ := by
  rfl

@[simp, grind =]
theorem ofLocallyIntegrable_apply (f : ℝ → ℂ) (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ofLocallyIntegrable f hf ha φ = ∫ x, (φ x : ℂ) * f x := by
  change Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ φ = ∫ x, (φ x : ℂ) * f x
  rw [Distribution.ofFun_apply (hf.locallyIntegrableOn univ)]
  simp [Complex.real_smul]

/-- Evaluation of `ofLocallyIntegrable` written via real scalar multiplication `φ x • f x`. -/
theorem ofLocallyIntegrable_apply_smul (f : ℝ → ℂ) (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ofLocallyIntegrable f hf ha φ = ∫ x, φ x • f x :=
  Distribution.ofFun_apply (hf.locallyIntegrableOn univ)

/-- Support bound for `ofLocallyIntegrable` from an explicit `Iio a` vanishing witness. -/
theorem dsupport_ofLocallyIntegrable_subset_Ici {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) {a₀ : ℝ}
    (ha₀ : f =ᵐ[volume.restrict (Iio a₀)] 0) :
    dsupport (ofLocallyIntegrable f hf ha).toDistribution ⊆ Ici a₀ :=
  (dsupport_ofFun_subset_Ici_iff hf a₀).mpr ha₀

/-- Two almost-everywhere equal locally integrable functions define the same element of
`LeftSupported`. -/
theorem ofLocallyIntegrable_congr_ae {f g : ℝ → ℂ} {hf : LocallyIntegrable f volume}
    {hg : LocallyIntegrable g volume} {haf : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0}
    {hag : ∃ a : ℝ, g =ᵐ[volume.restrict (Iio a)] 0} (hfg : f =ᵐ[volume] g) :
    ofLocallyIntegrable f hf haf = ofLocallyIntegrable g hg hag := by
  apply toDistribution_injective
  exact Distribution.ofFun_congr_ae (by simpa using hfg)

/-- A regular left-supported distribution vanishes if and only if its density vanishes almost
everywhere with respect to Lebesgue measure. -/
@[simp, grind =]
theorem ofLocallyIntegrable_eq_zero_iff (f : ℝ → ℂ) (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) :
    ofLocallyIntegrable f hf ha = 0 ↔ f =ᵐ[volume] 0 := by
  constructor
  · intro h
    have hfun : Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ =
        Distribution.ofFun (⊤ : Opens ℝ) (0 : ℝ → ℂ) volume ⊤ := by
      simpa [ofLocallyIntegrable_def] using congrArg toDistribution h
    have hae := Distribution.ofFun_injective (hf.locallyIntegrableOn univ)
      locallyIntegrableOn_zero hfun
    simpa [EventuallyEq] using hae
  · intro h
    apply toDistribution_injective
    rw [ofLocallyIntegrable_def, toDistribution_zero, ← Distribution.ofFun_zero]
    exact Distribution.ofFun_congr_ae (by simpa using h)

@[simp]
theorem ofLocallyIntegrable_zero :
    ofLocallyIntegrable (0 : ℝ → ℂ) locallyIntegrable_zero ⟨0, EventuallyEq.rfl⟩ = 0 := by
  rw [ofLocallyIntegrable_eq_zero_iff]

/-- Addition compatibility for `LeftSupported.ofLocallyIntegrable`. -/
theorem ofLocallyIntegrable_add {f g : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (haf : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
    (hag : ∃ a : ℝ, g =ᵐ[volume.restrict (Iio a)] 0)
    (hafg : ∃ a : ℝ, (f + g) =ᵐ[volume.restrict (Iio a)] 0) :
    ofLocallyIntegrable (f + g) (hf.add hg) hafg =
      ofLocallyIntegrable f hf haf + ofLocallyIntegrable g hg hag := by
  apply toDistribution_injective
  exact Distribution.ofFun_add (hf.locallyIntegrableOn univ) (hg.locallyIntegrableOn univ)

/-- Subtraction compatibility for `LeftSupported.ofLocallyIntegrable`. -/
theorem ofLocallyIntegrable_sub {f g : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (haf : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
    (hag : ∃ a : ℝ, g =ᵐ[volume.restrict (Iio a)] 0)
    (hafg : ∃ a : ℝ, (f - g) =ᵐ[volume.restrict (Iio a)] 0) :
    ofLocallyIntegrable (f - g) (hf.sub hg) hafg =
      ofLocallyIntegrable f hf haf - ofLocallyIntegrable g hg hag := by
  apply ext
  intro φ
  rw [ofLocallyIntegrable_apply, sub_apply, ofLocallyIntegrable_apply, ofLocallyIntegrable_apply]
  have hint_f : Integrable (fun x ↦ (φ x : ℂ) * f x) volume := by
    simpa [Complex.real_smul] using φ.integrable_smul (hf.locallyIntegrableOn univ)
  have hint_g : Integrable (fun x ↦ (φ x : ℂ) * g x) volume := by
    simpa [Complex.real_smul] using φ.integrable_smul (hg.locallyIntegrableOn univ)
  rw [← integral_sub hint_f hint_g]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_sub (φ x : ℂ) (f x) (g x))

/-- Complex scalar multiplication compatibility for `LeftSupported.ofLocallyIntegrable`. -/
theorem ofLocallyIntegrable_smul (c : ℂ) {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
    (hac : ∃ a : ℝ, (c • f) =ᵐ[volume.restrict (Iio a)] 0) :
    ofLocallyIntegrable (c • f) (hf.smul c) hac = c • ofLocallyIntegrable f hf ha := by
  apply ext
  intro φ
  rw [ofLocallyIntegrable_apply, smul_apply, ofLocallyIntegrable_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Translating `ofLocallyIntegrable f` by `τ` corresponds to shifting the function argument by
`x ↦ f (x - τ)`. -/
theorem shift_ofLocallyIntegrable (τ : ℝ) {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) :
    shift τ (ofLocallyIntegrable f hf ha) =
      ofLocallyIntegrable (fun x ↦ f (x - τ))
        (by
          intro x
          obtain ⟨s, hs, hfs⟩ := hf (x - τ)
          refine ⟨(· - τ) ⁻¹' s, (continuous_sub_right τ).continuousAt.preimage_mem_nhds hs, ?_⟩
          have hmp := measurePreserving_sub_right (volume : Measure ℝ) τ
          exact (hmp.integrableOn_comp_preimage (Homeomorph.subRight τ).measurableEmbedding).mpr
            hfs)
        (let ⟨a, ha'⟩ := ha
        ⟨a + τ, by
          have ha1 : ∀ᵐ x ∂volume, x < a → f x = 0 := by
            simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp ha'
          have ha2 : ∀ᵐ x ∂volume, x - τ < a → f (x - τ) = 0 := by
            simpa [sub_eq_add_neg] using
              (measurePreserving_add_right volume (-τ)).quasiMeasurePreserving.ae ha1
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
          filter_upwards [ha2] with x hx hlt
          exact hx (by linarith [mem_Iio.mp hlt])⟩) := by
  apply ext
  intro φ
  rw [shift_apply, ofLocallyIntegrable_apply, ofLocallyIntegrable_apply]
  have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ (φ (y + τ) : ℂ) * f y) τ
  simpa [TauCeti.translateTestFunction_apply, sub_neg_eq_add] using hsub.symm

/-- Canonical embedding of a real test function `ρ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` into `LeftSupported` as
a regular distribution. -/
def ofTestFunction (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) : LeftSupported :=
  ofLocallyIntegrable (fun x ↦ (ρ x : ℂ))
    (Complex.ofRealCLM.continuous.comp ρ.contDiff.continuous).locallyIntegrable
    (by
      obtain ⟨a, ha⟩ := ρ.hasCompactSupport.isCompact.bddBelow
      refine ⟨a, ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_⟩
      have hx' : x ∉ tsupport (ρ : ℝ → ℝ) := fun hm ↦ (not_le_of_gt hx) (ha hm)
      simp [image_eq_zero_of_notMem_tsupport hx'])

/-- Definitional unfolding of `LeftSupported.ofTestFunction`. -/
theorem ofTestFunction_def (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (ofTestFunction ρ).toDistribution =
      Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ (ρ x : ℂ)) volume ⊤ := by rfl

@[simp, grind =]
theorem ofTestFunction_apply (ρ φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ofTestFunction ρ φ = ∫ x, (φ x : ℂ) * (ρ x : ℂ) :=
  ofLocallyIntegrable_apply _ _ _ φ

/-- If `tsupport ρ ⊆ Ici a`, then `dsupport (ofTestFunction ρ).toDistribution ⊆ Ici a`. -/
theorem dsupport_ofTestFunction_subset_Ici {ρ : 𝓓((⊤ : Opens ℝ), ℝ)} {a : ℝ}
    (hρ : tsupport (ρ : ℝ → ℝ) ⊆ Ici a) :
    dsupport (ofTestFunction ρ).toDistribution ⊆ Ici a := by
  have hloc : LocallyIntegrable (fun x ↦ (ρ x : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp ρ.contDiff.continuous).locallyIntegrable
  rw [ofTestFunction_def, dsupport_ofFun_subset_Ici_iff hloc]
  refine ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_
  have hx' : x ∉ tsupport (ρ : ℝ → ℝ) := fun hm ↦ (not_le_of_gt hx) (mem_Ici.mp (hρ hm))
  simp [image_eq_zero_of_notMem_tsupport hx']

end LeftSupported

/-! ### Causal convolution of locally integrable functions on `ℝ` -/

/-- If `f, g : ℝ → ℂ` vanish a.e. on `Iio a` and `Iio b`, then their convolution
`f ⋆[mul ℂ ℂ, volume] g` vanishes everywhere on `Iio (a + b)` (hence a.e. on `Iio (a + b)`). -/
theorem ae_eq_zero_convolution_of_ae_eq_zero_Iio {f g : ℝ → ℂ} {a b : ℝ}
    (ha : f =ᵐ[volume.restrict (Iio a)] 0) (hb : g =ᵐ[volume.restrict (Iio b)] 0) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) =ᵐ[volume.restrict (Iio (a + b))] 0 := by
  have ha' : ∀ᵐ t ∂volume, t < a → f t = 0 := by
    simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp ha
  have hb' : ∀ᵐ t ∂volume, t < b → g t = 0 := by
    simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp hb
  refine ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_
  rw [convolution_def]
  have hx' : ∀ᵐ t ∂volume, ContinuousLinearMap.mul ℂ ℂ (f t) (g (x - t)) = 0 := by
    have hbshift : ∀ᵐ t ∂volume, x - t < b → g (x - t) = 0 := by
      have hq := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
      simpa using hq.ae hb'
    filter_upwards [ha', hbshift] with t hta hxtb
    rcases lt_or_ge t a with hlt | hge
    · simp [hta hlt]
    · have hxb : x - t < b := by linarith [mem_Iio.mp hx]
      simp [hxtb hxb]
  exact integral_eq_zero_of_ae hx'

/-- If `f, g : ℝ → ℂ` are locally integrable and vanish a.e. on `Iio a` and `Iio b`, then their
convolution `f ⋆[mul ℂ ℂ, volume] g` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_convolution_of_ae_eq_zero_Iio {f g : ℝ → ℂ} {a b : ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (ha : f =ᵐ[volume.restrict (Iio a)] 0) (hb : g =ᵐ[volume.restrict (Iio b)] 0) :
    LocallyIntegrable (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) volume := by
  have hIic : ∀ R : ℝ,
      IntegrableOn (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (Icc (a + b) R) volume := by
    intro R
    let fR : ℝ → ℂ := (Icc a (R - b)).indicator f
    let gR : ℝ → ℂ := (Icc b (R - a)).indicator g
    have hfR : Integrable fR volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (hf.integrableOn_isCompact (isCompact_Icc (a := a) (b := R - b)))
    have hgR : Integrable gR volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (hg.integrableOn_isCompact (isCompact_Icc (a := b) (b := R - a)))
    have hfgR : Integrable (fR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gR) volume :=
      hfR.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgR
    refine hfgR.integrableOn.congr_fun_ae ?_
    have ha' : ∀ᵐ t ∂volume, t < a → f t = 0 := by
      simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp ha
    have hb' : ∀ᵐ t ∂volume, t < b → g t = 0 := by
      simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp hb
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun x hx ↦ ?_
    rw [convolution_def, convolution_def]
    have hq := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [ha', hq.ae hb'] with t hta hxtb
    by_cases ht1 : t ∈ Icc a (R - b)
    · by_cases ht2 : x - t ∈ Icc b (R - a)
      · simp [fR, gR, ht1, ht2]
      · have hxb : x - t < b := by
          rcases not_and_or.mp ht2 with hlt | hgt
          · exact lt_of_not_ge hlt
          · exfalso; apply hgt; linarith [hx.2, ht1.1]
        simp [fR, gR, ht1, ht2, hxtb hxb]
    · rcases not_and_or.mp ht1 with hlt | hgt
      · simp [fR, ht1, hta (lt_of_not_ge hlt)]
      · have hxb : x - t < b := by linarith [hx.2, lt_of_not_ge hgt]
        have hg0 : g (x - t) = 0 := hxtb hxb
        have hgR0 : gR (x - t) = 0 := by
          by_cases hmem : x - t ∈ Icc b (R - a)
          · simp [gR, hmem, hg0]
          · simp [gR, hmem]
        simp [hg0, hgR0]
  intro x
  refine ⟨Ioo (x - 1) (x + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  have hsub : Ioo (x - 1) (x + 1) ⊆ Iio (a + b) ∪ Icc (a + b) (x + 1) := fun y hy ↦ by
    rcases lt_or_ge y (a + b) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨hge, hy.2.le⟩
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union ?_ (hIic (x + 1))
  exact integrableOn_zero.congr_fun_ae (ae_eq_zero_convolution_of_ae_eq_zero_Iio ha hb).symm

end Distribution

end

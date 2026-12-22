module

public import PaperLib.Analysis.Sobolev.EvenRealBessel.KdVFredholm
public import PaperLib.Analysis.Sobolev.SelbergTesfahun

import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Bilinear Multiplication and Banach Algebra Structure on `H_e^s(ℝ)`

This module restricts the one-dimensional Selberg–Tesfahun bilinear Sobolev multiplication
`selbergTesfahunMul` to the even real Bessel-potential spaces
`H_e^s(ℝ)` (`BesselPotentialSpace.EvenRealBesselSpace`), establishing:

* the continuous `ℝ`-bilinear multiplication
  `evenRealMul : H_e^a(ℝ) →L[ℝ] H_e^b(ℝ) →L[ℝ] H_e^r(ℝ)` under the optimal Selberg–Tesfahun
  regularity conditions `r ≤ a`, `r ≤ b`, `0 ≤ a + b`, `1 / 2 < a + b - r`, with sharp norm bound
  `‖evenRealMul ... u v‖ ≤ selbergTesfahunConst a b (-r) * ‖u‖ * ‖v‖`;
* commutativity, compatibility with canonical inclusions `evenRealInclusion`, spatial dilations
  `evenRealDilation`, the `C₀(ℝ, ℝ)` Sobolev embedding `evenRealToC0`, and even real Schwartz
  multiplication `evenRealSchwartzMul`;
* the commutative Banach algebra multiplication `evenRealAlgMul` on `H_e^s(ℝ)` for `s > 1 / 2`,
  including associativity, commutativity, dilation equivariance, and `C₀` homomorphism property;
* the algebra-form KdV solitary-wave equation and linearized KdV operator identities expressing
  `kdvSoliton γ s` and `kdvLinearizedOp s` in terms of `evenRealAlgMul`;
* the physical-Bessel-conjugated multiplication operator
  `physBesselConjMul hs f = J_{\mathrm{phys}}^{-2} ∘ (f ·) ∘ J_{\mathrm{phys}}^2` on `H_e^s(ℝ)` for
  `1 ≤ s` with explicit operator norm bound and higher-regularity compatibility.

## Main declarations

* `BesselPotentialSpace.evenReal_bilinear_ext`: density extensionality for continuous `ℝ`-bilinear
  maps on `H_e^a(ℝ) × H_e^b(ℝ)`.
* `BesselPotentialSpace.selbergTesfahunMul_mem_evenRealSubmodule`,
  `BesselPotentialSpace.evenRealMul`, `BesselPotentialSpace.coe_evenRealMul`,
  `BesselPotentialSpace.norm_evenRealMul_le`, `BesselPotentialSpace.evenRealMul_schwartz`,
  `BesselPotentialSpace.evenRealMul_comm`, `BesselPotentialSpace.evenRealInclusion_evenRealMul`,
  `BesselPotentialSpace.evenRealMul_evenRealDilation`,
  `BesselPotentialSpace.evenRealToC0_evenRealMul`,
  `BesselPotentialSpace.evenRealMul_kdvSechSq_eq_evenRealSchwartzMul`: bilinear multiplication on
  even real Bessel-potential spaces and its compatibility properties.
* `BesselPotentialSpace.evenRealAlgMul`, `BesselPotentialSpace.evenRealAlgMul_comm`,
  `BesselPotentialSpace.evenRealAlgMul_assoc`, `BesselPotentialSpace.norm_evenRealAlgMul_le`,
  `BesselPotentialSpace.evenRealToC0_evenRealAlgMul`,
  `BesselPotentialSpace.evenRealAlgMul_evenRealDilation`: commutative Banach algebra multiplication
  on `H_e^s(ℝ)` for `s > 1 / 2`.
* `BesselPotentialSpace.kdvSoliton_eq_mul`, `BesselPotentialSpace.kdvLinearizedOp_eq_sub_mul`:
  KdV solitary-wave equation and linearization bridge in algebra form.
* `BesselPotentialSpace.physBesselConjMul`, `BesselPotentialSpace.norm_physBesselConjMul_le`,
  `BesselPotentialSpace.physBesselConjMul_apply_physBesselEquiv_symm`,
  `BesselPotentialSpace.physBesselConjMul_eq_on_higher`: physical-Bessel-conjugated multiplication
  operator and bound for `1 ≤ s`.
* `BesselPotentialSpace.evenRealMul_kdvSechSq_ne_zero`: active non-vacuity witness across the full
  Selberg–Tesfahun regularity cone.

## References

* Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*, arXiv:2011.09543 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution Filter Function Set Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace Real ZeroAtInfty

namespace BesselPotentialSpace

/-! ### Bilinear extensionality and even real Schwartz products -/

/-- Two continuous `ℝ`-bilinear maps out of `H_e^a(ℝ) × H_e^b(ℝ)` into a real normed space coincide
if they agree on all pairs of even real Schwartz functions. -/
theorem evenReal_bilinear_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {B₁ B₂ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] G}
    (h : ∀ φ ψ : evenRealSchwartzSubmodule,
      B₁ (evenRealSchwartzToSpace a φ) (evenRealSchwartzToSpace b ψ) =
        B₂ (evenRealSchwartzToSpace a φ) (evenRealSchwartzToSpace b ψ)) :
    B₁ = B₂ := by
  ext u v
  have hstep : ∀ φ : evenRealSchwartzSubmodule,
      B₁ (evenRealSchwartzToSpace a φ) = B₂ (evenRealSchwartzToSpace a φ) :=
    fun φ ↦ evenReal_continuousLinearMap_ext (h φ)
  exact congrArg (fun L : EvenRealBesselSpace a →L[ℝ] G ↦ L u)
    (evenReal_continuousLinearMap_ext (T := B₁.flip v) (T' := B₂.flip v) fun φ ↦
      congrArg (fun L : EvenRealBesselSpace b →L[ℝ] G ↦ L v) (hstep φ))

/-- Pointwise multiplication of two even real Schwartz functions is again an even real Schwartz
function. -/
theorem smulLeftCLM_mem_evenRealSchwartzSubmodule {φ ψ : 𝓢(ℝ, ℂ)}
    (hφ : φ ∈ evenRealSchwartzSubmodule) (hψ : ψ ∈ evenRealSchwartzSubmodule) :
    SchwartzMap.smulLeftCLM ℂ (φ : ℝ → ℂ) ψ ∈ evenRealSchwartzSubmodule := by
  rw [mem_evenRealSchwartzSubmodule_iff] at hφ hψ ⊢
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul,
      Complex.mul_im, hφ.1 x, hψ.1 x, mul_zero, zero_mul, add_zero]
  · rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, hφ.2 x, hψ.2 x]

private theorem evenRealInclusion_schwartz {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (φ : evenRealSchwartzSubmodule) :
    evenRealInclusion h (evenRealSchwartzToSpace s₂ φ) = evenRealSchwartzToSpace s₁ φ := by
  apply Subtype.ext
  rw [coe_evenRealInclusion, coe_evenRealSchwartzToSpace, coe_evenRealSchwartzToSpace]
  exact inclusion_toBesselPotentialSpaceCLM h (φ : 𝓢(ℝ, ℂ))

private def c0EvalCLM (y : ℝ) : C₀(ℝ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun f := f y, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
    fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
        ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF y

/-! ### Bilinear Selberg–Tesfahun multiplication on `H_e^a(ℝ) × H_e^b(ℝ)` -/

/-- Under the Selberg–Tesfahun conditions `r ≤ a`, `r ≤ b`, `0 ≤ a + b`, and `1 / 2 < a + b - r`,
the bilinear product `selbergTesfahunMul` maps `H_e^a(ℝ) × H_e^b(ℝ)` into `H_e^r(ℝ)`. -/
theorem selbergTesfahunMul_mem_evenRealSubmodule {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    {u : H^{a}(ℝ)} {v : H^{b}(ℝ)}
    (hu : u ∈ evenRealSubmodule a) (hv : v ∈ evenRealSubmodule b) :
    selbergTesfahunMul hra hrb hab habr u v ∈ evenRealSubmodule r := by
  have hleft (φ : evenRealSchwartzSubmodule) (w : EvenRealBesselSpace b) :
      selbergTesfahunMul hra hrb hab habr
          (evenRealSchwartzToSpace a φ : H^{a}(ℝ)) (w : H^{b}(ℝ)) ∈
        evenRealSubmodule r := by
    have hclosed : IsClosed {w' : EvenRealBesselSpace b |
        selbergTesfahunMul hra hrb hab habr
            (evenRealSchwartzToSpace a φ : H^{a}(ℝ)) (w' : H^{b}(ℝ)) ∈
          evenRealSubmodule r} :=
      (isClosed_evenRealSubmodule r).preimage
        ((selbergTesfahunMul hra hrb hab habr
          (evenRealSchwartzToSpace a φ : H^{a}(ℝ))).continuous.comp continuous_subtypeVal)
    exact (denseRange_evenRealSchwartzToSpace b).induction_on w hclosed fun ψ ↦ by
      rw [coe_evenRealSchwartzToSpace, coe_evenRealSchwartzToSpace, selbergTesfahunMul_schwartz]
      have hmem := mem_evenRealSchwartzSubmodule_iff.mp
        (smulLeftCLM_mem_evenRealSchwartzSubmodule φ.property ψ.property)
      exact toBesselPotentialSpaceCLM_mem_evenRealSubmodule r hmem.1 hmem.2
  have hclosed_u : IsClosed {w : EvenRealBesselSpace a |
      selbergTesfahunMul hra hrb hab habr (w : H^{a}(ℝ)) v ∈ evenRealSubmodule r} :=
    (isClosed_evenRealSubmodule r).preimage
      (((selbergTesfahunMul hra hrb hab habr).flip v).continuous.comp continuous_subtypeVal)
  exact (denseRange_evenRealSchwartzToSpace a).induction_on
    (p := fun w : EvenRealBesselSpace a ↦
      selbergTesfahunMul hra hrb hab habr (w : H^{a}(ℝ)) v ∈ evenRealSubmodule r)
    ⟨u, hu⟩ hclosed_u fun φ ↦ hleft φ ⟨v, hv⟩

/-- **Bilinear multiplication on even real Bessel-potential spaces**
`M_{a, b, r} : H_e^a(ℝ) →L[ℝ] H_e^b(ℝ) →L[ℝ] H_e^r(ℝ)` for `r ≤ a`, `r ≤ b`, `0 ≤ a + b`, and
`1 / 2 < a + b - r`, obtained by restricting `selbergTesfahunMul`. -/
def evenRealMul {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r) :
    EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
  LinearMap.mkContinuous
    { toFun u :=
        ContinuousLinearMap.codRestrict
          (((selbergTesfahunMul hra hrb hab habr (u : H^{a}(ℝ))).restrictScalars ℝ).comp
            (evenRealSubmodule b).subtypeL)
          (evenRealSubmodule r)
          fun v ↦ selbergTesfahunMul_mem_evenRealSubmodule hra hrb hab habr u.property v.property
      map_add' u₁ u₂ := by
        ext1 v
        apply Subtype.ext
        change selbergTesfahunMul hra hrb hab habr ((u₁ + u₂ : EvenRealBesselSpace a) : H^{a}(ℝ))
            (v : H^{b}(ℝ)) =
          selbergTesfahunMul hra hrb hab habr (u₁ : H^{a}(ℝ)) (v : H^{b}(ℝ)) +
            selbergTesfahunMul hra hrb hab habr (u₂ : H^{a}(ℝ)) (v : H^{b}(ℝ))
        rw [Submodule.coe_add, map_add, add_apply]
      map_smul' c u := by
        ext1 v
        apply Subtype.ext
        change selbergTesfahunMul hra hrb hab habr ((c • u : EvenRealBesselSpace a) : H^{a}(ℝ))
            (v : H^{b}(ℝ)) =
          (c : ℂ) • selbergTesfahunMul hra hrb hab habr (u : H^{a}(ℝ)) (v : H^{b}(ℝ))
        have hcoe : ((c • u : EvenRealBesselSpace a) : H^{a}(ℝ)) = (c : ℂ) • (u : H^{a}(ℝ)) := rfl
        rw [hcoe, map_smul, smul_apply] }
    (selbergTesfahunConst a b (-r))
    fun u ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (selbergTesfahunConst_nonneg a b (-r)) (norm_nonneg u)) fun v ↦ ?_
      exact norm_selbergTesfahunMul_le hra hrb hab habr (u : H^{a}(ℝ)) (v : H^{b}(ℝ))

@[simp]
theorem coe_evenRealMul {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b) :
    (evenRealMul hra hrb hab habr u v : H^{r}(ℝ)) =
      selbergTesfahunMul hra hrb hab habr (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) := by rfl

/-- **Bilinear Selberg–Tesfahun norm estimate on `H_e^a(ℝ) × H_e^b(ℝ)`**:
`‖evenRealMul hra hrb hab habr u v‖ ≤ selbergTesfahunConst a b (-r) * ‖u‖ * ‖v‖`. -/
theorem norm_evenRealMul_le {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b) :
    ‖evenRealMul hra hrb hab habr u v‖ ≤ selbergTesfahunConst a b (-r) * ‖u‖ * ‖v‖ :=
  norm_selbergTesfahunMul_le hra hrb hab habr (u : H^{a}(ℝ)) (v : H^{b}(ℝ))

theorem norm_evenRealMul_apply_le {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : EvenRealBesselSpace a) :
    ‖evenRealMul hra hrb hab habr u‖ ≤ selbergTesfahunConst a b (-r) * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (selbergTesfahunConst_nonneg a b (-r)) (norm_nonneg u))
    (norm_evenRealMul_le hra hrb hab habr u)

theorem norm_evenRealMul_op_le {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r) :
    ‖evenRealMul hra hrb hab habr‖ ≤ selbergTesfahunConst a b (-r) :=
  ContinuousLinearMap.opNorm_le_bound _ (selbergTesfahunConst_nonneg a b (-r))
    (norm_evenRealMul_apply_le hra hrb hab habr)

/-- Action of `evenRealMul` on even real Schwartz functions: coincides with pointwise product. -/
theorem evenRealMul_schwartz {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (φ ψ : evenRealSchwartzSubmodule) :
    evenRealMul hra hrb hab habr (evenRealSchwartzToSpace a φ) (evenRealSchwartzToSpace b ψ) =
      evenRealSchwartzToSpace r
        ⟨SchwartzMap.smulLeftCLM ℂ ((φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (ψ : 𝓢(ℝ, ℂ)),
          smulLeftCLM_mem_evenRealSchwartzSubmodule φ.property ψ.property⟩ := by
  apply Subtype.ext
  rw [coe_evenRealMul, coe_evenRealSchwartzToSpace, coe_evenRealSchwartzToSpace,
    coe_evenRealSchwartzToSpace, selbergTesfahunMul_schwartz]

/-- Commutativity of `evenRealMul`. -/
theorem evenRealMul_comm {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b) :
    evenRealMul hra hrb hab habr u v =
      evenRealMul hrb hra (by linarith) (by linarith) v u := by
  apply Subtype.ext
  rw [coe_evenRealMul, coe_evenRealMul, selbergTesfahunMul_comm]

/-- Compatibility of `evenRealMul` with lowering the target regularity via `evenRealInclusion`. -/
theorem evenRealInclusion_evenRealMul {a b r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hra : r₂ ≤ a) (hrb : r₂ ≤ b)
    (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r₂)
    (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b) :
    evenRealInclusion hr (evenRealMul hra hrb hab habr u v) =
      evenRealMul (hr.trans hra) (hr.trans hrb) hab (by linarith) u v := by
  let B₁ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r₁ :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace b) (EvenRealBesselSpace r₂)
      (EvenRealBesselSpace r₁) (evenRealInclusion hr)).comp (evenRealMul hra hrb hab habr)
  let B₂ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r₁ :=
    evenRealMul (hr.trans hra) (hr.trans hrb) hab (by linarith)
  exact congrArg (fun B : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ]
      EvenRealBesselSpace r₁ ↦ B u v)
    (evenReal_bilinear_ext (B₁ := B₁) (B₂ := B₂) fun φ ψ ↦ by
      change evenRealInclusion hr
          (evenRealMul hra hrb hab habr (evenRealSchwartzToSpace a φ)
            (evenRealSchwartzToSpace b ψ)) =
        evenRealMul (hr.trans hra) (hr.trans hrb) hab (by linarith)
          (evenRealSchwartzToSpace a φ) (evenRealSchwartzToSpace b ψ)
      rw [evenRealMul_schwartz, evenRealInclusion_schwartz, evenRealMul_schwartz])

/-- Compatibility of `evenRealMul` with `evenRealInclusion` in the first argument. -/
theorem evenRealMul_evenRealInclusion_left {a₁ a₂ b r : ℝ}
    (ha : a₁ ≤ a₂) (hra₁ : r ≤ a₁) (hrb : r ≤ b)
    (hab₁ : 0 ≤ a₁ + b) (habr₁ : (1 / 2 : ℝ) < a₁ + b - r)
    (u : EvenRealBesselSpace a₂) (v : EvenRealBesselSpace b) :
    evenRealMul hra₁ hrb hab₁ habr₁ (evenRealInclusion ha u) v =
      evenRealMul (hra₁.trans ha) hrb (by linarith) (by linarith) u v := by
  let B₁ : EvenRealBesselSpace a₂ →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
    (evenRealMul hra₁ hrb hab₁ habr₁).comp (evenRealInclusion ha)
  let B₂ : EvenRealBesselSpace a₂ →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
    evenRealMul (hra₁.trans ha) hrb (by linarith) (by linarith)
  exact congrArg (fun B : EvenRealBesselSpace a₂ →L[ℝ] EvenRealBesselSpace b →L[ℝ]
      EvenRealBesselSpace r ↦ B u v)
    (evenReal_bilinear_ext (B₁ := B₁) (B₂ := B₂) fun φ ψ ↦ by
      change evenRealMul hra₁ hrb hab₁ habr₁
          (evenRealInclusion ha (evenRealSchwartzToSpace a₂ φ)) (evenRealSchwartzToSpace b ψ) =
        evenRealMul (hra₁.trans ha) hrb (by linarith) (by linarith)
          (evenRealSchwartzToSpace a₂ φ) (evenRealSchwartzToSpace b ψ)
      rw [evenRealInclusion_schwartz, evenRealMul_schwartz, evenRealMul_schwartz])

/-- Compatibility of `evenRealMul` with `evenRealInclusion` in the second argument. -/
theorem evenRealMul_evenRealInclusion_right {a b₁ b₂ r : ℝ}
    (hb : b₁ ≤ b₂) (hra : r ≤ a) (hrb₁ : r ≤ b₁)
    (hab₁ : 0 ≤ a + b₁) (habr₁ : (1 / 2 : ℝ) < a + b₁ - r)
    (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b₂) :
    evenRealMul hra hrb₁ hab₁ habr₁ u (evenRealInclusion hb v) =
      evenRealMul hra (hrb₁.trans hb) (by linarith) (by linarith) u v := by
  rw [evenRealMul_comm, evenRealMul_evenRealInclusion_left hb hrb₁ hra (by linarith) (by linarith),
    evenRealMul_comm]

/-- **Spatial scaling equivariance of `evenRealMul`**:
`S_ε (u · v) = (S_ε u) · (S_ε v)` for every `ε ≠ 0`. -/
theorem evenRealMul_evenRealDilation {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    {ε : ℝ} (hε : ε ≠ 0) (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b) :
    evenRealDilation r hε (evenRealMul hra hrb hab habr u v) =
      evenRealMul hra hrb hab habr (evenRealDilation a hε u) (evenRealDilation b hε v) := by
  let B₁ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace b) (EvenRealBesselSpace r)
      (EvenRealBesselSpace r) (evenRealDilation r hε).toContinuousLinearMap).comp
        (evenRealMul hra hrb hab habr)
  let B₂ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
    (((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace b) (EvenRealBesselSpace b)
      (EvenRealBesselSpace r)).flip (evenRealDilation b hε).toContinuousLinearMap).comp
        (evenRealMul hra hrb hab habr)).comp (evenRealDilation a hε).toContinuousLinearMap
  exact congrArg (fun B : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ]
      EvenRealBesselSpace r ↦ B u v)
    (evenReal_bilinear_ext (B₁ := B₁) (B₂ := B₂) fun φ ψ ↦ by
      change evenRealDilation r hε
          (evenRealMul hra hrb hab habr (evenRealSchwartzToSpace a φ)
            (evenRealSchwartzToSpace b ψ)) =
        evenRealMul hra hrb hab habr
          (evenRealDilation a hε (evenRealSchwartzToSpace a φ))
          (evenRealDilation b hε (evenRealSchwartzToSpace b ψ))
      rw [evenRealMul_schwartz, evenRealDilation_schwartz, evenRealDilation_schwartz,
        evenRealDilation_schwartz, evenRealMul_schwartz]
      congr 1
      apply Subtype.ext
      ext x
      let E : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε)
      have htg : ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) :
          ℝ → ℂ).HasTemperateGrowth :=
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (φ : 𝓢(ℝ, ℂ))).hasTemperateGrowth
      change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E
          (SchwartzMap.smulLeftCLM ℂ ((φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (ψ : 𝓢(ℝ, ℂ))) x =
        SchwartzMap.smulLeftCLM ℂ
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (ψ : 𝓢(ℝ, ℂ))) x
      rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        SchwartzMap.smulLeftCLM_apply_apply (φ : 𝓢(ℝ, ℂ)).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply htg,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply])

/-- For `r > 1 / 2`, the `C₀(ℝ, ℝ)` representative of `evenRealMul hra hrb hab habr u v` is the
pointwise product of the `C₀(ℝ, ℝ)` representatives of `u` and `v`. -/
theorem evenRealToC0_evenRealMul {a b r : ℝ} (hr : (1 / 2 : ℝ) < r)
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : EvenRealBesselSpace a) (v : EvenRealBesselSpace b) (x : ℝ) :
    evenRealToC0 hr (evenRealMul hra hrb hab habr u v) x =
      evenRealToC0 (hr.trans_le hra) u x * evenRealToC0 (hr.trans_le hrb) v x := by
  let ev_r : EvenRealBesselSpace r →L[ℝ] ℝ := (c0EvalCLM x).comp (evenRealToC0 hr)
  let ev_a : EvenRealBesselSpace a →L[ℝ] ℝ := (c0EvalCLM x).comp (evenRealToC0 (hr.trans_le hra))
  let ev_b : EvenRealBesselSpace b →L[ℝ] ℝ := (c0EvalCLM x).comp (evenRealToC0 (hr.trans_le hrb))
  let B₁ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace b) (EvenRealBesselSpace r) ℝ ev_r).comp
      (evenRealMul hra hrb hab habr)
  let B₂ : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] ℝ :=
    (((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace b) ℝ ℝ).flip ev_b).comp
      (ContinuousLinearMap.mul ℝ ℝ)).comp ev_a
  exact congrArg (fun B : EvenRealBesselSpace a →L[ℝ] EvenRealBesselSpace b →L[ℝ] ℝ ↦ B u v)
    (evenReal_bilinear_ext (B₁ := B₁) (B₂ := B₂) fun φ ψ ↦ by
      change evenRealToC0 hr
          (evenRealMul hra hrb hab habr (evenRealSchwartzToSpace a φ)
            (evenRealSchwartzToSpace b ψ)) x =
        evenRealToC0 (hr.trans_le hra) (evenRealSchwartzToSpace a φ) x *
          evenRealToC0 (hr.trans_le hrb) (evenRealSchwartzToSpace b ψ) x
      rw [evenRealMul_schwartz, evenRealToC0_schwartz, evenRealToC0_schwartz, evenRealToC0_schwartz]
      change (SchwartzMap.smulLeftCLM ℂ ((φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (ψ : 𝓢(ℝ, ℂ)) x).re = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (φ : 𝓢(ℝ, ℂ)).hasTemperateGrowth, smul_eq_mul,
        Complex.mul_re, (mem_evenRealSchwartzSubmodule_iff.mp φ.property).1 x,
        (mem_evenRealSchwartzSubmodule_iff.mp ψ.property).1 x, mul_zero, sub_zero])

/-- Compatibility of `evenRealMul` with `evenRealSchwartzMul` when the first factor is an even real
Schwartz function. -/
theorem evenRealMul_evenRealSchwartzToSpace_eq_evenRealSchwartzMul {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    {ψ : 𝓢(ℝ, ℂ)} (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x)
    (u : EvenRealBesselSpace b) :
    evenRealMul hra hrb hab habr
        (evenRealSchwartzToSpace a ⟨ψ, mem_evenRealSchwartzSubmodule_iff.mpr ⟨hre, heven⟩⟩) u =
      evenRealInclusion hrb (evenRealSchwartzMul b hre heven u) := by
  let ψe : evenRealSchwartzSubmodule := ⟨ψ, mem_evenRealSchwartzSubmodule_iff.mpr ⟨hre, heven⟩⟩
  let T₁ : EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
    evenRealMul hra hrb hab habr (evenRealSchwartzToSpace a ψe)
  let T₂ : EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r :=
    (evenRealInclusion hrb).comp (evenRealSchwartzMul b hre heven)
  refine congrArg (fun L : EvenRealBesselSpace b →L[ℝ] EvenRealBesselSpace r ↦ L u)
    (evenReal_continuousLinearMap_ext (T := T₁) (T' := T₂) fun φ ↦ ?_)
  change evenRealMul hra hrb hab habr (evenRealSchwartzToSpace a ψe) (evenRealSchwartzToSpace b φ) =
    evenRealInclusion hrb (evenRealSchwartzMul b hre heven (evenRealSchwartzToSpace b φ))
  have hmul : evenRealSchwartzMul b hre heven (evenRealSchwartzToSpace b φ) =
      evenRealSchwartzToSpace b
        ⟨SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ)),
          smulLeftCLM_mem_evenRealSchwartzSubmodule ψe.property φ.property⟩ :=
    Subtype.ext (BesselPotentialSpace.ext (by
      rw [toDistr_evenRealSchwartzMul, coe_evenRealSchwartzToSpace, coe_evenRealSchwartzToSpace,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]))
  rw [evenRealMul_schwartz, hmul, evenRealInclusion_schwartz]

/-- Compatibility of `evenRealMul` with `evenRealSchwartzMul` at matching target regularity `r = b`.
-/
theorem evenRealMul_ofEvenRealSchwartz_eq_evenRealSchwartzMul {a s : ℝ}
    (hsa : s ≤ a) (has : 0 ≤ a + s) (ha : (1 / 2 : ℝ) < a)
    (ψ : 𝓢(ℝ, ℝ)) (heven : ∀ x, ψ (-x) = ψ x) (u : EvenRealBesselSpace s) :
    evenRealMul hsa le_rfl has (by linarith) (ofEvenRealSchwartz a ψ heven) u =
      evenRealSchwartzMul s (ψ := ψ.postcompCLM Complex.ofRealCLM)
        (fun x ↦ by simp) (fun x ↦ by simp [heven x]) u := by
  let ψc : 𝓢(ℝ, ℂ) := ψ.postcompCLM Complex.ofRealCLM
  have hre : ∀ x, (ψc x).im = 0 := fun x ↦ by simp [ψc]
  have hev : ∀ x, ψc (-x) = ψc x := fun x ↦ by simp [ψc, heven x]
  have hof : ofEvenRealSchwartz a ψ heven =
      evenRealSchwartzToSpace a ⟨ψc, mem_evenRealSchwartzSubmodule_iff.mpr ⟨hre, hev⟩⟩ :=
    Subtype.ext (by simp [ψc])
  rw [hof]
  simpa only [evenRealInclusion_self] using
    evenRealMul_evenRealSchwartzToSpace_eq_evenRealSchwartzMul hsa le_rfl has (by linarith)
      hre hev u

/-- Compatibility of `evenRealMul` by `kdvSechSqEvenReal` with `evenRealSchwartzMul`. -/
theorem evenRealMul_kdvSechSq_eq_evenRealSchwartzMul {a s : ℝ}
    (hsa : s ≤ a) (has : 0 ≤ a + s) (ha : (1 / 2 : ℝ) < a) (u : EvenRealBesselSpace s) :
    evenRealMul hsa le_rfl has (by linarith) (kdvSechSqEvenReal a) u =
      evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u := by
  simpa only [kdvSechSqEvenReal_def, evenRealInclusion_self] using
    evenRealMul_evenRealSchwartzToSpace_eq_evenRealSchwartzMul hsa le_rfl has (by linarith)
      kdvSechSqSchwartz_im kdvSechSqSchwartz_even u

/-- Active non-vacuity witness: for every valid triple `(a, b, r)` in the Selberg–Tesfahun cone,
the product of `kdvSechSqEvenReal a` and `kdvSechSqEvenReal b` in `H_e^r(ℝ)` is nonzero. -/
theorem evenRealMul_kdvSechSq_ne_zero {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r) :
    evenRealMul hra hrb hab habr (kdvSechSqEvenReal a) (kdvSechSqEvenReal b) ≠ 0 := by
  intro h0
  let q1 : evenRealSchwartzSubmodule :=
    ⟨kdvSechSqSchwartz, kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule⟩
  let q2 : evenRealSchwartzSubmodule :=
    ⟨SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvSechSqSchwartz,
      smulLeftCLM_mem_evenRealSchwartzSubmodule kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule
        kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule⟩
  have heq : evenRealSchwartzToSpace r q2 = 0 := by
    rw [kdvSechSqEvenReal_def, kdvSechSqEvenReal_def] at h0
    exact (evenRealMul_schwartz hra hrb hab habr q1 q1).symm.trans h0
  have hmax : evenRealSchwartzToSpace (max r 1) q2 = 0 :=
    evenRealInclusion_injective (le_max_left r 1)
      (by rw [evenRealInclusion_schwartz, heq, map_zero])
  have hval := congrArg (fun w : EvenRealBesselSpace (max r 1) ↦
    evenRealToC0 (by linarith [le_max_right r 1] : (1 / 2 : ℝ) < max r 1) w 0) hmax
  rw [evenRealToC0_schwartz, ContinuousLinearMap.map_zero, zero_apply] at hval
  change (SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvSechSqSchwartz 0).re = 0 at hval
  rw [SchwartzMap.smulLeftCLM_apply_apply kdvSechSqSchwartz.hasTemperateGrowth, smul_eq_mul,
    kdvSechSqSchwartz_apply, kdvSechSq_zero] at hval
  norm_num at hval

/-! ### Commutative Banach algebra multiplication on `H_e^s(ℝ)` for `s > 1 / 2` -/

/-- **Banach algebra multiplication on `H_e^s(ℝ)`** for `s > 1 / 2`, defined as the diagonal
specialization `evenRealMul le_rfl le_rfl (by linarith) (by linarith)`. -/
def evenRealAlgMul {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  evenRealMul le_rfl le_rfl (by linarith) (by linarith)

theorem evenRealAlgMul_def {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    evenRealAlgMul hs = evenRealMul le_rfl le_rfl (by linarith) (by linarith) := by rfl

@[simp]
theorem coe_evenRealAlgMul {s : ℝ} (hs : (1 / 2 : ℝ) < s) (u v : EvenRealBesselSpace s) :
    (evenRealAlgMul hs u v : H^{s}(ℝ)) =
      selbergTesfahunMul le_rfl le_rfl (by linarith) (by linarith)
        (u : H^{s}(ℝ)) (v : H^{s}(ℝ)) := by rfl

/-- Banach-algebra submultiplicativity bound on `H_e^s(ℝ)` for `s > 1 / 2`. -/
theorem norm_evenRealAlgMul_le {s : ℝ} (hs : (1 / 2 : ℝ) < s) (u v : EvenRealBesselSpace s) :
    ‖evenRealAlgMul hs u v‖ ≤ selbergTesfahunConst s s (-s) * ‖u‖ * ‖v‖ :=
  norm_evenRealMul_le le_rfl le_rfl (by linarith) (by linarith) u v

theorem evenRealAlgMul_schwartz {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    (φ ψ : evenRealSchwartzSubmodule) :
    evenRealAlgMul hs (evenRealSchwartzToSpace s φ) (evenRealSchwartzToSpace s ψ) =
      evenRealSchwartzToSpace s
        ⟨SchwartzMap.smulLeftCLM ℂ ((φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (ψ : 𝓢(ℝ, ℂ)),
          smulLeftCLM_mem_evenRealSchwartzSubmodule φ.property ψ.property⟩ :=
  evenRealMul_schwartz le_rfl le_rfl (by linarith) (by linarith) φ ψ

/-- Commutativity of `evenRealAlgMul` on `H_e^s(ℝ)` for `s > 1 / 2`. -/
theorem evenRealAlgMul_comm {s : ℝ} (hs : (1 / 2 : ℝ) < s) (u v : EvenRealBesselSpace s) :
    evenRealAlgMul hs u v = evenRealAlgMul hs v u :=
  evenRealMul_comm le_rfl le_rfl (by linarith) (by linarith) u v

/-- For `s > 1 / 2`, `evenRealToC0 hs` is a multiplicative homomorphism from `evenRealAlgMul hs`
to pointwise multiplication on `C₀(ℝ, ℝ)`. -/
theorem evenRealToC0_evenRealAlgMul {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    (u v : EvenRealBesselSpace s) (x : ℝ) :
    evenRealToC0 hs (evenRealAlgMul hs u v) x =
      evenRealToC0 hs u x * evenRealToC0 hs v x :=
  evenRealToC0_evenRealMul hs le_rfl le_rfl (by linarith) (by linarith) u v x

/-- Associativity of `evenRealAlgMul` on `H_e^s(ℝ)` for `s > 1 / 2`. -/
theorem evenRealAlgMul_assoc {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    (u v w : EvenRealBesselSpace s) :
    evenRealAlgMul hs (evenRealAlgMul hs u v) w =
      evenRealAlgMul hs u (evenRealAlgMul hs v w) := by
  apply evenRealToC0_injective hs
  ext x
  simp only [evenRealToC0_evenRealAlgMul, mul_assoc]

/-- Spatial dilation equivariance of `evenRealAlgMul` for `s > 1 / 2` and `ε ≠ 0`. -/
theorem evenRealAlgMul_evenRealDilation {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    {ε : ℝ} (hε : ε ≠ 0) (u v : EvenRealBesselSpace s) :
    evenRealDilation s hε (evenRealAlgMul hs u v) =
      evenRealAlgMul hs (evenRealDilation s hε u) (evenRealDilation s hε v) :=
  evenRealMul_evenRealDilation le_rfl le_rfl (by linarith) (by linarith) hε u v

/-- Compatibility of `evenRealAlgMul` with `evenRealInclusion` for `1 / 2 < s₁ ≤ s₂`. -/
theorem evenRealInclusion_evenRealAlgMul {s₁ s₂ : ℝ} (hs₁ : (1 / 2 : ℝ) < s₁) (h : s₁ ≤ s₂)
    (u v : EvenRealBesselSpace s₂) :
    evenRealInclusion h (evenRealAlgMul (hs₁.trans_le h) u v) =
      evenRealAlgMul hs₁ (evenRealInclusion h u) (evenRealInclusion h v) := by
  apply evenRealToC0_injective hs₁
  ext x
  simp only [evenRealToC0_evenRealInclusion, evenRealToC0_evenRealAlgMul]

theorem evenRealAlgMul_kdvSechSq {s : ℝ} (hs : (1 / 2 : ℝ) < s) (u : EvenRealBesselSpace s) :
    evenRealAlgMul hs (kdvSechSqEvenReal s) u =
      evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u :=
  evenRealMul_kdvSechSq_eq_evenRealSchwartzMul le_rfl (by linarith) hs u

/-! ### KdV soliton equation and linearization bridge in algebra form -/

private theorem kdvSoliton_eq_schwartz (γ s : ℝ) :
    kdvSoliton γ s =
      evenRealSchwartzToSpace s
        ⟨kdvSolitonSchwartz γ,
          mem_evenRealSchwartzSubmodule_iff.mpr
            ⟨kdvSolitonSchwartz_im γ, kdvSolitonSchwartz_even γ⟩⟩ := by
  rw [kdvSoliton_def, kdvSechSqEvenReal_def, ← map_smul]
  congr 1
  exact Subtype.ext (kdvSolitonSchwartz_def γ).symm

private theorem evenRealInclusion_kdvSoliton {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (γ : ℝ) :
    evenRealInclusion h (kdvSoliton γ s₂) = kdvSoliton γ s₁ := by
  rw [kdvSoliton_def, kdvSoliton_def, map_smul, evenRealInclusion_kdvSechSqEvenReal]

/-- **KdV solitary-wave equation in Banach-algebra form**: for every `γ ≠ 0` and `s > 1 / 2`,
`σ_γ = γ · J_{\mathrm{phys}}^{-2}(σ_γ · σ_γ)` in `H_e^s(ℝ)`. -/
theorem kdvSoliton_eq_mul {γ s : ℝ} (hγ : γ ≠ 0) (hs : (1 / 2 : ℝ) < s) :
    kdvSoliton γ s =
      γ • (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealAlgMul hs (kdvSoliton γ s) (kdvSoliton γ s))) := by
  apply (physBesselEquiv s 2).injective
  rw [physBesselEquiv_two_kdvSoliton hγ s, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  have hmul : evenRealAlgMul hs (kdvSoliton γ s) (kdvSoliton γ s) =
      evenRealSchwartzMul s (kdvSolitonSchwartz_im γ) (kdvSolitonSchwartz_even γ)
        (kdvSoliton γ s) := by
    have h1 := evenRealMul_evenRealSchwartzToSpace_eq_evenRealSchwartzMul le_rfl le_rfl
      (by linarith : 0 ≤ s + s) (by linarith : (1 / 2 : ℝ) < s + s - s)
      (kdvSolitonSchwartz_im γ) (kdvSolitonSchwartz_even γ) (kdvSoliton γ s)
    rw [← kdvSoliton_eq_schwartz γ s, evenRealInclusion_self] at h1
    exact h1
  rw [hmul, evenRealInclusion_evenRealSchwartzMul, evenRealInclusion_kdvSoliton]

/-- **Linearized KdV operator in Banach-algebra form**: for every `γ ≠ 0`, `s > 1 / 2`, and
`w ∈ H_e^s(ℝ)`, `𝓛_{KdV, s} w = w - 2γ · J_{\mathrm{phys}}^{-2}(σ_γ · w)`. -/
theorem kdvLinearizedOp_eq_sub_mul {γ s : ℝ} (hγ : γ ≠ 0) (hs : (1 / 2 : ℝ) < s)
    (w : EvenRealBesselSpace s) :
    kdvLinearizedOp s w =
      w - (2 * γ) • (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealAlgMul hs (kdvSoliton γ s) w)) := by
  rw [kdvLinearizedOp_apply, kdvCompactOp_apply]
  congr 1
  have hprod : (2 * γ : ℝ) • evenRealAlgMul hs (kdvSoliton γ s) w =
      (3 : ℝ) • evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even w := by
    rw [← smul_apply, ← map_smul, two_mul_smul_kdvSoliton hγ s, map_smul,
      smul_apply, evenRealAlgMul_kdvSechSq]
  rw [← map_smul (physBesselEquiv s 2).symm, ← map_smul (evenRealInclusion _),
    ← hprod, map_smul, map_smul]

/-! ### Physical-Bessel-conjugated multiplication operator on `H_e^s(ℝ)` (`1 ≤ s`) -/

/-- **Physical-Bessel-conjugated multiplication operator**
`J_{\mathrm{phys}}^{-2} ∘ M_{s, s - 2, s - 2}(f, ·) ∘ J_{\mathrm{phys}}^2 : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`
for `1 ≤ s` and `f ∈ H_e^s(ℝ)`. -/
def physBesselConjMul {s : ℝ} (hs : 1 ≤ s) (f : EvenRealBesselSpace s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    ((evenRealMul (a := s) (b := s - 2) (r := s - 2)
      (by linarith) le_rfl (by linarith) (by linarith) f).comp
      (physBesselEquiv s 2).toContinuousLinearMap)

theorem physBesselConjMul_def {s : ℝ} (hs : 1 ≤ s) (f : EvenRealBesselSpace s) :
    physBesselConjMul hs f =
      (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
        ((evenRealMul (a := s) (b := s - 2) (r := s - 2)
          (by linarith) le_rfl (by linarith) (by linarith) f).comp
          (physBesselEquiv s 2).toContinuousLinearMap) := by rfl

theorem physBesselConjMul_apply {s : ℝ} (hs : 1 ≤ s) (f u : EvenRealBesselSpace s) :
    physBesselConjMul hs f u =
      (physBesselEquiv s 2).symm
        (evenRealMul (by linarith : s - 2 ≤ s) le_rfl
          (by linarith : 0 ≤ s + (s - 2))
          (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2))
          f (physBesselEquiv s 2 u)) := by rfl

@[simp]
theorem physBesselConjMul_zero {s : ℝ} (hs : 1 ≤ s) :
    physBesselConjMul hs 0 = 0 := by
  ext u
  simp [physBesselConjMul_apply]

theorem physBesselConjMul_add {s : ℝ} (hs : 1 ≤ s) (f g : EvenRealBesselSpace s) :
    physBesselConjMul hs (f + g) = physBesselConjMul hs f + physBesselConjMul hs g := by
  ext u
  simp [physBesselConjMul_apply]

theorem physBesselConjMul_sub {s : ℝ} (hs : 1 ≤ s) (f g : EvenRealBesselSpace s) :
    physBesselConjMul hs (f - g) = physBesselConjMul hs f - physBesselConjMul hs g := by
  ext u
  simp [physBesselConjMul_apply]

theorem physBesselConjMul_smul {s : ℝ} (hs : 1 ≤ s) (c : ℝ) (f : EvenRealBesselSpace s) :
    physBesselConjMul hs (c • f) = c • physBesselConjMul hs f := by
  ext u
  simp [physBesselConjMul_apply]

/-- **Operator norm bound for `physBesselConjMul`**: for `1 ≤ s` and `f ∈ H_e^s(ℝ)`,
`‖J_{\mathrm{phys}}^{-2} (f · J_{\mathrm{phys}}^2 ·)‖ ≤ (2π)^2 K_{s, s - 2, 2 - s} ‖f‖`. -/
theorem norm_physBesselConjMul_le {s : ℝ} (hs : 1 ≤ s) (f : EvenRealBesselSpace s) :
    ‖physBesselConjMul hs f‖ ≤
      (2 * Real.pi) ^ (2 : ℝ) * selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ := by
  have hinv :
      ‖((physBesselEquiv s 2).symm : EvenRealBesselSpace (s - 2) →L[ℝ] EvenRealBesselSpace s)‖ ≤
        1 := by
    have h := norm_physBesselEquiv_symm_le s 2
    rwa [show max (-(2 : ℝ)) 0 = 0 by norm_num, Real.rpow_zero] at h
  have hfwd :
      ‖(physBesselEquiv s 2 : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2))‖ ≤
        (2 * Real.pi) ^ (2 : ℝ) := by
    have h := norm_physBesselEquiv_le s 2
    rwa [show max (2 : ℝ) 0 = 2 by norm_num] at h
  have hmul :
      ‖evenRealMul (a := s) (b := s - 2) (r := s - 2)
        (by linarith) le_rfl (by linarith) (by linarith) f‖ ≤
        selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ := by
    simpa only [show -(s - 2) = 2 - s by ring] using
      norm_evenRealMul_apply_le (by linarith : s - 2 ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - 2))
        (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2)) f
  have h1 := ContinuousLinearMap.opNorm_comp_le
    ((physBesselEquiv s 2).symm.toContinuousLinearMap)
    ((evenRealMul (a := s) (b := s - 2) (r := s - 2)
      (by linarith) le_rfl (by linarith) (by linarith) f).comp
      (physBesselEquiv s 2).toContinuousLinearMap)
  have h2 := ContinuousLinearMap.opNorm_comp_le
    (evenRealMul (a := s) (b := s - 2) (r := s - 2)
      (by linarith) le_rfl (by linarith) (by linarith) f)
    (physBesselEquiv s 2).toContinuousLinearMap
  have h3 :
      ‖(evenRealMul (a := s) (b := s - 2) (r := s - 2)
        (by linarith) le_rfl (by linarith) (by linarith) f).comp
          (physBesselEquiv s 2).toContinuousLinearMap‖ ≤
        (selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖) * (2 * Real.pi) ^ (2 : ℝ) :=
    h2.trans (mul_le_mul hmul hfwd (norm_nonneg _)
      (mul_nonneg (selbergTesfahunConst_nonneg _ _ _) (norm_nonneg f)))
  calc ‖physBesselConjMul hs f‖
      ≤ ‖((physBesselEquiv s 2).symm :
          EvenRealBesselSpace (s - 2) →L[ℝ] EvenRealBesselSpace s)‖ *
        ‖(evenRealMul (a := s) (b := s - 2) (r := s - 2)
          (by linarith) le_rfl (by linarith) (by linarith) f).comp
            (physBesselEquiv s 2).toContinuousLinearMap‖ := h1
    _ ≤ 1 * ((selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖) * (2 * Real.pi) ^ (2 : ℝ)) :=
        mul_le_mul hinv h3 (norm_nonneg _) zero_le_one
    _ = (2 * Real.pi) ^ (2 : ℝ) * selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ := by ring

theorem norm_physBesselConjMul_apply_le {s : ℝ} (hs : 1 ≤ s)
    (f u : EvenRealBesselSpace s) :
    ‖physBesselConjMul hs f u‖ ≤
      (2 * Real.pi) ^ (2 : ℝ) * selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ * ‖u‖ :=
  (physBesselConjMul hs f).le_of_opNorm_le (norm_physBesselConjMul_le hs f) u

/-- Action of `physBesselConjMul hs f` on `J_{\mathrm{phys}}^{-2} g`: cancels `J_{\mathrm{phys}}^2`.
-/
theorem physBesselConjMul_apply_physBesselEquiv_symm {s : ℝ} (hs : 1 ≤ s)
    (f : EvenRealBesselSpace s) (g : EvenRealBesselSpace (s - 2)) :
    physBesselConjMul hs f ((physBesselEquiv s 2).symm g) =
      (physBesselEquiv s 2).symm
        (evenRealMul (by linarith : s - 2 ≤ s) le_rfl
          (by linarith : 0 ≤ s + (s - 2))
          (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2))
          f g) := by
  rw [physBesselConjMul_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Higher-regularity compatibility of `physBesselConjMul`: on `J_{\mathrm{phys}}^{-2} h` with
`h ∈ H_e^s(ℝ)`, `(J_{\mathrm{phys}}^{-2} f J_{\mathrm{phys}}^2)(J_{\mathrm{phys}}^{-2} h)` equals
`J_{\mathrm{phys}}^{-2}(f · h)`. -/
theorem physBesselConjMul_eq_on_higher {s : ℝ} (hs : 1 ≤ s)
    (f h : EvenRealBesselSpace s) :
    physBesselConjMul hs f
        ((physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s) h)) =
      (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) f h)) := by
  rw [physBesselConjMul_apply_physBesselEquiv_symm]
  congr 1
  rw [evenRealMul_evenRealInclusion_right (by linarith : s - 2 ≤ s) (by linarith : s - 2 ≤ s)
    le_rfl (by linarith : 0 ≤ s + (s - 2)) (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2)),
    evenRealAlgMul_def, evenRealInclusion_evenRealMul]

end BesselPotentialSpace

module

public import PaperLib.Geometry.Manifold.CartanCalculus

/-!
# Generalized Tangent Bundle, Neutral Pairing, Dorfman Bracket, and `B`-Field Gauge

On a `C^∞` real manifold `M` modeled on a real normed space `E`, smooth global sections
`GeneralizedTangentSection I M` (`Γ(𝕋M) = 𝔛(M) × Ω¹(M)`) of the generalized tangent bundle
`𝕋M = TM ⊕ T*M` carry the foundational structures of Courant–Dirac geometry:

1. **Neutral pairing, anchor, and `B`-field gauge twists**: `TauCeti.courantPairing`,
   `TauCeti.courantAnchor`, `TauCeti.bFieldGauge`, `TauCeti.bFieldGaugeEquiv`, orthogonality
   `TauCeti.courantPairing_bFieldGauge`, two-form graphs `TauCeti.twoFormGraph`, and isotropy
   `TauCeti.IsCourantIsotropic`.
2. **Differential lift and Dorfman brackets**: `TauCeti.courantDiffLift`, the `H`-twisted Dorfman
   bracket `TauCeti.twistedDorfmanBracket`, the untwisted bracket `TauCeti.dorfmanBracket`, and the
   Dirac subalgebra predicates `TauCeti.IsTwistedDiracSubalgebra` and `TauCeti.IsDiracSubalgebra`.

## Main declarations

- `TauCeti.GeneralizedTangentSection`, `TauCeti.courantPairing`, `TauCeti.courantAnchor`,
  `TauCeti.bFieldGauge`, `TauCeti.bFieldGaugeEquiv`, `TauCeti.twoFormGraph`,
  `TauCeti.IsCourantIsotropic`.
- `TauCeti.courantDiffLift`, `TauCeti.twistedDorfmanBracket`, `TauCeti.dorfmanBracket`,
  `TauCeti.IsTwistedDiracSubalgebra`, `TauCeti.IsDiracSubalgebra`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Generalized tangent sections, neutral pairing, Dorfman bracket, and `B`-field gauge -/

namespace TauCeti

section GeneralizedTangentCarrier
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Smooth global sections `Γ(𝕋M) = 𝔛(M) × Ω¹(M)` of the generalized tangent bundle
`𝕋M = TM ⊕ T*M`. -/
abbrev GeneralizedTangentSection (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] : Type _ :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × SmoothForm I M ℝ 1

end GeneralizedTangentCarrier

section GeneralizedTangentDefs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section SmoothnessOne
variable [IsManifold I 1 M]

/-- Neutral symmetric `C^∞⟮I, M; ℝ⟯`-bilinear pairing on `GeneralizedTangentSection I M`, sending
`(X, α)` and `(Y, β)` at `x` to `α_x(Y(x)) + β_x(X(x))`. -/
def courantPairing : GeneralizedTangentSection I M →ₗ[C^∞⟮I, M; ℝ⟯]
      GeneralizedTangentSection I M →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun e₁ e₂ ↦ SmoothForm.evalVectorField e₁.2 e₂.1 + SmoothForm.evalVectorField e₂.2 e₁.1)
    (fun _ _ _ ↦ by simp; abel)
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_add])
    (fun _ _ _ ↦ by simp; abel)
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_add])

/-- Pointwise formula for `courantPairing` via `SmoothForm.degreeOneEquiv`. -/
theorem courantPairing_def (e₁ e₂ : GeneralizedTangentSection I M) (x : M) :
    courantPairing e₁ e₂ x =
      SmoothForm.degreeOneEquiv e₁.2 x (e₂.1 x) + SmoothForm.degreeOneEquiv e₂.2 x (e₁.1 x) := by
  change (SmoothForm.evalVectorField e₁.2 e₂.1 + SmoothForm.evalVectorField e₂.2 e₁.1) x = _
  rw [ContMDiffMap.coe_add, Pi.add_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.evalVectorField_apply]

/-- Pointwise evaluation formula `⟨(X, α), (Y, β)⟩(x) = α_x(Y(x)) + β_x(X(x))`. -/
@[simp, grind =] theorem courantPairing_apply (e₁ e₂ : GeneralizedTangentSection I M) (x : M) :
    courantPairing e₁ e₂ x = e₁.2.val x ![e₂.1 x] + e₂.2.val x ![e₁.1 x] := by
  rw [courantPairing_def, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Symmetry `⟨e₁, e₂⟩ = ⟨e₂, e₁⟩` of `courantPairing`. -/
theorem courantPairing_symm (e₁ e₂ : GeneralizedTangentSection I M) :
    courantPairing e₁ e₂ = courantPairing e₂ e₁ :=
  ContMDiffMap.ext fun x ↦ by rw [courantPairing_apply, courantPairing_apply, add_comm]

/-- Diagonal evaluation `⟨e, e⟩(x) = 2 * α_x(X(x))` of `courantPairing`. -/
theorem courantPairing_self_apply (e : GeneralizedTangentSection I M) (x : M) :
    courantPairing e e x = 2 * e.2.val x ![e.1 x] := by rw [courantPairing_apply, two_mul]

/-- Generalized anchor `pr₁ : Γ(𝕋M) →ₗ[C^∞(M, ℝ)] 𝔛(M)` projecting onto the vector-field slot. -/
def courantAnchor :
    GeneralizedTangentSection I M →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  LinearMap.fst C^∞⟮I, M; ℝ⟯ _ _

/-- Applying `courantAnchor` to `(X, α)` returns its vector-field component `X`. -/
@[simp, grind =] theorem courantAnchor_apply (e : GeneralizedTangentSection I M) :
    courantAnchor e = e.1 := by rfl

/-- `B`-field gauge transformation `e^B(X, α) = (X, α + ι_X B)` as a `C^∞(M, ℝ)`-linear map. -/
def bFieldGauge (B : SmoothForm I M ℝ 2) :
    GeneralizedTangentSection I M →ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M where
  toFun e := (e.1, e.2 + B.interior e.1)
  map_add' e₁ e₂ := Prod.ext rfl (by simp [add_add_add_comm])
  map_smul' f e := Prod.ext rfl (by simp [smul_add])

/-- Definitional formula `bFieldGauge B (X, α) = (X, α + ι_X B)`. -/
theorem bFieldGauge_def (B : SmoothForm I M ℝ 2) (e : GeneralizedTangentSection I M) :
    bFieldGauge B e = (e.1, e.2 + B.interior e.1) := by rfl

/-- Vector-field component of `bFieldGauge B e`. -/
@[simp, grind =] theorem bFieldGauge_fst (B : SmoothForm I M ℝ 2)
    (e : GeneralizedTangentSection I M) : (bFieldGauge B e).1 = e.1 := by rfl

/-- One-form component of `bFieldGauge B e`. -/
@[simp, grind =] theorem bFieldGauge_snd (B : SmoothForm I M ℝ 2)
    (e : GeneralizedTangentSection I M) : (bFieldGauge B e).2 = e.2 + B.interior e.1 := by rfl

/-- The `B`-field gauge transformation for `B = 0` is the identity map. -/
@[simp, grind =] theorem bFieldGauge_zero :
    bFieldGauge (0 : SmoothForm I M ℝ 2) = LinearMap.id := by
  refine LinearMap.ext fun e ↦ Prod.ext ?_ ?_ <;> simp

/-- Composition law `e^{B₁} ∘ e^{B₂} = e^{B₁ + B₂}` for `B`-field gauge transformations. -/
@[simp, grind =] theorem bFieldGauge_comp (B₁ B₂ : SmoothForm I M ℝ 2) :
    (bFieldGauge B₁).comp (bFieldGauge B₂) = bFieldGauge (B₁ + B₂) :=
  LinearMap.ext fun e ↦ Prod.ext (by simp) (by simp [add_assoc, add_comm (B₁.interior e.1)])

/-- Applied composition law `e^{B₁}(e^{B₂}(e)) = e^{B₁ + B₂}(e)`. -/
@[simp, grind =] theorem bFieldGauge_comp_apply (B₁ B₂ : SmoothForm I M ℝ 2)
    (e : GeneralizedTangentSection I M) :
    bFieldGauge B₁ (bFieldGauge B₂ e) = bFieldGauge (B₁ + B₂) e :=
  LinearMap.congr_fun (bFieldGauge_comp B₁ B₂) e

/-- `B`-field gauge transformation bundled as a `C^∞(M, ℝ)`-linear equivalence with inverse
`bFieldGauge (-B)`. -/
def bFieldGaugeEquiv (B : SmoothForm I M ℝ 2) :
    GeneralizedTangentSection I M ≃ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M :=
  LinearEquiv.ofLinearMap (bFieldGauge B) (bFieldGauge (-B))
    (by rw [bFieldGauge_comp, add_neg_cancel, bFieldGauge_zero])
    (by rw [bFieldGauge_comp, neg_add_cancel, bFieldGauge_zero])

/-- Underlying map of `bFieldGaugeEquiv B` is `bFieldGauge B`. -/
@[simp, grind =] theorem bFieldGaugeEquiv_apply (B : SmoothForm I M ℝ 2)
    (e : GeneralizedTangentSection I M) : bFieldGaugeEquiv B e = bFieldGauge B e := by rfl

/-- Inverse of `bFieldGaugeEquiv B` is `bFieldGaugeEquiv (-B)`. -/
@[simp, grind =] theorem bFieldGaugeEquiv_symm (B : SmoothForm I M ℝ 2) :
    (bFieldGaugeEquiv B).symm = bFieldGaugeEquiv (-B) := by ext e : 1; rfl

/-- `bFieldGaugeEquiv 0` is the identity equivalence. -/
@[simp, grind =] theorem bFieldGaugeEquiv_zero :
    bFieldGaugeEquiv (0 : SmoothForm I M ℝ 2) = LinearEquiv.refl _ _ := by ext e : 1; simp

/-- `B`-field gauge transformations are orthogonal with respect to `courantPairing`. -/
@[simp, grind =] theorem courantPairing_bFieldGauge (B : SmoothForm I M ℝ 2)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    courantPairing (bFieldGauge B e₁) (bFieldGauge B e₂) = courantPairing e₁ e₂ := by
  ext x
  rw [courantPairing_apply, courantPairing_apply, bFieldGauge_fst, bFieldGauge_fst,
    bFieldGauge_snd, bFieldGauge_snd, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
    Pi.add_apply, Pi.add_apply, add_apply, add_apply, SmoothForm.interior_apply,
    SmoothForm.interior_apply]
  have hswap : B.val x ![e₂.1 x, e₁.1 x] = -B.val x ![e₁.1 x, e₂.1 x] := by
    simpa using (B.val x).map_swap ![e₁.1 x, e₂.1 x] Fin.zero_ne_one
  change e₁.2.val x ![e₂.1 x] + B.val x ![e₁.1 x, e₂.1 x] +
      (e₂.2.val x ![e₁.1 x] + B.val x ![e₂.1 x, e₁.1 x]) = _
  rw [hswap]; ring

/-- `B`-field gauge transformations preserve the generalized anchor `courantAnchor`. -/
@[grind =] theorem courantAnchor_bFieldGauge (B : SmoothForm I M ℝ 2)
    (e : GeneralizedTangentSection I M) : courantAnchor (bFieldGauge B e) = courantAnchor e := by
  rfl

/-- Graph `L_σ = {(X, ι_X σ) | X ∈ 𝔛(M)}` of a smooth two-form `σ` inside `Γ(𝕋M)`. -/
def twoFormGraph (σ : SmoothForm I M ℝ 2) :
    Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M) :=
  LinearMap.range ((bFieldGauge σ).comp (LinearMap.inl C^∞⟮I, M; ℝ⟯ _ _))

/-- `twoFormGraph σ` is the image of `𝔛(M) × {0}` under the `B`-field gauge map `bFieldGauge σ`. -/
theorem twoFormGraph_eq_map_bFieldGauge (σ : SmoothForm I M ℝ 2) : twoFormGraph σ =
      Submodule.map (bFieldGauge σ) (LinearMap.range (LinearMap.inl C^∞⟮I, M; ℝ⟯ _ _)) :=
  LinearMap.range_comp _ _

/-- Membership criterion for `twoFormGraph σ`: `(X, α) ∈ L_σ` iff `α = ι_X σ`. -/
@[simp, grind =] theorem mem_twoFormGraph_iff (σ : SmoothForm I M ℝ 2)
    (e : GeneralizedTangentSection I M) : e ∈ twoFormGraph σ ↔ e.2 = σ.interior e.1 := by
  rw [twoFormGraph, LinearMap.mem_range]
  exact ⟨by rintro ⟨X, rfl⟩; simp, fun h ↦ ⟨e.1, Prod.ext rfl (by simpa using h.symm)⟩⟩

/-- A `C^∞(M, ℝ)`-submodule `L ⊆ Γ(𝕋M)` is isotropic with respect to `courantPairing` if
`⟨e₁, e₂⟩ = 0` for all `e₁, e₂ ∈ L`. -/
def IsCourantIsotropic (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ L → ∀ ⦃e₂⦄, e₂ ∈ L → courantPairing e₁ e₂ = 0

/-- Unfolding characterization of `TauCeti.IsCourantIsotropic`. -/
@[simp, grind =] theorem isCourantIsotropic_iff
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) :
    IsCourantIsotropic L ↔ ∀ e₁ ∈ L, ∀ e₂ ∈ L, courantPairing e₁ e₂ = 0 := Iff.rfl

/-- Every isotropic generalized-tangent section satisfies `α_x(X(x)) = 0` pointwise. -/
theorem IsCourantIsotropic.apply_self_eq_zero
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)} (hL : IsCourantIsotropic L)
    {e : GeneralizedTangentSection I M} (he : e ∈ L) (x : M) : e.2.val x ![e.1 x] = 0 := by
  have hx := congrArg (· x) (hL he he)
  rw [courantPairing_self_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx; linarith

/-- The graph `twoFormGraph σ` of any smooth two-form `σ` is isotropic under `courantPairing`. -/
theorem isCourantIsotropic_twoFormGraph (σ : SmoothForm I M ℝ 2) :
    IsCourantIsotropic (twoFormGraph σ) := by
  intro e₁ he₁ e₂ he₂
  have h1 : e₁ = bFieldGauge σ (e₁.1, 0) :=
    Prod.ext rfl (by simp [(mem_twoFormGraph_iff σ e₁).mp he₁])
  have h2 : e₂ = bFieldGauge σ (e₂.1, 0) :=
    Prod.ext rfl (by simp [(mem_twoFormGraph_iff σ e₂).mp he₂])
  rw [h1, h2, courantPairing_bFieldGauge]; ext x; simp

end SmoothnessOne

section SmoothnessInfty
variable [IsManifold I ∞ M]

/-- Differential lift `𝓓 : C^∞(M, ℝ) →ₗ[ℝ] Γ(𝕋M)` sending `f` to `(0, df)`. -/
def courantDiffLift : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] GeneralizedTangentSection I M :=
  (LinearMap.inr ℝ _ _).comp SmoothForm.extDerivDerivation.toLinearMap

/-- Definitional formula `courantDiffLift f = (0, df)`. -/
theorem courantDiffLift_def (f : C^∞⟮I, M; ℝ⟯) :
    courantDiffLift (I := I) f = (0, mextDerivₗ I 0 (SmoothForm.ofFunction f)) := by
  change (0, SmoothForm.extDerivDerivation f) = _; rw [SmoothForm.extDerivDerivation_apply]

/-- Vector-field component of `courantDiffLift f` vanishes. -/
@[simp, grind =] theorem courantDiffLift_fst (f : C^∞⟮I, M; ℝ⟯) :
    (courantDiffLift (I := I) f).1 = 0 := by rfl

/-- One-form component of `courantDiffLift f` is `df`. -/
@[simp, grind =] theorem courantDiffLift_snd (f : C^∞⟮I, M; ℝ⟯) :
    (courantDiffLift (I := I) f).2 = mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  rw [courantDiffLift_def]

/-- The generalized anchor of a differential lift `𝓓 f` vanishes. -/
@[grind =] theorem courantAnchor_courantDiffLift (f : C^∞⟮I, M; ℝ⟯) :
    courantAnchor (courantDiffLift (I := I) f) = 0 := by rfl

/-- Leibniz rule `𝓓(f * g) = f • 𝓓 g + g • 𝓓 f` for `courantDiffLift`. -/
theorem courantDiffLift_mul (f g : C^∞⟮I, M; ℝ⟯) : courantDiffLift (I := I) (f * g) =
      f • courantDiffLift (I := I) g + g • courantDiffLift (I := I) f := Prod.ext (by simp) <| by
    simpa only [Prod.smul_snd, Prod.snd_add, courantDiffLift_snd,
      ← SmoothForm.extDerivDerivation_apply] using SmoothForm.extDerivDerivation.leibniz f g

/-- Pairing a generalized tangent section `e` on the right with `𝓓 f` yields `pr₁(e)(f)`. -/
@[simp, grind =] theorem courantPairing_courantDiffLift_right (e : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    courantPairing e (courantDiffLift f) = vectorFieldDerivation (courantAnchor e) f := by
  ext x
  rw [courantPairing_apply, courantDiffLift_fst, courantDiffLift_snd, ContMDiffSection.coe_zero,
    Pi.zero_apply, (e.2.val x).map_coord_zero 0 (by simp), zero_add,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply]

/-- Pairing `𝓓 f` on the left with a generalized tangent section `e` yields `pr₁(e)(f)`. -/
@[simp, grind =] theorem courantPairing_courantDiffLift_left (f : C^∞⟮I, M; ℝ⟯)
    (e : GeneralizedTangentSection I M) :
    courantPairing (courantDiffLift f) e = vectorFieldDerivation (courantAnchor e) f := by
  rw [courantPairing_symm, courantPairing_courantDiffLift_right]

section FiniteDim
variable [FiniteDimensional ℝ E]

/-- `H`-twisted Dorfman bracket `⟦(X, α), (Y, β)⟧_H = ([X, Y], L_X β - ι_Y dα + ι_Y ι_X H)` on
`GeneralizedTangentSection I M` for `H_flux : SmoothForm I M ℝ 3`. -/
def twistedDorfmanBracket (H_flux : SmoothForm I M ℝ 3) : GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M := LinearMap.mk₂ ℝ
    (fun e₁ e₂ ↦ ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1,
      SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I 1 e₁.2).interior e₂.1 +
        (H_flux.interior e₁.1).interior e₂.1))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_sub, smul_add]))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_sub, smul_add]))

/-- Definitional expansion of `twistedDorfmanBracket H_flux e₁ e₂`. -/
theorem twistedDorfmanBracket_def (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) : twistedDorfmanBracket H_flux e₁ e₂ =
      ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1,
        SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I 1 e₁.2).interior e₂.1 +
          (H_flux.interior e₁.1).interior e₂.1) := by rfl

/-- Vector-field component of `twistedDorfmanBracket H_flux e₁ e₂`. -/
@[simp, grind =] theorem twistedDorfmanBracket_fst (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedDorfmanBracket H_flux e₁ e₂).1 = (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by rfl

/-- One-form component of `twistedDorfmanBracket H_flux e₁ e₂`. -/
@[simp, grind =] theorem twistedDorfmanBracket_snd (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedDorfmanBracket H_flux e₁ e₂).2 =
      SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I 1 e₁.2).interior e₂.1 +
        (H_flux.interior e₁.1).interior e₂.1 := by rfl

/-- `courantAnchor` intertwines `twistedDorfmanBracket H_flux` with the vector-field Lie bracket. -/
@[grind =] theorem courantAnchor_twistedDorfmanBracket (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) : courantAnchor (twistedDorfmanBracket H_flux e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (courantAnchor e₁) (courantAnchor e₂) := by rfl

/-- Untwisted (standard) Dorfman bracket `⟦·, ·⟧ = ⟦·, ·⟧_0` on `GeneralizedTangentSection I M`. -/
def dorfmanBracket : GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M :=
  twistedDorfmanBracket (0 : SmoothForm I M ℝ 3)

/-- Definitional identity `dorfmanBracket = twistedDorfmanBracket 0`. -/
theorem dorfmanBracket_def :
    dorfmanBracket (I := I) (M := M) = twistedDorfmanBracket (0 : SmoothForm I M ℝ 3) := by rfl

/-- Vector-field component of `dorfmanBracket e₁ e₂`. -/
@[simp, grind =] theorem dorfmanBracket_fst (e₁ e₂ : GeneralizedTangentSection I M) :
    (dorfmanBracket e₁ e₂).1 = (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by rfl

/-- One-form component of `dorfmanBracket e₁ e₂`. -/
@[simp, grind =] theorem dorfmanBracket_snd (e₁ e₂ : GeneralizedTangentSection I M) :
    (dorfmanBracket e₁ e₂).2 =
      SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I 1 e₁.2).interior e₂.1 := by
  simp [dorfmanBracket_def]

/-- `courantAnchor` intertwines `dorfmanBracket` with the vector-field Lie bracket. -/
@[grind =] theorem courantAnchor_dorfmanBracket (e₁ e₂ : GeneralizedTangentSection I M) :
    courantAnchor (dorfmanBracket e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (courantAnchor e₁) (courantAnchor e₂) := by rfl

/-- A `C^∞(M, ℝ)`-submodule `L ⊆ Γ(𝕋M)` is an `H`-twisted Dirac subalgebra if `L` is isotropic
under `courantPairing` and closed under `twistedDorfmanBracket H_flux`. -/
def IsTwistedDiracSubalgebra (H_flux : SmoothForm I M ℝ 3)
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) : Prop :=
  IsCourantIsotropic L ∧ ∀ ⦃e₁⦄, e₁ ∈ L → ∀ ⦃e₂⦄, e₂ ∈ L → twistedDorfmanBracket H_flux e₁ e₂ ∈ L

/-- Unfolding characterization of `TauCeti.IsTwistedDiracSubalgebra`. -/
@[simp, grind =] theorem isTwistedDiracSubalgebra_iff (H_flux : SmoothForm I M ℝ 3)
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) :
    IsTwistedDiracSubalgebra H_flux L ↔
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, courantPairing e₁ e₂ = 0) ∧
        ∀ e₁ ∈ L, ∀ e₂ ∈ L, twistedDorfmanBracket H_flux e₁ e₂ ∈ L := Iff.rfl

/-- Every `H`-twisted Dirac subalgebra is isotropic with respect to `courantPairing`. -/
theorem IsTwistedDiracSubalgebra.isCourantIsotropic {H_flux : SmoothForm I M ℝ 3}
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
    (hL : IsTwistedDiracSubalgebra H_flux L) : IsCourantIsotropic L := hL.1

/-- Closure of an `H`-twisted Dirac subalgebra under `twistedDorfmanBracket H_flux`. -/
theorem IsTwistedDiracSubalgebra.mem_twistedDorfmanBracket {H_flux : SmoothForm I M ℝ 3}
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
    (hL : IsTwistedDiracSubalgebra H_flux L) {e₁ e₂ : GeneralizedTangentSection I M}
    (he₁ : e₁ ∈ L) (he₂ : e₂ ∈ L) : twistedDorfmanBracket H_flux e₁ e₂ ∈ L := hL.2 he₁ he₂

/-- Untwisted Dirac subalgebra of `Γ(𝕋M)`, i.e., an isotropic `C^∞(M, ℝ)`-submodule closed under
the standard Dorfman bracket `dorfmanBracket`. -/
def IsDiracSubalgebra (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) : Prop :=
  IsTwistedDiracSubalgebra (0 : SmoothForm I M ℝ 3) L

/-- Definitional equivalence between `IsDiracSubalgebra L` and `IsTwistedDiracSubalgebra 0 L`. -/
theorem isDiracSubalgebra_def (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) :
    IsDiracSubalgebra L ↔ IsTwistedDiracSubalgebra (0 : SmoothForm I M ℝ 3) L := Iff.rfl

/-- Unfolding characterization of `TauCeti.IsDiracSubalgebra`. -/
@[simp, grind =] theorem isDiracSubalgebra_iff
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) : IsDiracSubalgebra L ↔
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, courantPairing e₁ e₂ = 0) ∧
        ∀ e₁ ∈ L, ∀ e₂ ∈ L, dorfmanBracket e₁ e₂ ∈ L := Iff.rfl

/-- Viewing an untwisted Dirac subalgebra as a `0`-twisted Dirac subalgebra. -/
theorem IsDiracSubalgebra.isTwistedDiracSubalgebra
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)} (hL : IsDiracSubalgebra L) :
    IsTwistedDiracSubalgebra (0 : SmoothForm I M ℝ 3) L := hL

/-- Every untwisted Dirac subalgebra is isotropic with respect to `courantPairing`. -/
theorem IsDiracSubalgebra.isCourantIsotropic
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)} (hL : IsDiracSubalgebra L) :
    IsCourantIsotropic L := hL.1

/-- Closure of an untwisted Dirac subalgebra under `dorfmanBracket`. -/
theorem IsDiracSubalgebra.mem_dorfmanBracket
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)} (hL : IsDiracSubalgebra L)
    {e₁ e₂ : GeneralizedTangentSection I M} (he₁ : e₁ ∈ L) (he₂ : e₂ ∈ L) :
    dorfmanBracket e₁ e₂ ∈ L := hL.2 he₁ he₂

end FiniteDim
end SmoothnessInfty
end GeneralizedTangentDefs

end TauCeti

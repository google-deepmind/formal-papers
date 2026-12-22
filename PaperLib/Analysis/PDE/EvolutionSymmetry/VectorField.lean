module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Point Vector Fields, Coordinate Partials, and Invariance for `(1+1)`-Dimensional Evolution PDEs

Coordinate-level Lie point symmetry infrastructure on the `(1+1)`-dimensional base space
`ℝ × ℝ × ℝ` with coordinates `(x, t, u)`:

* `PointVectorField2D` (`ξ ∂_x + η ∂_t + φ ∂_u`), pointwise `ℝ`-module instances, and canonical
  translation and scaling generators (`transX`, `transT`, `transU`, `scaleX`, `scaleT`, `scaleU`).
* Coordinate partial derivatives `partialX`, `partialT`, `partialU`, Fréchet coordinate expansion
  `fderiv_base_eq_coord_sum`, `C^{n+1} → C^n` regularity, and Schwarz symmetry of mixed partials.
* Directional action `actionBase` and Lie bracket `lieBracket` with skew-symmetry, bilinearity,
  coordinate expansions, and the commutator identity `actionBase_lieBracket`.
* Infinitesimal flows `IsInfinitesimalFlowAt` and their Taylor-1 expansion
  `IsInfinitesimalFlowAt.isLittleO_sub`, invariant functions `IsInvariantFuncOn`, invariant
  surfaces `IsInvariantSurfaceOn`, and the invariant-ansatz theorem
  `isInvariantSurfaceOn_of_invariant_ansatz`.
* Concrete non-degenerate witnesses (`[transX, transT] = 0`, `[scaleT, transT] = -transT`,
  flows, and traveling-wave and scaling similarity ansätze).

## Main declarations

* `EvolutionSymmetry.PointVectorField2D`, `EvolutionSymmetry.PointVectorField2D.transX`,
  `EvolutionSymmetry.PointVectorField2D.transT`, `EvolutionSymmetry.PointVectorField2D.transU`,
  `EvolutionSymmetry.PointVectorField2D.scaleX`, `EvolutionSymmetry.PointVectorField2D.scaleT`,
  `EvolutionSymmetry.PointVectorField2D.scaleU`.
* `EvolutionSymmetry.partialX`, `EvolutionSymmetry.partialT`, `EvolutionSymmetry.partialU`,
  `EvolutionSymmetry.fderiv_base_eq_coord_sum`, `EvolutionSymmetry.contDiffAt_partialX`,
  `EvolutionSymmetry.contDiffAt_partialT`, `EvolutionSymmetry.contDiffAt_partialU`,
  `EvolutionSymmetry.partialX_partialT_eq`, `EvolutionSymmetry.partialX_partialU_eq`,
  `EvolutionSymmetry.partialT_partialU_eq`.
* `EvolutionSymmetry.PointVectorField2D.actionBase`,
  `EvolutionSymmetry.PointVectorField2D.actionBase_eq_coord_sum`,
  `EvolutionSymmetry.PointVectorField2D.lieBracket`,
  `EvolutionSymmetry.PointVectorField2D.lieBracket_coord_sum`,
  `EvolutionSymmetry.PointVectorField2D.actionBase_lieBracket`.
* `EvolutionSymmetry.PointVectorField2D.IsInfinitesimalFlowAt`,
  `EvolutionSymmetry.PointVectorField2D.IsInfinitesimalFlowAt.isLittleO_sub`,
  `EvolutionSymmetry.PointVectorField2D.IsInvariantFuncOn`,
  `EvolutionSymmetry.PointVectorField2D.IsInvariantSurfaceOn`,
  `EvolutionSymmetry.PointVectorField2D.isInvariantSurfaceOn_of_invariant_ansatz`.

## References

* Mehdi Nadjafikhah, Saeed Dodangeh, *Group analysis for generalized reaction-diffusion
  convection equation*, arXiv:1007.1113 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Topology
open scoped ContDiff

namespace EvolutionSymmetry

/-! ### Private projection and calculus helpers -/
section Helpers
private lemma hasDerivAt_lineX (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (τ, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
  (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2.1, p.2.2))

private lemma hasDerivAt_lineT (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (p.1, τ, p.2.2)) (0, 1, 0) p.2.1 :=
  (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))

private lemma hasDerivAt_lineU (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (p.1, p.2.1, τ)) (0, 0, 1) p.2.2 :=
  (hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))

private lemma fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ c * f p) z = c • fderiv ℝ f z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f z
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun p ↦ c * f p) z := fun h ↦
        hf ((funext fun p ↦ by field_simp : (fun p ↦ c⁻¹ * (c * f p)) = f) ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private lemma decomp_coord3 (δ : ℝ × ℝ × ℝ) :
    δ = δ.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + δ.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      δ.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
end Helpers

/-! ### 1. Point vector fields on `ℝ × ℝ × ℝ` -/

/-- A point vector field `ξ(x, t, u) ∂_x + η(x, t, u) ∂_t + φ(x, t, u) ∂_u` on base space
`ℝ × ℝ × ℝ`. -/
@[ext]
structure PointVectorField2D where
  /-- Coefficient of `∂_x`. -/
  xi : ℝ × ℝ × ℝ → ℝ
  /-- Coefficient of `∂_t`. -/
  eta : ℝ × ℝ × ℝ → ℝ
  /-- Coefficient of `∂_u`. -/
  phi : ℝ × ℝ × ℝ → ℝ

namespace PointVectorField2D

/-- Zero point vector field on `ℝ³`. -/
instance instZero : Zero PointVectorField2D := ⟨⟨0, 0, 0⟩⟩

/-- Pointwise addition of point vector fields on `ℝ³`. -/
instance instAdd : Add PointVectorField2D :=
  ⟨fun X Y ↦ ⟨X.xi + Y.xi, X.eta + Y.eta, X.phi + Y.phi⟩⟩

/-- Pointwise negation of a point vector field on `ℝ³`. -/
instance instNeg : Neg PointVectorField2D := ⟨fun X ↦ ⟨-X.xi, -X.eta, -X.phi⟩⟩

/-- Pointwise subtraction of point vector fields on `ℝ³`. -/
instance instSub : Sub PointVectorField2D :=
  ⟨fun X Y ↦ ⟨X.xi - Y.xi, X.eta - Y.eta, X.phi - Y.phi⟩⟩

/-- Pointwise scalar multiplication of a point vector field on `ℝ³` by `ℝ`. -/
instance instSMul : SMul ℝ PointVectorField2D := ⟨fun c X ↦ ⟨c • X.xi, c • X.eta, c • X.phi⟩⟩

section Simp
variable (c : ℝ) (X Y : PointVectorField2D) (p : ℝ × ℝ × ℝ)
lemma zero_xi : (0 : PointVectorField2D).xi p = 0 := by rfl

lemma zero_eta : (0 : PointVectorField2D).eta p = 0 := by rfl

lemma zero_phi : (0 : PointVectorField2D).phi p = 0 := by rfl

lemma add_xi : (X + Y).xi p = X.xi p + Y.xi p := by rfl

lemma add_eta : (X + Y).eta p = X.eta p + Y.eta p := by rfl

lemma add_phi : (X + Y).phi p = X.phi p + Y.phi p := by rfl

lemma neg_xi : (-X).xi p = -X.xi p := by rfl

lemma neg_eta : (-X).eta p = -X.eta p := by rfl

lemma neg_phi : (-X).phi p = -X.phi p := by rfl

lemma sub_xi : (X - Y).xi p = X.xi p - Y.xi p := by rfl

lemma sub_eta : (X - Y).eta p = X.eta p - Y.eta p := by rfl

lemma sub_phi : (X - Y).phi p = X.phi p - Y.phi p := by rfl

lemma smul_xi : (c • X).xi p = c * X.xi p := by rfl

lemma smul_eta : (c • X).eta p = c * X.eta p := by rfl

lemma smul_phi : (c • X).phi p = c * X.phi p := by rfl
attribute [simp] zero_xi zero_eta zero_phi add_xi add_eta add_phi neg_xi neg_eta neg_phi
  sub_xi sub_eta sub_phi smul_xi smul_eta smul_phi
end Simp

/-- Pointwise abelian group structure on `PointVectorField2D`. -/
instance instAddCommGroup : AddCommGroup PointVectorField2D where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Pointwise `ℝ`-vector space structure on `PointVectorField2D`. -/
instance instModule : Module ℝ PointVectorField2D where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

@[simp] lemma sum_xi {ι : Type*} (t : Finset ι) (f : ι → PointVectorField2D) (p : ℝ × ℝ × ℝ) :
    (∑ i ∈ t, f i).xi p = ∑ i ∈ t, (f i).xi p := by
  induction t using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]

@[simp] lemma sum_eta {ι : Type*} (t : Finset ι) (f : ι → PointVectorField2D) (p : ℝ × ℝ × ℝ) :
    (∑ i ∈ t, f i).eta p = ∑ i ∈ t, (f i).eta p := by
  induction t using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]

@[simp] lemma sum_phi {ι : Type*} (t : Finset ι) (f : ι → PointVectorField2D) (p : ℝ × ℝ × ℝ) :
    (∑ i ∈ t, f i).phi p = ∑ i ∈ t, (f i).phi p := by
  induction t using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]

/-- Spatial translation generator `∂_x`. -/
def transX : PointVectorField2D := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Time translation generator `∂_t`. -/
def transT : PointVectorField2D := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Dependent-variable translation generator `∂_u`. -/
def transU : PointVectorField2D := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1⟩

/-- Spatial scaling generator `x ∂_x`. -/
def scaleX : PointVectorField2D := ⟨fun p ↦ p.1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Time scaling generator `t ∂_t`. -/
def scaleT : PointVectorField2D := ⟨fun _ ↦ 0, fun p ↦ p.2.1, fun _ ↦ 0⟩

/-- Dependent-variable scaling generator `u ∂_u`. -/
def scaleU : PointVectorField2D := ⟨fun _ ↦ 0, fun _ ↦ 0, fun p ↦ p.2.2⟩

section Generators
variable (p : ℝ × ℝ × ℝ)
lemma transX_xi : transX.xi p = 1 := by rfl

lemma transX_eta : transX.eta p = 0 := by rfl

lemma transX_phi : transX.phi p = 0 := by rfl

lemma transT_xi : transT.xi p = 0 := by rfl

lemma transT_eta : transT.eta p = 1 := by rfl

lemma transT_phi : transT.phi p = 0 := by rfl

lemma transU_xi : transU.xi p = 0 := by rfl

lemma transU_eta : transU.eta p = 0 := by rfl

lemma transU_phi : transU.phi p = 1 := by rfl

lemma scaleX_xi : scaleX.xi p = p.1 := by rfl

lemma scaleX_eta : scaleX.eta p = 0 := by rfl

lemma scaleX_phi : scaleX.phi p = 0 := by rfl

lemma scaleT_xi : scaleT.xi p = 0 := by rfl

lemma scaleT_eta : scaleT.eta p = p.2.1 := by rfl

lemma scaleT_phi : scaleT.phi p = 0 := by rfl

lemma scaleU_xi : scaleU.xi p = 0 := by rfl

lemma scaleU_eta : scaleU.eta p = 0 := by rfl

lemma scaleU_phi : scaleU.phi p = p.2.2 := by rfl
attribute [simp] transX_xi transX_eta transX_phi transT_xi transT_eta transT_phi
  transU_xi transU_eta transU_phi scaleX_xi scaleX_eta scaleX_phi
  scaleT_xi scaleT_eta scaleT_phi scaleU_xi scaleU_eta scaleU_phi
end Generators

end PointVectorField2D

/-! ### 2. Partial derivatives on base space `ℝ × ℝ × ℝ` -/

section Partials

/-- Partial derivative `∂_x F(x, t, u)` with respect to the spatial coordinate. -/
noncomputable def partialX (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (τ, p.2.1, p.2.2)) p.1

/-- Partial derivative `∂_t F(x, t, u)` with respect to the time coordinate. -/
noncomputable def partialT (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (p.1, τ, p.2.2)) p.2.1

/-- Partial derivative `∂_u F(x, t, u)` with respect to the dependent coordinate. -/
noncomputable def partialU (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (p.1, p.2.1, τ)) p.2.2

section Basic
variable (c : ℝ) (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ)
lemma partialX_def : partialX F p = deriv (fun τ : ℝ ↦ F (τ, p.2.1, p.2.2)) p.1 := by rfl

lemma partialT_def : partialT F p = deriv (fun τ : ℝ ↦ F (p.1, τ, p.2.2)) p.2.1 := by rfl

lemma partialU_def : partialU F p = deriv (fun τ : ℝ ↦ F (p.1, p.2.1, τ)) p.2.2 := by rfl

lemma partialX_zero : partialX (0 : ℝ × ℝ × ℝ → ℝ) p = 0 := by simp [partialX_def]

lemma partialX_const : partialX (fun _ ↦ c) p = 0 := by simp [partialX_def]

lemma partialX_neg : partialX (fun q ↦ -F q) p = -partialX F p := deriv.neg

lemma partialX_smul : partialX (fun q ↦ c * F q) p = c * partialX F p := deriv_const_mul_field c

lemma partialT_zero : partialT (0 : ℝ × ℝ × ℝ → ℝ) p = 0 := by simp [partialT_def]

lemma partialT_const : partialT (fun _ ↦ c) p = 0 := by simp [partialT_def]

lemma partialT_neg : partialT (fun q ↦ -F q) p = -partialT F p := deriv.neg

lemma partialT_smul : partialT (fun q ↦ c * F q) p = c * partialT F p := deriv_const_mul_field c

lemma partialU_zero : partialU (0 : ℝ × ℝ × ℝ → ℝ) p = 0 := by simp [partialU_def]

lemma partialU_const : partialU (fun _ ↦ c) p = 0 := by simp [partialU_def]

lemma partialU_neg : partialU (fun q ↦ -F q) p = -partialU F p := deriv.neg

lemma partialU_smul : partialU (fun q ↦ c * F q) p = c * partialU F p := deriv_const_mul_field c

lemma partialX_fst : partialX (fun q : ℝ × ℝ × ℝ ↦ q.1) p = 1 := by simp [partialX_def]

lemma partialX_snd_fst : partialX (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p = 0 := by simp [partialX_def]

lemma partialX_snd_snd : partialX (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p = 0 := by simp [partialX_def]

lemma partialT_fst : partialT (fun q : ℝ × ℝ × ℝ ↦ q.1) p = 0 := by simp [partialT_def]

lemma partialT_snd_fst : partialT (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p = 1 := by simp [partialT_def]

lemma partialT_snd_snd : partialT (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p = 0 := by simp [partialT_def]

lemma partialU_fst : partialU (fun q : ℝ × ℝ × ℝ ↦ q.1) p = 0 := by simp [partialU_def]

lemma partialU_snd_fst : partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p = 0 := by simp [partialU_def]

lemma partialU_snd_snd : partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p = 1 := by simp [partialU_def]
attribute [simp] partialX_zero partialX_const partialX_neg partialX_smul
  partialT_zero partialT_const partialT_neg partialT_smul
  partialU_zero partialU_const partialU_neg partialU_smul
  partialX_fst partialX_snd_fst partialX_snd_snd partialT_fst partialT_snd_fst partialT_snd_snd
  partialU_fst partialU_snd_fst partialU_snd_snd
end Basic

variable {F G : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}

lemma partialX_of_hasFDerivAt {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hF : HasFDerivAt F L p) :
    partialX F p = L (1, 0, 0) := (hF.comp_hasDerivAt p.1 (hasDerivAt_lineX p)).deriv

lemma partialT_of_hasFDerivAt {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hF : HasFDerivAt F L p) :
    partialT F p = L (0, 1, 0) := (hF.comp_hasDerivAt p.2.1 (hasDerivAt_lineT p)).deriv

lemma partialU_of_hasFDerivAt {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hF : HasFDerivAt F L p) :
    partialU F p = L (0, 0, 1) := (hF.comp_hasDerivAt p.2.2 (hasDerivAt_lineU p)).deriv

lemma partialX_eq_fderiv (hF : DifferentiableAt ℝ F p) :
    partialX F p = fderiv ℝ F p (1, 0, 0) := partialX_of_hasFDerivAt hF.hasFDerivAt

lemma partialT_eq_fderiv (hF : DifferentiableAt ℝ F p) :
    partialT F p = fderiv ℝ F p (0, 1, 0) := partialT_of_hasFDerivAt hF.hasFDerivAt

lemma partialU_eq_fderiv (hF : DifferentiableAt ℝ F p) :
    partialU F p = fderiv ℝ F p (0, 0, 1) := partialU_of_hasFDerivAt hF.hasFDerivAt

lemma hasDerivAt_sliceX (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun τ : ℝ ↦ F (τ, p.2.1, p.2.2)) (partialX F p) p.1 := by
  rw [partialX_eq_fderiv hF]; exact hF.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_lineX p)

lemma hasDerivAt_sliceT (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun τ : ℝ ↦ F (p.1, τ, p.2.2)) (partialT F p) p.2.1 := by
  rw [partialT_eq_fderiv hF]; exact hF.hasFDerivAt.comp_hasDerivAt p.2.1 (hasDerivAt_lineT p)

lemma hasDerivAt_sliceU (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun τ : ℝ ↦ F (p.1, p.2.1, τ)) (partialU F p) p.2.2 := by
  rw [partialU_eq_fderiv hF]; exact hF.hasFDerivAt.comp_hasDerivAt p.2.2 (hasDerivAt_lineU p)

/-- Coordinate expansion of the Fréchet derivative on `ℝ × ℝ × ℝ`. -/
theorem fderiv_base_eq_coord_sum (hF : DifferentiableAt ℝ F p) (δ : ℝ × ℝ × ℝ) :
    fderiv ℝ F p δ =
      partialX F p * δ.1 + partialT F p * δ.2.1 + partialU F p * δ.2.2 := by
  conv_lhs => rw [decomp_coord3 δ]
  simp only [map_add, map_smul, smul_eq_mul, partialX_eq_fderiv hF, partialT_eq_fderiv hF,
    partialU_eq_fderiv hF]
  ring

lemma partialX_add (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialX (fun q ↦ F q + G q) p = partialX F p + partialX G p :=
  ((hasDerivAt_sliceX hF).add (hasDerivAt_sliceX hG)).deriv

lemma partialT_add (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialT (fun q ↦ F q + G q) p = partialT F p + partialT G p :=
  ((hasDerivAt_sliceT hF).add (hasDerivAt_sliceT hG)).deriv

lemma partialU_add (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialU (fun q ↦ F q + G q) p = partialU F p + partialU G p :=
  ((hasDerivAt_sliceU hF).add (hasDerivAt_sliceU hG)).deriv

lemma partialX_sub (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialX (fun q ↦ F q - G q) p = partialX F p - partialX G p :=
  ((hasDerivAt_sliceX hF).sub (hasDerivAt_sliceX hG)).deriv

lemma partialT_sub (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialT (fun q ↦ F q - G q) p = partialT F p - partialT G p :=
  ((hasDerivAt_sliceT hF).sub (hasDerivAt_sliceT hG)).deriv

lemma partialU_sub (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialU (fun q ↦ F q - G q) p = partialU F p - partialU G p :=
  ((hasDerivAt_sliceU hF).sub (hasDerivAt_sliceU hG)).deriv

lemma partialX_mul (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialX (fun q ↦ F q * G q) p = partialX F p * G p + F p * partialX G p :=
  ((hasDerivAt_sliceX hF).mul (hasDerivAt_sliceX hG)).deriv

lemma partialT_mul (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialT (fun q ↦ F q * G q) p = partialT F p * G p + F p * partialT G p :=
  ((hasDerivAt_sliceT hF).mul (hasDerivAt_sliceT hG)).deriv

lemma partialU_mul (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    partialU (fun q ↦ F q * G q) p = partialU F p * G p + F p * partialU G p :=
  ((hasDerivAt_sliceU hF).mul (hasDerivAt_sliceU hG)).deriv

lemma partialX_congr_nhds (h : F =ᶠ[𝓝 p] G) : partialX F p = partialX G p :=
  (h.comp_tendsto (hasDerivAt_lineX p).continuousAt.tendsto).deriv_eq

lemma partialT_congr_nhds (h : F =ᶠ[𝓝 p] G) : partialT F p = partialT G p :=
  (h.comp_tendsto (hasDerivAt_lineT p).continuousAt.tendsto).deriv_eq

lemma partialU_congr_nhds (h : F =ᶠ[𝓝 p] G) : partialU F p = partialU G p :=
  (h.comp_tendsto (hasDerivAt_lineU p).continuousAt.tendsto).deriv_eq

private lemma contDiffAt_fderiv_dir {n : ℕ∞ω} (hF : ContDiffAt ℝ (n + 1) F p)
    (e : ℝ × ℝ × ℝ) : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q e) p :=
  (hF.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma eventually_differentiableAt_of_contDiffAt_succ {n : ℕ∞ω}
    (hF : ContDiffAt ℝ (n + 1) F p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
  have h1 : ContDiffAt ℝ 1 F p := hF.of_le (by simp)
  exact (h1.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero

/-- If `F` is `C^{n+1}` at `p`, then `partialX F` is `C^n` at `p`. -/
theorem contDiffAt_partialX {n : ℕ∞ω} (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (partialX F) p :=
  (contDiffAt_fderiv_dir hF (1, 0, 0)).congr_of_eventuallyEq
    ((eventually_differentiableAt_of_contDiffAt_succ hF).mono fun _ hq ↦ partialX_eq_fderiv hq)

/-- If `F` is `C^{n+1}` at `p`, then `partialT F` is `C^n` at `p`. -/
theorem contDiffAt_partialT {n : ℕ∞ω} (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (partialT F) p :=
  (contDiffAt_fderiv_dir hF (0, 1, 0)).congr_of_eventuallyEq
    ((eventually_differentiableAt_of_contDiffAt_succ hF).mono fun _ hq ↦ partialT_eq_fderiv hq)

/-- If `F` is `C^{n+1}` at `p`, then `partialU F` is `C^n` at `p`. -/
theorem contDiffAt_partialU {n : ℕ∞ω} (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (partialU F) p :=
  (contDiffAt_fderiv_dir hF (0, 0, 1)).congr_of_eventuallyEq
    ((eventually_differentiableAt_of_contDiffAt_succ hF).mono fun _ hq ↦ partialU_eq_fderiv hq)

/-- If `F` is `C²` at `p`, then `partialX F` is differentiable at `p`. -/
lemma differentiableAt_partialX (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (partialX F) p :=
  (contDiffAt_partialX hF).differentiableAt one_ne_zero

/-- If `F` is `C²` at `p`, then `partialT F` is differentiable at `p`. -/
lemma differentiableAt_partialT (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (partialT F) p :=
  (contDiffAt_partialT hF).differentiableAt one_ne_zero

/-- If `F` is `C²` at `p`, then `partialU F` is differentiable at `p`. -/
lemma differentiableAt_partialU (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (partialU F) p :=
  (contDiffAt_partialU hF).differentiableAt one_ne_zero

private lemma partialX_fderiv_apply (hF : ContDiffAt ℝ 2 F p) (e : ℝ × ℝ × ℝ) :
    partialX (fun q ↦ fderiv ℝ F q e) p = fderiv ℝ (fderiv ℝ F) p (1, 0, 0) e := by
  simpa using partialX_of_hasFDerivAt (hF.hasFDerivAt_fderiv_apply le_rfl e)

private lemma partialT_fderiv_apply (hF : ContDiffAt ℝ 2 F p) (e : ℝ × ℝ × ℝ) :
    partialT (fun q ↦ fderiv ℝ F q e) p = fderiv ℝ (fderiv ℝ F) p (0, 1, 0) e := by
  simpa using partialT_of_hasFDerivAt (hF.hasFDerivAt_fderiv_apply le_rfl e)

private lemma partialU_fderiv_apply (hF : ContDiffAt ℝ 2 F p) (e : ℝ × ℝ × ℝ) :
    partialU (fun q ↦ fderiv ℝ F q e) p = fderiv ℝ (fderiv ℝ F) p (0, 0, 1) e := by
  simpa using partialU_of_hasFDerivAt (hF.hasFDerivAt_fderiv_apply le_rfl e)

/-- Schwarz symmetry `∂_x ∂_t F = ∂_t ∂_x F` at a `C²` point. -/
theorem partialX_partialT_eq (hF : ContDiffAt ℝ 2 F p) :
    partialX (partialT F) p = partialT (partialX F) p := by
  have hev := eventually_differentiableAt_of_contDiffAt_succ (n := 1) hF
  rw [partialX_congr_nhds (hev.mono fun _ hq ↦ partialT_eq_fderiv hq),
    partialT_congr_nhds (hev.mono fun _ hq ↦ partialX_eq_fderiv hq),
    partialX_fderiv_apply hF, partialT_fderiv_apply hF]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

/-- Schwarz symmetry `∂_x ∂_u F = ∂_u ∂_x F` at a `C²` point. -/
theorem partialX_partialU_eq (hF : ContDiffAt ℝ 2 F p) :
    partialX (partialU F) p = partialU (partialX F) p := by
  have hev := eventually_differentiableAt_of_contDiffAt_succ (n := 1) hF
  rw [partialX_congr_nhds (hev.mono fun _ hq ↦ partialU_eq_fderiv hq),
    partialU_congr_nhds (hev.mono fun _ hq ↦ partialX_eq_fderiv hq),
    partialX_fderiv_apply hF, partialU_fderiv_apply hF]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

/-- Schwarz symmetry `∂_t ∂_u F = ∂_u ∂_t F` at a `C²` point. -/
theorem partialT_partialU_eq (hF : ContDiffAt ℝ 2 F p) :
    partialT (partialU F) p = partialU (partialT F) p := by
  have hev := eventually_differentiableAt_of_contDiffAt_succ (n := 1) hF
  rw [partialT_congr_nhds (hev.mono fun _ hq ↦ partialU_eq_fderiv hq),
    partialU_congr_nhds (hev.mono fun _ hq ↦ partialT_eq_fderiv hq),
    partialT_fderiv_apply hF, partialU_fderiv_apply hF]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

end Partials

/-! ### 3. Directional action and Lie bracket -/

namespace PointVectorField2D

/-- Directional derivative `X(F)(p) = dF_p(ξ(p), η(p), φ(p))` on base functions. -/
noncomputable def actionBase (X : PointVectorField2D) (F : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (X.xi p, X.eta p, X.phi p)

section ActionSimp
variable (c : ℝ) (X Y : PointVectorField2D) (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ)
lemma actionBase_def : X.actionBase F p = fderiv ℝ F p (X.xi p, X.eta p, X.phi p) := by rfl

lemma actionBase_zero_left : (0 : PointVectorField2D).actionBase F p = 0 := by
  rw [actionBase_def, zero_xi, zero_eta, zero_phi]; exact map_zero _

lemma actionBase_zero_right : X.actionBase (0 : ℝ × ℝ × ℝ → ℝ) p = 0 := by simp [actionBase_def]

lemma actionBase_const : X.actionBase (fun _ ↦ c) p = 0 := by simp [actionBase_def]

lemma actionBase_neg_left : (-X).actionBase F p = -X.actionBase F p := by
  simp only [actionBase_def, neg_xi, neg_eta, neg_phi, ← Prod.neg_mk, map_neg]

lemma actionBase_neg_right : X.actionBase (fun q ↦ -F q) p = -X.actionBase F p := by
  rw [actionBase_def, fderiv_fun_neg]; rfl

lemma actionBase_add_left : (X + Y).actionBase F p = X.actionBase F p + Y.actionBase F p := by
  simp only [actionBase_def, add_xi, add_eta, add_phi, ← Prod.mk_add_mk, map_add]

lemma actionBase_sub_left : (X - Y).actionBase F p = X.actionBase F p - Y.actionBase F p := by
  simp only [actionBase_def, sub_xi, sub_eta, sub_phi, ← Prod.mk_sub_mk, map_sub]

lemma actionBase_smul_left : (c • X).actionBase F p = c * X.actionBase F p := by
  simp only [actionBase_def, smul_xi, smul_eta, smul_phi, ← smul_eq_mul, ← Prod.smul_mk, map_smul]

lemma actionBase_smul_right : X.actionBase (fun q ↦ c * F q) p = c * X.actionBase F p := by
  simp only [actionBase_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

lemma actionBase_sum_left {ι : Type*} (t : Finset ι) (f : ι → PointVectorField2D) :
    (∑ i ∈ t, f i).actionBase F p = ∑ i ∈ t, (f i).actionBase F p := by
  induction t using Finset.cons_induction with
  | empty => simp [actionBase_zero_left]
  | cons _ _ _ ih => simp [actionBase_add_left, ih]
attribute [simp] actionBase_zero_left actionBase_zero_right actionBase_const
  actionBase_neg_left actionBase_neg_right actionBase_add_left actionBase_sub_left
  actionBase_smul_left actionBase_smul_right actionBase_sum_left
end ActionSimp

variable {X Y Z : PointVectorField2D} {F G : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}

/-- Coordinate expansion `X(F) = ξ ∂_x F + η ∂_t F + φ ∂_u F` for differentiable `F`. -/
theorem actionBase_eq_coord_sum (X : PointVectorField2D) (hF : DifferentiableAt ℝ F p) :
    X.actionBase F p =
      X.xi p * partialX F p + X.eta p * partialT F p + X.phi p * partialU F p := by
  rw [actionBase_def, fderiv_base_eq_coord_sum hF]; ring

lemma actionBase_congr_nhds (X : PointVectorField2D) (h : F =ᶠ[𝓝 p] G) :
    X.actionBase F p = X.actionBase G p := by simp only [actionBase_def, h.fderiv_eq]

lemma actionBase_add_right (X : PointVectorField2D) (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) :
    X.actionBase (fun q ↦ F q + G q) p = X.actionBase F p + X.actionBase G p := by
  rw [actionBase_def, fderiv_fun_add hF hG, add_apply]; rfl

lemma actionBase_sub_right (X : PointVectorField2D) (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) :
    X.actionBase (fun q ↦ F q - G q) p = X.actionBase F p - X.actionBase G p := by
  rw [actionBase_def, fderiv_fun_sub hF hG, sub_apply]; rfl

lemma actionBase_mul_right (X : PointVectorField2D) (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) :
    X.actionBase (fun q ↦ F q * G q) p = X.actionBase F p * G p + F p * X.actionBase G p := by
  rw [actionBase_eq_coord_sum X (hF.fun_mul hG), partialX_mul hF hG, partialT_mul hF hG,
    partialU_mul hF hG, actionBase_eq_coord_sum X hF, actionBase_eq_coord_sum X hG]; ring

lemma actionBase_transX (hF : DifferentiableAt ℝ F p) : transX.actionBase F p = partialX F p := by
  rw [actionBase_eq_coord_sum transX hF, transX_xi, transX_eta, transX_phi]; ring

lemma actionBase_transT (hF : DifferentiableAt ℝ F p) : transT.actionBase F p = partialT F p := by
  rw [actionBase_eq_coord_sum transT hF, transT_xi, transT_eta, transT_phi]; ring

lemma actionBase_transU (hF : DifferentiableAt ℝ F p) : transU.actionBase F p = partialU F p := by
  rw [actionBase_eq_coord_sum transU hF, transU_xi, transU_eta, transU_phi]; ring

lemma actionBase_scaleX (hF : DifferentiableAt ℝ F p) :
    scaleX.actionBase F p = p.1 * partialX F p := by
  rw [actionBase_eq_coord_sum scaleX hF, scaleX_xi, scaleX_eta, scaleX_phi]; ring

lemma actionBase_scaleT (hF : DifferentiableAt ℝ F p) :
    scaleT.actionBase F p = p.2.1 * partialT F p := by
  rw [actionBase_eq_coord_sum scaleT hF, scaleT_xi, scaleT_eta, scaleT_phi]; ring

lemma actionBase_scaleU (hF : DifferentiableAt ℝ F p) :
    scaleU.actionBase F p = p.2.2 * partialU F p := by
  rw [actionBase_eq_coord_sum scaleU hF, scaleU_xi, scaleU_eta, scaleU_phi]; ring

/-- Lie bracket `[X, Y]` of two point vector fields on `ℝ × ℝ × ℝ`. -/
noncomputable def lieBracket (X Y : PointVectorField2D) : PointVectorField2D where
  xi p := X.actionBase Y.xi p - Y.actionBase X.xi p
  eta p := X.actionBase Y.eta p - Y.actionBase X.eta p
  phi p := X.actionBase Y.phi p - Y.actionBase X.phi p

section LieSimp
variable (c : ℝ) (X Y : PointVectorField2D) (p : ℝ × ℝ × ℝ)
lemma lieBracket_xi : (X.lieBracket Y).xi p = X.actionBase Y.xi p - Y.actionBase X.xi p := by rfl

lemma lieBracket_eta :
    (X.lieBracket Y).eta p = X.actionBase Y.eta p - Y.actionBase X.eta p := by rfl

lemma lieBracket_phi :
    (X.lieBracket Y).phi p = X.actionBase Y.phi p - Y.actionBase X.phi p := by rfl
attribute [simp] lieBracket_xi lieBracket_eta lieBracket_phi

/-- Skew-symmetry of the Lie bracket: `[X, Y] = -[Y, X]`. -/
theorem lieBracket_skew : X.lieBracket Y = -(Y.lieBracket X) := by ext p <;> simp [neg_sub]

lemma lieBracket_self : X.lieBracket X = 0 := by ext p <;> simp

lemma lieBracket_zero_left : (0 : PointVectorField2D).lieBracket Y = 0 := by
  have h1 : (0 : PointVectorField2D).xi = 0 := funext zero_xi
  have h2 : (0 : PointVectorField2D).eta = 0 := funext zero_eta
  have h3 : (0 : PointVectorField2D).phi = 0 := funext zero_phi
  ext p <;> simp [h1, h2, h3]

lemma lieBracket_zero_right : X.lieBracket 0 = 0 := by
  rw [lieBracket_skew, lieBracket_zero_left, neg_zero]

lemma lieBracket_smul_left : (c • X).lieBracket Y = c • (X.lieBracket Y) := by
  have h1 : (c • X).xi = fun q ↦ c * X.xi q := funext (smul_xi c X)
  have h2 : (c • X).eta = fun q ↦ c * X.eta q := funext (smul_eta c X)
  have h3 : (c • X).phi = fun q ↦ c * X.phi q := funext (smul_phi c X)
  ext p <;> simp [h1, h2, h3, mul_sub]

lemma lieBracket_smul_right : X.lieBracket (c • Y) = c • (X.lieBracket Y) := by
  rw [lieBracket_skew, lieBracket_smul_left, ← smul_neg, ← lieBracket_skew]

lemma lieBracket_neg_left : (-X).lieBracket Y = -(X.lieBracket Y) := by
  rw [← neg_one_smul ℝ X, lieBracket_smul_left, neg_one_smul]

lemma lieBracket_neg_right : X.lieBracket (-Y) = -(X.lieBracket Y) := by
  rw [← neg_one_smul ℝ Y, lieBracket_smul_right, neg_one_smul]
attribute [simp] lieBracket_self lieBracket_zero_left lieBracket_zero_right
  lieBracket_smul_left lieBracket_smul_right lieBracket_neg_left lieBracket_neg_right
end LieSimp

/-- Left additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_left
    (hXxi : Differentiable ℝ X.xi) (hYxi : Differentiable ℝ Y.xi)
    (hXeta : Differentiable ℝ X.eta) (hYeta : Differentiable ℝ Y.eta)
    (hXphi : Differentiable ℝ X.phi) (hYphi : Differentiable ℝ Y.phi) :
    (X + Y).lieBracket Z = X.lieBracket Z + Y.lieBracket Z := by
  have h1 : (X + Y).xi = fun q ↦ X.xi q + Y.xi q := funext (add_xi X Y)
  have h2 : (X + Y).eta = fun q ↦ X.eta q + Y.eta q := funext (add_eta X Y)
  have h3 : (X + Y).phi = fun q ↦ X.phi q + Y.phi q := funext (add_phi X Y)
  ext p
  · simp [h1, actionBase_add_right Z (hXxi p) (hYxi p)]; ring
  · simp [h2, actionBase_add_right Z (hXeta p) (hYeta p)]; ring
  · simp [h3, actionBase_add_right Z (hXphi p) (hYphi p)]; ring

/-- Right additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_right
    (hYxi : Differentiable ℝ Y.xi) (hZxi : Differentiable ℝ Z.xi)
    (hYeta : Differentiable ℝ Y.eta) (hZeta : Differentiable ℝ Z.eta)
    (hYphi : Differentiable ℝ Y.phi) (hZphi : Differentiable ℝ Z.phi) :
    X.lieBracket (Y + Z) = X.lieBracket Y + X.lieBracket Z := by
  rw [lieBracket_skew, lieBracket_add_left hYxi hZxi hYeta hZeta hYphi hZphi, neg_add,
    ← lieBracket_skew, ← lieBracket_skew]

lemma lieBracket_xi_eq_coord_sum
    (hX : DifferentiableAt ℝ X.xi p) (hY : DifferentiableAt ℝ Y.xi p) :
    (X.lieBracket Y).xi p =
      (X.xi p * partialX Y.xi p + X.eta p * partialT Y.xi p + X.phi p * partialU Y.xi p) -
      (Y.xi p * partialX X.xi p + Y.eta p * partialT X.xi p + Y.phi p * partialU X.xi p) := by
  rw [lieBracket_xi, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]

lemma lieBracket_eta_eq_coord_sum
    (hX : DifferentiableAt ℝ X.eta p) (hY : DifferentiableAt ℝ Y.eta p) :
    (X.lieBracket Y).eta p =
      (X.xi p * partialX Y.eta p + X.eta p * partialT Y.eta p + X.phi p * partialU Y.eta p) -
      (Y.xi p * partialX X.eta p + Y.eta p * partialT X.eta p + Y.phi p * partialU X.eta p) := by
  rw [lieBracket_eta, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]

lemma lieBracket_phi_eq_coord_sum
    (hX : DifferentiableAt ℝ X.phi p) (hY : DifferentiableAt ℝ Y.phi p) :
    (X.lieBracket Y).phi p =
      (X.xi p * partialX Y.phi p + X.eta p * partialT Y.phi p + X.phi p * partialU Y.phi p) -
      (Y.xi p * partialX X.phi p + Y.eta p * partialT X.phi p + Y.phi p * partialU X.phi p) := by
  rw [lieBracket_phi, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]

/-- Full coordinate expansion of `[X, Y]` on differentiable point vector fields. -/
theorem lieBracket_coord_sum
    (hXxi : Differentiable ℝ X.xi) (hXeta : Differentiable ℝ X.eta)
    (hXphi : Differentiable ℝ X.phi) (hYxi : Differentiable ℝ Y.xi)
    (hYeta : Differentiable ℝ Y.eta) (hYphi : Differentiable ℝ Y.phi) :
    X.lieBracket Y =
      ⟨fun p ↦ (X.xi p * partialX Y.xi p + X.eta p * partialT Y.xi p +
          X.phi p * partialU Y.xi p) - (Y.xi p * partialX X.xi p +
          Y.eta p * partialT X.xi p + Y.phi p * partialU X.xi p),
       fun p ↦ (X.xi p * partialX Y.eta p + X.eta p * partialT Y.eta p +
          X.phi p * partialU Y.eta p) - (Y.xi p * partialX X.eta p +
          Y.eta p * partialT X.eta p + Y.phi p * partialU X.eta p),
       fun p ↦ (X.xi p * partialX Y.phi p + X.eta p * partialT Y.phi p +
          X.phi p * partialU Y.phi p) - (Y.xi p * partialX X.phi p +
          Y.eta p * partialT X.phi p + Y.phi p * partialU X.phi p)⟩ := by
  ext p
  · exact lieBracket_xi_eq_coord_sum (hXxi p) (hYxi p)
  · exact lieBracket_eta_eq_coord_sum (hXeta p) (hYeta p)
  · exact lieBracket_phi_eq_coord_sum (hXphi p) (hYphi p)

private lemma actionBase_actionBase_of_contDiffAt
    (X Y : PointVectorField2D) {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hYxi : DifferentiableAt ℝ Y.xi p)
    (hYeta : DifferentiableAt ℝ Y.eta p) (hYphi : DifferentiableAt ℝ Y.phi p) :
    X.actionBase (Y.actionBase F) p =
      X.actionBase Y.xi p * partialX F p + X.actionBase Y.eta p * partialT F p +
        X.actionBase Y.phi p * partialU F p +
      Y.xi p * (X.xi p * partialX (partialX F) p + X.eta p * partialT (partialX F) p +
        X.phi p * partialU (partialX F) p) +
      Y.eta p * (X.xi p * partialX (partialT F) p + X.eta p * partialT (partialT F) p +
        X.phi p * partialU (partialT F) p) +
      Y.phi p * (X.xi p * partialX (partialU F) p + X.eta p * partialT (partialU F) p +
        X.phi p * partialU (partialU F) p) := by
  have hev : Y.actionBase F =ᶠ[𝓝 p]
      fun q ↦ Y.xi q * partialX F q + Y.eta q * partialT F q + Y.phi q * partialU F q :=
    (eventually_differentiableAt_of_contDiffAt_succ (n := 1) hF).mono fun _ hq ↦
      actionBase_eq_coord_sum Y hq
  have hdX := differentiableAt_partialX hF; have hdT := differentiableAt_partialT hF
  have hdU := differentiableAt_partialU hF
  rw [actionBase_congr_nhds X hev,
    actionBase_add_right X ((hYxi.fun_mul hdX).fun_add (hYeta.fun_mul hdT)) (hYphi.fun_mul hdU),
    actionBase_add_right X (hYxi.fun_mul hdX) (hYeta.fun_mul hdT),
    actionBase_mul_right X hYxi hdX, actionBase_mul_right X hYeta hdT,
    actionBase_mul_right X hYphi hdU, actionBase_eq_coord_sum X hdX,
    actionBase_eq_coord_sum X hdT, actionBase_eq_coord_sum X hdU]; ring

/-- Commutator identity `[X, Y](F) = X(Y(F)) - Y(X(F))` for `C²` functions `F` and
differentiable vector field components. -/
theorem actionBase_lieBracket (hF : ContDiffAt ℝ 2 F p)
    (hXxi : DifferentiableAt ℝ X.xi p) (hXeta : DifferentiableAt ℝ X.eta p)
    (hXphi : DifferentiableAt ℝ X.phi p) (hYxi : DifferentiableAt ℝ Y.xi p)
    (hYeta : DifferentiableAt ℝ Y.eta p) (hYphi : DifferentiableAt ℝ Y.phi p) :
    (X.lieBracket Y).actionBase F p =
      X.actionBase (Y.actionBase F) p - Y.actionBase (X.actionBase F) p := by
  rw [actionBase_eq_coord_sum (X.lieBracket Y) (hF.differentiableAt (by norm_num)),
    lieBracket_xi, lieBracket_eta, lieBracket_phi,
    actionBase_actionBase_of_contDiffAt X Y hF hYxi hYeta hYphi,
    actionBase_actionBase_of_contDiffAt Y X hF hXxi hXeta hXphi,
    partialX_partialT_eq hF, partialX_partialU_eq hF, partialT_partialU_eq hF]
  ring

end PointVectorField2D

/-! ### 4. Infinitesimal flows, invariant functions, and invariant surfaces -/

namespace PointVectorField2D

/-- `Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ` is an infinitesimal one-parameter flow of `X` at `p` if
`Φ 0 p = p` and `∂_ε Φ(0, p) = (X.xi p, X.eta p, X.phi p)`. -/
def IsInfinitesimalFlowAt (X : PointVectorField2D) (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) : Prop :=
  Φ 0 p = p ∧ HasDerivAt (fun ε ↦ Φ ε p) (X.xi p, X.eta p, X.phi p) 0

lemma isInfinitesimalFlowAt_def (X : PointVectorField2D) (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) : X.IsInfinitesimalFlowAt Φ p =
      (Φ 0 p = p ∧ HasDerivAt (fun ε ↦ Φ ε p) (X.xi p, X.eta p, X.phi p) 0) := by rfl

@[simp, grind =]
lemma isInfinitesimalFlowAt_iff (X : PointVectorField2D) (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) : X.IsInfinitesimalFlowAt Φ p ↔
      Φ 0 p = p ∧ HasDerivAt (fun ε ↦ Φ ε p) (X.xi p, X.eta p, X.phi p) 0 := Iff.rfl

section Flow
variable {X : PointVectorField2D} {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
lemma IsInfinitesimalFlowAt.map_zero (hΦ : X.IsInfinitesimalFlowAt Φ p) : Φ 0 p = p := hΦ.1

lemma IsInfinitesimalFlowAt.hasDerivAt (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    HasDerivAt (fun ε ↦ Φ ε p) (X.xi p, X.eta p, X.phi p) 0 := hΦ.2

lemma IsInfinitesimalFlowAt.hasDerivAt_fst (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    HasDerivAt (fun ε ↦ (Φ ε p).1) (X.xi p) 0 := hΦ.2.fst

lemma IsInfinitesimalFlowAt.hasDerivAt_snd_fst (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    HasDerivAt (fun ε ↦ (Φ ε p).2.1) (X.eta p) 0 := hΦ.2.snd.fst

lemma IsInfinitesimalFlowAt.hasDerivAt_snd_snd (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    HasDerivAt (fun ε ↦ (Φ ε p).2.2) (X.phi p) 0 := hΦ.2.snd.snd

/-- First-order Taylor expansion of an infinitesimal flow at `ε = 0`:
`Φ ε p - (p + ε • (X.xi p, X.eta p, X.phi p)) =o[𝓝 0] id`. -/
theorem IsInfinitesimalFlowAt.isLittleO_sub (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    (fun ε : ℝ ↦ Φ ε p - (p + ε • (X.xi p, X.eta p, X.phi p))) =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  simpa only [zero_add, hΦ.1, sub_add_eq_sub_sub, id_eq] using
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hΦ.2).bound hc

/-- First-order Taylor expansion of the `x`-coordinate of an infinitesimal flow. -/
theorem IsInfinitesimalFlowAt.isLittleO_sub_fst (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    (fun ε : ℝ ↦ (Φ ε p).1 - (p.1 + ε * X.xi p)) =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  simpa only [zero_add, hΦ.1, smul_eq_mul, sub_add_eq_sub_sub, id_eq] using
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hΦ.hasDerivAt_fst).bound hc

/-- First-order Taylor expansion of the `t`-coordinate of an infinitesimal flow. -/
theorem IsInfinitesimalFlowAt.isLittleO_sub_snd_fst (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    (fun ε : ℝ ↦ (Φ ε p).2.1 - (p.2.1 + ε * X.eta p)) =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  simpa only [zero_add, hΦ.1, smul_eq_mul, sub_add_eq_sub_sub, id_eq] using
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hΦ.hasDerivAt_snd_fst).bound hc

/-- First-order Taylor expansion of the `u`-coordinate of an infinitesimal flow. -/
theorem IsInfinitesimalFlowAt.isLittleO_sub_snd_snd (hΦ : X.IsInfinitesimalFlowAt Φ p) :
    (fun ε : ℝ ↦ (Φ ε p).2.2 - (p.2.2 + ε * X.phi p)) =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  simpa only [zero_add, hΦ.1, smul_eq_mul, sub_add_eq_sub_sub, id_eq] using
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hΦ.hasDerivAt_snd_snd).bound hc

/-- Derivative of a differentiable base function along an infinitesimal flow at `ε = 0`. -/
theorem IsInfinitesimalFlowAt.hasDerivAt_comp (hΦ : X.IsInfinitesimalFlowAt Φ p)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun ε ↦ F (Φ ε p)) (X.actionBase F p) 0 :=
  hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hΦ.2 hΦ.1.symm

/-- First-order Taylor expansion of `F ∘ Φ(·, p)` along an infinitesimal flow. -/
theorem IsInfinitesimalFlowAt.isLittleO_comp_sub (hΦ : X.IsInfinitesimalFlowAt Φ p)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F p) :
    (fun ε : ℝ ↦ F (Φ ε p) - (F p + ε * X.actionBase F p)) =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  simpa only [zero_add, hΦ.1, smul_eq_mul, sub_add_eq_sub_sub, id_eq] using
    (hasDerivAt_iff_isLittleO_nhds_zero.mp (hΦ.hasDerivAt_comp hF)).bound hc
end Flow

/-- `F : ℝ × ℝ × ℝ → ℝ` is `X`-invariant on `U ⊆ ℝ × ℝ × ℝ` if `X(F) = 0` everywhere on `U`. -/
def IsInvariantFuncOn (X : PointVectorField2D) (U : Set (ℝ × ℝ × ℝ))
    (F : ℝ × ℝ × ℝ → ℝ) : Prop := ∀ p ∈ U, X.actionBase F p = 0

lemma isInvariantFuncOn_def (X : PointVectorField2D) (U : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) :
    X.IsInvariantFuncOn U F = (∀ p ∈ U, X.actionBase F p = 0) := by rfl

@[simp, grind =]
lemma isInvariantFuncOn_iff (X : PointVectorField2D) (U : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) :
    X.IsInvariantFuncOn U F ↔ ∀ p ∈ U, X.actionBase F p = 0 := Iff.rfl

section InvariantFunc
variable {X : PointVectorField2D} {U V : Set (ℝ × ℝ × ℝ)} {F G : ℝ × ℝ × ℝ → ℝ}
lemma IsInvariantFuncOn.eq_zero (hF : X.IsInvariantFuncOn U F) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    X.actionBase F p = 0 := hF p hp

lemma IsInvariantFuncOn.mono (hF : X.IsInvariantFuncOn U F) (hVU : V ⊆ U) :
    X.IsInvariantFuncOn V F := fun p hp ↦ hF p (hVU hp)

lemma isInvariantFuncOn_zero (X : PointVectorField2D) (U : Set (ℝ × ℝ × ℝ)) :
    X.IsInvariantFuncOn U (0 : ℝ × ℝ × ℝ → ℝ) := fun _ _ ↦ by simp

lemma isInvariantFuncOn_const (X : PointVectorField2D) (U : Set (ℝ × ℝ × ℝ)) (c : ℝ) :
    X.IsInvariantFuncOn U (fun _ ↦ c) := fun _ _ ↦ by simp

lemma IsInvariantFuncOn.neg (hF : X.IsInvariantFuncOn U F) :
    X.IsInvariantFuncOn U (fun q ↦ -F q) := fun p hp ↦ by simp [hF p hp]

lemma IsInvariantFuncOn.smul (hF : X.IsInvariantFuncOn U F) (c : ℝ) :
    X.IsInvariantFuncOn U (fun q ↦ c * F q) := fun p hp ↦ by simp [hF p hp]

lemma IsInvariantFuncOn.add (hF : X.IsInvariantFuncOn U F) (hG : X.IsInvariantFuncOn U G)
    (hFd : ∀ p ∈ U, DifferentiableAt ℝ F p) (hGd : ∀ p ∈ U, DifferentiableAt ℝ G p) :
    X.IsInvariantFuncOn U (fun q ↦ F q + G q) := fun p hp ↦ by
  rw [actionBase_add_right X (hFd p hp) (hGd p hp), hF p hp, hG p hp, add_zero]

lemma IsInvariantFuncOn.sub (hF : X.IsInvariantFuncOn U F) (hG : X.IsInvariantFuncOn U G)
    (hFd : ∀ p ∈ U, DifferentiableAt ℝ F p) (hGd : ∀ p ∈ U, DifferentiableAt ℝ G p) :
    X.IsInvariantFuncOn U (fun q ↦ F q - G q) := fun p hp ↦ by
  rw [actionBase_sub_right X (hFd p hp) (hGd p hp), hF p hp, hG p hp, sub_zero]

lemma IsInvariantFuncOn.mul (hF : X.IsInvariantFuncOn U F) (hG : X.IsInvariantFuncOn U G)
    (hFd : ∀ p ∈ U, DifferentiableAt ℝ F p) (hGd : ∀ p ∈ U, DifferentiableAt ℝ G p) :
    X.IsInvariantFuncOn U (fun q ↦ F q * G q) := fun p hp ↦ by
  rw [actionBase_mul_right X (hFd p hp) (hGd p hp), hF p hp, hG p hp]; ring

lemma IsInvariantFuncOn.comp (hF : X.IsInvariantFuncOn U F)
    (hFd : ∀ p ∈ U, DifferentiableAt ℝ F p) {W : ℝ → ℝ}
    (hW : ∀ p ∈ U, DifferentiableAt ℝ W (F p)) :
    X.IsInvariantFuncOn U (fun q ↦ W (F q)) := fun p hp ↦ by
  have hc : HasFDerivAt (fun q ↦ W (F q)) (deriv W (F p) • fderiv ℝ F p) p :=
    (hW p hp).hasDerivAt.comp_hasFDerivAt p (hFd p hp).hasFDerivAt
  rw [actionBase_def, hc.fderiv, smul_apply, smul_eq_mul, ← actionBase_def, hF p hp, mul_zero]
end InvariantFunc

/-- A graph `u = u(x, t)` is an invariant surface of `X` on `U ⊆ ℝ × ℝ` if `X` is tangent to
the graph everywhere over `U`: `φ - ξ ∂_x u - η ∂_t u = 0`. -/
def IsInvariantSurfaceOn (X : PointVectorField2D) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ U → X.phi (x, t, u (x, t)) -
    X.xi (x, t, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x -
    X.eta (x, t, u (x, t)) * deriv (fun τ ↦ u (x, τ)) t = 0

lemma isInvariantSurfaceOn_def (X : PointVectorField2D) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    X.IsInvariantSurfaceOn U u = (∀ x t, (x, t) ∈ U → X.phi (x, t, u (x, t)) -
      X.xi (x, t, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x -
      X.eta (x, t, u (x, t)) * deriv (fun τ ↦ u (x, τ)) t = 0) := by rfl

@[simp, grind =]
lemma isInvariantSurfaceOn_iff (X : PointVectorField2D) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    X.IsInvariantSurfaceOn U u ↔ ∀ x t, (x, t) ∈ U → X.phi (x, t, u (x, t)) -
      X.xi (x, t, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x -
      X.eta (x, t, u (x, t)) * deriv (fun τ ↦ u (x, τ)) t = 0 := Iff.rfl

lemma IsInvariantSurfaceOn.eq_zero {X : PointVectorField2D} {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : X.IsInvariantSurfaceOn U u) {x t : ℝ} (hxt : (x, t) ∈ U) :
    X.phi (x, t, u (x, t)) - X.xi (x, t, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x -
      X.eta (x, t, u (x, t)) * deriv (fun τ ↦ u (x, τ)) t = 0 := hu x t hxt

lemma IsInvariantSurfaceOn.mono {X : PointVectorField2D} {U V : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : X.IsInvariantSurfaceOn U u) (hVU : V ⊆ U) : X.IsInvariantSurfaceOn V u :=
  fun x t hxt ↦ hu x t (hVU hxt)

/-- **Invariant-ansatz theorem**: if two `X`-invariant functions `r, w` satisfy the ansatz
relation `w(x, t, u(x, t)) = W(r(x, t, u(x, t)))` on an open set `U` with nonvanishing vertical
transversality `∂_u w - W'(r) ∂_u r ≠ 0`, then `u` is an `X`-invariant surface on `U`. -/
theorem isInvariantSurfaceOn_of_invariant_ansatz
    {X : PointVectorField2D} {U : Set (ℝ × ℝ)} {U₃ : Set (ℝ × ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {r w : ℝ × ℝ × ℝ → ℝ} {W : ℝ → ℝ}
    (hU : IsOpen U) (hmem : ∀ x t, (x, t) ∈ U → (x, t, u (x, t)) ∈ U₃)
    (hr_inv : X.IsInvariantFuncOn U₃ r) (hw_inv : X.IsInvariantFuncOn U₃ w)
    (hr : ∀ x t, (x, t) ∈ U → DifferentiableAt ℝ r (x, t, u (x, t)))
    (hw : ∀ x t, (x, t) ∈ U → DifferentiableAt ℝ w (x, t, u (x, t)))
    (hu : ∀ x t, (x, t) ∈ U → DifferentiableAt ℝ u (x, t))
    (hW : ∀ x t, (x, t) ∈ U → DifferentiableAt ℝ W (r (x, t, u (x, t))))
    (hansatz : ∀ x t, (x, t) ∈ U → w (x, t, u (x, t)) = W (r (x, t, u (x, t))))
    (hnd : ∀ x t, (x, t) ∈ U →
      partialU w (x, t, u (x, t)) -
        deriv W (r (x, t, u (x, t))) * partialU r (x, t, u (x, t)) ≠ 0) :
    X.IsInvariantSurfaceOn U u := by
  intro x t hxt
  set p : ℝ × ℝ × ℝ := (x, t, u (x, t))
  have hrp := hr x t hxt; have hwp := hw x t hxt
  have hgx : HasDerivAt (fun τ ↦ (τ, t, u (τ, t))) (1, 0, deriv (fun τ ↦ u (τ, t)) x) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x t).prodMk
      (TauCeti.hasDerivAt_slice_left (hu x t hxt)).differentiableAt.hasDerivAt)
  have hgt : HasDerivAt (fun τ ↦ (x, τ, u (x, τ))) (0, 1, deriv (fun τ ↦ u (x, τ)) t) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).prodMk
      (TauCeti.hasDerivAt_slice_right (hu x t hxt)).differentiableAt.hasDerivAt)
  have hevx : (fun τ ↦ w (τ, t, u (τ, t))) =ᶠ[𝓝 x] fun τ ↦ W (r (τ, t, u (τ, t))) :=
    ((TauCeti.hasDerivAt_prodMk_left x t).continuousAt.tendsto.eventually
      (hU.mem_nhds hxt)).mono fun τ hτ ↦ hansatz τ t hτ
  have hevt : (fun τ ↦ w (x, τ, u (x, τ))) =ᶠ[𝓝 t] fun τ ↦ W (r (x, τ, u (x, τ))) :=
    ((TauCeti.hasDerivAt_prodMk_right x t).continuousAt.tendsto.eventually
      (hU.mem_nhds hxt)).mono fun τ hτ ↦ hansatz x τ hτ
  have hdx := (hwp.hasFDerivAt.comp_hasDerivAt x hgx).unique
    ((show HasDerivAt (fun τ ↦ W (r (τ, t, u (τ, t)))) _ x from
      (hW x t hxt).hasDerivAt.comp x (hrp.hasFDerivAt.comp_hasDerivAt x hgx)).congr_of_eventuallyEq
      hevx)
  have hdt := (hwp.hasFDerivAt.comp_hasDerivAt t hgt).unique
    ((show HasDerivAt (fun τ ↦ W (r (x, τ, u (x, τ)))) _ t from
      (hW x t hxt).hasDerivAt.comp t (hrp.hasFDerivAt.comp_hasDerivAt t hgt)).congr_of_eventuallyEq
      hevt)
  rw [fderiv_base_eq_coord_sum hwp, fderiv_base_eq_coord_sum hrp] at hdx hdt
  simp only [mul_one, mul_zero, add_zero, zero_add] at hdx hdt
  have hinv_r : X.actionBase r p = 0 := hr_inv p (hmem x t hxt)
  have hinv_w : X.actionBase w p = 0 := hw_inv p (hmem x t hxt)
  rw [actionBase_eq_coord_sum X hrp] at hinv_r
  rw [actionBase_eq_coord_sum X hwp] at hinv_w
  have hprod : (partialU w p - deriv W (r p) * partialU r p) *
      (X.phi p - X.xi p * deriv (fun τ ↦ u (τ, t)) x -
        X.eta p * deriv (fun τ ↦ u (x, τ)) t) = 0 := by
    linear_combination hinv_w - deriv W (r p) * hinv_r - X.xi p * hdx - X.eta p * hdt
  exact (mul_eq_zero.mp hprod).resolve_left (hnd x t hxt)

/-- Implicit-surface corollary: if an `X`-invariant function `F` vanishes along `u` on an open
set `U` and `∂_u F ≠ 0` along the graph, then `u` is an `X`-invariant surface on `U`. -/
theorem isInvariantSurfaceOn_of_invariant_implicit
    {X : PointVectorField2D} {U : Set (ℝ × ℝ)} {U₃ : Set (ℝ × ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hmem : ∀ x t, (x, t) ∈ U → (x, t, u (x, t)) ∈ U₃)
    (hFinv : X.IsInvariantFuncOn U₃ F)
    (hFd : ∀ x t, (x, t) ∈ U → DifferentiableAt ℝ F (x, t, u (x, t)))
    (hu : ∀ x t, (x, t) ∈ U → DifferentiableAt ℝ u (x, t))
    (hzero : ∀ x t, (x, t) ∈ U → F (x, t, u (x, t)) = 0)
    (hnd : ∀ x t, (x, t) ∈ U → partialU F (x, t, u (x, t)) ≠ 0) :
    X.IsInvariantSurfaceOn U u :=
  isInvariantSurfaceOn_of_invariant_ansatz (r := fun _ ↦ 0) (w := F) (W := fun _ ↦ 0)
    hU hmem (isInvariantFuncOn_zero X U₃) hFinv (fun _ _ _ ↦ differentiableAt_const _) hFd hu
    (fun _ _ _ ↦ differentiableAt_const _) hzero (fun x t hxt ↦ by simpa using hnd x t hxt)

end PointVectorField2D

/-! ### 5. Concrete non-degenerate witnesses -/

section Witnesses

private lemma gen_eqs :
    (PointVectorField2D.transX.xi = fun _ ↦ 1) ∧ PointVectorField2D.transX.eta = 0 ∧
      PointVectorField2D.transX.phi = 0 ∧ PointVectorField2D.transT.xi = 0 ∧
      (PointVectorField2D.transT.eta = fun _ ↦ 1) ∧ PointVectorField2D.transT.phi = 0 ∧
      PointVectorField2D.transU.xi = 0 ∧ PointVectorField2D.transU.eta = 0 ∧
      (PointVectorField2D.transU.phi = fun _ ↦ 1) ∧
      (PointVectorField2D.scaleX.xi = fun q ↦ q.1) ∧ PointVectorField2D.scaleX.eta = 0 ∧
      PointVectorField2D.scaleX.phi = 0 ∧ PointVectorField2D.scaleT.xi = 0 ∧
      (PointVectorField2D.scaleT.eta = fun q ↦ q.2.1) ∧ PointVectorField2D.scaleT.phi = 0 ∧
      PointVectorField2D.scaleU.xi = 0 ∧ PointVectorField2D.scaleU.eta = 0 ∧
      (PointVectorField2D.scaleU.phi = fun q ↦ q.2.2) :=
  ⟨funext PointVectorField2D.transX_xi, funext PointVectorField2D.transX_eta,
    funext PointVectorField2D.transX_phi, funext PointVectorField2D.transT_xi,
    funext PointVectorField2D.transT_eta, funext PointVectorField2D.transT_phi,
    funext PointVectorField2D.transU_xi, funext PointVectorField2D.transU_eta,
    funext PointVectorField2D.transU_phi, funext PointVectorField2D.scaleX_xi,
    funext PointVectorField2D.scaleX_eta, funext PointVectorField2D.scaleX_phi,
    funext PointVectorField2D.scaleT_xi, funext PointVectorField2D.scaleT_eta,
    funext PointVectorField2D.scaleT_phi, funext PointVectorField2D.scaleU_xi,
    funext PointVectorField2D.scaleU_eta, funext PointVectorField2D.scaleU_phi⟩

/-- Spatial and time translations commute: `[∂_x, ∂_t] = 0`. -/
theorem lieBracket_transX_transT :
    PointVectorField2D.transX.lieBracket PointVectorField2D.transT = 0 := by
  rcases gen_eqs with ⟨h1, h2, h3, h4, h5, h6, _⟩; ext p <;> simp [h1, h2, h3, h4, h5, h6]

/-- Spatial and dependent translations commute: `[∂_x, ∂_u] = 0`. -/
theorem lieBracket_transX_transU :
    PointVectorField2D.transX.lieBracket PointVectorField2D.transU = 0 := by
  rcases gen_eqs with ⟨h1, h2, h3, _, _, _, h7, h8, h9, _⟩; ext p <;> simp [h1, h2, h3, h7, h8, h9]

/-- Time and dependent translations commute: `[∂_t, ∂_u] = 0`. -/
theorem lieBracket_transT_transU :
    PointVectorField2D.transT.lieBracket PointVectorField2D.transU = 0 := by
  rcases gen_eqs with ⟨_, _, _, h4, h5, h6, h7, h8, h9, _⟩; ext p <;> simp [h4, h5, h6, h7, h8, h9]

/-- `[x ∂_x, ∂_x] = -∂_x`. -/
theorem lieBracket_scaleX_transX :
    PointVectorField2D.scaleX.lieBracket PointVectorField2D.transX =
      -PointVectorField2D.transX := by
  rcases gen_eqs with ⟨h1, h2, h3, _, _, _, _, _, _, h10, h11, h12, _⟩
  ext p <;> simp [h1, h2, h3, h10, h11, h12,
    PointVectorField2D.actionBase_transX differentiableAt_fst]

/-- `[t ∂_t, ∂_t] = -∂_t`. -/
theorem lieBracket_scaleT_transT :
    PointVectorField2D.scaleT.lieBracket PointVectorField2D.transT =
      -PointVectorField2D.transT := by
  rcases gen_eqs with ⟨_, _, _, h4, h5, h6, _, _, _, _, _, _, h13, h14, h15, _⟩
  ext p <;> simp [h4, h5, h6, h13, h14, h15,
    PointVectorField2D.actionBase_transT differentiableAt_snd.fst]

/-- `[u ∂_u, ∂_u] = -∂_u`. -/
theorem lieBracket_scaleU_transU :
    PointVectorField2D.scaleU.lieBracket PointVectorField2D.transU =
      -PointVectorField2D.transU := by
  rcases gen_eqs with ⟨_, _, _, _, _, _, h7, h8, h9, _, _, _, _, _, _, h16, h17, h18⟩
  ext p <;> simp [h7, h8, h9, h16, h17, h18,
    PointVectorField2D.actionBase_transU differentiableAt_snd.snd]

/-- Non-degeneracy witness: `[t ∂_t, ∂_t] ≠ 0`. -/
theorem lieBracket_scaleT_transT_ne_zero :
    PointVectorField2D.scaleT.lieBracket PointVectorField2D.transT ≠ 0 := by
  intro h; have h0 := congrArg (fun X : PointVectorField2D ↦ X.eta (0, 0, 0)) h
  rw [lieBracket_scaleT_transT] at h0; simp at h0

/-- The linear flow `(ε, x, t, u) ↦ (x + c ε, t + ε, u)` is an infinitesimal flow for
`c ∂_x + ∂_t`. -/
theorem isInfinitesimalFlowAt_travelingWave (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (c • PointVectorField2D.transX + PointVectorField2D.transT).IsInfinitesimalFlowAt
      (fun ε q ↦ (q.1 + c * ε, q.2.1 + ε, q.2.2)) p := by
  refine ⟨by simp, ?_⟩
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add p.1).prodMk
    (((hasDerivAt_id (0 : ℝ)).const_add p.2.1).prodMk (hasDerivAt_const 0 p.2.2))

/-- The linear flow `(ε, x, t, u) ↦ ((1 + ε) x, (1 + 2 ε) t, (1 - 2 ε) u)` is an infinitesimal
flow for the scaling symmetry `x ∂_x + 2 t ∂_t - 2 u ∂_u`. -/
theorem isInfinitesimalFlowAt_scaling (p : ℝ × ℝ × ℝ) :
    (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT -
        (2 : ℝ) • PointVectorField2D.scaleU).IsInfinitesimalFlowAt
      (fun ε q ↦ ((1 + ε) * q.1, (1 + 2 * ε) * q.2.1, (1 - 2 * ε) * q.2.2)) p := by
  refine ⟨by simp, ?_⟩
  simpa [sub_eq_add_neg] using
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).mul_const p.1).prodMk
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id 0).const_mul 2)).mul_const
        p.2.1).prodMk
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 2)).mul_const p.2.2))

/-- Positive witness: every differentiable traveling wave `u(x, t) = W(x - c t)` is an invariant
surface of `c ∂_x + ∂_t` on `ℝ × ℝ`. -/
theorem isInvariantSurfaceOn_travelingWave (c : ℝ) {W : ℝ → ℝ} (hW : Differentiable ℝ W) :
    (c • PointVectorField2D.transX + PointVectorField2D.transT).IsInvariantSurfaceOn Set.univ
      (fun q : ℝ × ℝ ↦ W (q.1 - c * q.2)) := by
  let X := c • PointVectorField2D.transX + PointVectorField2D.transT
  let r : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 - c * q.2.1
  let w : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2
  have hr_diff : Differentiable ℝ r := differentiable_fst.sub (differentiable_snd.fst.const_mul c)
  have hw_diff : Differentiable ℝ w := differentiable_snd.snd
  have hr_inv : X.IsInvariantFuncOn Set.univ r := fun q _ ↦ by
    rw [PointVectorField2D.actionBase_eq_coord_sum X (hr_diff q)]
    simp [X, r, partialX_def, partialT_def, partialU_def]
  have hw_inv : X.IsInvariantFuncOn Set.univ w := fun q _ ↦ by
    rw [PointVectorField2D.actionBase_eq_coord_sum X (hw_diff q)]; simp [X, w]
  have hu_diff : Differentiable ℝ (fun q : ℝ × ℝ ↦ W (q.1 - c * q.2)) :=
    hW.comp (differentiable_fst.sub (differentiable_snd.const_mul c))
  exact PointVectorField2D.isInvariantSurfaceOn_of_invariant_ansatz (U₃ := Set.univ) isOpen_univ
    (fun _ _ _ ↦ Set.mem_univ _) hr_inv hw_inv (fun x t _ ↦ hr_diff (x, t, _))
    (fun x t _ ↦ hw_diff (x, t, _)) (fun x t _ ↦ hu_diff (x, t)) (fun x t _ ↦ hW _)
    (fun _ _ _ ↦ rfl) (fun x t _ ↦ by simp [w, r, partialU_def])

/-- Positive witness: every scaling similarity profile `u(x, t) = W(x² / t) / t` on `{t > 0}` is
an invariant surface of `x ∂_x + 2 t ∂_t - 2 u ∂_u`. -/
theorem isInvariantSurfaceOn_scalingAnsatz {W : ℝ → ℝ} (hW : Differentiable ℝ W) :
    (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT -
        (2 : ℝ) • PointVectorField2D.scaleU).IsInvariantSurfaceOn
      {q : ℝ × ℝ | 0 < q.2} (fun q : ℝ × ℝ ↦ W (q.1 ^ 2 / q.2) / q.2) := by
  let X := PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT -
    (2 : ℝ) • PointVectorField2D.scaleU
  let r : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 / q.2.1
  let w : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1 * q.2.2
  have hr_diff : ∀ q ∈ {q : ℝ × ℝ × ℝ | 0 < q.2.1}, DifferentiableAt ℝ r q := fun q hq ↦ by
    have h0 : q.2.1 ≠ 0 := ne_of_gt hq; fun_prop (disch := exact h0)
  have hw_diff : Differentiable ℝ w := differentiable_snd.fst.mul differentiable_snd.snd
  have hr_inv : X.IsInvariantFuncOn {q : ℝ × ℝ × ℝ | 0 < q.2.1} r := fun q hq ↦ by
    rw [PointVectorField2D.actionBase_eq_coord_sum X (hr_diff q hq)]
    simp [X, r, partialX_def, partialT_def, partialU_def, neg_div]; field_simp; ring
  have hw_inv : X.IsInvariantFuncOn {q : ℝ × ℝ × ℝ | 0 < q.2.1} w := fun q _ ↦ by
    rw [PointVectorField2D.actionBase_eq_coord_sum X (hw_diff q)]
    simp [X, w, partialX_def, partialT_def, partialU_def]; ring
  have hu_diff : ∀ x t, (x, t) ∈ {q : ℝ × ℝ | 0 < q.2} →
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ W (q.1 ^ 2 / q.2) / q.2) (x, t) := by
    intro x t hxt; have h0 : t ≠ 0 := ne_of_gt hxt; fun_prop (disch := exact h0)
  exact PointVectorField2D.isInvariantSurfaceOn_of_invariant_ansatz
    (U := {q : ℝ × ℝ | 0 < q.2}) (U₃ := {q : ℝ × ℝ × ℝ | 0 < q.2.1})
    (isOpen_lt continuous_const continuous_snd) (fun _ _ hxt ↦ hxt) hr_inv hw_inv
    (fun _ _ hxt ↦ hr_diff _ hxt) (fun _ _ _ ↦ hw_diff _) hu_diff (fun _ _ _ ↦ hW _)
    (fun x t hxt ↦ by have h0 : t ≠ 0 := ne_of_gt hxt; simp [w, r, mul_div_cancel₀ _ h0])
    (fun x t hxt ↦ by have h0 : t ≠ 0 := ne_of_gt hxt; simp [w, r, partialU_def, h0])

/-- Negative witness: `u(x, t) = x` is not an invariant surface of `∂_x`. -/
theorem not_isInvariantSurfaceOn_transX_fst :
    ¬ PointVectorField2D.transX.IsInvariantSurfaceOn Set.univ (fun q : ℝ × ℝ ↦ q.1) := by
  intro h; have h0 := h 0 0 (Set.mem_univ _); simp at h0

end Witnesses

end EvolutionSymmetry

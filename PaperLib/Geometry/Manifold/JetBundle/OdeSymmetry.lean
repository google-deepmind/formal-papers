module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Jet-Bundle Point Symmetries, Prolongations, Noether Currents, and Second-Order ODEs

Coordinate-level jet-bundle symmetry infrastructure on canonical carriers `ℝ × (Fin m → ℝ)`,
`ℝ × (Fin m → ℝ) × (Fin m → ℝ)`, and `ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)`.

## Main declarations

- `PointVectorField`, `spatial`, `paramTrans`, `paramScale`, `coordBasis`, `actionBase`,
  `lieBracket`, `paramPartial`, `statePartial`, `fderiv_eq_coord_sum`,
  `differentiableOn_paramPartial`, `differentiableOn_statePartial`.
- `totalDeriv1`, `totalDeriv2`, `hasFDerivAt_totalDeriv1`, `prolong1Coeff`, `prolong1Action`,
  `prolong1Action_eq_lagrangianVariation`, `prolong2Coeff`, `prolong2Coeff_eq_of_contDiffAt`,
  `prolong2Action`.
- `IsNoetherPointSymmetryOn`, `IsStrictNoetherPointSymmetryOn`, `noetherCurrent`,
  `noetherCurrent_eq_noetherCharge`, `hasDerivAt_noetherCurrent_eq_zero`,
  `noetherCurrent_eq_of_eulerLagrange`, `totalDeriv2_noetherCurrent_eq_zero`.
- `IsSecondOrderOdeSymmetryOn`, `isSecondOrderOdeSymmetryOn_iff_prolong2Action`,
  `isSecondOrderOdeSymmetryOn_paramTrans`, `isSecondOrderOdeSymmetryOn_paramScale`,
  and `m = 1` witnesses (`freeParticleLagrangian`, `*_free`, `*_zero`).

## References

* Davood Farrokhi, Rohollah Bakhshandeh-Chamazkoti, Mehdi Nadjafikhah, *On the invariance
  properties of Vaidya-Bonner geodesics via symmetry operators*, arXiv:2103.03838 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

/-! ### Private projection & calculus helpers -/
section Helpers
open ContinuousLinearMap (fst snd proj)
private abbrev j1X (m : ℕ) : (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  (fst ℝ (Fin m → ℝ) (Fin m → ℝ)).comp (snd ℝ ℝ _)

private abbrev j1V (m : ℕ) : (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  (snd ℝ (Fin m → ℝ) (Fin m → ℝ)).comp (snd ℝ ℝ _)

private abbrev j1Base (m : ℕ) : (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (ℝ × (Fin m → ℝ)) :=
  (fst ℝ ℝ _).prod (j1X m)

private abbrev j1VCoord {m : ℕ} (μ : Fin m) : (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).comp (j1V m)

private abbrev j1InrX (m : ℕ) : (Fin m → ℝ) →L[ℝ] (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) :=
  (0 : _ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] _))

private abbrev j1InrV (m : ℕ) : (Fin m → ℝ) →L[ℝ] (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) :=
  (0 : _ →L[ℝ] ℝ).prod ((0 : _ →L[ℝ] _).prod (ContinuousLinearMap.id ℝ _))

private abbrev j2ToJ1 (m : ℕ) :
    (ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) :=
  (fst ℝ ℝ _).prod (((fst ℝ (Fin m → ℝ) _).comp (snd ℝ ℝ _)).prod
    (((fst ℝ (Fin m → ℝ) _).comp (snd ℝ (Fin m → ℝ) _)).comp (snd ℝ ℝ _)))

private abbrev j2ACoord {m : ℕ} (α : Fin m) :
    (ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) α).comp
    (((snd ℝ (Fin m → ℝ) _).comp (snd ℝ (Fin m → ℝ) _)).comp (snd ℝ ℝ _))
end Helpers
private theorem eventuallyEq_of_open {m : ℕ} {F G : ℝ × (Fin m → ℝ) → ℝ} {s : ℝ} {x : Fin m → ℝ}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ s' : ℝ, ∀ y ∈ U, F (s', y) = G (s', y)) : F =ᶠ[𝓝 (s, x)] G :=
  eventually_of_mem ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hx⟩) fun p hp ↦ h p.1 p.2 hp.2

private theorem fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ c * f p) z = c • fderiv ℝ f z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f z
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun p ↦ c * f p) z := fun h ↦
        hf ((funext fun p ↦ by field_simp : (fun p ↦ c⁻¹ * (c * f p)) = f) ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private theorem hasDerivAt_stateLine {m : ℕ} (μ : Fin m) (s : ℝ) (x : Fin m → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (s, x + τ • Pi.single μ (1 : ℝ))) (0, Pi.single μ (1 : ℝ)) 0 := by
  have hx : HasDerivAt (fun τ : ℝ ↦ x + τ • Pi.single μ (1 : ℝ)) (Pi.single μ (1 : ℝ)) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1)).const_add x
  exact (hasDerivAt_const (0 : ℝ) s).prodMk hx

private theorem decomp_prod_coord {m : ℕ} (δs : ℝ) (δx : Fin m → ℝ) :
    (δs, δx) = δs • ((1 : ℝ), (0 : Fin m → ℝ)) +
      ∑ μ : Fin m, δx μ • ((0 : ℝ), Pi.single μ (1 : ℝ)) := by
  ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ]; simp

private theorem hasFDerivAt_coord_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (z : E) : HasFDerivAt (fun p : E ↦ (L p) ^ 2) ((2 * L z) • L) z := by
  have hm := (L.hasFDerivAt (x := z)).fun_mul (L.hasFDerivAt (x := z))
  rw [(funext fun p ↦ (pow_two _).symm : (fun p : E ↦ L p * L p) = fun p ↦ (L p) ^ 2)] at hm
  convert hm using 1; simp [two_mul, add_smul]

/-! ### 1. Point vector fields on `ℝ × ℝᵐ` -/
/-- A point vector field `ξ(s, x) ∂_s + ∑ μ, η^μ(s, x) ∂_{x^μ}` on `ℝ × (Fin m → ℝ)`. -/
@[ext] structure PointVectorField (m : ℕ) where
  /-- Component along the independent parameter `s : ℝ`. -/
  xi : ℝ → (Fin m → ℝ) → ℝ
  /-- Components along the state coordinates `x : Fin m → ℝ`. -/
  eta : ℝ → (Fin m → ℝ) → (Fin m → ℝ)
namespace PointVectorField
variable {m : ℕ}
instance instZero : Zero (PointVectorField m) := ⟨⟨0, 0⟩⟩

instance instAdd : Add (PointVectorField m) := ⟨fun X Y ↦ ⟨X.xi + Y.xi, X.eta + Y.eta⟩⟩

instance instNeg : Neg (PointVectorField m) := ⟨fun X ↦ ⟨-X.xi, -X.eta⟩⟩

instance instSub : Sub (PointVectorField m) := ⟨fun X Y ↦ ⟨X.xi - Y.xi, X.eta - Y.eta⟩⟩

instance instSMul : SMul ℝ (PointVectorField m) := ⟨fun c X ↦ ⟨c • X.xi, c • X.eta⟩⟩
section Simp
variable (c : ℝ) (X Y : PointVectorField m) (s : ℝ) (x : Fin m → ℝ)
lemma zero_xi : (0 : PointVectorField m).xi s x = 0 := by rfl

lemma zero_eta : (0 : PointVectorField m).eta s x = 0 := by rfl

lemma add_xi : (X + Y).xi s x = X.xi s x + Y.xi s x := by rfl

lemma add_eta : (X + Y).eta s x = X.eta s x + Y.eta s x := by rfl

lemma neg_xi : (-X).xi s x = -X.xi s x := by rfl

lemma neg_eta : (-X).eta s x = -X.eta s x := by rfl

lemma sub_xi : (X - Y).xi s x = X.xi s x - Y.xi s x := by rfl

lemma sub_eta : (X - Y).eta s x = X.eta s x - Y.eta s x := by rfl

lemma smul_xi : (c • X).xi s x = c * X.xi s x := by rfl

lemma smul_eta : (c • X).eta s x = c • X.eta s x := by rfl
attribute [simp] zero_xi zero_eta add_xi add_eta neg_xi neg_eta sub_xi sub_eta smul_xi smul_eta
end Simp
/-- Pointwise abelian group structure on `PointVectorField m`. -/
instance instAddCommGroup : AddCommGroup (PointVectorField m) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Pointwise `ℝ`-vector space structure on `PointVectorField m`. -/
instance instModule : Module ℝ (PointVectorField m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

@[simp] lemma sum_xi {ι : Type*} (t : Finset ι) (f : ι → PointVectorField m) (s : ℝ)
    (x : Fin m → ℝ) : (∑ i ∈ t, f i).xi s x = ∑ i ∈ t, (f i).xi s x := by
  induction t using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]

@[simp] lemma sum_eta {ι : Type*} (t : Finset ι) (f : ι → PointVectorField m) (s : ℝ)
    (x : Fin m → ℝ) : (∑ i ∈ t, f i).eta s x = ∑ i ∈ t, (f i).eta s x := by
  induction t using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Autonomous vertical (spatial) vector field `∑ μ, V^μ(x) ∂_{x^μ}` with `ξ = 0`. -/
def spatial (V : (Fin m → ℝ) → (Fin m → ℝ)) : PointVectorField m := ⟨fun _ _ ↦ 0, fun _ x ↦ V x⟩

/-- Parameter-translation generator `∂_s`. -/
def paramTrans (m : ℕ) : PointVectorField m := ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩

/-- Parameter-scaling generator `s ∂_s`. -/
def paramScale (m : ℕ) : PointVectorField m := ⟨fun s _ ↦ s, fun _ _ ↦ 0⟩

/-- Coordinate basis vector field `∂_{x^μ}`. -/
def coordBasis (μ : Fin m) : PointVectorField m := ⟨fun _ _ ↦ 0, fun _ _ ↦ Pi.single μ 1⟩
section Generators
variable (V : (Fin m → ℝ) → (Fin m → ℝ)) (μ : Fin m) (s : ℝ) (x : Fin m → ℝ)
lemma spatial_xi : (spatial V).xi s x = 0 := by rfl

lemma spatial_eta : (spatial V).eta s x = V x := by rfl

lemma paramTrans_xi : (paramTrans m).xi s x = 1 := by rfl

lemma paramTrans_eta : (paramTrans m).eta s x = 0 := by rfl

lemma paramScale_xi : (paramScale m).xi s x = s := by rfl

lemma paramScale_eta : (paramScale m).eta s x = 0 := by rfl

lemma coordBasis_xi : (coordBasis μ).xi s x = 0 := by rfl

lemma coordBasis_eta : (coordBasis μ).eta s x = Pi.single μ 1 := by rfl
attribute [simp] spatial_xi spatial_eta paramTrans_xi paramTrans_eta paramScale_xi paramScale_eta
  coordBasis_xi coordBasis_eta
end Generators
end PointVectorField

/-! ### 2. Coordinate partial derivatives and Lie bracket -/
section Partials
variable {m : ℕ}
/-- Partial derivative `∂_s F(s, x)` with respect to the independent parameter `s`. -/
noncomputable def paramPartial (F : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (τ, x)) s

/-- Partial derivative `∂_{x^μ} F(s, x)` with respect to the `μ`-th state coordinate. -/
noncomputable def statePartial (μ : Fin m) (F : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (s, x + τ • Pi.single μ (1 : ℝ))) 0
section Basic
variable (μ : Fin m) (c : ℝ) (F : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ)
lemma paramPartial_def : paramPartial F s x = deriv (fun τ : ℝ ↦ F (τ, x)) s := by rfl

lemma statePartial_def :
    statePartial μ F s x = deriv (fun τ : ℝ ↦ F (s, x + τ • Pi.single μ (1 : ℝ))) 0 := by rfl

lemma paramPartial_zero : paramPartial (0 : ℝ × (Fin m → ℝ) → ℝ) s x = 0 := by
  simp [paramPartial_def]

lemma paramPartial_const : paramPartial (fun _ ↦ c) s x = 0 := by simp [paramPartial_def]

lemma paramPartial_neg : paramPartial (fun p ↦ -F p) s x = -paramPartial F s x := deriv.neg

lemma paramPartial_smul : paramPartial (fun p ↦ c * F p) s x = c * paramPartial F s x :=
  deriv_const_mul_field c

lemma statePartial_zero : statePartial μ (0 : ℝ × (Fin m → ℝ) → ℝ) s x = 0 := by
  simp [statePartial_def]

lemma statePartial_const : statePartial μ (fun _ ↦ c) s x = 0 := by simp [statePartial_def]

lemma statePartial_neg : statePartial μ (fun p ↦ -F p) s x = -statePartial μ F s x := deriv.neg

lemma statePartial_smul : statePartial μ (fun p ↦ c * F p) s x = c * statePartial μ F s x :=
  deriv_const_mul_field c
attribute [simp] paramPartial_zero paramPartial_const paramPartial_neg paramPartial_smul
  statePartial_zero statePartial_const statePartial_neg statePartial_smul
end Basic
variable {F G : ℝ × (Fin m → ℝ) → ℝ} {s : ℝ} {x : Fin m → ℝ}
lemma paramPartial_of_hasFDerivAt {L : ℝ × (Fin m → ℝ) →L[ℝ] ℝ} (hF : HasFDerivAt F L (s, x)) :
    paramPartial F s x = L (1, 0) :=
  (hF.comp_hasDerivAt s (TauCeti.hasDerivAt_prodMk_left s x)).deriv

lemma paramPartial_eq_fderiv (hF : DifferentiableAt ℝ F (s, x)) :
    paramPartial F s x = fderiv ℝ F (s, x) (1, 0) := paramPartial_of_hasFDerivAt hF.hasFDerivAt

lemma statePartial_of_hasFDerivAt {L : ℝ × (Fin m → ℝ) →L[ℝ] ℝ} (μ : Fin m)
    (hF : HasFDerivAt F L (s, x)) : statePartial μ F s x = L (0, Pi.single μ 1) :=
  (hF.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_stateLine μ s x) (by simp)).deriv

lemma statePartial_eq_fderiv (μ : Fin m) (hF : DifferentiableAt ℝ F (s, x)) :
    statePartial μ F s x = fderiv ℝ F (s, x) (0, Pi.single μ 1) :=
  statePartial_of_hasFDerivAt μ hF.hasFDerivAt

/-- Coordinate expansion of the Fréchet derivative on `ℝ × (Fin m → ℝ)`. -/
theorem fderiv_eq_coord_sum (hF : DifferentiableAt ℝ F (s, x)) (δs : ℝ) (δx : Fin m → ℝ) :
    fderiv ℝ F (s, x) (δs, δx) =
      paramPartial F s x * δs + ∑ μ : Fin m, statePartial μ F s x * δx μ := by
  conv_lhs => rw [decomp_prod_coord δs δx]
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul, paramPartial_eq_fderiv hF,
    statePartial_eq_fderiv _ hF, mul_comm]

lemma paramPartial_add (hF : DifferentiableAt ℝ F (s, x)) (hG : DifferentiableAt ℝ G (s, x)) :
    paramPartial (fun p ↦ F p + G p) s x = paramPartial F s x + paramPartial G s x := by
  rw [paramPartial_eq_fderiv (hF.fun_add hG), paramPartial_eq_fderiv hF,
    paramPartial_eq_fderiv hG, fderiv_fun_add hF hG, add_apply]

lemma paramPartial_sub (hF : DifferentiableAt ℝ F (s, x)) (hG : DifferentiableAt ℝ G (s, x)) :
    paramPartial (fun p ↦ F p - G p) s x = paramPartial F s x - paramPartial G s x := by
  rw [paramPartial_eq_fderiv (hF.fun_sub hG), paramPartial_eq_fderiv hF,
    paramPartial_eq_fderiv hG, fderiv_fun_sub hF hG, sub_apply]

lemma statePartial_add (μ : Fin m) (hF : DifferentiableAt ℝ F (s, x))
    (hG : DifferentiableAt ℝ G (s, x)) :
    statePartial μ (fun p ↦ F p + G p) s x = statePartial μ F s x + statePartial μ G s x := by
  rw [statePartial_eq_fderiv μ (hF.fun_add hG), statePartial_eq_fderiv μ hF,
    statePartial_eq_fderiv μ hG, fderiv_fun_add hF hG, add_apply]

lemma statePartial_sub (μ : Fin m) (hF : DifferentiableAt ℝ F (s, x))
    (hG : DifferentiableAt ℝ G (s, x)) :
    statePartial μ (fun p ↦ F p - G p) s x = statePartial μ F s x - statePartial μ G s x := by
  rw [statePartial_eq_fderiv μ (hF.fun_sub hG), statePartial_eq_fderiv μ hF,
    statePartial_eq_fderiv μ hG, fderiv_fun_sub hF hG, sub_apply]

lemma paramPartial_sum {ι : Type*} (t : Finset ι) (H : ι → ℝ × (Fin m → ℝ) → ℝ)
    (hH : ∀ i ∈ t, DifferentiableAt ℝ (H i) (s, x)) :
    paramPartial (fun p ↦ ∑ i ∈ t, H i p) s x = ∑ i ∈ t, paramPartial (H i) s x := by
  rw [paramPartial_eq_fderiv (DifferentiableAt.fun_sum hH), fderiv_fun_sum hH, sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ (paramPartial_eq_fderiv (hH i hi)).symm

lemma statePartial_sum {ι : Type*} (μ : Fin m) (t : Finset ι) (H : ι → ℝ × (Fin m → ℝ) → ℝ)
    (hH : ∀ i ∈ t, DifferentiableAt ℝ (H i) (s, x)) :
    statePartial μ (fun p ↦ ∑ i ∈ t, H i p) s x = ∑ i ∈ t, statePartial μ (H i) s x := by
  rw [statePartial_eq_fderiv μ (DifferentiableAt.fun_sum hH), fderiv_fun_sum hH, sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ (statePartial_eq_fderiv μ (hH i hi)).symm

lemma paramPartial_congr_open {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ s' : ℝ, ∀ y ∈ U, F (s', y) = G (s', y)) : paramPartial F s x = paramPartial G s x :=
  ((eventuallyEq_of_open hU hx h).comp_tendsto
    (TauCeti.hasDerivAt_prodMk_left s x).continuousAt.tendsto).deriv_eq

lemma statePartial_congr_open (μ : Fin m) {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ s' : ℝ, ∀ y ∈ U, F (s', y) = G (s', y)) : statePartial μ F s x = statePartial μ G s x :=
  ((eventuallyEq_of_open hU hx h).comp_tendsto
    (by simpa using (hasDerivAt_stateLine μ s x).continuousAt.tendsto)).deriv_eq

private lemma contDiffAt_fderiv_dir (hF : ContDiffAt ℝ 2 F (s, x)) (e : ℝ × (Fin m → ℝ)) :
    ContDiffAt ℝ 1 (fun p : ℝ × (Fin m → ℝ) ↦ fderiv ℝ F p e) (s, x) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- If `F` is `C²` at `(s, x)`, then `paramPartial F` is `C¹` at `(s, x)`. -/
theorem contDiffAt_paramPartial (hF : ContDiffAt ℝ 2 F (s, x)) :
    ContDiffAt ℝ 1 (fun p ↦ paramPartial F p.1 p.2) (s, x) :=
  (contDiffAt_fderiv_dir hF (1, 0)).congr_of_eventuallyEq ((hF.eventually (by norm_num)).mono
    fun _ hp ↦ paramPartial_eq_fderiv (hp.differentiableAt (by norm_num)))

/-- If `F` is `C²` at `(s, x)`, then `statePartial μ F` is `C¹` at `(s, x)`. -/
theorem contDiffAt_statePartial (μ : Fin m) (hF : ContDiffAt ℝ 2 F (s, x)) :
    ContDiffAt ℝ 1 (fun p ↦ statePartial μ F p.1 p.2) (s, x) :=
  (contDiffAt_fderiv_dir hF (0, Pi.single μ 1)).congr_of_eventuallyEq
    ((hF.eventually (by norm_num)).mono fun _ hp ↦
      statePartial_eq_fderiv μ (hp.differentiableAt (by norm_num)))

/-- If `F` is `C²` on `Set.univ ×ˢ U` (`U` open), `paramPartial F` is differentiable there. -/
theorem differentiableOn_paramPartial {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (Set.univ ×ˢ U)) :
    DifferentiableOn ℝ (fun p ↦ paramPartial F p.1 p.2) (Set.univ ×ˢ U) := fun _ hp ↦
  (contDiffAt_paramPartial (hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp))).differentiableAt
    (by norm_num) |>.differentiableWithinAt

/-- If `F` is `C²` on `Set.univ ×ˢ U` (`U` open), `statePartial μ F` is differentiable there. -/
theorem differentiableOn_statePartial (μ : Fin m) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (Set.univ ×ˢ U)) :
    DifferentiableOn ℝ (fun p ↦ statePartial μ F p.1 p.2) (Set.univ ×ˢ U) := fun _ hp ↦
  (contDiffAt_statePartial μ (hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp))).differentiableAt
    (by norm_num) |>.differentiableWithinAt
end Partials

namespace PointVectorField
variable {m : ℕ}
/-- Directional derivative `X(F)(s, x) = dF_(s, x)(ξ(s, x), η(s, x))` on base functions. -/
noncomputable def actionBase (X : PointVectorField m) (F : ℝ × (Fin m → ℝ) → ℝ)
    (s : ℝ) (x : Fin m → ℝ) : ℝ := fderiv ℝ F (s, x) (X.xi s x, X.eta s x)
section ActionSimp
variable (c : ℝ) (X Y : PointVectorField m) (F : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ)
lemma actionBase_def : X.actionBase F s x = fderiv ℝ F (s, x) (X.xi s x, X.eta s x) := by rfl

lemma actionBase_zero_left : (0 : PointVectorField m).actionBase F s x = 0 := by
  rw [actionBase_def, zero_xi, zero_eta]; exact map_zero _

lemma actionBase_add_left : (X + Y).actionBase F s x = X.actionBase F s x + Y.actionBase F s x := by
  simp only [actionBase_def, add_xi, add_eta, ← Prod.mk_add_mk, map_add]

lemma actionBase_smul_left : (c • X).actionBase F s x = c * X.actionBase F s x := by
  simp only [actionBase_def, smul_xi, smul_eta, ← smul_eq_mul, ← Prod.smul_mk, map_smul]

lemma actionBase_smul_right : X.actionBase (fun p ↦ c * F p) s x = c * X.actionBase F s x := by
  simp only [actionBase_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]
attribute [simp] actionBase_zero_left actionBase_add_left actionBase_smul_left actionBase_smul_right
end ActionSimp
variable {X Y Z : PointVectorField m} {F G : ℝ × (Fin m → ℝ) → ℝ} {s : ℝ} {x : Fin m → ℝ}
/-- Coordinate expansion `X(F) = ξ ∂_s F + ∑ μ, η^μ ∂_{x^μ} F` for differentiable `F`. -/
theorem actionBase_eq_coord_sum (X : PointVectorField m) (hF : DifferentiableAt ℝ F (s, x)) :
    X.actionBase F s x =
      X.xi s x * paramPartial F s x + ∑ μ : Fin m, X.eta s x μ * statePartial μ F s x := by
  rw [actionBase_def, fderiv_eq_coord_sum hF]; simp only [mul_comm]

lemma actionBase_add_right (X : PointVectorField m) (hF : DifferentiableAt ℝ F (s, x))
    (hG : DifferentiableAt ℝ G (s, x)) :
    X.actionBase (fun p ↦ F p + G p) s x = X.actionBase F s x + X.actionBase G s x := by
  rw [actionBase_def, fderiv_fun_add hF hG, add_apply]; rfl

/-- Lie bracket `[X, Y]` of two point vector fields on `ℝ × (Fin m → ℝ)`. -/
noncomputable def lieBracket (X Y : PointVectorField m) : PointVectorField m where
  xi s x := X.actionBase (fun p ↦ Y.xi p.1 p.2) s x - Y.actionBase (fun p ↦ X.xi p.1 p.2) s x
  eta s x μ := X.actionBase (fun p ↦ Y.eta p.1 p.2 μ) s x -
    Y.actionBase (fun p ↦ X.eta p.1 p.2 μ) s x
section LieSimp
variable (c : ℝ) (X Y : PointVectorField m) (s : ℝ) (x : Fin m → ℝ) (μ : Fin m)
lemma lieBracket_xi : (X.lieBracket Y).xi s x =
    X.actionBase (fun p ↦ Y.xi p.1 p.2) s x - Y.actionBase (fun p ↦ X.xi p.1 p.2) s x := by rfl

lemma lieBracket_eta : (X.lieBracket Y).eta s x μ =
    X.actionBase (fun p ↦ Y.eta p.1 p.2 μ) s x -
      Y.actionBase (fun p ↦ X.eta p.1 p.2 μ) s x := by rfl
attribute [simp] lieBracket_xi lieBracket_eta
/-- Skew-symmetry of the Lie bracket: `[X, Y] = -[Y, X]`. -/
theorem lieBracket_skew : X.lieBracket Y = -(Y.lieBracket X) := by ext s x <;> simp [neg_sub]

lemma lieBracket_self : X.lieBracket X = 0 := by ext s x <;> simp

lemma lieBracket_zero_left : (0 : PointVectorField m).lieBracket Y = 0 := by
  ext s x
  · rw [lieBracket_xi, zero_xi, actionBase_zero_left]; simp [actionBase_def]
  · rw [lieBracket_eta, zero_eta, Pi.zero_apply, actionBase_zero_left]; simp [actionBase_def]

lemma lieBracket_zero_right : X.lieBracket 0 = 0 := by
  rw [lieBracket_skew, lieBracket_zero_left, neg_zero]

lemma lieBracket_smul_left : (c • X).lieBracket Y = c • (X.lieBracket Y) := by
  ext s x <;> simp [mul_sub]

lemma lieBracket_smul_right : X.lieBracket (c • Y) = c • (X.lieBracket Y) := by
  rw [lieBracket_skew, lieBracket_smul_left, ← smul_neg, ← lieBracket_skew]
attribute [simp] lieBracket_self lieBracket_zero_left lieBracket_zero_right
end LieSimp
/-- Left additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_left
    (hXxi : Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ X.xi p.1 p.2))
    (hYxi : Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ Y.xi p.1 p.2))
    (hXeta : ∀ μ, Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ X.eta p.1 p.2 μ))
    (hYeta : ∀ μ, Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ Y.eta p.1 p.2 μ)) :
    (X + Y).lieBracket Z = X.lieBracket Z + Y.lieBracket Z := by
  ext s x
  · simp only [lieBracket_xi, add_xi, actionBase_add_left]
    rw [actionBase_add_right Z (hXxi (s, x)) (hYxi (s, x))]; ring
  · simp only [lieBracket_eta, add_eta, Pi.add_apply, actionBase_add_left]
    rw [actionBase_add_right Z (hXeta _ (s, x)) (hYeta _ (s, x))]; ring

theorem lieBracket_add_right
    (hYxi : Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ Y.xi p.1 p.2))
    (hZxi : Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ Z.xi p.1 p.2))
    (hYeta : ∀ μ, Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ Y.eta p.1 p.2 μ))
    (hZeta : ∀ μ, Differentiable ℝ (fun p : ℝ × (Fin m → ℝ) ↦ Z.eta p.1 p.2 μ)) :
    X.lieBracket (Y + Z) = X.lieBracket Y + X.lieBracket Z := by
  rw [lieBracket_skew, lieBracket_add_left hYxi hZxi hYeta hZeta, neg_add, ← lieBracket_skew,
    ← lieBracket_skew]

lemma lieBracket_xi_eq_coord_sum (hX : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (s, x))
    (hY : DifferentiableAt ℝ (fun p ↦ Y.xi p.1 p.2) (s, x)) : (X.lieBracket Y).xi s x =
      (X.xi s x * paramPartial (fun p ↦ Y.xi p.1 p.2) s x +
        ∑ μ : Fin m, X.eta s x μ * statePartial μ (fun p ↦ Y.xi p.1 p.2) s x) -
      (Y.xi s x * paramPartial (fun p ↦ X.xi p.1 p.2) s x +
        ∑ μ : Fin m, Y.eta s x μ * statePartial μ (fun p ↦ X.xi p.1 p.2) s x) := by
  rw [lieBracket_xi, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]

lemma lieBracket_eta_eq_coord_sum (ν : Fin m)
    (hX : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2 ν) (s, x))
    (hY : DifferentiableAt ℝ (fun p ↦ Y.eta p.1 p.2 ν) (s, x)) : (X.lieBracket Y).eta s x ν =
      (X.xi s x * paramPartial (fun p ↦ Y.eta p.1 p.2 ν) s x +
        ∑ μ : Fin m, X.eta s x μ * statePartial μ (fun p ↦ Y.eta p.1 p.2 ν) s x) -
      (Y.xi s x * paramPartial (fun p ↦ X.eta p.1 p.2 ν) s x +
        ∑ μ : Fin m, Y.eta s x μ * statePartial μ (fun p ↦ X.eta p.1 p.2 ν) s x) := by
  rw [lieBracket_eta, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]
end PointVectorField

/-! ### 3. Total derivatives and first / second prolongations -/
section TotalDerivs
variable {m : ℕ}
/-- First-order total derivative `D_s A(s, x, v) = dA_(s, x)(1, v)`. -/
noncomputable def totalDeriv1 (A : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x v : Fin m → ℝ) : ℝ :=
  fderiv ℝ A (s, x) (1, v)

/-- Second-order total derivative `D_s H(s, x, v, a) = dH_(s, x, v)(1, v, a)`. -/
noncomputable def totalDeriv2 (H : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (s : ℝ) (x v a : Fin m → ℝ) : ℝ := fderiv ℝ H (s, x, v) (1, v, a)
section TotalSimp
variable (c : ℝ) (A : ℝ × (Fin m → ℝ) → ℝ) (H : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
  (s : ℝ) (x v a : Fin m → ℝ)
lemma totalDeriv1_def : totalDeriv1 A s x v = fderiv ℝ A (s, x) (1, v) := by rfl

lemma totalDeriv1_zero : totalDeriv1 (0 : ℝ × (Fin m → ℝ) → ℝ) s x v = 0 := by
  simp [totalDeriv1_def]

lemma totalDeriv1_const : totalDeriv1 (fun _ ↦ c) s x v = 0 := by simp [totalDeriv1_def]

lemma totalDeriv1_smul : totalDeriv1 (fun p ↦ c * A p) s x v = c * totalDeriv1 A s x v := by
  simp only [totalDeriv1_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

lemma totalDeriv2_def : totalDeriv2 H s x v a = fderiv ℝ H (s, x, v) (1, v, a) := by rfl

lemma totalDeriv2_zero : totalDeriv2 (0 : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) s x v a = 0 := by
  simp [totalDeriv2_def]

lemma totalDeriv2_const : totalDeriv2 (fun _ : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ c) s x v a = 0 := by
  simp [totalDeriv2_def]

lemma totalDeriv2_smul : totalDeriv2 (fun q ↦ c * H q) s x v a = c * totalDeriv2 H s x v a := by
  simp only [totalDeriv2_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]
attribute [simp] totalDeriv1_zero totalDeriv1_const totalDeriv1_smul
  totalDeriv2_zero totalDeriv2_const totalDeriv2_smul
end TotalSimp
variable {A B : ℝ × (Fin m → ℝ) → ℝ} {H K : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
  {s : ℝ} {x v a : Fin m → ℝ}
/-- Coordinate expansion `D_s A = ∂_s A + ∑ μ, ∂_{x^μ} A · v^μ`. -/
theorem totalDeriv1_eq_coord_sum (hA : DifferentiableAt ℝ A (s, x)) :
    totalDeriv1 A s x v = paramPartial A s x + ∑ μ : Fin m, statePartial μ A s x * v μ := by
  rw [totalDeriv1_def, fderiv_eq_coord_sum hA, mul_one]

lemma totalDeriv1_add (hA : DifferentiableAt ℝ A (s, x)) (hB : DifferentiableAt ℝ B (s, x)) :
    totalDeriv1 (fun p ↦ A p + B p) s x v = totalDeriv1 A s x v + totalDeriv1 B s x v := by
  rw [totalDeriv1_def, fderiv_fun_add hA hB, add_apply]; rfl

lemma totalDeriv1_sum {ι : Type*} (t : Finset ι) (F : ι → ℝ × (Fin m → ℝ) → ℝ)
    (hF : ∀ i ∈ t, DifferentiableAt ℝ (F i) (s, x)) :
    totalDeriv1 (fun p ↦ ∑ i ∈ t, F i p) s x v = ∑ i ∈ t, totalDeriv1 (F i) s x v := by
  rw [totalDeriv1_def, fderiv_fun_sum hF, sum_apply]; rfl

lemma totalDeriv1_congr_open {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ s' : ℝ, ∀ y ∈ U, A (s', y) = B (s', y)) : totalDeriv1 A s x v = totalDeriv1 B s x v := by
  simp only [totalDeriv1_def, (eventuallyEq_of_open hU hx h).fderiv_eq]

lemma totalDeriv2_congr_nhds (h : H =ᶠ[𝓝 (s, x, v)] K) :
    totalDeriv2 H s x v a = totalDeriv2 K s x v a := by simp only [totalDeriv2_def, h.fderiv_eq]

/-- Differentiability and closed-form second total derivative of `totalDeriv1 A` for `C²` `A`. -/
theorem hasFDerivAt_totalDeriv1 (hA : ContDiffAt ℝ 2 A (s, x)) :
    DifferentiableAt ℝ (fun q ↦ totalDeriv1 A q.1 q.2.1 q.2.2) (s, x, v) ∧
    ∀ a : Fin m → ℝ, totalDeriv2 (fun q ↦ totalDeriv1 A q.1 q.2.1 q.2.2) s x v a =
      fderiv ℝ (fderiv ℝ A) (s, x) (1, v) (1, v) + fderiv ℝ A (s, x) (0, a) := by
  have h1 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ fderiv ℝ A (q.1, q.2.1))
      ((fderiv ℝ (fderiv ℝ A) (s, x)).comp (j1Base m)) (s, x, v) := by
    simpa [Function.comp_def] using
      ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
        (s, x, v) (j1Base m).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ ((1 : ℝ), q.2.2))
      ((0 : (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ).prod (j1V m)) (s, x, v) :=
    (hasFDerivAt_const (1 : ℝ) (s, x, v)).prodMk (j1V m).hasFDerivAt
  refine ⟨(h1.clm_apply h2).differentiableAt, fun a ↦ ?_⟩
  rw [totalDeriv2_def]; simp_rw [totalDeriv1_def]; rw [(h1.clm_apply h2).fderiv]
  simp only [add_apply, comp_apply, flip_apply, ContinuousLinearMap.prod_apply, zero_apply,
    coe_fst', coe_snd']; ring

private lemma totalDeriv1_fst (s : ℝ) (x v : Fin m → ℝ) :
    totalDeriv1 (fun p : ℝ × (Fin m → ℝ) ↦ p.1) s x v = 1 := by
  have hf : HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)) (s, x) := hasFDerivAt_fst
  simp [totalDeriv1_def, hf.fderiv]

private lemma fderiv_eta_apply {X : PointVectorField m}
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (s, x)) (ν : Fin m) :
    fderiv ℝ (fun p ↦ X.eta p.1 p.2) (s, x) (1, v) ν =
      totalDeriv1 (fun p ↦ X.eta p.1 p.2 ν) s x v := by
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ν).hasFDerivAt.comp
    (s, x) heta.hasFDerivAt
  simpa [Function.comp_def, totalDeriv1_def] using (congrArg (· (1, v)) hp.fderiv).symm
end TotalDerivs

namespace PointVectorField
variable {m : ℕ}
/-- First prolongation coefficient `η^{[1]ν}(s, x, v) = D_s(η^ν) - v^ν D_s(ξ)`. -/
noncomputable def prolong1Coeff (X : PointVectorField m) (s : ℝ) (x v : Fin m → ℝ) (ν : Fin m) :
    ℝ :=
  totalDeriv1 (fun p ↦ X.eta p.1 p.2 ν) s x v - v ν * totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v

/-- First prolongation action `X^{[1]}(L)(s, x, v) = dL_(s, x, v)(ξ, η, η^{[1]})`. -/
noncomputable def prolong1Action (X : PointVectorField m)
    (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (s : ℝ) (x v : Fin m → ℝ) : ℝ :=
  fderiv ℝ L (s, x, v) (X.xi s x, X.eta s x, X.prolong1Coeff s x v)

/-- Second prolongation coefficient `η^{[2]ν}(s, x, v, a) = D_s(η^{[1]ν}) - a^ν D_s(ξ)`. -/
noncomputable def prolong2Coeff (X : PointVectorField m) (s : ℝ) (x v a : Fin m → ℝ) (ν : Fin m) :
    ℝ :=
  totalDeriv2 (fun q ↦ X.prolong1Coeff q.1 q.2.1 q.2.2 ν) s x v a -
    a ν * totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v

/-- Second prolongation action `X^{[2]}(Φ)(s, x, v, a) = dΦ(ξ, η, η^{[1]}, η^{[2]})`. -/
noncomputable def prolong2Action (X : PointVectorField m)
    (Φ : ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (s : ℝ) (x v a : Fin m → ℝ) : ℝ :=
  fderiv ℝ Φ (s, x, v, a) (X.xi s x, X.eta s x, X.prolong1Coeff s x v, X.prolong2Coeff s x v a)

section ProlongSimp
variable (c : ℝ) (X : PointVectorField m) (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
  (Φ : ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (s : ℝ) (x v a : Fin m → ℝ) (μ ν : Fin m)
lemma prolong1Coeff_def : X.prolong1Coeff s x v ν = totalDeriv1 (fun p ↦ X.eta p.1 p.2 ν) s x v -
    v ν * totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v := by rfl

lemma prolong1Coeff_zero : (0 : PointVectorField m).prolong1Coeff s x v ν = 0 := by
  simp [prolong1Coeff_def]

lemma prolong1Coeff_smul : (c • X).prolong1Coeff s x v ν = c * X.prolong1Coeff s x v ν := by
  simp only [prolong1Coeff_def, smul_eta, smul_xi, Pi.smul_apply, smul_eq_mul, totalDeriv1_smul]
  ring

lemma prolong1Coeff_paramTrans : (paramTrans m).prolong1Coeff s x v ν = 0 := by
  simp [prolong1Coeff_def]

lemma prolong1Coeff_coordBasis : (coordBasis μ).prolong1Coeff s x v ν = 0 := by
  simp [prolong1Coeff_def]

lemma prolong1Coeff_paramScale : (paramScale m).prolong1Coeff s x v ν = -v ν := by
  simp [prolong1Coeff_def, totalDeriv1_fst]

lemma prolong1Action_def : X.prolong1Action L s x v =
    fderiv ℝ L (s, x, v) (X.xi s x, X.eta s x, X.prolong1Coeff s x v) := by rfl

lemma prolong1Action_zero_left : (0 : PointVectorField m).prolong1Action L s x v = 0 := by
  have hc : (0 : PointVectorField m).prolong1Coeff s x v = 0 := funext fun _ ↦ prolong1Coeff_zero ..
  rw [prolong1Action_def, zero_xi, zero_eta, hc]; exact map_zero _

lemma prolong1Action_zero_right :
    X.prolong1Action (0 : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) s x v = 0 := by
  simp [prolong1Action_def]

lemma prolong1Action_const : X.prolong1Action (fun _ ↦ c) s x v = 0 := by simp [prolong1Action_def]

lemma prolong1Action_smul_left : (c • X).prolong1Action L s x v = c * X.prolong1Action L s x v := by
  have hc : (c • X).prolong1Coeff s x v = c • X.prolong1Coeff s x v :=
    funext fun ν ↦ prolong1Coeff_smul c X s x v ν
  rw [prolong1Action_def, prolong1Action_def, smul_xi, smul_eta, hc]
  exact (map_smul (fderiv ℝ L (s, x, v)) c (X.xi s x, X.eta s x, X.prolong1Coeff s x v)).trans rfl

lemma prolong1Action_smul_right :
    X.prolong1Action (fun q ↦ c * L q) s x v = c * X.prolong1Action L s x v := by
  simp only [prolong1Action_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

lemma prolong2Coeff_def : X.prolong2Coeff s x v a ν =
    totalDeriv2 (fun q ↦ X.prolong1Coeff q.1 q.2.1 q.2.2 ν) s x v a -
      a ν * totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v := by rfl
attribute [simp] prolong1Coeff_zero prolong1Coeff_smul prolong1Coeff_paramTrans
  prolong1Coeff_coordBasis prolong1Coeff_paramScale prolong1Action_zero_left
  prolong1Action_zero_right prolong1Action_const prolong1Action_smul_left prolong1Action_smul_right
lemma prolong2Coeff_zero : (0 : PointVectorField m).prolong2Coeff s x v a ν = 0 := by
  simp [prolong2Coeff_def]

lemma prolong2Coeff_smul : (c • X).prolong2Coeff s x v a ν = c * X.prolong2Coeff s x v a ν := by
  simp only [prolong2Coeff_def, prolong1Coeff_smul, totalDeriv2_smul, smul_xi, totalDeriv1_smul]
  ring

lemma prolong2Coeff_paramTrans : (paramTrans m).prolong2Coeff s x v a ν = 0 := by
  simp [prolong2Coeff_def]

lemma prolong2Coeff_coordBasis : (coordBasis μ).prolong2Coeff s x v a ν = 0 := by
  simp [prolong2Coeff_def]

lemma prolong2Coeff_paramScale : (paramScale m).prolong2Coeff s x v a ν = -2 * a ν := by
  rw [prolong2Coeff_def]; simp only [prolong1Coeff_paramScale, paramScale_xi, totalDeriv1_fst]
  have h1 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ -q.2.2 ν) (-(j1VCoord ν))
      (s, x, v) := (j1VCoord ν).hasFDerivAt.fun_neg
  rw [totalDeriv2_def, h1.fderiv]; simp only [neg_apply, comp_apply, proj_apply, coe_snd']; ring

lemma prolong2Action_def : X.prolong2Action Φ s x v a = fderiv ℝ Φ (s, x, v, a)
    (X.xi s x, X.eta s x, X.prolong1Coeff s x v, X.prolong2Coeff s x v a) := by rfl
attribute [simp] prolong2Coeff_zero prolong2Coeff_smul prolong2Coeff_paramTrans
  prolong2Coeff_coordBasis prolong2Coeff_paramScale
end ProlongSimp

variable {X Y : PointVectorField m} {s : ℝ} {x v a : Fin m → ℝ}
/-- Exact coordinate expansion of `prolong1Coeff`. -/
theorem prolong1Coeff_eq_coord_sum (X : PointVectorField m) (ν : Fin m)
    (hxi : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (s, x))
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2 ν) (s, x)) :
    X.prolong1Coeff s x v ν = paramPartial (fun p ↦ X.eta p.1 p.2 ν) s x +
      ∑ μ : Fin m, statePartial μ (fun p ↦ X.eta p.1 p.2 ν) s x * v μ -
      paramPartial (fun p ↦ X.xi p.1 p.2) s x * v ν -
      ∑ μ : Fin m, statePartial μ (fun p ↦ X.xi p.1 p.2) s x * v μ * v ν := by
  rw [prolong1Coeff_def, totalDeriv1_eq_coord_sum heta, totalDeriv1_eq_coord_sum hxi,
    mul_add, Finset.mul_sum, Finset.sum_congr rfl fun μ _ ↦
      show v ν * (statePartial μ (fun p ↦ X.xi p.1 p.2) s x * v μ) =
        statePartial μ (fun p ↦ X.xi p.1 p.2) s x * v μ * v ν by ring]; ring

lemma prolong1Coeff_add (ν : Fin m)
    (hXxi : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (s, x))
    (hYxi : DifferentiableAt ℝ (fun p ↦ Y.xi p.1 p.2) (s, x))
    (hXeta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2 ν) (s, x))
    (hYeta : DifferentiableAt ℝ (fun p ↦ Y.eta p.1 p.2 ν) (s, x)) :
    (X + Y).prolong1Coeff s x v ν = X.prolong1Coeff s x v ν + Y.prolong1Coeff s x v ν := by
  simp only [prolong1Coeff_def, add_eta, add_xi, Pi.add_apply]
  rw [totalDeriv1_add hXeta hYeta, totalDeriv1_add hXxi hYxi]; ring

lemma prolong1Coeff_sum {ι : Type*} (t : Finset ι) (f : ι → PointVectorField m) (ν : Fin m)
    (hxi : ∀ i ∈ t, DifferentiableAt ℝ (fun p ↦ (f i).xi p.1 p.2) (s, x))
    (heta : ∀ i ∈ t, DifferentiableAt ℝ (fun p ↦ (f i).eta p.1 p.2 ν) (s, x)) :
    (∑ i ∈ t, f i).prolong1Coeff s x v ν = ∑ i ∈ t, (f i).prolong1Coeff s x v ν := by
  simp only [prolong1Coeff_def, sum_eta, sum_xi, Finset.sum_apply]
  rw [totalDeriv1_sum t _ heta, totalDeriv1_sum t _ hxi, Finset.mul_sum, Finset.sum_sub_distrib]

lemma prolong1Coeff_congr_open {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hx : x ∈ U) (ν : Fin m)
    (hxi : ∀ s' : ℝ, ∀ y ∈ U, X.xi s' y = Y.xi s' y)
    (heta : ∀ s' : ℝ, ∀ y ∈ U, X.eta s' y ν = Y.eta s' y ν) :
    X.prolong1Coeff s x v ν = Y.prolong1Coeff s x v ν := by
  rw [prolong1Coeff_def, prolong1Coeff_def,
    totalDeriv1_congr_open (A := fun p ↦ X.eta p.1 p.2 ν) (B := fun p ↦ Y.eta p.1 p.2 ν) hU hx heta,
    totalDeriv1_congr_open (A := fun p ↦ X.xi p.1 p.2) (B := fun p ↦ Y.xi p.1 p.2) hU hx hxi]

lemma prolong1Coeff_spatial (V : (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ) (x v : Fin m → ℝ) (ν : Fin m)
    (hV : DifferentiableAt ℝ (fun y ↦ V y ν) x) :
    (spatial V).prolong1Coeff s x v ν = fderiv ℝ (fun y ↦ V y ν) x v := by
  simp only [prolong1Coeff_def, spatial_eta, spatial_xi, totalDeriv1_const, mul_zero, sub_zero]
  rw [totalDeriv1_def]
  have hsnd : HasFDerivAt (Prod.snd : ℝ × (Fin m → ℝ) → Fin m → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (s, x) := hasFDerivAt_snd
  simpa [Function.comp_def] using congrArg (· (1, v)) (hV.hasFDerivAt.comp (s, x) hsnd).fderiv

lemma prolong1Action_add_left (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (hXxi : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (s, x))
    (hYxi : DifferentiableAt ℝ (fun p ↦ Y.xi p.1 p.2) (s, x))
    (hXeta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (s, x))
    (hYeta : DifferentiableAt ℝ (fun p ↦ Y.eta p.1 p.2) (s, x)) :
    (X + Y).prolong1Action L s x v = X.prolong1Action L s x v + Y.prolong1Action L s x v := by
  have hc : (X + Y).prolong1Coeff s x v = X.prolong1Coeff s x v + Y.prolong1Coeff s x v :=
    funext fun ν ↦ prolong1Coeff_add ν hXxi hYxi
      ((differentiableAt_pi.mp hXeta) ν) ((differentiableAt_pi.mp hYeta) ν)
  rw [prolong1Action_def, prolong1Action_def, prolong1Action_def, add_xi, add_eta, hc,
    ← Prod.mk_add_mk, ← Prod.mk_add_mk, map_add]

lemma prolong1Action_sum_left {ι : Type*} (t : Finset ι) (f : ι → PointVectorField m)
    (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (hxi : ∀ i ∈ t, DifferentiableAt ℝ (fun p ↦ (f i).xi p.1 p.2) (s, x))
    (heta : ∀ i ∈ t, DifferentiableAt ℝ (fun p ↦ (f i).eta p.1 p.2) (s, x)) :
    (∑ i ∈ t, f i).prolong1Action L s x v = ∑ i ∈ t, (f i).prolong1Action L s x v := by
  have hc : (∑ i ∈ t, f i).prolong1Coeff s x v = ∑ i ∈ t, (f i).prolong1Coeff s x v :=
    funext fun ν ↦ by simpa [Finset.sum_apply] using
      prolong1Coeff_sum t f ν hxi fun i hi ↦ (differentiableAt_pi.mp (heta i hi)) ν
  have hmk : (∑ i ∈ t, (f i).xi s x, ∑ i ∈ t, (f i).eta s x, ∑ i ∈ t, (f i).prolong1Coeff s x v) =
      ∑ i ∈ t, ((f i).xi s x, (f i).eta s x, (f i).prolong1Coeff s x v) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [prolong1Action_def, sum_xi, sum_eta, hc, hmk, map_sum]; rfl

lemma prolong1Action_add_right (X : PointVectorField m) {L₁ L₂ : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (h₁ : DifferentiableAt ℝ L₁ (s, x, v)) (h₂ : DifferentiableAt ℝ L₂ (s, x, v)) :
    X.prolong1Action (fun q ↦ L₁ q + L₂ q) s x v =
      X.prolong1Action L₁ s x v + X.prolong1Action L₂ s x v := by
  rw [prolong1Action_def, fderiv_fun_add h₁ h₂, add_apply]; rfl

lemma prolong1Action_congr_open {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (hx : x ∈ U)
    (hxi : ∀ s' : ℝ, ∀ y ∈ U, X.xi s' y = Y.xi s' y)
    (heta : ∀ s' : ℝ, ∀ y ∈ U, X.eta s' y = Y.eta s' y) :
    X.prolong1Action L s x v = Y.prolong1Action L s x v := by
  have hc : X.prolong1Coeff s x v = Y.prolong1Coeff s x v :=
    funext fun ν ↦ prolong1Coeff_congr_open hU hx ν hxi fun s' y hy ↦ congrFun (heta s' y hy) ν
  rw [prolong1Action_def, prolong1Action_def, hxi s x hx, heta s x hx, hc]

/-- Bridge to `TauCeti.lagrangianVariation` for vertical vector fields (`X.xi = 0`). -/
theorem prolong1Action_eq_lagrangianVariation {L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hxi : X.xi = 0) (hL : DifferentiableAt ℝ L (s, x, v))
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (s, x)) :
    X.prolong1Action L s x v = TauCeti.lagrangianVariation (fun t qv ↦ L (t, qv.1, qv.2))
      (fun p ↦ X.eta p.1 p.2) s (x, v) := by
  have hc : X.prolong1Coeff s x v = fderiv ℝ (fun p ↦ X.eta p.1 p.2) (s, x) (1, v) := by
    funext ν; rw [prolong1Coeff_def, hxi]
    simp only [Pi.zero_apply, totalDeriv1_const, mul_zero, sub_zero]
    exact (fderiv_eta_apply heta ν).symm
  rw [prolong1Action_def, hxi, Pi.zero_apply, Pi.zero_apply, hc, TauCeti.lagrangianVariation_apply]
  change fderiv ℝ L (s, x, v) (0, X.eta s x, _) = _
  rw [TauCeti.fderiv_slice_right (a := s) (b := (x, v)) hL]; rfl

/-- Closed-form `C²` formula for `prolong2Coeff`. -/
theorem prolong2Coeff_eq_of_contDiffAt (ν : Fin m)
    (hxi : ContDiffAt ℝ 2 (fun p ↦ X.xi p.1 p.2) (s, x))
    (heta : ContDiffAt ℝ 2 (fun p ↦ X.eta p.1 p.2 ν) (s, x)) :
    X.prolong2Coeff s x v a ν =
      fderiv ℝ (fderiv ℝ (fun p ↦ X.eta p.1 p.2 ν)) (s, x) (1, v) (1, v) +
        fderiv ℝ (fun p ↦ X.eta p.1 p.2 ν) (s, x) (0, a) -
        v ν * fderiv ℝ (fderiv ℝ (fun p ↦ X.xi p.1 p.2)) (s, x) (1, v) (1, v) -
        v ν * fderiv ℝ (fun p ↦ X.xi p.1 p.2) (s, x) (0, a) -
        2 * a ν * fderiv ℝ (fun p ↦ X.xi p.1 p.2) (s, x) (1, v) := by
  have h1 := hasFDerivAt_totalDeriv1 (v := v) heta
  have h2 := hasFDerivAt_totalDeriv1 (v := v) hxi
  have hv : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ q.2.2 ν) (j1VCoord ν) (s, x, v) :=
    (j1VCoord ν).hasFDerivAt
  rw [prolong2Coeff_def, totalDeriv2_def]; simp_rw [prolong1Coeff_def]
  rw [(h1.1.hasFDerivAt.fun_sub (hv.fun_mul h2.1.hasFDerivAt)).fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, comp_apply, proj_apply, coe_snd']
  change totalDeriv2 (fun q ↦ totalDeriv1 (fun p ↦ X.eta p.1 p.2 ν) q.1 q.2.1 q.2.2) s x v a -
    (v ν * totalDeriv2 (fun q ↦ totalDeriv1 (fun p ↦ X.xi p.1 p.2) q.1 q.2.1 q.2.2) s x v a +
      totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v * a ν) -
    a ν * totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v = _
  rw [h1.2 a, h2.2 a, totalDeriv1_def]; ring

private lemma fderiv_snd_add {f g : ℝ × (Fin m → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f (s, x)) (hg : ContDiffAt ℝ 2 g (s, x)) (u w : ℝ × (Fin m → ℝ)) :
    fderiv ℝ (fderiv ℝ (fun p ↦ f p + g p)) (s, x) u w =
      fderiv ℝ (fderiv ℝ f) (s, x) u w + fderiv ℝ (fderiv ℝ g) (s, x) u w := by
  have hev : fderiv ℝ (fun p ↦ f p + g p) =ᶠ[𝓝 (s, x)] fun p ↦ fderiv ℝ f p + fderiv ℝ g p := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with p h1 h2
    exact fderiv_fun_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  rw [hev.fderiv_eq, fderiv_fun_add
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]; rfl

theorem prolong2Coeff_add (ν : Fin m)
    (hXxi : ContDiffAt ℝ 2 (fun p ↦ X.xi p.1 p.2) (s, x))
    (hYxi : ContDiffAt ℝ 2 (fun p ↦ Y.xi p.1 p.2) (s, x))
    (hXeta : ContDiffAt ℝ 2 (fun p ↦ X.eta p.1 p.2 ν) (s, x))
    (hYeta : ContDiffAt ℝ 2 (fun p ↦ Y.eta p.1 p.2 ν) (s, x)) :
    (X + Y).prolong2Coeff s x v a ν = X.prolong2Coeff s x v a ν + Y.prolong2Coeff s x v a ν := by
  rw [prolong2Coeff_eq_of_contDiffAt ν (by simpa [add_xi] using hXxi.add hYxi)
      (by simpa [add_eta, Pi.add_apply] using hXeta.add hYeta),
    prolong2Coeff_eq_of_contDiffAt ν hXxi hXeta, prolong2Coeff_eq_of_contDiffAt ν hYxi hYeta]
  simp only [add_xi, add_eta, Pi.add_apply]
  rw [fderiv_snd_add hXeta hYeta, fderiv_snd_add hXxi hYxi,
    fderiv_fun_add (hXeta.differentiableAt (by norm_num)) (hYeta.differentiableAt (by norm_num)),
    fderiv_fun_add (hXxi.differentiableAt (by norm_num)) (hYxi.differentiableAt (by norm_num))]
  simp only [add_apply]; ring

theorem prolong2Coeff_sum {ι : Type*} (t : Finset ι) (f : ι → PointVectorField m) (ν : Fin m)
    (hxi : ∀ i ∈ t, ContDiffAt ℝ 2 (fun p ↦ (f i).xi p.1 p.2) (s, x))
    (heta : ∀ i ∈ t, ContDiffAt ℝ 2 (fun p ↦ (f i).eta p.1 p.2 ν) (s, x)) :
    (∑ i ∈ t, f i).prolong2Coeff s x v a ν = ∑ i ∈ t, (f i).prolong2Coeff s x v a ν := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons b t _ ih =>
    simp only [Finset.sum_cons]
    refine (prolong2Coeff_add ν (hxi b (Finset.mem_cons_self b t))
      (by simpa [sum_xi] using ContDiffAt.sum fun i hi ↦ hxi i (Finset.mem_cons_of_mem hi))
      (heta b (Finset.mem_cons_self b t))
      (by simpa [sum_eta, Finset.sum_apply] using
        ContDiffAt.sum fun i hi ↦ heta i (Finset.mem_cons_of_mem hi))).trans ?_
    rw [ih (fun i hi ↦ hxi i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ heta i (Finset.mem_cons_of_mem hi))]

lemma prolong2Coeff_congr_open {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hx : x ∈ U) (ν : Fin m)
    (hxi : ∀ s' : ℝ, ∀ y ∈ U, X.xi s' y = Y.xi s' y)
    (heta : ∀ s' : ℝ, ∀ y ∈ U, X.eta s' y ν = Y.eta s' y ν) :
    X.prolong2Coeff s x v a ν = Y.prolong2Coeff s x v a ν := by
  have hev : (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ X.prolong1Coeff q.1 q.2.1 q.2.2 ν)
      =ᶠ[𝓝 (s, x, v)] fun q ↦ Y.prolong1Coeff q.1 q.2.1 q.2.2 ν :=
    eventually_of_mem ((isOpen_univ.prod (hU.prod isOpen_univ)).mem_nhds ⟨trivial, hx, trivial⟩)
      fun _ hq ↦ prolong1Coeff_congr_open hU hq.2.1 ν hxi heta
  rw [prolong2Coeff_def, prolong2Coeff_def, totalDeriv2_congr_nhds hev,
    totalDeriv1_congr_open (A := fun p ↦ X.xi p.1 p.2) (B := fun p ↦ Y.xi p.1 p.2) hU hx hxi]

/-- Second prolongation coefficient of a `C²` spatial vector field `V(x) ∂_x`. -/
theorem prolong2Coeff_spatial {V : (Fin m → ℝ) → (Fin m → ℝ)} (ν : Fin m)
    (hV : ContDiffAt ℝ 2 (fun y ↦ V y ν) x) :
    (spatial V).prolong2Coeff s x v a ν =
      fderiv ℝ (fderiv ℝ (fun y ↦ V y ν)) x v v + fderiv ℝ (fun y ↦ V y ν) x a := by
  have hev : (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ (spatial V).prolong1Coeff q.1 q.2.1 q.2.2 ν)
      =ᶠ[𝓝 (s, x, v)] fun q ↦ fderiv ℝ (fun y ↦ V y ν) q.2.1 ((j1V m) q) :=
    (((j1X m).continuous.continuousAt (x := (s, x, v)).tendsto).eventually
      (hV.eventually (by norm_num))).mono fun _ hq ↦
        prolong1Coeff_spatial V _ _ _ ν (hq.differentiableAt (by norm_num))
  rw [prolong2Coeff_def, totalDeriv2_congr_nhds hev]
  simp only [spatial_xi, totalDeriv1_const, mul_zero, sub_zero, totalDeriv2_def]
  have h1 : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ fderiv ℝ (fun y ↦ V y ν) q.2.1)
      ((fderiv ℝ (fderiv ℝ (fun y ↦ V y ν)) x).comp (j1X m)) (s, x, v) := by
    simpa [Function.comp_def] using
      ((hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
        (s, x, v) (j1X m).hasFDerivAt
  rw [(h1.clm_apply (j1V m).hasFDerivAt).fderiv]
  simp only [add_apply, comp_apply, flip_apply, coe_fst', coe_snd']; ring
end PointVectorField

/-! ### 4. Noether point symmetries and generalized Noether's theorem -/
section Noether
variable {m : ℕ} {U : Set (Fin m → ℝ)} {X Y : PointVectorField m}
  {L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {A B : ℝ × (Fin m → ℝ) → ℝ}
/-- Divergence Noether point symmetry on `U`: `X^{[1]}(L) + D_s(ξ) · L = D_s(A)`. -/
def IsNoetherPointSymmetryOn (U : Set (Fin m → ℝ)) (X : PointVectorField m)
    (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (A : ℝ × (Fin m → ℝ) → ℝ) : Prop :=
  ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ,
    X.prolong1Action L s x v + totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v * L (s, x, v) =
      totalDeriv1 A s x v

lemma isNoetherPointSymmetryOn_iff : IsNoetherPointSymmetryOn U X L A ↔
    ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ,
      X.prolong1Action L s x v + totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v * L (s, x, v) =
        totalDeriv1 A s x v := by rfl

/-- Strict (zero-gauge) Noether point symmetry on `U`: `X^{[1]}(L) + D_s(ξ) · L = 0`. -/
def IsStrictNoetherPointSymmetryOn (U : Set (Fin m → ℝ)) (X : PointVectorField m)
    (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) : Prop := IsNoetherPointSymmetryOn U X L 0

lemma isStrictNoetherPointSymmetryOn_iff : IsStrictNoetherPointSymmetryOn U X L ↔
    ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ,
      X.prolong1Action L s x v + totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v * L (s, x, v) = 0 := by
  simp only [IsStrictNoetherPointSymmetryOn, IsNoetherPointSymmetryOn, totalDeriv1_zero]

lemma IsNoetherPointSymmetryOn.congr_open (hU : IsOpen U) (hX : IsNoetherPointSymmetryOn U X L A)
    (hxi : ∀ s : ℝ, ∀ x ∈ U, X.xi s x = Y.xi s x) (heta : ∀ s : ℝ, ∀ x ∈ U, X.eta s x = Y.eta s x)
    (hAB : ∀ s : ℝ, ∀ x ∈ U, A (s, x) = B (s, x)) : IsNoetherPointSymmetryOn U Y L B :=
  fun s x hx v ↦ by
    rw [← PointVectorField.prolong1Action_congr_open (s := s) (v := v) hU L hx hxi heta,
      ← totalDeriv1_congr_open (A := fun p ↦ X.xi p.1 p.2) (B := fun p ↦ Y.xi p.1 p.2) hU hx hxi,
      ← totalDeriv1_congr_open (s := s) (v := v) hU hx hAB]; exact hX s x hx v

lemma isStrictNoetherPointSymmetryOn_zero (U : Set (Fin m → ℝ))
    (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) : IsStrictNoetherPointSymmetryOn U 0 L := by
  rw [isStrictNoetherPointSymmetryOn_iff]; intro s x _ v; simp

lemma IsStrictNoetherPointSymmetryOn.smul (hX : IsStrictNoetherPointSymmetryOn U X L) (c : ℝ) :
    IsStrictNoetherPointSymmetryOn U (c • X) L := by
  rw [isStrictNoetherPointSymmetryOn_iff] at hX ⊢; intro s x hx v
  simp only [PointVectorField.prolong1Action_smul_left, PointVectorField.smul_xi, totalDeriv1_smul]
  linear_combination c * hX s x hx v

theorem IsStrictNoetherPointSymmetryOn.add
    (hX : IsStrictNoetherPointSymmetryOn U X L) (hY : IsStrictNoetherPointSymmetryOn U Y L)
    (hXxi : ∀ s : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (s, x))
    (hYxi : ∀ s : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (fun p ↦ Y.xi p.1 p.2) (s, x))
    (hXeta : ∀ s : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (s, x))
    (hYeta : ∀ s : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (fun p ↦ Y.eta p.1 p.2) (s, x)) :
    IsStrictNoetherPointSymmetryOn U (X + Y) L := by
  rw [isStrictNoetherPointSymmetryOn_iff] at hX hY ⊢; intro s x hx v
  rw [PointVectorField.prolong1Action_add_left L (hXxi s x hx) (hYxi s x hx)
    (hXeta s x hx) (hYeta s x hx)]
  simp only [PointVectorField.add_xi]; rw [totalDeriv1_add (hXxi s x hx) (hYxi s x hx)]
  linear_combination hX s x hx v + hY s x hx v

theorem isStrictNoetherPointSymmetryOn_sum {ι : Type*} (t : Finset ι)
    (f : ι → PointVectorField m) (hf : ∀ i ∈ t, IsStrictNoetherPointSymmetryOn U (f i) L)
    (hxi : ∀ i ∈ t, ∀ s : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (fun p ↦ (f i).xi p.1 p.2) (s, x))
    (heta : ∀ i ∈ t, ∀ s : ℝ, ∀ x ∈ U, DifferentiableAt ℝ (fun p ↦ (f i).eta p.1 p.2) (s, x)) :
    IsStrictNoetherPointSymmetryOn U (∑ i ∈ t, f i) L := by
  rw [isStrictNoetherPointSymmetryOn_iff]; intro s x hx v
  rw [PointVectorField.prolong1Action_sum_left t f L
    (fun i hi ↦ hxi i hi s x hx) (fun i hi ↦ heta i hi s x hx)]
  simp only [PointVectorField.sum_xi]
  rw [totalDeriv1_sum t _ (fun i hi ↦ hxi i hi s x hx), Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i hi ↦ isStrictNoetherPointSymmetryOn_iff.mp (hf i hi) s x hx v

/-- Generalized Noether current (allowing `ξ ≠ 0`). -/
noncomputable def noetherCurrent (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (X : PointVectorField m) (A : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x v : Fin m → ℝ) : ℝ :=
  L (s, x, v) * X.xi s x +
    fderiv ℝ (fun w ↦ L (s, x, w)) v (X.eta s x - X.xi s x • v) - A (s, x)

lemma noetherCurrent_def (L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (X : PointVectorField m)
    (A : ℝ × (Fin m → ℝ) → ℝ) (s : ℝ) (x v : Fin m → ℝ) :
    noetherCurrent L X A s x v = L (s, x, v) * X.xi s x +
      fderiv ℝ (fun w ↦ L (s, x, w)) v (X.eta s x - X.xi s x • v) - A (s, x) := by rfl

/-- Bridge to `TauCeti.noetherCharge` when `X.xi s x = 0`. -/
theorem noetherCurrent_eq_noetherCharge {s : ℝ} {x v : Fin m → ℝ} (hxi : X.xi s x = 0) :
    noetherCurrent L X A s x v =
      TauCeti.noetherCharge (fun t qv ↦ L (t, qv.1, qv.2))
        (fun p ↦ X.eta p.1 p.2) A s (x, v) := by
  simp [noetherCurrent_def, TauCeti.noetherCharge_apply, hxi]

private lemma fderiv_L_split {s : ℝ} {x v : Fin m → ℝ} (hL : DifferentiableAt ℝ L (s, x, v))
    (δs : ℝ) (δx δv : Fin m → ℝ) : fderiv ℝ L (s, x, v) (δs, δx, δv) =
      δs * fderiv ℝ L (s, x, v) (1, 0, 0) + fderiv ℝ (fun y ↦ L (s, y, v)) x δx +
        fderiv ℝ (fun w ↦ L (s, x, w)) v δv := by
  have h1 : (δs, δx, δv) = δs • ((1 : ℝ), (0 : Fin m → ℝ), (0 : Fin m → ℝ)) +
      ((0 : ℝ), δx, (0 : Fin m → ℝ)) + ((0 : ℝ), (0 : Fin m → ℝ), δv) := by ext <;> simp
  have hx_m : HasFDerivAt (fun y : Fin m → ℝ ↦ (s, y, v)) (j1InrX m) x :=
    (hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have hv_m : HasFDerivAt (fun w : Fin m → ℝ ↦ (s, x, w)) (j1InrV m) v :=
    (hasFDerivAt_const s v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have hx : fderiv ℝ (fun y ↦ L (s, y, v)) x δx = fderiv ℝ L (s, x, v) (0, δx, 0) := by
    simpa [Function.comp_def] using congrArg (· δx) (hL.hasFDerivAt.comp x hx_m).fderiv
  have hv : fderiv ℝ (fun w ↦ L (s, x, w)) v δv = fderiv ℝ L (s, x, v) (0, 0, δv) := by
    simpa [Function.comp_def] using congrArg (· δv) (hL.hasFDerivAt.comp v hv_m).fderiv
  conv_lhs => rw [h1]
  rw [map_add, map_add, map_smul, smul_eq_mul, hx, hv]

/-- **Generalized Noether's theorem** (pointwise in time) along a curve `γ`. -/
theorem hasDerivAt_noetherCurrent_eq_zero {γ : ℝ → (Fin m → ℝ)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hγ' : DifferentiableAt ℝ (deriv γ) t)
    (hEL : HasDerivAt (fun τ ↦ fderiv ℝ (fun w ↦ L (τ, γ τ, w)) (deriv γ τ))
      (fderiv ℝ (fun y ↦ L (t, y, deriv γ t)) (γ t)) t)
    (hL : DifferentiableAt ℝ L (t, γ t, deriv γ t))
    (hxi : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (t, γ t))
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (t, γ t))
    (hA : DifferentiableAt ℝ A (t, γ t))
    (hsym : X.prolong1Action L t (γ t) (deriv γ t) +
      totalDeriv1 (fun p ↦ X.xi p.1 p.2) t (γ t) (deriv γ t) * L (t, γ t, deriv γ t) =
      totalDeriv1 A t (γ t) (deriv γ t)) :
    HasDerivAt (fun τ ↦ noetherCurrent L X A τ (γ τ) (deriv γ τ)) 0 t := by
  set v := deriv γ t; set a := deriv (deriv γ) t
  have hb : HasDerivAt (fun τ ↦ (τ, γ τ)) (1, v) t := (hasDerivAt_id t).prodMk hγ.hasDerivAt
  have h12 : HasDerivAt (fun τ ↦ (γ τ, deriv γ τ)) (v, a) t := hγ.hasDerivAt.prodMk hγ'.hasDerivAt
  have hjet : HasDerivAt (fun τ ↦ (τ, γ τ, deriv γ τ)) (1, v, a) t := (hasDerivAt_id t).prodMk h12
  have hLc : HasDerivAt (fun τ ↦ L (τ, γ τ, deriv γ τ)) (fderiv ℝ L (t, γ t, v) (1, v, a)) t := by
    simpa [Function.comp_def] using hL.hasFDerivAt.comp_hasDerivAt t hjet
  have hxic : HasDerivAt (fun τ ↦ X.xi τ (γ τ))
      (totalDeriv1 (fun p ↦ X.xi p.1 p.2) t (γ t) v) t := by
    simpa [Function.comp_def, totalDeriv1_def] using hxi.hasFDerivAt.comp_hasDerivAt t hb
  have hetac : HasDerivAt (fun τ ↦ X.eta τ (γ τ))
      (fderiv ℝ (fun p ↦ X.eta p.1 p.2) (t, γ t) (1, v)) t := by
    simpa [Function.comp_def] using heta.hasFDerivAt.comp_hasDerivAt t hb
  have hAc : HasDerivAt (fun τ ↦ A (τ, γ τ)) (totalDeriv1 A t (γ t) v) t := by
    simpa [Function.comp_def, totalDeriv1_def] using hA.hasFDerivAt.comp_hasDerivAt t hb
  have hvec : HasDerivAt (fun τ ↦ X.eta τ (γ τ) - X.xi τ (γ τ) • deriv γ τ)
      (X.prolong1Coeff t (γ t) v - X.xi t (γ t) • a) t := by
    refine (hetac.fun_sub (hxic.fun_smul hγ'.hasDerivAt)).congr_deriv ?_; funext ν
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fderiv_eta_apply heta ν,
      PointVectorField.prolong1Coeff_def]; ring
  refine (((hLc.fun_mul hxic).fun_add (hEL.clm_apply hvec)).fun_sub hAc).congr_deriv ?_
  rw [← hsym, PointVectorField.prolong1Action_def,
    fderiv_L_split hL (X.xi t (γ t)) (X.eta t (γ t)) (X.prolong1Coeff t (γ t) v),
    fderiv_L_split hL 1 v a]
  simp only [one_mul, map_sub, map_smul, smul_eq_mul]; ring

/-- **Generalized Noether's theorem** on an open preconnected set of times `I`. -/
theorem noetherCurrent_eq_of_eulerLagrange {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {γ : ℝ → (Fin m → ℝ)} (hsym : IsNoetherPointSymmetryOn U X L A) (hmem : ∀ t ∈ I, γ t ∈ U)
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) (hγ' : ∀ t ∈ I, DifferentiableAt ℝ (deriv γ) t)
    (hEL : ∀ t ∈ I, HasDerivAt (fun τ ↦ fderiv ℝ (fun w ↦ L (τ, γ τ, w)) (deriv γ τ))
      (fderiv ℝ (fun y ↦ L (t, y, deriv γ t)) (γ t)) t)
    (hL : ∀ t ∈ I, DifferentiableAt ℝ L (t, γ t, deriv γ t))
    (hxi : ∀ t ∈ I, DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (t, γ t))
    (heta : ∀ t ∈ I, DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (t, γ t))
    (hA : ∀ t ∈ I, DifferentiableAt ℝ A (t, γ t)) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ I) (h₁ : t₁ ∈ I) :
    noetherCurrent L X A t₀ (γ t₀) (deriv γ t₀) = noetherCurrent L X A t₁ (γ t₁) (deriv γ t₁) :=
  have hd : ∀ t ∈ I, HasDerivAt (fun τ ↦ noetherCurrent L X A τ (γ τ) (deriv γ τ)) 0 t :=
    fun t ht ↦ hasDerivAt_noetherCurrent_eq_zero (hγ t ht) (hγ' t ht) (hEL t ht) (hL t ht)
      (hxi t ht) (heta t ht) (hA t ht) (hsym t (γ t) (hmem t ht) (deriv γ t))
  hI.is_const_of_deriv_eq_zero hIc
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h₀ h₁

/-- Pointwise 2-jet version of generalized Noether's theorem. -/
theorem totalDeriv2_noetherCurrent_eq_zero {s : ℝ} {x v a : Fin m → ℝ}
    (hL : ContDiffAt ℝ 2 L (s, x, v))
    (hxi : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (s, x))
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (s, x))
    (hA : DifferentiableAt ℝ A (s, x))
    (hEL : fderiv ℝ (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦
      fderiv ℝ (fun w ↦ L (q.1, q.2.1, w)) q.2.2) (s, x, v) (1, v, a) =
      fderiv ℝ (fun y ↦ L (s, y, v)) x)
    (hsym : X.prolong1Action L s x v +
      totalDeriv1 (fun p ↦ X.xi p.1 p.2) s x v * L (s, x, v) = totalDeriv1 A s x v) :
    totalDeriv2 (fun q ↦ noetherCurrent L X A q.1 q.2.1 q.2.2) s x v a = 0 := by
  have hLd := hL.differentiableAt (by norm_num)
  have hmom_ev : (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦
      fderiv ℝ (fun w ↦ L (q.1, q.2.1, w)) q.2.2) =ᶠ[𝓝 (s, x, v)]
      fun q ↦ (fderiv ℝ L q).comp (j1InrV m) :=
    (hL.eventually (by norm_num)).mono fun q hq ↦
      (show HasFDerivAt (fun w ↦ L (q.1, q.2.1, w)) ((fderiv ℝ L q).comp (j1InrV m)) q.2.2 by
        simpa [Function.comp_def] using (hq.differentiableAt (by norm_num)).hasFDerivAt.comp q.2.2
          ((hasFDerivAt_const q.1 q.2.2).prodMk
            ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2)))).fderiv
  have hmom : DifferentiableAt ℝ (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦
      fderiv ℝ (fun w ↦ L (q.1, q.2.1, w)) q.2.2) (s, x, v) :=
    DifferentiableAt.congr_of_eventuallyEq
      (((ContinuousLinearMap.compL ℝ (Fin m → ℝ)
        (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) ℝ).flip (j1InrV m)).differentiableAt.comp (s, x, v)
        ((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))) hmom_ev
  have hLq : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ L (q.1, q.2.1, q.2.2))
      (fderiv ℝ L (s, x, v)) (s, x, v) := hLd.hasFDerivAt
  have hV : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ q.2.2) (j1V m) (s, x, v) :=
    (j1V m).hasFDerivAt
  have hxiq : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ X.xi q.1 q.2.1)
      ((fderiv ℝ (fun p ↦ X.xi p.1 p.2) (s, x)).comp (j1Base m)) (s, x, v) := by
    simpa [Function.comp_def] using hxi.hasFDerivAt.comp (s, x, v) (j1Base m).hasFDerivAt
  have hetaq : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ X.eta q.1 q.2.1)
      ((fderiv ℝ (fun p ↦ X.eta p.1 p.2) (s, x)).comp (j1Base m)) (s, x, v) := by
    simpa [Function.comp_def] using heta.hasFDerivAt.comp (s, x, v) (j1Base m).hasFDerivAt
  have hAq : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦ A (q.1, q.2.1))
      ((fderiv ℝ A (s, x)).comp (j1Base m)) (s, x, v) := by
    simpa [Function.comp_def] using hA.hasFDerivAt.comp (s, x, v) (j1Base m).hasFDerivAt
  have hnc : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦
      noetherCurrent L X A q.1 q.2.1 q.2.2) _ (s, x, v) :=
    ((hLq.fun_mul hxiq).fun_add
      (hmom.hasFDerivAt.clm_apply (hetaq.fun_sub (hxiq.fun_smul hV)))).fun_sub hAq
  have hvec : fderiv ℝ (fun p ↦ X.eta p.1 p.2) (s, x) (1, v) -
      (X.xi s x • a + fderiv ℝ (fun p ↦ X.xi p.1 p.2) (s, x) (1, v) • v) =
      X.prolong1Coeff s x v - X.xi s x • a := by
    funext ν; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      fderiv_eta_apply heta ν, PointVectorField.prolong1Coeff_def, totalDeriv1_def]; ring
  rw [totalDeriv2_def, hnc.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, comp_apply, flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, coe_fst', coe_snd', hEL]
  rw [hvec, ← totalDeriv1_def, ← totalDeriv1_def, ← hsym, PointVectorField.prolong1Action_def,
    fderiv_L_split hLd (X.xi s x) (X.eta s x) (X.prolong1Coeff s x v), fderiv_L_split hLd 1 v a]
  simp only [one_mul, map_sub, map_smul, smul_eq_mul]; ring
end Noether

/-! ### 5. On-shell second-order ODE Lie point symmetries -/
section SecondOrderOde
variable {m : ℕ} {U : Set (Fin m → ℝ)} {X Y : PointVectorField m}
  {F : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
/-- On-shell Lie point symmetry predicate for `x'' = F(s, x, x')`. -/
def IsSecondOrderOdeSymmetryOn (U : Set (Fin m → ℝ)) (X : PointVectorField m)
    (F : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, ∀ α : Fin m,
    X.prolong2Coeff s x v (F (s, x, v)) α = X.prolong1Action (fun q ↦ F q α) s x v

lemma isSecondOrderOdeSymmetryOn_iff : IsSecondOrderOdeSymmetryOn U X F ↔
    ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, ∀ α : Fin m,
      X.prolong2Coeff s x v (F (s, x, v)) α = X.prolong1Action (fun q ↦ F q α) s x v := by rfl

/-- Evaluation of the second prolongation action on `a^α - F^α(s, x, v)`. -/
theorem prolong2Action_sub_eq (X : PointVectorField m) {s : ℝ} {x v a : Fin m → ℝ} (α : Fin m)
    (hF : DifferentiableAt ℝ (fun q ↦ F q α) (s, x, v)) :
    X.prolong2Action (fun r ↦ r.2.2.2 α - F (r.1, r.2.1, r.2.2.1) α) s x v a =
      X.prolong2Coeff s x v a α - X.prolong1Action (fun q ↦ F q α) s x v := by
  have hcomp : HasFDerivAt (fun r ↦ F (r.1, r.2.1, r.2.2.1) α)
      ((fderiv ℝ (fun q ↦ F q α) (s, x, v)).comp (j2ToJ1 m)) (s, x, v, a) := by
    simpa [Function.comp_def] using hF.hasFDerivAt.comp (s, x, v, a) (j2ToJ1 m).hasFDerivAt
  have hsub : HasFDerivAt (fun r ↦ r.2.2.2 α - F (r.1, r.2.1, r.2.2.1) α)
      (j2ACoord α - (fderiv ℝ (fun q ↦ F q α) (s, x, v)).comp (j2ToJ1 m)) (s, x, v, a) :=
    (j2ACoord α).hasFDerivAt.fun_sub hcomp
  rw [PointVectorField.prolong2Action_def, hsub.fderiv, PointVectorField.prolong1Action_def]
  simp only [sub_apply, comp_apply, proj_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd']

/-- `IsSecondOrderOdeSymmetryOn` is equivalent to `X^{[2]}(a^α - F^α) = 0` on `a = F(s, x, v)`. -/
theorem isSecondOrderOdeSymmetryOn_iff_prolong2Action
    (hF : ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, DifferentiableAt ℝ F (s, x, v)) :
    IsSecondOrderOdeSymmetryOn U X F ↔ ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, ∀ α : Fin m,
      X.prolong2Action (fun r ↦ r.2.2.2 α - F (r.1, r.2.1, r.2.2.1) α) s x v (F (s, x, v)) = 0 :=
  ⟨fun h s x hx v α ↦ by
      rw [prolong2Action_sub_eq X α ((differentiableAt_pi.mp (hF s x hx v)) α),
        h s x hx v α, sub_self],
    fun h s x hx v α ↦ sub_eq_zero.mp <|
      (prolong2Action_sub_eq X α ((differentiableAt_pi.mp (hF s x hx v)) α)).symm.trans
        (h s x hx v α)⟩

lemma IsSecondOrderOdeSymmetryOn.congr_open (hU : IsOpen U) (hX : IsSecondOrderOdeSymmetryOn U X F)
    (hxi : ∀ s : ℝ, ∀ x ∈ U, X.xi s x = Y.xi s x) (heta : ∀ s : ℝ, ∀ x ∈ U, X.eta s x = Y.eta s x) :
    IsSecondOrderOdeSymmetryOn U Y F := fun s x hx v α ↦ by
  rw [← PointVectorField.prolong2Coeff_congr_open hU hx α hxi
      (fun s' y hy ↦ congrFun (heta s' y hy) α),
    ← PointVectorField.prolong1Action_congr_open hU _ hx hxi heta]; exact hX s x hx v α

lemma isSecondOrderOdeSymmetryOn_zero (U : Set (Fin m → ℝ))
    (F : ℝ × (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) :
    IsSecondOrderOdeSymmetryOn U 0 F := fun _ _ _ _ _ ↦ by simp

lemma IsSecondOrderOdeSymmetryOn.smul (hX : IsSecondOrderOdeSymmetryOn U X F) (c : ℝ) :
    IsSecondOrderOdeSymmetryOn U (c • X) F := fun s x hx v α ↦ by
  simp only [PointVectorField.prolong2Coeff_smul, PointVectorField.prolong1Action_smul_left,
    hX s x hx v α]

private lemma contDiffAt_proj_eta {s : ℝ} {x : Fin m → ℝ} (α : Fin m)
    (h : ContDiffAt ℝ 2 (fun p ↦ X.eta p.1 p.2) (s, x)) :
    ContDiffAt ℝ 2 (fun p ↦ X.eta p.1 p.2 α) (s, x) := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) α).contDiff.contDiffAt).comp
      (s, x) h

theorem IsSecondOrderOdeSymmetryOn.add
    (hX : IsSecondOrderOdeSymmetryOn U X F) (hY : IsSecondOrderOdeSymmetryOn U Y F)
    (hXxi : ∀ s : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p ↦ X.xi p.1 p.2) (s, x))
    (hYxi : ∀ s : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p ↦ Y.xi p.1 p.2) (s, x))
    (hXeta : ∀ s : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p ↦ X.eta p.1 p.2) (s, x))
    (hYeta : ∀ s : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p ↦ Y.eta p.1 p.2) (s, x)) :
    IsSecondOrderOdeSymmetryOn U (X + Y) F := fun s x hx v α ↦ by
  rw [PointVectorField.prolong2Coeff_add α (hXxi s x hx) (hYxi s x hx)
      (contDiffAt_proj_eta α (hXeta s x hx)) (contDiffAt_proj_eta α (hYeta s x hx)),
    PointVectorField.prolong1Action_add_left _ ((hXxi s x hx).differentiableAt (by norm_num))
      ((hYxi s x hx).differentiableAt (by norm_num)) ((hXeta s x hx).differentiableAt (by norm_num))
      ((hYeta s x hx).differentiableAt (by norm_num)), hX s x hx v α, hY s x hx v α]

theorem isSecondOrderOdeSymmetryOn_sum {ι : Type*} (t : Finset ι) (f : ι → PointVectorField m)
    (hf : ∀ i ∈ t, IsSecondOrderOdeSymmetryOn U (f i) F)
    (hxi : ∀ i ∈ t, ∀ s : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p ↦ (f i).xi p.1 p.2) (s, x))
    (heta : ∀ i ∈ t, ∀ s : ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p ↦ (f i).eta p.1 p.2) (s, x)) :
    IsSecondOrderOdeSymmetryOn U (∑ i ∈ t, f i) F := fun s x hx v α ↦ by
  rw [PointVectorField.prolong2Coeff_sum t f α (fun i hi ↦ hxi i hi s x hx)
      (fun i hi ↦ contDiffAt_proj_eta α (heta i hi s x hx)),
    PointVectorField.prolong1Action_sum_left t f _
      (fun i hi ↦ (hxi i hi s x hx).differentiableAt (by norm_num))
      (fun i hi ↦ (heta i hi s x hx).differentiableAt (by norm_num))]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi s x hx v α

private lemma fderiv_autonomous_param_zero {s : ℝ} {x v : Fin m → ℝ} (α : Fin m)
    (haut : ∀ τ : ℝ, F (τ, x, v) = F (0, x, v))
    (hF : DifferentiableAt ℝ (fun q ↦ F q α) (s, x, v)) :
    fderiv ℝ (fun q ↦ F q α) (s, x, v) (1, 0, 0) = 0 := by
  have hl : HasDerivAt (fun τ : ℝ ↦ (τ, x, v)) (1, 0, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (x, v))
  have hc : HasDerivAt (fun τ : ℝ ↦ F (τ, x, v) α)
      (fderiv ℝ (fun q ↦ F q α) (s, x, v) (1, 0, 0)) s := by
    simpa [Function.comp_def] using hF.hasFDerivAt.comp_hasDerivAt s hl
  have hconst : (fun τ : ℝ ↦ F (τ, x, v) α) = fun _ ↦ F (0, x, v) α :=
    funext fun τ ↦ congrFun (haut τ) α
  rw [hconst] at hc; exact hc.unique (hasDerivAt_const s (F (0, x, v) α))

/-- **Universal parameter-translation symmetry** for autonomous differentiable `x'' = F(x, x')`. -/
theorem isSecondOrderOdeSymmetryOn_paramTrans
    (haut : ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, F (s, x, v) = F (0, x, v))
    (hF : ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, DifferentiableAt ℝ F (s, x, v)) :
    IsSecondOrderOdeSymmetryOn U (PointVectorField.paramTrans m) F := fun s x hx v α ↦ by
  have hz : (PointVectorField.paramTrans m).prolong1Coeff s x v = 0 := funext fun _ ↦ by simp
  rw [PointVectorField.prolong2Coeff_paramTrans, PointVectorField.prolong1Action_def,
    PointVectorField.paramTrans_xi, PointVectorField.paramTrans_eta, hz,
    fderiv_autonomous_param_zero α (fun τ ↦ haut τ x hx v)
      ((differentiableAt_pi.mp (hF s x hx v)) α)]

/-- **Universal parameter-scaling symmetry** for autonomous quadratic sprays `x'' = F(x, x')`. -/
theorem isSecondOrderOdeSymmetryOn_paramScale
    (haut : ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, F (s, x, v) = F (0, x, v))
    (hquad : ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, ∀ c : ℝ, F (s, x, c • v) = c ^ 2 • F (s, x, v))
    (hF : ∀ s : ℝ, ∀ x ∈ U, ∀ v : Fin m → ℝ, DifferentiableAt ℝ F (s, x, v)) :
    IsSecondOrderOdeSymmetryOn U (PointVectorField.paramScale m) F := fun s x hx v α ↦ by
  have hc : (PointVectorField.paramScale m).prolong1Coeff s x v = -v := funext fun _ ↦ by simp
  rw [PointVectorField.prolong2Coeff_paramScale, PointVectorField.prolong1Action_def,
    PointVectorField.paramScale_xi, PointVectorField.paramScale_eta, hc]
  have hFd := (differentiableAt_pi.mp (hF s x hx v)) α
  have hs0 := fderiv_autonomous_param_zero α (fun τ ↦ haut τ x hx v) hFd
  have heuler : fderiv ℝ (fun q ↦ F q α) (s, x, v) (0, 0, v) = 2 * F (s, x, v) α := by
    have hcv : HasDerivAt (fun c : ℝ ↦ c • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have h12 : HasDerivAt (fun c : ℝ ↦ (x, c • v)) (0, v) 1 :=
      (hasDerivAt_const (1 : ℝ) x).prodMk hcv
    have hp : HasDerivAt (fun c : ℝ ↦ (s, x, c • v)) (0, 0, v) 1 :=
      (hasDerivAt_const (1 : ℝ) s).prodMk h12
    have h1 : HasDerivAt (fun c : ℝ ↦ F (s, x, c • v) α)
        (fderiv ℝ (fun q ↦ F q α) (s, x, v) (0, 0, v)) 1 := by
      simpa [Function.comp_def] using hFd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hp (by simp)
    have heq : (fun c : ℝ ↦ F (s, x, c • v) α) = fun c ↦ c ^ 2 * F (s, x, v) α :=
      funext fun c ↦ by simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hquad s x hx v c) α
    rw [heq] at h1
    exact h1.unique (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (F (s, x, v) α))
  have hd : (s, (0 : Fin m → ℝ), -v) =
      s • ((1 : ℝ), (0 : Fin m → ℝ), (0 : Fin m → ℝ)) - ((0 : ℝ), (0 : Fin m → ℝ), v) := by
    ext <;> simp
  rw [hd, map_sub, map_smul, smul_eq_mul, hs0, heuler]; ring
end SecondOrderOde

/-! ### 6. Nontrivial positive and negative witnesses on `m = 1` -/
section Witnesses
/-- Free particle kinetic Lagrangian `L(s, x, v) = (v 0)^2` on `ℝ × (Fin 1 → ℝ)`. -/
def freeParticleLagrangian (q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ := (q.2.2 0) ^ 2

lemma freeParticleLagrangian_def (q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    freeParticleLagrangian q = (q.2.2 0) ^ 2 := by rfl

private lemma hasFDerivAt_free (s : ℝ) (x v : Fin 1 → ℝ) :
    HasFDerivAt freeParticleLagrangian ((2 * v 0) • j1VCoord (0 : Fin 1)) (s, x, v) :=
  hasFDerivAt_coord_sq (j1VCoord (0 : Fin 1)) (s, x, v)

/-- Positive witness: `∂_s` is a strict Noether point symmetry of `L(s, x, v) = (v 0)^2`. -/
theorem isStrictNoetherPointSymmetryOn_paramTrans_free :
    IsStrictNoetherPointSymmetryOn (Set.univ : Set (Fin 1 → ℝ))
      (PointVectorField.paramTrans 1) freeParticleLagrangian := by
  rw [isStrictNoetherPointSymmetryOn_iff]; intro s x _ v
  have hz : (PointVectorField.paramTrans 1).prolong1Coeff s x v = 0 := funext fun _ ↦ by simp
  rw [PointVectorField.prolong1Action_def, (hasFDerivAt_free s x v).fderiv,
    PointVectorField.paramTrans_xi, PointVectorField.paramTrans_eta, hz]; simp [totalDeriv1_const]

/-- Negative witness: `s ∂_s` is not a strict Noether point symmetry of `L(s, x, v) = (v 0)^2`. -/
theorem not_isStrictNoetherPointSymmetryOn_paramScale_free :
    ¬ IsStrictNoetherPointSymmetryOn (Set.univ : Set (Fin 1 → ℝ))
      (PointVectorField.paramScale 1) freeParticleLagrangian := by
  rw [isStrictNoetherPointSymmetryOn_iff]; intro h
  have h0 := h 0 0 (Set.mem_univ _) (fun _ ↦ 1)
  have hc : (PointVectorField.paramScale 1).prolong1Coeff 0 0 (fun _ ↦ 1) = fun _ ↦ -1 :=
    funext fun _ ↦ by simp
  rw [PointVectorField.prolong1Action_def, (hasFDerivAt_free 0 0 (fun _ ↦ 1)).fderiv] at h0
  simp only [PointVectorField.paramScale_xi, PointVectorField.paramScale_eta, hc,
    totalDeriv1_fst, freeParticleLagrangian_def] at h0
  norm_num at h0

/-- Positive witness: `∂_s` is a Lie point symmetry of `x'' = 0` on `m = 1`. -/
theorem isSecondOrderOdeSymmetryOn_paramTrans_zero :
    IsSecondOrderOdeSymmetryOn (Set.univ : Set (Fin 1 → ℝ)) (PointVectorField.paramTrans 1) 0 :=
  isSecondOrderOdeSymmetryOn_paramTrans (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ differentiableAt_const _)

/-- Positive witness: `s ∂_s` is a Lie point symmetry of `x'' = 0` on `m = 1`. -/
theorem isSecondOrderOdeSymmetryOn_paramScale_zero :
    IsSecondOrderOdeSymmetryOn (Set.univ : Set (Fin 1 → ℝ)) (PointVectorField.paramScale 1) 0 :=
  isSecondOrderOdeSymmetryOn_paramScale (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ differentiableAt_const _)

private lemma snd_fderiv_coord_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (z u : E) :
    fderiv ℝ (fderiv ℝ (fun p : E ↦ (L p) ^ 2)) z u u = 2 * (L u) ^ 2 := by
  have heq : fderiv ℝ (fun p : E ↦ (L p) ^ 2) = fun p ↦ (2 * L p) • L :=
    funext fun p ↦ (hasFDerivAt_coord_sq L p).fderiv
  rw [heq, (((L.hasFDerivAt (x := z)).const_mul 2).smul_const L).fderiv]; simp [pow_two]; ring

/-- Negative witness: `s² ∂_x` is not a Lie point symmetry of `x'' = 0` on `m = 1`. -/
theorem not_isSecondOrderOdeSymmetryOn_paramSq_zero :
    ¬ IsSecondOrderOdeSymmetryOn (Set.univ : Set (Fin 1 → ℝ))
      ⟨fun _ _ ↦ 0, fun s _ _ ↦ s ^ 2⟩ 0 := by
  intro h; let X : PointVectorField 1 := ⟨fun _ _ ↦ 0, fun s _ _ ↦ s ^ 2⟩
  let ps : (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)
  have h0' : X.prolong2Coeff 0 0 0 0 0 = 0 := by
    simpa [PointVectorField.prolong1Action_zero_right] using h 0 0 (Set.mem_univ _) 0 0
  rw [PointVectorField.prolong2Coeff_eq_of_contDiffAt 0 contDiffAt_const
    (ps.contDiff.pow 2).contDiffAt] at h0'; dsimp only [X] at h0'
  have h2 := snd_fderiv_coord_sq ps (0, 0) (1, 0); simp only [ps, coe_fst'] at h2
  have hz : fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ p.1 ^ 2) (0, 0) (0, 0) = 0 := map_zero _
  simp [h2, hz] at h0'

/-- Negative witness: `x² ∂_s` is not a Lie point symmetry of `x'' = 0` on `m = 1`. -/
theorem not_isSecondOrderOdeSymmetryOn_stateSq_zero :
    ¬ IsSecondOrderOdeSymmetryOn (Set.univ : Set (Fin 1 → ℝ))
      ⟨fun _ x ↦ (x 0) ^ 2, fun _ _ ↦ 0⟩ 0 := by
  intro h; let X : PointVectorField 1 := ⟨fun _ x ↦ (x 0) ^ 2, fun _ _ ↦ 0⟩
  let px : (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))
  have h0' : X.prolong2Coeff 0 0 (fun _ ↦ 1) 0 0 = 0 := by
    simpa [PointVectorField.prolong1Action_zero_right] using h 0 0 (Set.mem_univ _) (fun _ ↦ 1) 0
  rw [PointVectorField.prolong2Coeff_eq_of_contDiffAt 0
    (px.contDiff.pow 2).contDiffAt contDiffAt_const] at h0'; dsimp only [X] at h0'
  have h2 := snd_fderiv_coord_sq px (0, 0) (1, fun _ ↦ 1)
  simp only [px, comp_apply, proj_apply, coe_snd'] at h2
  have hz : fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0 ^ 2) (0, 0) (0, 0) = 0 := map_zero _
  simp [h2, hz] at h0'
end Witnesses

end Manifold


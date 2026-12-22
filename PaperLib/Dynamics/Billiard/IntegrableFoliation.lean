module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Symplectic Integrable Foliations, Translation Coordinates, and 2-Jet Invariance

Self-contained foundations for planar area-preserving maps with regular invariant foliations, the
local discrete planar Arnold–Liouville theorem, and 2-jet invariance of curves tangent to a leaf
under leafwise translations (shears), following.

On $\mathbb{R} \times \mathbb{R}$, `TauCeti.stdSymplecticForm` represents $d\alpha \wedge dp$,
while the planar area form $\omega = dp \wedge d\alpha$ is `-TauCeti.stdSymplecticForm`. A map
$T : \mathbb{R}^2 \to \mathbb{R}^2$ preserves $\omega$ at $r$ iff $\det DT(r) = 1$. The planar
Hamiltonian vector field $X_f = (-\partial_p f, \partial_\alpha f)$ satisfies
$\omega(X_f, \cdot) = df$, is $T$-invariant whenever $f \circ T = f$ locally, and scales by
$\varphi'(f(r))$ under $f \mapsto \varphi \circ f$. Integrating the induced $1$-form density along
regular level curves produces local Hamiltonian-flow coordinates in which $T$ is a translation
$u \mapsto u + c$. For $C^2$ leaf-tangent curves $(t, \lambda)$, `Dynamics.leafTangencyCurvature`
$\lambda''(s_0)/(2 t'(s_0)^2)$ is invariant under reparametrization and leafwise shears and
characterizes 2-jet equivalence.

## Main declarations

- `Dynamics.IsPlanarSymplecticAt`, `Dynamics.isPlanarSymplecticAt_iff_det_eq_one`,
  `Dynamics.IsPlanarSymplecticAt.fderiv_bijective`, `Dynamics.IsPlanarSymplecticAt.comp`,
  `Dynamics.IsPlanarSymplecticAt.iterate`: planar area-preserving maps at a point, determinant
  characterization, invertibility of the differential, and closure under composition and iteration.
- `Dynamics.planarHamField`, `Dynamics.planarHamField_eq_fderiv`,
  `Dynamics.planarHamField_of_hasFDerivAt`, `Dynamics.fderiv_planarHamField`,
  `Dynamics.planarHamField_ne_zero_iff`,
  `Dynamics.fderiv_planarHamField_of_isPlanarSymplecticAt`, `Dynamics.planarHamField_comp`:
  planar Hamiltonian vector field $X_f = (-\partial_p f, \partial_\alpha f)$, $T$-invariance, and
  reparametrization scaling.
- `Dynamics.leafFormDensity`, `Dynamics.deriv_eq_leafFormDensity_smul_planarHamField`,
  `Dynamics.eq_leafFormDensity_of_deriv_eq_smul`, `Dynamics.leafFormDensity_ne_zero`,
  `Dynamics.deriv_mul_leafFormDensity_eq_of_isPlanarSymplecticAt`, `Dynamics.leafFormDensity_comp`,
  `Dynamics.local_translation_of_hamFlow_coords`, `Dynamics.exists_local_hamFlow_coord`,
  `Dynamics.exists_local_translation_coord_of_symplectic_invariant`:
  induced $1$-form density, $T$-invariance, scaling uniqueness, local Hamiltonian-flow coordinates,
  and the local planar discrete Arnold–Liouville translation theorem.
- `Dynamics.leafTangencyCurvature`, `Dynamics.leafTangencyCurvature_comp`,
  `Dynamics.deriv_leafShift_eq`, `Dynamics.leafTangencyCurvature_leafShift`,
  `Dynamics.leafTangencyCurvature_scaled_leafShift`, `Dynamics.HasMatchingTwoJetVia`,
  `Dynamics.HasMatchingTwoJetVia.comp`,
  `Dynamics.exists_hasMatchingTwoJetVia_iff_leafTangencyCurvature_eq`,
  `Dynamics.exists_hasMatchingTwoJetVia_leafShift`:
  second-order leaf-tangency invariant, reparametrization and shear invariance, $C^2$-map
  transport of 2-jets, and complete 2-jet matching criterion.
- `Dynamics.isPlanarSymplecticAt_shear`, `Dynamics.planarHamField_snd`,
  `Dynamics.leafFormDensity_snd_horizontal`, `Dynamics.not_isPlanarSymplecticAt_dilation`,
  `Dynamics.leafTangencyCurvature_parabola`, `Dynamics.leafTangencyCurvature_steepParabola`,
  `Dynamics.exists_hasMatchingTwoJetVia_shearParabola`,
  `Dynamics.not_exists_hasMatchingTwoJetVia_parabola_steepParabola`:
  positive and negative witnesses on $\mathbb{R} \times \mathbb{R}$.

## References

* Gil Bor, Mark Spivakovsky, Serge Tabachnikov, *Cusps of caustics by reflection in ellipses*,
  arXiv:2406.11074 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Set
open scoped Topology

/-! ### 1. Planar area-preserving maps and Hamiltonian vector fields -/

section PlanarSymplectic

private noncomputable def stdProdBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun v ↦ ![v.1, v.2]
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }

private lemma linearMap_det_prod (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix stdProdBasis L, Matrix.det_fin_two]
  have h0 : stdProdBasis 0 = (1, 0) := by ext <;> simp [stdProdBasis]
  have h1 : stdProdBasis 1 = (0, 1) := by ext <;> simp [stdProdBasis]
  simp only [LinearMap.toMatrix_apply, h0, h1]
  simp only [stdProdBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

private lemma stdSymplecticForm_prod_apply (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) u v = u.1 * v.2 - u.2 * v.1 := by
  rw [TauCeti.stdSymplecticForm_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma prod_eq_smul_add_smul (v : ℝ × ℝ) :
    v = v.1 • (1, 0) + v.2 • (0, 1) := by
  ext <;> simp

private lemma linearMap_prod_apply (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (u : ℝ × ℝ) :
    L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
  conv_lhs => rw [prod_eq_smul_add_smul u]
  rw [map_add, map_smul, map_smul]

private lemma stdSymplecticForm_linearMap_apply (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) (L u) (L v) =
      LinearMap.det L * TauCeti.stdSymplecticForm (V := ℝ) u v := by
  rw [linearMap_prod_apply L u, linearMap_prod_apply L v, stdSymplecticForm_prod_apply,
    stdSymplecticForm_prod_apply, linearMap_det_prod]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A planar map `T : ℝ × ℝ → ℝ × ℝ` is area-preserving (planar symplectic) at `r` if it is
differentiable at `r` and its Fréchet derivative preserves `TauCeti.stdSymplecticForm`
(equivalently, preserves the area form $dp \wedge d\alpha = -\omega_0$). -/
def IsPlanarSymplecticAt (T : ℝ × ℝ → ℝ × ℝ) (r : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ T r ∧
    ∀ u v : ℝ × ℝ,
      TauCeti.stdSymplecticForm (V := ℝ) (fderiv ℝ T r u) (fderiv ℝ T r v) =
        TauCeti.stdSymplecticForm (V := ℝ) u v

/-- Definitional equation for `Dynamics.IsPlanarSymplecticAt`. -/
lemma isPlanarSymplecticAt_def (T : ℝ × ℝ → ℝ × ℝ) (r : ℝ × ℝ) :
    IsPlanarSymplecticAt T r =
      (DifferentiableAt ℝ T r ∧
        ∀ u v : ℝ × ℝ,
          TauCeti.stdSymplecticForm (V := ℝ) (fderiv ℝ T r u) (fderiv ℝ T r v) =
            TauCeti.stdSymplecticForm (V := ℝ) u v) :=
  rfl

@[simp, grind =]
lemma isPlanarSymplecticAt_iff (T : ℝ × ℝ → ℝ × ℝ) (r : ℝ × ℝ) :
    IsPlanarSymplecticAt T r ↔
      DifferentiableAt ℝ T r ∧
        ∀ u v : ℝ × ℝ,
          TauCeti.stdSymplecticForm (V := ℝ) (fderiv ℝ T r u) (fderiv ℝ T r v) =
            TauCeti.stdSymplecticForm (V := ℝ) u v :=
  Iff.rfl

lemma IsPlanarSymplecticAt.differentiableAt {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hT : IsPlanarSymplecticAt T r) : DifferentiableAt ℝ T r := hT.1

lemma IsPlanarSymplecticAt.map_stdSymplecticForm {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hT : IsPlanarSymplecticAt T r) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) (fderiv ℝ T r u) (fderiv ℝ T r v) =
      TauCeti.stdSymplecticForm (V := ℝ) u v :=
  hT.2 u v

/-- A planar map is area-preserving at `r` if and only if it is differentiable at `r` and its
differential has determinant `1`. -/
theorem isPlanarSymplecticAt_iff_det_eq_one {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ} :
    IsPlanarSymplecticAt T r ↔
      DifferentiableAt ℝ T r ∧ LinearMap.det (fderiv ℝ T r).toLinearMap = 1 := by
  constructor
  · rintro ⟨hd, hω⟩
    refine ⟨hd, ?_⟩
    have h1 := hω (1, 0) (0, 1)
    change TauCeti.stdSymplecticForm (V := ℝ) ((fderiv ℝ T r).toLinearMap (1, 0))
        ((fderiv ℝ T r).toLinearMap (0, 1)) = _ at h1
    rw [stdSymplecticForm_linearMap_apply, stdSymplecticForm_prod_apply] at h1
    linarith
  · rintro ⟨hd, hdet⟩
    refine ⟨hd, fun u v ↦ ?_⟩
    change TauCeti.stdSymplecticForm (V := ℝ) ((fderiv ℝ T r).toLinearMap u)
        ((fderiv ℝ T r).toLinearMap v) = _
    rw [stdSymplecticForm_linearMap_apply, hdet, one_mul]

lemma IsPlanarSymplecticAt.det_fderiv_eq_one {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hT : IsPlanarSymplecticAt T r) : LinearMap.det (fderiv ℝ T r).toLinearMap = 1 :=
  (isPlanarSymplecticAt_iff_det_eq_one.mp hT).2

/-- The differential of a planar symplectic map at `r` is bijective. -/
theorem IsPlanarSymplecticAt.fderiv_bijective {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hT : IsPlanarSymplecticAt T r) : Function.Bijective (fderiv ℝ T r) := by
  have hinj : Function.Injective (fderiv ℝ T r).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply (TauCeti.stdSymplecticForm (V := ℝ)).nondegenerate.1 u
    intro v
    have h1 := hT.2 u v
    rw [show fderiv ℝ T r u = (0 : ℝ × ℝ) from hu, stdSymplecticForm_prod_apply] at h1
    simpa using h1.symm
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The differential of a planar symplectic map at `r` is a unit in `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
theorem IsPlanarSymplecticAt.isUnit_fderiv {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hT : IsPlanarSymplecticAt T r) : IsUnit (fderiv ℝ T r) := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ T r).toLinearMap hT.fderiv_bijective).toContinuousLinearEquiv
  refine ⟨⟨fderiv ℝ T r, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v
  · exact ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v

/-- The identity map on `ℝ × ℝ` is planar symplectic at every point. -/
theorem isPlanarSymplecticAt_id (r : ℝ × ℝ) : IsPlanarSymplecticAt id r :=
  ⟨differentiableAt_id, fun _ _ ↦ by simp⟩

/-- Planar symplecticity is closed under composition. -/
theorem IsPlanarSymplecticAt.comp {T₁ T₂ : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (h₁ : IsPlanarSymplecticAt T₁ (T₂ r)) (h₂ : IsPlanarSymplecticAt T₂ r) :
    IsPlanarSymplecticAt (T₁ ∘ T₂) r := by
  refine ⟨h₁.1.comp r h₂.1, fun u v ↦ ?_⟩
  rw [fderiv_comp r h₁.1 h₂.1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h₁.2, h₂.2]

/-- If `T` is planar symplectic along `r, T r, …, T^[n - 1] r`, then `T^[n]` is planar symplectic
at `r`. -/
theorem IsPlanarSymplecticAt.iterate {T : ℝ × ℝ → ℝ × ℝ} {r : ℝ × ℝ} {n : ℕ}
    (h : ∀ k < n, IsPlanarSymplecticAt T (T^[k] r)) :
    IsPlanarSymplecticAt (T^[n]) r := by
  induction n with
  | zero => exact isPlanarSymplecticAt_id r
  | succ m ih =>
    rw [Function.iterate_succ']
    exact (h m (Nat.lt_succ_self m)).comp (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk))

/-- The planar Hamiltonian vector field $X_f = (-\partial_p f, \partial_\alpha f)$ with respect
to $\omega = dp \wedge d\alpha = -\omega_0$. -/
noncomputable def planarHamField (f : ℝ × ℝ → ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  -(TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField f r

/-- Definitional equation for `Dynamics.planarHamField`. -/
lemma planarHamField_def (f : ℝ × ℝ → ℝ) (r : ℝ × ℝ) :
    planarHamField f r = -(TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField f r := rfl

@[grind =]
lemma stdSymplecticForm_planarHamField_left (f : ℝ × ℝ → ℝ) (r v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) (planarHamField f r) v = -fderiv ℝ f r v := by
  have h := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    (TauCeti.stdSymplecticForm (V := ℝ)) f r v
  rw [planarHamField_def, stdSymplecticForm_prod_apply]
  rw [stdSymplecticForm_prod_apply] at h
  simp only [Prod.fst_neg, Prod.snd_neg]
  linarith

@[grind =]
lemma stdSymplecticForm_planarHamField_right (f : ℝ × ℝ → ℝ) (r v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) v (planarHamField f r) = fderiv ℝ f r v := by
  rw [← (TauCeti.stdSymplecticForm (V := ℝ)).neg_eq, stdSymplecticForm_planarHamField_left, neg_neg]

lemma neg_stdSymplecticForm_planarHamField (f : ℝ × ℝ → ℝ) (r v : ℝ × ℝ) :
    -TauCeti.stdSymplecticForm (V := ℝ) (planarHamField f r) v = fderiv ℝ f r v := by
  rw [stdSymplecticForm_planarHamField_left, neg_neg]

lemma eq_planarHamField_iff (f : ℝ × ℝ → ℝ) (r u : ℝ × ℝ) :
    u = planarHamField f r ↔
      ∀ v : ℝ × ℝ, -TauCeti.stdSymplecticForm (V := ℝ) u v = fderiv ℝ f r v := by
  rw [planarHamField_def]
  have hneg : u = -(TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField f r ↔
      -u = (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField f r := by
    constructor <;> intro h
    · rw [h, neg_neg]
    · rw [← neg_neg u, h]
  rw [hneg, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  refine forall_congr' fun v ↦ ?_
  rw [stdSymplecticForm_prod_apply, stdSymplecticForm_prod_apply]
  simp only [Prod.fst_neg, Prod.snd_neg]
  constructor <;> intro h <;> linarith

/-- Explicit coordinate formula: $X_f(r) = (-\partial_p f(r), \partial_\alpha f(r))$. -/
theorem planarHamField_eq_fderiv (f : ℝ × ℝ → ℝ) (r : ℝ × ℝ) :
    planarHamField f r = (-fderiv ℝ f r (0, 1), fderiv ℝ f r (1, 0)) := by
  symm
  rw [eq_planarHamField_iff]
  intro v
  rw [stdSymplecticForm_prod_apply]
  conv_rhs => rw [prod_eq_smul_add_smul v]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- Explicit coordinate formula for `Dynamics.planarHamField` given `HasFDerivAt f L r`. -/
theorem planarHamField_of_hasFDerivAt {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {r : ℝ × ℝ}
    (hf : HasFDerivAt f L r) :
    planarHamField f r = (-L (0, 1), L (1, 0)) := by
  rw [planarHamField_eq_fderiv, hf.fderiv]

@[simp, grind =]
lemma fderiv_planarHamField (f : ℝ × ℝ → ℝ) (r : ℝ × ℝ) :
    fderiv ℝ f r (planarHamField f r) = 0 := by
  rw [← stdSymplecticForm_planarHamField_right, (TauCeti.stdSymplecticForm (V := ℝ)).self_eq_zero]

@[simp, grind =]
lemma planarHamField_eq_zero_iff (f : ℝ × ℝ → ℝ) (r : ℝ × ℝ) :
    planarHamField f r = 0 ↔ fderiv ℝ f r = 0 := by
  rw [planarHamField_def, neg_eq_zero, TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff]

lemma planarHamField_ne_zero_iff (f : ℝ × ℝ → ℝ) (r : ℝ × ℝ) :
    planarHamField f r ≠ 0 ↔ fderiv ℝ f r ≠ 0 :=
  (planarHamField_eq_zero_iff f r).not

lemma planarHamField_congr_of_eventuallyEq {f g : ℝ × ℝ → ℝ} {r : ℝ × ℝ} (h : f =ᶠ[𝓝 r] g) :
    planarHamField f r = planarHamField g r := by
  rw [planarHamField_def, planarHamField_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ h]

/-- **$T$-invariance of $X_f$.** If `T` is planar symplectic at `r`, `f` is differentiable at `T r`,
and `f ∘ T =ᶠ[𝓝 r] f`, then `DT(r)(X_f(r)) = X_f(T r)`. -/
theorem fderiv_planarHamField_of_isPlanarSymplecticAt {T : ℝ × ℝ → ℝ × ℝ}
    {f : ℝ × ℝ → ℝ} {r : ℝ × ℝ}
    (hT : IsPlanarSymplecticAt T r) (hf : DifferentiableAt ℝ f (T r))
    (hinv : f ∘ T =ᶠ[𝓝 r] f) :
    fderiv ℝ T r (planarHamField f r) = planarHamField f (T r) := by
  rw [eq_planarHamField_iff]
  intro w
  obtain ⟨v, rfl⟩ := hT.fderiv_bijective.surjective w
  rw [hT.2, neg_stdSymplecticForm_planarHamField, ← hinv.fderiv_eq,
    fderiv_comp r hf hT.1, ContinuousLinearMap.comp_apply]

/-- **Reparametrization scaling of $X_f$.** Replacing `f` by `φ ∘ f` scales `planarHamField` at `r`
by `φ' = deriv φ (f r)`. -/
theorem planarHamField_comp {φ : ℝ → ℝ} {φ' : ℝ} {f : ℝ × ℝ → ℝ} {r : ℝ × ℝ}
    (hφ : HasDerivAt φ φ' (f r)) (hf : DifferentiableAt ℝ f r) :
    planarHamField (φ ∘ f) r = φ' • planarHamField f r := by
  have hcomp : HasFDerivAt (φ ∘ f)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ').comp (fderiv ℝ f r)) r :=
    hφ.hasFDerivAt.comp r hf.hasFDerivAt
  rw [planarHamField_of_hasFDerivAt hcomp, planarHamField_eq_fderiv]
  ext <;> simp [smul_eq_mul, mul_comm]

end PlanarSymplectic

/-! ### 2. Planar discrete Arnold–Liouville theorem -/

section PlanarArnoldLiouville

/-- Induced leaf $1$-form density along a curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ with respect
to $X_f$: $(\gamma'_1 X_{f,1} + \gamma'_2 X_{f,2}) / (X_{f,1}^2 + X_{f,2}^2)$. -/
noncomputable def leafFormDensity (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  ((deriv γ s).1 * (planarHamField f (γ s)).1 + (deriv γ s).2 * (planarHamField f (γ s)).2) /
    ((planarHamField f (γ s)).1 ^ 2 + (planarHamField f (γ s)).2 ^ 2)

/-- Definitional equation for `Dynamics.leafFormDensity`. -/
lemma leafFormDensity_def (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    leafFormDensity f γ s =
      ((deriv γ s).1 * (planarHamField f (γ s)).1 + (deriv γ s).2 * (planarHamField f (γ s)).2) /
        ((planarHamField f (γ s)).1 ^ 2 + (planarHamField f (γ s)).2 ^ 2) :=
  rfl

@[simp, grind =]
lemma leafFormDensity_apply (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    leafFormDensity f γ s =
      ((deriv γ s).1 * (planarHamField f (γ s)).1 + (deriv γ s).2 * (planarHamField f (γ s)).2) /
        ((planarHamField f (γ s)).1 ^ 2 + (planarHamField f (γ s)).2 ^ 2) :=
  rfl

private lemma prod_sq_add_sq_pos {x : ℝ × ℝ} (hx : x ≠ 0) : 0 < x.1 ^ 2 + x.2 ^ 2 := by
  by_contra h
  push Not at h
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact hx (Prod.ext h1 h2)

/-- If `deriv γ s₀` lies in `ker (fderiv ℝ f (γ s₀))` at a regular point of `f`, then
`deriv γ s₀ = leafFormDensity f γ s₀ • planarHamField f (γ s₀)`. -/
theorem deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero {f : ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ} {s₀ : ℝ} (hker : fderiv ℝ f (γ s₀) (deriv γ s₀) = 0)
    (hreg : fderiv ℝ f (γ s₀) ≠ 0) :
    deriv γ s₀ = leafFormDensity f γ s₀ • planarHamField f (γ s₀) := by
  set v := deriv γ s₀
  set x := planarHamField f (γ s₀)
  have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 :=
    prod_sq_add_sq_pos ((planarHamField_ne_zero_iff f (γ s₀)).2 hreg)
  have hdet : v.1 * x.2 - v.2 * x.1 = 0 := by
    rw [← stdSymplecticForm_prod_apply, stdSymplecticForm_planarHamField_right, hker]
  rw [leafFormDensity_apply]
  apply Prod.ext
  · change v.1 = (v.1 * x.1 + v.2 * x.2) / (x.1 ^ 2 + x.2 ^ 2) * x.1
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    linear_combination x.2 * hdet
  · change v.2 = (v.1 * x.1 + v.2 * x.2) / (x.1 ^ 2 + x.2 ^ 2) * x.2
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    linear_combination -x.1 * hdet

/-- Along a regular level curve of `f`, `deriv γ s₀ = leafFormDensity f γ s₀ • X_f(γ s₀)`. -/
theorem deriv_eq_leafFormDensity_smul_planarHamField {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {s₀ c : ℝ} (hγ : DifferentiableAt ℝ γ s₀) (hf : DifferentiableAt ℝ f (γ s₀))
    (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 s₀] fun _ ↦ c) (hreg : fderiv ℝ f (γ s₀) ≠ 0) :
    deriv γ s₀ = leafFormDensity f γ s₀ • planarHamField f (γ s₀) := by
  have hker : fderiv ℝ f (γ s₀) (deriv γ s₀) = 0 := by
    have hcomp : HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ s₀) (deriv γ s₀)) s₀ :=
      hf.hasFDerivAt.comp_hasDerivAt s₀ hγ.hasDerivAt
    rw [← hcomp.deriv, hlevel.deriv_eq, deriv_const]
  exact deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero hker hreg

/-- Uniqueness of the scalar multiple: at a regular point of `f`, if
`deriv γ s₀ = a • planarHamField f (γ s₀)`, then `a = leafFormDensity f γ s₀`. -/
theorem eq_leafFormDensity_of_deriv_eq_smul {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s₀ a : ℝ}
    (hreg : fderiv ℝ f (γ s₀) ≠ 0) (h : deriv γ s₀ = a • planarHamField f (γ s₀)) :
    a = leafFormDensity f γ s₀ := by
  set x := planarHamField f (γ s₀)
  have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 :=
    prod_sq_add_sq_pos ((planarHamField_ne_zero_iff f (γ s₀)).2 hreg)
  rw [leafFormDensity_apply, h]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [eq_div_iff hpos.ne']
  ring

/-- Along a regular level curve of `f`, `deriv γ s₀` is a unique scalar multiple of
`planarHamField f (γ s₀)`. -/
theorem existsUnique_deriv_eq_smul_planarHamField {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s₀ c : ℝ}
    (hγ : DifferentiableAt ℝ γ s₀) (hf : DifferentiableAt ℝ f (γ s₀))
    (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 s₀] fun _ ↦ c) (hreg : fderiv ℝ f (γ s₀) ≠ 0) :
    ∃! a : ℝ, deriv γ s₀ = a • planarHamField f (γ s₀) :=
  ⟨leafFormDensity f γ s₀,
    deriv_eq_leafFormDensity_smul_planarHamField hγ hf hlevel hreg,
    fun _ ha ↦ eq_leafFormDensity_of_deriv_eq_smul hreg ha⟩

/-- Non-vanishing of `leafFormDensity` along a regular parametrization of a regular level curve. -/
theorem leafFormDensity_ne_zero {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s₀ c : ℝ}
    (hγ : DifferentiableAt ℝ γ s₀) (hf : DifferentiableAt ℝ f (γ s₀))
    (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 s₀] fun _ ↦ c) (hreg : fderiv ℝ f (γ s₀) ≠ 0)
    (hγ' : deriv γ s₀ ≠ 0) :
    leafFormDensity f γ s₀ ≠ 0 := by
  intro hzero
  have h := deriv_eq_leafFormDensity_smul_planarHamField hγ hf hlevel hreg
  rw [hzero, zero_smul] at h
  exact hγ' h

/-- **$T$-invariance of the induced leaf $1$-form.** If `T` is planar symplectic at `γ s₀` and
preserves `f` near `γ s₀`, and `T ∘ γ =ᶠ[𝓝 s₀] γ₁ ∘ τ` along a regular level curve `γ`, then
`deriv τ s₀ * leafFormDensity f γ₁ (τ s₀) = leafFormDensity f γ s₀`. -/
theorem deriv_mul_leafFormDensity_eq_of_isPlanarSymplecticAt {T : ℝ × ℝ → ℝ × ℝ}
    {f : ℝ × ℝ → ℝ} {γ γ₁ : ℝ → ℝ × ℝ} {τ : ℝ → ℝ} {s₀ c : ℝ}
    (hT : IsPlanarSymplecticAt T (γ s₀)) (hf_T : DifferentiableAt ℝ f (T (γ s₀)))
    (hinv : f ∘ T =ᶠ[𝓝 (γ s₀)] f) (hreg : fderiv ℝ f (γ s₀) ≠ 0)
    (hγ : DifferentiableAt ℝ γ s₀) (hγ₁ : DifferentiableAt ℝ γ₁ (τ s₀))
    (hτ : DifferentiableAt ℝ τ s₀) (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 s₀] fun _ ↦ c)
    (hconj : (fun s ↦ T (γ s)) =ᶠ[𝓝 s₀] fun s ↦ γ₁ (τ s)) :
    deriv τ s₀ * leafFormDensity f γ₁ (τ s₀) = leafFormDensity f γ s₀ := by
  have hf : DifferentiableAt ℝ f (γ s₀) :=
    (hf_T.comp (γ s₀) hT.1).congr_of_eventuallyEq hinv.symm
  have hTγ : T (γ s₀) = γ₁ (τ s₀) := hconj.eq_of_nhds
  have hX_T : fderiv ℝ T (γ s₀) (planarHamField f (γ s₀)) = planarHamField f (T (γ s₀)) :=
    fderiv_planarHamField_of_isPlanarSymplecticAt hT hf_T hinv
  have hX_ne : planarHamField f (T (γ s₀)) ≠ 0 := by
    rw [← hX_T]
    intro hz
    exact (planarHamField_ne_zero_iff f (γ s₀)).2 hreg
      (hT.fderiv_bijective.injective (hz.trans (map_zero _).symm))
  have hreg_T : fderiv ℝ f (γ₁ (τ s₀)) ≠ 0 :=
    hTγ ▸ (planarHamField_ne_zero_iff f (T (γ s₀))).1 hX_ne
  have hlhs : deriv (fun s ↦ T (γ s)) s₀ =
      leafFormDensity f γ s₀ • planarHamField f (T (γ s₀)) := by
    have hd : HasDerivAt (fun s ↦ T (γ s)) (fderiv ℝ T (γ s₀) (deriv γ s₀)) s₀ :=
      hT.1.hasFDerivAt.comp_hasDerivAt s₀ hγ.hasDerivAt
    rw [hd.deriv, deriv_eq_leafFormDensity_smul_planarHamField hγ hf hlevel hreg, map_smul, hX_T]
  have hrhs : deriv (fun s ↦ γ₁ (τ s)) s₀ = deriv τ s₀ • deriv γ₁ (τ s₀) :=
    (hγ₁.hasDerivAt.scomp s₀ hτ.hasDerivAt).deriv
  have heq : deriv τ s₀ • deriv γ₁ (τ s₀) =
      leafFormDensity f γ s₀ • planarHamField f (γ₁ (τ s₀)) := by
    rw [← hrhs, ← hconj.deriv_eq, hlhs, hTγ]
  by_cases hτ' : deriv τ s₀ = 0
  · rw [hτ', zero_smul] at heq
    have hzero : leafFormDensity f γ s₀ = 0 :=
      (smul_eq_zero.mp heq.symm).resolve_right (hTγ.symm ▸ hX_ne)
    rw [hτ', zero_mul, hzero]
  · have hγ₁' : deriv γ₁ (τ s₀) =
        ((deriv τ s₀)⁻¹ * leafFormDensity f γ s₀) • planarHamField f (γ₁ (τ s₀)) := by
      have := congrArg ((deriv τ s₀)⁻¹ • ·) heq
      simpa only [smul_smul, inv_mul_cancel₀ hτ', one_smul] using this
    rw [← eq_leafFormDensity_of_deriv_eq_smul hreg_T hγ₁', mul_inv_cancel_left₀ hτ']

/-- **Uniqueness up to a constant multiple.** Replacing `f` by `φ ∘ f` with
`HasDerivAt φ φ' (f (γ s₀))` and `φ' ≠ 0` multiplies `leafFormDensity` by `φ'⁻¹`. -/
theorem leafFormDensity_comp {φ : ℝ → ℝ} {φ' : ℝ} {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hφ : HasDerivAt φ φ' (f (γ s₀))) (hφ' : φ' ≠ 0) (hf : DifferentiableAt ℝ f (γ s₀))
    (hreg : fderiv ℝ f (γ s₀) ≠ 0) :
    leafFormDensity (φ ∘ f) γ s₀ = φ'⁻¹ * leafFormDensity f γ s₀ := by
  set x := planarHamField f (γ s₀)
  have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 :=
    prod_sq_add_sq_pos ((planarHamField_ne_zero_iff f (γ s₀)).2 hreg)
  rw [leafFormDensity_apply, leafFormDensity_apply, planarHamField_comp hφ hf]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [hφ', hpos.ne']

/-- **General local translation law for Hamiltonian-flow coordinates.** Given two integral curves
`γ₀, γ₁` of `planarHamField f` with local left-inverse coordinates `t₀, t₁` such that
`T (γ₀ u₀) = γ₁ v₀`, `T` is planar symplectic preserving `f` near `γ₀ u₀`, and
`γ₁ (t₁ (T (γ₀ u))) = T (γ₀ u)` near `u₀`, the map `T` acts locally as translation by
`v₀ - u₀`. -/
theorem local_translation_of_hamFlow_coords {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {γ₀ γ₁ : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ × ℝ → ℝ} {u₀ v₀ : ℝ}
    (hT_eq : T (γ₀ u₀) = γ₁ v₀)
    (hT : ∀ᶠ u in 𝓝 u₀, IsPlanarSymplecticAt T (γ₀ u))
    (hf_T : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ f (T (γ₀ u)))
    (hinv : ∀ᶠ u in 𝓝 u₀, f ∘ T =ᶠ[𝓝 (γ₀ u)] f)
    (hreg : ∀ᶠ u in 𝓝 u₀, fderiv ℝ f (γ₀ u) ≠ 0)
    (hγ₀ : ∀ᶠ u in 𝓝 u₀, HasDerivAt γ₀ (planarHamField f (γ₀ u)) u)
    (hγ₁ : ∀ᶠ v in 𝓝 v₀, HasDerivAt γ₁ (planarHamField f (γ₁ v)) v)
    (ht₀ : ∀ᶠ u in 𝓝 u₀, t₀ (γ₀ u) = u)
    (ht₁_left : t₁ (γ₁ v₀) = v₀)
    (ht₁_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ t₁ (T (γ₀ u)))
    (hγ₁_inv : ∀ᶠ u in 𝓝 u₀, γ₁ (t₁ (T (γ₀ u))) = T (γ₀ u)) :
    ∀ᶠ u in 𝓝 u₀,
      T (γ₀ u) = γ₁ (u + (v₀ - u₀)) ∧ t₁ (T (γ₀ u)) = t₀ (γ₀ u) + (v₀ - u₀) := by
  let τ : ℝ → ℝ := fun u ↦ t₁ (T (γ₀ u))
  have hτ_u₀ : τ u₀ = v₀ := by simp only [τ, hT_eq, ht₁_left]
  have hτ_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ τ u := by
    filter_upwards [ht₁_diff, hT, hγ₀] with u ht₁u hTu hγ₀u
    exact ht₁u.comp u (hTu.1.comp u hγ₀u.differentiableAt)
  have hτ_cont : ContinuousAt τ u₀ := hτ_diff.self_of_nhds.continuousAt
  have hγ₁_along : ∀ᶠ u in 𝓝 u₀, HasDerivAt γ₁ (planarHamField f (γ₁ (τ u))) (τ u) :=
    hτ_cont.tendsto.eventually (by rwa [hτ_u₀])
  have hγ₁_inv_nhds : ∀ᶠ u in 𝓝 u₀, (fun s ↦ γ₁ (τ s)) =ᶠ[𝓝 u] fun s ↦ T (γ₀ s) :=
    eventually_eventually_nhds.mpr hγ₁_inv
  have hτ_deriv : ∀ᶠ u in 𝓝 u₀, HasDerivAt τ 1 u := by
    filter_upwards [hT, hf_T, hinv, hreg, hγ₀, hγ₁_along, hτ_diff, hγ₁_inv_nhds] with
      u hTu hfTu hinvu hregu hγ₀u hγ₁u hτu hinv_eq
    have hX_T : fderiv ℝ T (γ₀ u) (planarHamField f (γ₀ u)) = planarHamField f (T (γ₀ u)) :=
      fderiv_planarHamField_of_isPlanarSymplecticAt hTu hfTu hinvu
    have hX_ne : planarHamField f (T (γ₀ u)) ≠ 0 := by
      rw [← hX_T]
      intro hz
      exact (planarHamField_ne_zero_iff f (γ₀ u)).2 hregu
        (hTu.fderiv_bijective.injective (hz.trans (map_zero _).symm))
    have hd_lhs : deriv (fun s ↦ γ₁ (τ s)) u = deriv τ u • planarHamField f (T (γ₀ u)) := by
      have h := (hγ₁u.scomp u hτu.hasDerivAt).deriv
      change deriv (fun s ↦ γ₁ (τ s)) u = deriv τ u • planarHamField f (γ₁ (τ u)) at h
      rw [h, hinv_eq.eq_of_nhds]
    have hd_rhs : deriv (fun s ↦ T (γ₀ s)) u = planarHamField f (T (γ₀ u)) := by
      have h := hTu.1.hasFDerivAt.comp_hasDerivAt u hγ₀u
      rw [hX_T] at h
      exact h.deriv
    have heq : deriv τ u • planarHamField f (T (γ₀ u)) = (1 : ℝ) • planarHamField f (T (γ₀ u)) := by
      rw [← hd_lhs, hinv_eq.deriv_eq, hd_rhs, one_smul]
    have h1 : deriv τ u = 1 := smul_left_injective ℝ hX_ne heq
    simpa only [h1] using hτu.hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hτ_deriv
  have hconst : ∀ u ∈ Metric.ball u₀ δ, τ u - u = τ u₀ - u₀ := by
    intro u hu
    have hzero : ∀ s ∈ Metric.ball u₀ δ, HasDerivAt (fun x ↦ τ x - x) 0 s := fun s hs ↦ by
      have h : HasDerivAt (fun x ↦ τ x - x) (1 - 1) s := (hball hs).sub (hasDerivAt_id s)
      rwa [sub_self] at h
    exact (convex_ball u₀ δ).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hzero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hzero s hs).hasFDerivAt.fderiv]
        ext; simp)
      hu (Metric.mem_ball_self hδ)
  filter_upwards [Metric.ball_mem_nhds u₀ hδ, ht₀, hγ₁_inv] with u hu ht₀u hinvu
  have hτ_eq : τ u = u + (v₀ - u₀) := by linarith [hconst u hu, hτ_u₀]
  exact ⟨by rw [← hinvu, ← hτ_eq], by change τ u = _; rw [hτ_eq, ht₀u]⟩

private lemma contDiffAt_planarHamField {f : ℝ × ℝ → ℝ} {r : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f r) : ContDiffAt ℝ 1 (planarHamField f) r := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) r := hf.fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun q ↦ -fderiv ℝ f q (0, 1)) r :=
    (hfd.clm_apply contDiffAt_const).neg
  have h2 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ f q (1, 0)) r :=
    hfd.clm_apply contDiffAt_const
  rw [show planarHamField f = fun q ↦ (-fderiv ℝ f q (0, 1), fderiv ℝ f q (1, 0)) from
    funext (planarHamField_eq_fderiv f)]
  exact h1.prodMk h2

private lemma exists_local_level_graph_of_snd_ne_zero {f : ℝ × ℝ → ℝ} {r₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f r₀) (hb₀ : fderiv ℝ f r₀ (0, 1) ≠ 0) :
    ∃ η : ℝ → ℝ × ℝ,
      η r₀.1 = r₀ ∧ ContDiffAt ℝ 2 η r₀.1 ∧
      (∀ᶠ q in 𝓝 r₀, f q = f r₀ → η q.1 = q) ∧
      (∀ᶠ α in 𝓝 r₀.1,
        (η α).1 = α ∧ f (η α) = f r₀ ∧ ContDiffAt ℝ 2 η α ∧ ContDiffAt ℝ 2 f (η α) ∧
        (planarHamField f (η α)).1 ≠ 0 ∧
        deriv η α = ((planarHamField f (η α)).1)⁻¹ • planarHamField f (η α)) := by
  set a₀ := fderiv ℝ f r₀ (1, 0)
  set b₀ := fderiv ℝ f r₀ (0, 1)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, f q)
  let eL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ (v.1, a₀ * v.1 + b₀ * v.2)
        invFun := fun w ↦ (w.1, b₀⁻¹ * (w.2 - a₀ * w.1))
        map_add' := fun u v ↦ Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        map_smul' := fun c v ↦ Prod.ext rfl (by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        left_inv := fun ⟨_, u₂⟩ ↦ Prod.ext rfl (by
          simp only [add_sub_cancel_left]; exact inv_mul_cancel_left₀ hb₀ u₂)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp only [mul_inv_cancel_left₀ hb₀]; ring) }
  have hΦ_cd : ContDiffAt ℝ 2 Φ r₀ := contDiffAt_fst.prodMk hf
  have hΦ_fd : HasFDerivAt Φ (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) r₀ := by
    have hprod := hasFDerivAt_fst.prodMk (hf.differentiableAt (by norm_num)).hasFDerivAt
    convert hprod using 1
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_
    change a₀ * v.1 + b₀ * v.2 = fderiv ℝ f r₀ v
    conv_rhs => rw [prod_eq_smul_add_smul v]
    simp only [map_add, map_smul, smul_eq_mul, a₀, b₀]
    ring
  have hΦ_strict := hΦ_cd.hasStrictFDerivAt hΦ_fd (by norm_num)
  let Ψ := hΦ_cd.localInverse hΦ_fd (by norm_num)
  let η : ℝ → ℝ × ℝ := fun α ↦ Ψ (α, f r₀)
  have hη_r₀ : η r₀.1 = r₀ := hΦ_cd.localInverse_apply_image hΦ_fd (by norm_num)
  have hη_cd : ContDiffAt ℝ 2 η r₀.1 :=
    (hΦ_cd.to_localInverse hΦ_fd (by norm_num)).comp r₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hX₁_ev : ∀ᶠ q in 𝓝 r₀, (planarHamField f q).1 ≠ 0 :=
    (continuousAt_fst.comp (contDiffAt_planarHamField hf).continuousAt).eventually_ne
      (by
        change (planarHamField f r₀).1 ≠ 0
        rw [planarHamField_eq_fderiv]
        exact neg_ne_zero.mpr hb₀)
  have hη_ev_props : ∀ᶠ α in 𝓝 r₀.1,
      (η α).1 = α ∧ f (η α) = f r₀ ∧ ContDiffAt ℝ 2 η α ∧ ContDiffAt ℝ 2 f (η α) ∧
      (planarHamField f (η α)).1 ≠ 0 := by
    have h1 : ∀ᶠ α in 𝓝 r₀.1, Φ (η α) = (α, f r₀) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        hΦ_strict.eventually_right_inverse
    have h3 : ∀ᶠ α in 𝓝 r₀.1, ContDiffAt ℝ 2 f (η α) :=
      hη_cd.continuousAt.tendsto.eventually (by rw [hη_r₀]; exact hf.eventually (by norm_num))
    have h4 : ∀ᶠ α in 𝓝 r₀.1, (planarHamField f (η α)).1 ≠ 0 :=
      hη_cd.continuousAt.tendsto.eventually (by rwa [hη_r₀])
    filter_upwards [h1, hη_cd.eventually (by norm_num), h3, h4] with α hΦα hηα hfα hXα
    exact ⟨congrArg Prod.fst hΦα, congrArg Prod.snd hΦα, hηα, hfα, hXα⟩
  refine ⟨η, hη_r₀, hη_cd, ?_, ?_⟩
  · filter_upwards [hΦ_strict.eventually_left_inverse] with q hΨl hfq
    change Ψ (q.1, f r₀) = q
    rw [← hfq]
    exact hΨl
  · filter_upwards [eventually_eventually_nhds.mpr hη_ev_props] with α hα
    have hs := hα.self_of_nhds
    have hreg : fderiv ℝ f (η α) ≠ 0 :=
      (planarHamField_ne_zero_iff f (η α)).1 fun hz ↦ hs.2.2.2.2 (by rw [hz]; rfl)
    have hscal := deriv_eq_leafFormDensity_smul_planarHamField
      (hs.2.2.1.differentiableAt (by norm_num)) (hs.2.2.2.1.differentiableAt (by norm_num))
      (hα.mono fun _ h ↦ h.2.1) hreg
    have hfst_deriv : (deriv η α).1 = 1 := by
      have hd1 : HasDerivAt (Prod.fst ∘ η) (deriv η α).1 α :=
        hasFDerivAt_fst.comp_hasDerivAt α (hs.2.2.1.differentiableAt (by norm_num)).hasDerivAt
      have hfst : (fun s ↦ (η s).1) =ᶠ[𝓝 α] fun s ↦ s := hα.mono fun _ h ↦ h.1
      rw [← hd1.deriv]
      change deriv (fun s ↦ (η s).1) α = 1
      rw [hfst.deriv_eq, deriv_id'']
    have hlam : leafFormDensity f η α * (planarHamField f (η α)).1 = 1 := by
      simpa only [hfst_deriv, Prod.smul_fst, smul_eq_mul, eq_comm] using congrArg Prod.fst hscal
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
      by rwa [eq_inv_of_mul_eq_one_left hlam] at hscal⟩

private lemma exists_local_hamFlow_coord_of_snd_ne_zero {f : ℝ × ℝ → ℝ} {r₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f r₀) (hb₀ : fderiv ℝ f r₀ (0, 1) ≠ 0) :
    ∃ ε > 0, ∃ (γ : ℝ → ℝ × ℝ) (t : ℝ × ℝ → ℝ),
      γ 0 = r₀ ∧
      ContDiffOn ℝ 1 γ (Ioo (-ε) ε) ∧
      (∀ u ∈ Ioo (-ε) ε,
        f (γ u) = f r₀ ∧ HasDerivAt γ (planarHamField f (γ u)) u ∧ deriv γ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε) ε, t (γ u) = u) ∧
      (∀ᶠ q in 𝓝 r₀, DifferentiableAt ℝ t q ∧ (f q = f r₀ → γ (t q) = q)) := by
  obtain ⟨η, hη_r₀, hη_cd, hη_left, hη_ev⟩ := exists_local_level_graph_of_snd_ne_zero hf hb₀
  have hX_cd : ContDiffAt ℝ 1 (planarHamField f) r₀ := contDiffAt_planarHamField hf
  have hX₁_r₀ : (planarHamField f r₀).1 ≠ 0 := by
    rw [planarHamField_eq_fderiv]; exact neg_ne_zero.mpr hb₀
  let ρ : ℝ → ℝ := fun α ↦ ((planarHamField f (η α)).1)⁻¹
  have hρ_cd : ContDiffAt ℝ 1 ρ r₀.1 :=
    (contDiffAt_fst.comp r₀.1
      ((hη_r₀.symm ▸ hX_cd).comp r₀.1 (hη_cd.of_le (by norm_num)))).inv
        (by change (planarHamField f (η r₀.1)).1 ≠ 0; rwa [hη_r₀])
  have hρ_r₀ : ρ r₀.1 ≠ 0 := inv_ne_zero (by rwa [hη_r₀])
  obtain ⟨δ, hδ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp (hρ_cd.eventually (by norm_num))
  have hρ_contOn : ContinuousOn ρ (Metric.ball r₀.1 δ) := fun α hα ↦
    (hρ_ball hα).continuousAt.continuousWithinAt
  let σ : ℝ → ℝ := fun α ↦ ∫ x in r₀.1..α, ρ x
  have hσ_r₀ : σ r₀.1 = 0 := intervalIntegral.integral_same
  have hσ_strict_ball : ∀ α ∈ Metric.ball r₀.1 δ, HasStrictDerivAt σ (ρ α) α := fun α hα ↦
    intervalIntegral.integral_hasStrictDerivAt_right
      ((hρ_contOn.mono ((convex_ball r₀.1 δ).ordConnected.uIcc_subset
        (Metric.mem_ball_self hδ) hα)).intervalIntegrable)
      (hρ_contOn.stronglyMeasurableAtFilter Metric.isOpen_ball α hα)
      (hρ_ball hα).continuousAt
  have hσ_strict₀ := hσ_strict_ball r₀.1 (Metric.mem_ball_self hδ)
  let αInv := hσ_strict₀.localInverse σ (ρ r₀.1) r₀.1 hρ_r₀
  have hαInv_zero : αInv 0 = r₀.1 := by
    rw [← hσ_r₀]; exact HasStrictFDerivAt.localInverse_apply_image ..
  have hαInv_left : ∀ᶠ α in 𝓝 r₀.1, αInv (σ α) = α := hσ_strict₀.eventually_left_inverse hρ_r₀
  have hαInv_right : ∀ᶠ u in 𝓝 0, σ (αInv u) = u := by
    simpa only [hσ_r₀] using hσ_strict₀.eventually_right_inverse hρ_r₀
  have hαInv_cont : ContinuousAt αInv 0 := by
    have hinv : HasStrictDerivAt αInv (ρ r₀.1)⁻¹ (σ r₀.1) := hσ_strict₀.to_localInverse hρ_r₀
    rw [hσ_r₀] at hinv
    exact hinv.hasDerivAt.continuousAt
  let γ : ℝ → ℝ × ℝ := η ∘ αInv
  let t : ℝ × ℝ → ℝ := fun q ↦ σ q.1
  have hγ_zero : γ 0 = r₀ := by simp only [γ, Function.comp_apply, hαInv_zero, hη_r₀]
  have hαInv_deriv_ev : ∀ᶠ u in 𝓝 0,
      HasDerivAt αInv (planarHamField f (η (αInv u))).1 u := by
    have h1 := hαInv_cont.tendsto.eventually
      (by rw [hαInv_zero]; exact Metric.ball_mem_nhds r₀.1 hδ)
    have h2 := hαInv_cont.tendsto.eventually
      (by rw [hαInv_zero]; exact eventually_eventually_nhds.mpr hαInv_left)
    have h3 := hαInv_cont.tendsto.eventually
      (by rw [hαInv_zero]; exact hη_ev.mono fun _ h ↦ h.2.2.2.2.1)
    filter_upwards [h1, h2, h3, hαInv_right] with u hu_ball hleft hXne hright
    have hinv_d := (hσ_strict_ball (αInv u) hu_ball).to_local_left_inverse (inv_ne_zero hXne) hleft
    rw [hright] at hinv_d
    simpa only [ρ, inv_inv] using hinv_d.hasDerivAt
  have hγ_ev : ∀ᶠ u in 𝓝 0,
      f (γ u) = f r₀ ∧ HasDerivAt γ (planarHamField f (γ u)) u ∧
      deriv γ u ≠ 0 ∧ t (γ u) = u ∧ ContinuousAt (fun s ↦ planarHamField f (γ s)) u := by
    have h1 := hαInv_cont.tendsto.eventually (by rw [hαInv_zero]; exact hη_ev)
    have hγ_cont0 : ContinuousAt γ 0 := (hαInv_zero.symm ▸ hη_cd.continuousAt).comp hαInv_cont
    have h3 : ∀ᶠ u in 𝓝 0, ContinuousAt (planarHamField f) (γ u) :=
      hγ_cont0.tendsto.eventually
        (by rw [hγ_zero]; exact (hX_cd.eventually (by norm_num)).mono fun _ h ↦ h.continuousAt)
    filter_upwards [h1, h3, hαInv_deriv_ev, hαInv_right] with u hηu hXcont hα'u hσu
    have hγd : HasDerivAt γ (planarHamField f (γ u)) u := by
      have hd := (hηu.2.2.1.differentiableAt (by norm_num)).hasDerivAt.scomp u hα'u
      rw [hηu.2.2.2.2.2, smul_smul, mul_inv_cancel₀ hηu.2.2.2.2.1, one_smul] at hd
      exact hd
    have hγne : deriv γ u ≠ 0 := by
      rw [hγd.deriv]
      intro hz
      exact hηu.2.2.2.2.1 (by change (planarHamField f (γ u)).1 = 0; rw [hz]; rfl)
    exact ⟨hηu.2.1, hγd, hγne, by simp only [t, γ, Function.comp_apply, hηu.1, hσu],
      hXcont.comp hγd.continuousAt⟩
  obtain ⟨ε, hε, hγ_ball⟩ := Metric.eventually_nhds_iff.mp hγ_ev
  have hIoo_sub : Ioo (-ε) ε ⊆ Metric.ball (0 : ℝ) ε := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hu
  refine ⟨ε, hε, γ, t, hγ_zero, ?_, fun u hu ↦ ?_, fun u hu ↦ (hγ_ball (hIoo_sub hu)).2.2.2.1, ?_⟩
  · rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun u hu ↦ (hγ_ball (hIoo_sub hu)).2.1.differentiableAt.differentiableWithinAt,
      ContinuousOn.congr (fun u hu ↦ (hγ_ball (hIoo_sub hu)).2.2.2.2.continuousWithinAt)
        fun u hu ↦ by rw [derivWithin_of_isOpen isOpen_Ioo hu, (hγ_ball (hIoo_sub hu)).2.1.deriv]⟩
  · have h := hγ_ball (hIoo_sub hu); exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have hq_ball := continuousAt_fst.tendsto.eventually (Metric.ball_mem_nhds r₀.1 hδ)
    have hq_left := continuousAt_fst.tendsto.eventually hαInv_left
    filter_upwards [hq_ball, hq_left, hη_left] with q hqb hql hηl
    refine ⟨((hσ_strict_ball q.1 hqb).hasDerivAt.hasFDerivAt.comp q
        hasFDerivAt_fst).differentiableAt, fun hfq ↦ ?_⟩
    change η (αInv (σ q.1)) = q
    rw [hql]
    exact hηl hfq

/-- **Existence of local Hamiltonian-flow coordinates.** At any regular point `r₀` of a `C²`
function `f : ℝ × ℝ → ℝ`, there exist an open interval `Ioo (-ε) ε`, a `C¹` regular integral curve
`γ` of `planarHamField f` with `γ 0 = r₀` in `{f = f r₀}`, and a local coordinate `t` with
`t (γ u) = u` on `Ioo (-ε) ε` and `γ (t q) = q` near `r₀` on `{f = f r₀}`. -/
theorem exists_local_hamFlow_coord {f : ℝ × ℝ → ℝ} {r₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f r₀) (hreg : fderiv ℝ f r₀ ≠ 0) :
    ∃ ε > 0, ∃ (γ : ℝ → ℝ × ℝ) (t : ℝ × ℝ → ℝ),
      γ 0 = r₀ ∧
      ContDiffOn ℝ 1 γ (Ioo (-ε) ε) ∧
      (∀ u ∈ Ioo (-ε) ε,
        f (γ u) = f r₀ ∧ HasDerivAt γ (planarHamField f (γ u)) u ∧ deriv γ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε) ε, t (γ u) = u) ∧
      (∀ᶠ q in 𝓝 r₀, DifferentiableAt ℝ t q ∧ (f q = f r₀ → γ (t q) = q)) := by
  by_cases hb : fderiv ℝ f r₀ (0, 1) ≠ 0
  · exact exists_local_hamFlow_coord_of_snd_ne_zero hf hb
  · push Not at hb
    have ha : fderiv ℝ f r₀ (1, 0) ≠ 0 := by
      intro ha0
      apply hreg
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change fderiv ℝ f r₀ v = 0
      conv_lhs => rw [prod_eq_smul_add_smul v]
      rw [map_add, map_smul, map_smul, ha0, hb, smul_zero, smul_zero, add_zero]
    let swapL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    let g : ℝ × ℝ → ℝ := fun q ↦ -f (swapL q)
    have hswap_self : swapL (swapL r₀) = r₀ := by simp [swapL]
    have hg_cd : ContDiffAt ℝ 2 g (swapL r₀) :=
      ((hswap_self.symm ▸ hf).comp (swapL r₀) swapL.contDiff.contDiffAt).neg
    have hg_fd : ∀ q, DifferentiableAt ℝ f (swapL q) →
        HasFDerivAt g (-(fderiv ℝ f (swapL q)).comp swapL.toContinuousLinearMap) q := fun q hfq ↦
      (hfq.hasFDerivAt.comp q swapL.hasFDerivAt).neg
    have hgb : fderiv ℝ g (swapL r₀) (0, 1) ≠ 0 := by
      rw [(hg_fd (swapL r₀) (hswap_self.symm ▸ hf.differentiableAt (by norm_num))).fderiv]
      simpa [swapL] using neg_ne_zero.mpr ha
    obtain ⟨ε, hε, γs, ts, hγs0, hγs_cd, hγs_prop, hts_left, hts_ev⟩ :=
      exists_local_hamFlow_coord_of_snd_ne_zero hg_cd hgb
    have hf_ev : ∀ᶠ q in 𝓝 r₀, DifferentiableAt ℝ f q :=
      (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
    have hγs_diff_ev : ∀ᶠ u in 𝓝 0, DifferentiableAt ℝ f (swapL (γs u)) := by
      have hcont : ContinuousAt (fun u ↦ swapL (γs u)) 0 :=
        swapL.continuous.continuousAt.comp
          (hγs_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩))
      exact hcont.tendsto.eventually (by simpa [hγs0, swapL] using hf_ev)
    obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.mp hγs_diff_ev
    set δ := min ε ε'
    have hδ : 0 < δ := lt_min hε hε'
    have hsub₁ : Ioo (-δ) δ ⊆ Ioo (-ε) ε :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hsub₂ : Ioo (-δ) δ ⊆ Metric.ball (0 : ℝ) ε' := fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hu.1,
        lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
    refine ⟨δ, hδ, swapL ∘ γs, ts ∘ swapL, by simp [hγs0, swapL],
      swapL.contDiff.comp_contDiffOn (hγs_cd.mono hsub₁), fun u hu ↦ ?_,
      fun u hu ↦ by simpa [swapL] using hts_left u (hsub₁ hu), ?_⟩
    · have hprop := hγs_prop u (hsub₁ hu)
      have hswap_X : swapL (planarHamField g (γs u)) = planarHamField f (swapL (γs u)) := by
        rw [planarHamField_eq_fderiv, planarHamField_eq_fderiv,
          (hg_fd (γs u) (hball' (hsub₂ hu))).fderiv]
        ext <;> simp [swapL]
      have hf_eq : f (swapL (γs u)) = f r₀ := by
        have hg_eq : -f (swapL (γs u)) = -f (swapL (swapL r₀)) := hprop.1
        simpa [swapL] using neg_inj.mp hg_eq
      have hd : HasDerivAt (swapL ∘ γs) (planarHamField f (swapL (γs u))) u := by
        have h := swapL.hasFDerivAt.comp_hasDerivAt u hprop.2.1
        change HasDerivAt (swapL ∘ γs) (swapL (planarHamField g (γs u))) u at h
        rwa [hswap_X] at h
      have hne : deriv (swapL ∘ γs) u ≠ 0 := by
        rw [hd.deriv, ← hswap_X]
        intro hz
        exact hprop.2.2 (hprop.2.1.deriv.trans (swapL.injective (hz.trans (map_zero _).symm)))
      exact ⟨hf_eq, hd, hne⟩
    · filter_upwards [swapL.continuous.continuousAt.tendsto.eventually hts_ev] with q ⟨hdt, hinv⟩
      refine ⟨hdt.comp q swapL.differentiableAt, fun hfq ↦ ?_⟩
      have := congrArg swapL (hinv (by simp [g, swapL, hfq]))
      simpa [swapL] using this

/-- **Planar discrete Arnold–Liouville theorem (local translation coordinates).** Let `U` be open,
`T : ℝ × ℝ → ℝ × ℝ` planar symplectic on `U`, and `f : ℝ × ℝ → ℝ` `C²` on `U` with
`f ∘ T =ᶠ[𝓝 r₀] f`, `r₀ ∈ U`, `T r₀ ∈ U`, and `fderiv ℝ f r₀ ≠ 0`. Then there exist open intervals
`Ioo (-ε₀) ε₀` and `Ioo (-ε₁) ε₁`, `C¹` regular integral curves `γ₀, γ₁` of `planarHamField f`
through `r₀` and `T r₀`, local coordinates `t₀, t₁` inverting `γ₀, γ₁` on those intervals, and a
constant `c : ℝ` such that `T (γ₀ u) = γ₁ (u + c)` and `t₁ (T (γ₀ u)) = t₀ (γ₀ u) + c` near `0`.
-/
theorem exists_local_translation_coord_of_symplectic_invariant {U : Set (ℝ × ℝ)}
    {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ} {r₀ : ℝ × ℝ}
    (hU : IsOpen U) (hT : ∀ r ∈ U, IsPlanarSymplecticAt T r)
    (hf : ContDiffOn ℝ 2 f U) (hinv : f ∘ T =ᶠ[𝓝 r₀] f)
    (hr₀ : r₀ ∈ U) (hTr₀ : T r₀ ∈ U) (hreg : fderiv ℝ f r₀ ≠ 0) :
    ∃ ε₀ > 0, ∃ ε₁ > 0, ∃ (γ₀ γ₁ : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ × ℝ → ℝ) (c : ℝ),
      γ₀ 0 = r₀ ∧ γ₁ 0 = T r₀ ∧
      ContDiffOn ℝ 1 γ₀ (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ 1 γ₁ (Ioo (-ε₁) ε₁) ∧
      (∀ u ∈ Ioo (-ε₀) ε₀,
        f (γ₀ u) = f r₀ ∧ HasDerivAt γ₀ (planarHamField f (γ₀ u)) u ∧ deriv γ₀ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε₁) ε₁,
        f (γ₁ u) = f r₀ ∧ HasDerivAt γ₁ (planarHamField f (γ₁ u)) u ∧ deriv γ₁ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε₀) ε₀, t₀ (γ₀ u) = u) ∧
      (∀ u ∈ Ioo (-ε₁) ε₁, t₁ (γ₁ u) = u) ∧
      ∀ᶠ u in 𝓝 0, T (γ₀ u) = γ₁ (u + c) ∧ t₁ (T (γ₀ u)) = t₀ (γ₀ u) + c := by
  have hf_r₀ := hf.contDiffAt (hU.mem_nhds hr₀)
  have hf_Tr₀ := hf.contDiffAt (hU.mem_nhds hTr₀)
  have hTr₀_f : f (T r₀) = f r₀ := hinv.eq_of_nhds
  have hreg_T : fderiv ℝ f (T r₀) ≠ 0 := by
    have hX := fderiv_planarHamField_of_isPlanarSymplecticAt (hT r₀ hr₀)
      (hf_Tr₀.differentiableAt (by norm_num)) hinv
    rw [← planarHamField_ne_zero_iff, ← hX]
    intro hz
    exact (planarHamField_ne_zero_iff f r₀).2 hreg
      ((hT r₀ hr₀).fderiv_bijective.injective (hz.trans (map_zero _).symm))
  obtain ⟨ε₀, hε₀, γ₀, t₀, hγ₀0, hγ₀_cd, hγ₀_prop, ht₀_left, _⟩ :=
    exists_local_hamFlow_coord hf_r₀ hreg
  obtain ⟨ε₁, hε₁, γ₁, t₁, hγ₁0, hγ₁_cd, hγ₁_prop, ht₁_left, ht₁_ev⟩ :=
    exists_local_hamFlow_coord hf_Tr₀ hreg_T
  have h0₀ : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_lt_zero.mpr hε₀, hε₀⟩
  have h0₁ : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨neg_lt_zero.mpr hε₁, hε₁⟩
  have hγ₀_cont : ContinuousAt γ₀ 0 := hγ₀_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0₀)
  have hTγ₀_cont : ContinuousAt (fun u ↦ T (γ₀ u)) 0 :=
    ((hγ₀0.symm ▸ (hT r₀ hr₀).1.continuousAt) : ContinuousAt T (γ₀ 0)).comp hγ₀_cont
  have hTγ₀_U : ∀ᶠ u in 𝓝 0, T (γ₀ u) ∈ U :=
    hTγ₀_cont.tendsto.eventually (by rw [show T (γ₀ 0) = T r₀ by rw [hγ₀0]]; exact hU.mem_nhds hTr₀)
  have hinv_u : ∀ᶠ u in 𝓝 0, f ∘ T =ᶠ[𝓝 (γ₀ u)] f :=
    hγ₀_cont.tendsto.eventually (by rw [hγ₀0]; exact eventually_eventually_nhds.mpr hinv)
  have hγ₀_ev : ∀ᶠ u in 𝓝 0, u ∈ Ioo (-ε₀) ε₀ := isOpen_Ioo.mem_nhds h0₀
  have hTγ₀_ht₁ : ∀ᶠ u in 𝓝 0,
      DifferentiableAt ℝ t₁ (T (γ₀ u)) ∧
        (f (T (γ₀ u)) = f (T r₀) → γ₁ (t₁ (T (γ₀ u))) = T (γ₀ u)) :=
    hTγ₀_cont.tendsto.eventually (by rwa [show T (γ₀ 0) = T r₀ by rw [hγ₀0]])
  have hγ₁_ev : ∀ᶠ v in 𝓝 0, v ∈ Ioo (-ε₁) ε₁ := isOpen_Ioo.mem_nhds h0₁
  have htrans := local_translation_of_hamFlow_coords (u₀ := 0) (v₀ := 0)
    (by rw [hγ₀0, hγ₁0])
    ((hγ₀_cont.tendsto.eventually (by rw [hγ₀0]; exact hU.mem_nhds hr₀)).mono fun u hu ↦ hT _ hu)
    (hTγ₀_U.mono fun u hu ↦ (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))
    hinv_u
    (hγ₀_ev.mono fun u hu ↦ (planarHamField_ne_zero_iff f (γ₀ u)).1
      (by rw [← (hγ₀_prop u hu).2.1.deriv]; exact (hγ₀_prop u hu).2.2))
    (hγ₀_ev.mono fun u hu ↦ (hγ₀_prop u hu).2.1)
    (hγ₁_ev.mono fun v hv ↦ (hγ₁_prop v hv).2.1)
    (hγ₀_ev.mono fun u hu ↦ ht₀_left u hu)
    (ht₁_left 0 h0₁)
    (hTγ₀_ht₁.mono fun _ h ↦ h.1)
    (by
      filter_upwards [hTγ₀_ht₁, hinv_u, hγ₀_ev] with u ht₁u hinvu hu
      have hfu : f (T (γ₀ u)) = f (γ₀ u) := hinvu.eq_of_nhds
      exact ht₁u.2 (by rw [hfu, (hγ₀_prop u hu).1, hTr₀_f]))
  refine ⟨ε₀, hε₀, ε₁, hε₁, γ₀, γ₁, t₀, t₁, 0, hγ₀0, hγ₁0, hγ₀_cd, hγ₁_cd, hγ₀_prop,
    fun u hu ↦ ⟨(hγ₁_prop u hu).1.trans hTr₀_f, (hγ₁_prop u hu).2.1, (hγ₁_prop u hu).2.2⟩,
    ht₀_left, ht₁_left, by simpa only [sub_self] using htrans⟩

end PlanarArnoldLiouville

/-! ### 3. Action-angle leaf tangency curvature and 2-jet invariance -/

section LeafTangencyTwoJet

/-- Second-order tangency invariant $\kappa = \lambda''(s_0) / (2 t'(s_0)^2)$ for a curve
$s \mapsto (t(s), \lambda(s))$ tangent to a leaf $\lambda = \lambda_0$ at $s_0$. -/
noncomputable def leafTangencyCurvature (t lam : ℝ → ℝ) (s₀ : ℝ) : ℝ :=
  deriv (deriv lam) s₀ / (2 * (deriv t s₀) ^ 2)

/-- Definitional equation for `Dynamics.leafTangencyCurvature`. -/
lemma leafTangencyCurvature_def (t lam : ℝ → ℝ) (s₀ : ℝ) :
    leafTangencyCurvature t lam s₀ = deriv (deriv lam) s₀ / (2 * (deriv t s₀) ^ 2) := rfl

@[simp, grind =]
lemma leafTangencyCurvature_apply (t lam : ℝ → ℝ) (s₀ : ℝ) :
    leafTangencyCurvature t lam s₀ = deriv (deriv lam) s₀ / (2 * (deriv t s₀) ^ 2) := rfl

lemma leafTangencyCurvature_eq_iteratedDeriv (t lam : ℝ → ℝ) (s₀ : ℝ) :
    leafTangencyCurvature t lam s₀ = iteratedDeriv 2 lam s₀ / (2 * (deriv t s₀) ^ 2) := by
  rw [leafTangencyCurvature_apply, iteratedDeriv_succ, iteratedDeriv_one]

/-- **Reparametrization invariance of `leafTangencyCurvature`.** -/
theorem leafTangencyCurvature_comp {t lam ψ : ℝ → ℝ} {u₀ s₀ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ u₀) (hψ₀ : ψ u₀ = s₀) (hψ' : deriv ψ u₀ ≠ 0)
    (ht : ContDiffAt ℝ 2 t s₀) (hlam : ContDiffAt ℝ 2 lam s₀) (htang : deriv lam s₀ = 0) :
    leafTangencyCurvature (t ∘ ψ) (lam ∘ ψ) u₀ = leafTangencyCurvature t lam s₀ := by
  rw [leafTangencyCurvature_eq_iteratedDeriv, leafTangencyCurvature_eq_iteratedDeriv]
  have h2 : iteratedDeriv 2 (lam ∘ ψ) u₀ = iteratedDeriv 2 lam s₀ * (deriv ψ u₀) ^ 2 := by
    rw [iteratedDeriv_comp_two (hψ₀.symm ▸ hlam) hψ, hψ₀, htang, zero_mul, add_zero]
  have h1 : deriv (t ∘ ψ) u₀ = deriv t s₀ * deriv ψ u₀ := by
    rw [deriv_comp u₀ ((hψ₀.symm ▸ ht).differentiableAt (by norm_num))
      (hψ.differentiableAt (by norm_num)), hψ₀]
  rw [h2, h1]
  by_cases ht' : deriv t s₀ = 0
  · simp [ht']
  · field_simp [ht', hψ']

/-- At a leaf-tangency point `deriv lam s₀ = 0`, adding a differentiable leafwise shift `c ∘ lam`
to `t` preserves `deriv t s₀`. -/
theorem deriv_leafShift_eq {t lam c : ℝ → ℝ} {s₀ : ℝ}
    (ht : DifferentiableAt ℝ t s₀) (hlam : DifferentiableAt ℝ lam s₀)
    (hc : DifferentiableAt ℝ c (lam s₀)) (htang : deriv lam s₀ = 0) :
    deriv (fun s ↦ t s + c (lam s)) s₀ = deriv t s₀ := by
  have hcomp : HasDerivAt (fun s ↦ c (lam s)) (deriv c (lam s₀) * deriv lam s₀) s₀ :=
    hc.hasDerivAt.comp s₀ hlam.hasDerivAt
  rw [htang, mul_zero] at hcomp
  have hadd : HasDerivAt (fun s ↦ t s + c (lam s)) (deriv t s₀ + 0) s₀ := ht.hasDerivAt.add hcomp
  simpa only [add_zero] using hadd.deriv

/-- **Leaf-translation (shear) invariance of `leafTangencyCurvature`.** -/
theorem leafTangencyCurvature_leafShift {t lam c : ℝ → ℝ} {s₀ : ℝ}
    (ht : DifferentiableAt ℝ t s₀) (hlam : DifferentiableAt ℝ lam s₀)
    (hc : DifferentiableAt ℝ c (lam s₀)) (htang : deriv lam s₀ = 0) :
    leafTangencyCurvature (fun s ↦ t s + c (lam s)) lam s₀ =
      leafTangencyCurvature t lam s₀ := by
  rw [leafTangencyCurvature_apply, leafTangencyCurvature_apply,
    deriv_leafShift_eq ht hlam hc htang]

/-- **Scaled leaf-shear transformation of `leafTangencyCurvature`.** Under
`(t, lam) ↦ (ε * t + c(lam), lam)` with `ε ≠ 0`, `leafTangencyCurvature` scales by `ε⁻¹ ^ 2`. -/
theorem leafTangencyCurvature_scaled_leafShift {t lam c : ℝ → ℝ} {s₀ ε : ℝ}
    (ht : DifferentiableAt ℝ t s₀) (hlam : DifferentiableAt ℝ lam s₀)
    (hc : DifferentiableAt ℝ c (lam s₀)) (htang : deriv lam s₀ = 0) (hε : ε ≠ 0) :
    leafTangencyCurvature (fun s ↦ ε * t s + c (lam s)) lam s₀ =
      ε⁻¹ ^ 2 * leafTangencyCurvature t lam s₀ := by
  have h1 : deriv (fun s ↦ ε * t s + c (lam s)) s₀ = ε * deriv t s₀ := by
    rw [deriv_leafShift_eq (ht.const_mul ε) hlam hc htang, deriv_const_mul ε ht]
  rw [leafTangencyCurvature_apply, leafTangencyCurvature_apply, h1]
  by_cases ht' : deriv t s₀ = 0
  · simp [ht']
  · field_simp [hε, ht']

/-- Two curves `γ₁, γ₂ : ℝ → E` have matching 2-jets at `s₁, s₂` via `ψ : ℝ → ℝ` if `γ₁` is `C²`
at `s₁`, `γ₂` is `C²` at `s₂`, `ψ` is `C²` at `s₁` with `ψ s₁ = s₂`, `deriv ψ s₁ ≠ 0`, and
`iteratedDeriv k (γ₁ - γ₂ ∘ ψ) s₁ = 0` for `k ≤ 2`. -/
def HasMatchingTwoJetVia {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ₁ γ₂ : ℝ → E) (s₁ s₂ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ 2 γ₁ s₁ ∧ ContDiffAt ℝ 2 γ₂ s₂ ∧
    ContDiffAt ℝ 2 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
    ∀ k ≤ 2, iteratedDeriv k (fun s ↦ γ₁ s - γ₂ (ψ s)) s₁ = 0

/-- Definitional equation for `Dynamics.HasMatchingTwoJetVia`. -/
lemma hasMatchingTwoJetVia_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ₁ γ₂ : ℝ → E) (s₁ s₂ : ℝ) (ψ : ℝ → ℝ) :
    HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ =
      (ContDiffAt ℝ 2 γ₁ s₁ ∧ ContDiffAt ℝ 2 γ₂ s₂ ∧
        ContDiffAt ℝ 2 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
        ∀ k ≤ 2, iteratedDeriv k (fun s ↦ γ₁ s - γ₂ (ψ s)) s₁ = 0) := rfl

@[simp, grind =]
lemma hasMatchingTwoJetVia_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ₁ γ₂ : ℝ → E) (s₁ s₂ : ℝ) (ψ : ℝ → ℝ) :
    HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ ↔
      ContDiffAt ℝ 2 γ₁ s₁ ∧ ContDiffAt ℝ 2 γ₂ s₂ ∧
        ContDiffAt ℝ 2 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
        ∀ k ≤ 2, iteratedDeriv k (fun s ↦ γ₁ s - γ₂ (ψ s)) s₁ = 0 := Iff.rfl

/-- For `C²` curves `γ₁, γ₂`, matching 2-jets via `ψ` is equivalent to equality of the `0`-, `1`-,
and `2`-nd derivatives of `γ₁` and `γ₂ ∘ ψ` at `s₁`. -/
theorem hasMatchingTwoJetVia_iff_iteratedDeriv_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ₁ γ₂ : ℝ → E} {s₁ s₂ : ℝ} {ψ : ℝ → ℝ}
    (hγ₁ : ContDiffAt ℝ 2 γ₁ s₁) (hγ₂ : ContDiffAt ℝ 2 γ₂ s₂) :
    HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ ↔
      ContDiffAt ℝ 2 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
        γ₁ s₁ = γ₂ s₂ ∧ deriv γ₁ s₁ = deriv (γ₂ ∘ ψ) s₁ ∧
        iteratedDeriv 2 γ₁ s₁ = iteratedDeriv 2 (γ₂ ∘ ψ) s₁ := by
  constructor
  · rintro ⟨_, _, hψ, hψ₀, hψ', hk⟩
    have hcomp : ContDiffAt ℝ 2 (γ₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hγ₂).comp s₁ hψ
    refine ⟨hψ, hψ₀, hψ', ?_, ?_, ?_⟩
    · have := hk 0 (by norm_num); rwa [iteratedDeriv_zero, sub_eq_zero, hψ₀] at this
    · have := hk 1 (by norm_num)
      rw [iteratedDeriv_one] at this
      change deriv (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0 at this
      rwa [deriv_fun_sub (hγ₁.differentiableAt (by norm_num))
        (hcomp.differentiableAt (by norm_num)), sub_eq_zero] at this
    · have := hk 2 le_rfl
      change iteratedDeriv 2 (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0 at this
      rwa [iteratedDeriv_fun_sub hγ₁ hcomp, sub_eq_zero] at this
  · rintro ⟨hψ, hψ₀, hψ', h0, h1, h2⟩
    have hcomp : ContDiffAt ℝ 2 (γ₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hγ₂).comp s₁ hψ
    refine ⟨hγ₁, hγ₂, hψ, hψ₀, hψ', fun k hk ↦ ?_⟩
    interval_cases k
    · rw [iteratedDeriv_zero, hψ₀, h0, sub_self]
    · rw [iteratedDeriv_one]
      change deriv (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0
      rw [deriv_fun_sub (hγ₁.differentiableAt (by norm_num))
        (hcomp.differentiableAt (by norm_num)), h1, sub_self]
    · change iteratedDeriv 2 (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0
      rw [iteratedDeriv_fun_sub hγ₁ hcomp, h2, sub_self]

lemma HasMatchingTwoJetVia.refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) : HasMatchingTwoJetVia γ γ s s id := by
  refine ⟨hγ, hγ, contDiffAt_id, rfl, by simp, fun _ _ ↦ ?_⟩
  simp only [id_eq, sub_self]
  exact iteratedDeriv_const_zero

/-- **Transport of matching 2-jets under `C²` maps.** If `Φ : E → F` is `C²` at `γ₁ s₁` and
`γ₁, γ₂` have matching 2-jets via `ψ` at `s₁, s₂`, then `Φ ∘ γ₁` and `Φ ∘ γ₂` have matching 2-jets
via the same `ψ` at `s₁, s₂`. -/
theorem HasMatchingTwoJetVia.comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} {γ₁ γ₂ : ℝ → E} {s₁ s₂ : ℝ}
    {ψ : ℝ → ℝ} (hΦ : ContDiffAt ℝ 2 Φ (γ₁ s₁))
    (hmatch : HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ) :
    HasMatchingTwoJetVia (Φ ∘ γ₁) (Φ ∘ γ₂) s₁ s₂ ψ := by
  have hγ₁ : ContDiffAt ℝ 2 γ₁ s₁ := hmatch.1
  have hγ₂ : ContDiffAt ℝ 2 γ₂ s₂ := hmatch.2.1
  obtain ⟨hψ, hψ₀, hψ', h0, h1, h2⟩ :=
    (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mp hmatch
  have hcomp_γ₂ : ContDiffAt ℝ 2 (γ₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hγ₂).comp s₁ hψ
  have hpt : (γ₂ ∘ ψ) s₁ = γ₁ s₁ := by simp [hψ₀, h0]
  rw [hasMatchingTwoJetVia_iff_iteratedDeriv_eq (hΦ.comp s₁ hγ₁) ((h0 ▸ hΦ).comp s₂ hγ₂)]
  refine ⟨hψ, hψ₀, hψ', by simp [h0], ?_, ?_⟩
  · have hd₁ := ((hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s₁
      (hγ₁.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hd₂ := (((hpt.symm ▸ hΦ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s₁
      (hcomp_γ₂.differentiableAt (by norm_num)).hasDerivAt).deriv
    change deriv (Φ ∘ γ₁) s₁ = deriv (Φ ∘ (γ₂ ∘ ψ)) s₁
    rw [hd₁, hd₂, hpt, h1]
  · change iteratedDeriv 2 (Φ ∘ γ₁) s₁ = iteratedDeriv 2 (Φ ∘ (γ₂ ∘ ψ)) s₁
    rw [iteratedDeriv_vcomp_two hΦ hγ₁, iteratedDeriv_vcomp_two (hpt.symm ▸ hΦ) hcomp_γ₂,
      hpt, h1, h2]

private lemma deriv_prodMk_apply {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    deriv (fun x ↦ (f x, g x)) s = (deriv f s, deriv g s) :=
  (HasDerivAt.prodMk hf.hasDerivAt hg.hasDerivAt).deriv

private lemma iteratedDeriv_two_prodMk {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hg : ContDiffAt ℝ 2 g s) :
    iteratedDeriv 2 (fun x ↦ (f x, g x)) s = (iteratedDeriv 2 f s, iteratedDeriv 2 g s) := by
  have h1 : deriv (fun x ↦ (f x, g x)) =ᶠ[𝓝 s] fun x ↦ (deriv f x, deriv g x) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with x hfx hgx
    exact deriv_prodMk_apply (hfx.differentiableAt (by norm_num))
      (hgx.differentiableAt (by norm_num))
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  exact deriv_prodMk_apply ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- **Complete 2-jet matching criterion for leaf-tangent curves.** Two `C²` curves `(t₁, lam₁)` at
`s₁` and `(t₂, lam₂)` at `s₂` meeting at a common point and both tangent to the same leaf admit a
`C²` reparametrization matching their 2-jets if and only if their `leafTangencyCurvature` values
agree. -/
theorem exists_hasMatchingTwoJetVia_iff_leafTangencyCurvature_eq
    {t₁ lam₁ t₂ lam₂ : ℝ → ℝ} {s₁ s₂ : ℝ}
    (ht₁ : ContDiffAt ℝ 2 t₁ s₁) (hlam₁ : ContDiffAt ℝ 2 lam₁ s₁)
    (ht₂ : ContDiffAt ℝ 2 t₂ s₂) (hlam₂ : ContDiffAt ℝ 2 lam₂ s₂)
    (ht_eq : t₁ s₁ = t₂ s₂) (hlam_eq : lam₁ s₁ = lam₂ s₂)
    (htang₁ : deriv lam₁ s₁ = 0) (htang₂ : deriv lam₂ s₂ = 0)
    (ht₁' : deriv t₁ s₁ ≠ 0) (ht₂' : deriv t₂ s₂ ≠ 0) :
    (∃ ψ : ℝ → ℝ, HasMatchingTwoJetVia (fun s ↦ (t₁ s, lam₁ s)) (fun s ↦ (t₂ s, lam₂ s)) s₁ s₂ ψ) ↔
      leafTangencyCurvature t₁ lam₁ s₁ = leafTangencyCurvature t₂ lam₂ s₂ := by
  have hγ₁ : ContDiffAt ℝ 2 (fun s ↦ (t₁ s, lam₁ s)) s₁ := ht₁.prodMk hlam₁
  have hγ₂ : ContDiffAt ℝ 2 (fun s ↦ (t₂ s, lam₂ s)) s₂ := ht₂.prodMk hlam₂
  constructor
  · rintro ⟨ψ, hmatch⟩
    obtain ⟨hψ, hψ₀, hψ', _, h1, h2⟩ :=
      (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mp hmatch
    have ht₂ψ : ContDiffAt ℝ 2 (t₂ ∘ ψ) s₁ := (hψ₀.symm ▸ ht₂).comp s₁ hψ
    have hlam₂ψ : ContDiffAt ℝ 2 (lam₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hlam₂).comp s₁ hψ
    have ht1_eq : deriv t₁ s₁ = deriv (t₂ ∘ ψ) s₁ := by
      have hd₁ := deriv_prodMk_apply (ht₁.differentiableAt (by norm_num))
        (hlam₁.differentiableAt (by norm_num))
      have hd₂ : deriv ((fun s ↦ (t₂ s, lam₂ s)) ∘ ψ) s₁ =
          (deriv (t₂ ∘ ψ) s₁, deriv (lam₂ ∘ ψ) s₁) :=
        deriv_prodMk_apply (ht₂ψ.differentiableAt (by norm_num))
          (hlam₂ψ.differentiableAt (by norm_num))
      simpa only [hd₁, hd₂] using congrArg Prod.fst h1
    have hlam2_eq : iteratedDeriv 2 lam₁ s₁ = iteratedDeriv 2 (lam₂ ∘ ψ) s₁ := by
      simpa only [iteratedDeriv_two_prodMk ht₁ hlam₁,
        show (fun s ↦ (t₂ s, lam₂ s)) ∘ ψ = fun s ↦ ((t₂ ∘ ψ) s, (lam₂ ∘ ψ) s) from rfl,
        iteratedDeriv_two_prodMk ht₂ψ hlam₂ψ] using congrArg Prod.snd h2
    rw [leafTangencyCurvature_eq_iteratedDeriv, ht1_eq, hlam2_eq,
      ← leafTangencyCurvature_eq_iteratedDeriv]
    exact leafTangencyCurvature_comp hψ hψ₀ hψ' ht₂ hlam₂ htang₂
  · intro hcurv
    set a := deriv t₁ s₁ / deriv t₂ s₂
    set b := (iteratedDeriv 2 t₁ s₁ - iteratedDeriv 2 t₂ s₂ * a ^ 2) / deriv t₂ s₂
    let ψ : ℝ → ℝ := fun s ↦ s₂ + a * (s - s₁) + (b / 2) * (s - s₁) ^ 2
    have hψ_cd : ContDiffAt ℝ 2 ψ s₁ := by
      have hsub : ContDiffAt ℝ 2 (fun s ↦ s - s₁) s₁ := contDiffAt_id.sub contDiffAt_const
      exact (contDiffAt_const.add (contDiffAt_const.mul hsub)).add
        (contDiffAt_const.mul (hsub.pow 2))
    have hψ₀ : ψ s₁ = s₂ := by simp [ψ]
    have hψ_deriv_all : ∀ s, HasDerivAt ψ (a + b * (s - s₁)) s := fun s ↦ by
      have hlin : HasDerivAt (fun x ↦ a * (x - s₁)) a s := by
        simpa using ((hasDerivAt_id s).sub_const s₁).const_mul a
      have h1 : HasDerivAt (fun x ↦ s₂ + a * (x - s₁)) a s := by
        simpa using hlin.const_add s₂
      have hp : HasDerivAt (fun x ↦ (x - s₁) ^ 2) (2 * (s - s₁)) s := by
        have hsub : HasDerivAt (fun x ↦ x - s₁) 1 s := (hasDerivAt_id s).sub_const s₁
        convert hsub.mul hsub using 1
        · funext x; exact sq (x - s₁)
        · ring
      have h2 : HasDerivAt (fun x ↦ (b / 2) * (x - s₁) ^ 2) (b * (s - s₁)) s := by
        convert hp.const_mul (b / 2) using 1; ring
      exact h1.add h2
    have hψ_d1 : deriv ψ s₁ = a := by simpa using (hψ_deriv_all s₁).deriv
    have hψ_d2 : iteratedDeriv 2 ψ s₁ = b := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv ψ = fun s ↦ a + b * (s - s₁) from funext fun s ↦ (hψ_deriv_all s).deriv]
      have hlin : HasDerivAt (fun s ↦ b * (s - s₁)) b s₁ := by
        simpa using ((hasDerivAt_id s₁).sub_const s₁).const_mul b
      exact (hlin.const_add a).deriv
    have ht₂ψ : ContDiffAt ℝ 2 (t₂ ∘ ψ) s₁ := (hψ₀.symm ▸ ht₂).comp s₁ hψ_cd
    have hlam₂ψ : ContDiffAt ℝ 2 (lam₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hlam₂).comp s₁ hψ_cd
    refine ⟨ψ, (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mpr ?_⟩
    refine ⟨hψ_cd, hψ₀, hψ_d1.symm ▸ div_ne_zero ht₁' ht₂', Prod.ext ht_eq hlam_eq, ?_, ?_⟩
    · rw [deriv_prodMk_apply (ht₁.differentiableAt (by norm_num))
          (hlam₁.differentiableAt (by norm_num)),
        show (fun s ↦ (t₂ s, lam₂ s)) ∘ ψ = fun s ↦ ((t₂ ∘ ψ) s, (lam₂ ∘ ψ) s) from rfl,
        deriv_prodMk_apply (ht₂ψ.differentiableAt (by norm_num))
          (hlam₂ψ.differentiableAt (by norm_num))]
      apply Prod.ext
      · change deriv t₁ s₁ = deriv (t₂ ∘ ψ) s₁
        rw [deriv_comp s₁ ((hψ₀.symm ▸ ht₂).differentiableAt (by norm_num))
          (hψ_cd.differentiableAt (by norm_num)), hψ₀, hψ_d1]
        exact (mul_div_cancel₀ (deriv t₁ s₁) ht₂').symm
      · change deriv lam₁ s₁ = deriv (lam₂ ∘ ψ) s₁
        rw [deriv_comp s₁ ((hψ₀.symm ▸ hlam₂).differentiableAt (by norm_num))
          (hψ_cd.differentiableAt (by norm_num)), hψ₀, htang₁, htang₂, zero_mul]
    · rw [iteratedDeriv_two_prodMk ht₁ hlam₁,
        show (fun s ↦ (t₂ s, lam₂ s)) ∘ ψ = fun s ↦ ((t₂ ∘ ψ) s, (lam₂ ∘ ψ) s) from rfl,
        iteratedDeriv_two_prodMk ht₂ψ hlam₂ψ]
      apply Prod.ext
      · change iteratedDeriv 2 t₁ s₁ = iteratedDeriv 2 (t₂ ∘ ψ) s₁
        rw [iteratedDeriv_comp_two (hψ₀.symm ▸ ht₂) hψ_cd, hψ₀, hψ_d1, hψ_d2]
        linarith [mul_div_cancel₀ (iteratedDeriv 2 t₁ s₁ - iteratedDeriv 2 t₂ s₂ * a ^ 2) ht₂']
      · change iteratedDeriv 2 lam₁ s₁ = iteratedDeriv 2 (lam₂ ∘ ψ) s₁
        rw [iteratedDeriv_comp_two (hψ₀.symm ▸ hlam₂) hψ_cd, hψ₀, hψ_d1, htang₂, zero_mul,
          add_zero]
        rw [leafTangencyCurvature_eq_iteratedDeriv, leafTangencyCurvature_eq_iteratedDeriv] at hcurv
        have hcurv' : iteratedDeriv 2 lam₁ s₁ * (2 * (deriv t₂ s₂) ^ 2) =
            iteratedDeriv 2 lam₂ s₂ * (2 * (deriv t₁ s₁) ^ 2) :=
          (div_eq_div_iff (by positivity) (by positivity)).mp hcurv
        dsimp only [a]
        field_simp [ht₂']
        linarith

/-- **2-jet preservation under leafwise translations (shears).** -/
theorem exists_hasMatchingTwoJetVia_leafShift {t₁ lam₁ t₂ lam₂ c : ℝ → ℝ} {s₁ s₂ : ℝ}
    (ht₁ : ContDiffAt ℝ 2 t₁ s₁) (hlam₁ : ContDiffAt ℝ 2 lam₁ s₁)
    (ht₂ : ContDiffAt ℝ 2 t₂ s₂) (hlam₂ : ContDiffAt ℝ 2 lam₂ s₂)
    (hc : ContDiffAt ℝ 2 c (lam₁ s₁))
    (ht_eq : t₁ s₁ + c (lam₁ s₁) = t₂ s₂) (hlam_eq : lam₁ s₁ = lam₂ s₂)
    (htang₁ : deriv lam₁ s₁ = 0) (htang₂ : deriv lam₂ s₂ = 0)
    (ht₁' : deriv t₁ s₁ ≠ 0) (ht₂' : deriv t₂ s₂ ≠ 0)
    (hcurv : leafTangencyCurvature t₁ lam₁ s₁ = leafTangencyCurvature t₂ lam₂ s₂) :
    ∃ ψ : ℝ → ℝ, HasMatchingTwoJetVia (fun s ↦ (t₁ s + c (lam₁ s), lam₁ s))
      (fun s ↦ (t₂ s, lam₂ s)) s₁ s₂ ψ := by
  have ht₁_shift : ContDiffAt ℝ 2 (fun s ↦ t₁ s + c (lam₁ s)) s₁ := ht₁.add (hc.comp s₁ hlam₁)
  have ht₁_shift' : deriv (fun s ↦ t₁ s + c (lam₁ s)) s₁ ≠ 0 := by
    rw [deriv_leafShift_eq (ht₁.differentiableAt (by norm_num))
      (hlam₁.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)) htang₁]
    exact ht₁'
  rw [exists_hasMatchingTwoJetVia_iff_leafTangencyCurvature_eq ht₁_shift hlam₁ ht₂ hlam₂
    ht_eq hlam_eq htang₁ htang₂ ht₁_shift' ht₂',
    leafTangencyCurvature_leafShift (ht₁.differentiableAt (by norm_num))
      (hlam₁.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)) htang₁]
  exact hcurv

end LeafTangencyTwoJet

/-! ### 4. Positive and negative witnesses -/

section Witnesses

/-- Positive witness: the planar shear `(α, p) ↦ (α + p, p)` is planar symplectic everywhere. -/
theorem isPlanarSymplecticAt_shear (r : ℝ × ℝ) :
    IsPlanarSymplecticAt (fun q : ℝ × ℝ ↦ (q.1 + q.2, q.2)) r := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.2, q.2)) L r :=
    (hasFDerivAt_fst.add hasFDerivAt_snd).prodMk hasFDerivAt_snd
  rw [isPlanarSymplecticAt_iff_det_eq_one]
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv, linearMap_det_prod]
  simp [L]

/-- Witness: for `f(α, p) = p`, `planarHamField Prod.snd r = (-1, 0)`. -/
theorem planarHamField_snd (r : ℝ × ℝ) : planarHamField Prod.snd r = (-1, 0) := by
  rw [planarHamField_of_hasFDerivAt (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := r))]
  simp

/-- Witness: along `s ↦ (s, p₀)` of `f(α, p) = p`, `leafFormDensity` equals `-1`. -/
theorem leafFormDensity_snd_horizontal (p₀ s : ℝ) :
    leafFormDensity Prod.snd (fun u : ℝ ↦ (u, p₀)) s = -1 := by
  have hd : deriv (fun u : ℝ ↦ (u, p₀)) s = (1, 0) :=
    (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s p₀)).deriv
  rw [leafFormDensity_apply, hd, planarHamField_snd]
  norm_num

/-- Negative witness: the dilation `(α, p) ↦ (2 * α, p)` is not planar symplectic at any point. -/
theorem not_isPlanarSymplecticAt_dilation (r : ℝ × ℝ) :
    ¬ IsPlanarSymplecticAt (fun q : ℝ × ℝ ↦ (2 * q.1, q.2)) r := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ (2 * q.1, q.2)) L r :=
    (hasFDerivAt_fst.const_mul 2).prodMk hasFDerivAt_snd
  rw [isPlanarSymplecticAt_iff_det_eq_one]
  rintro ⟨_, hdet⟩
  rw [hL.fderiv, linearMap_det_prod] at hdet
  simp [L] at hdet

/-- Positive witness: `s ↦ (s, s^2)` has `leafTangencyCurvature` equal to `1` at `0`. -/
theorem leafTangencyCurvature_parabola :
    leafTangencyCurvature id (fun s : ℝ ↦ s ^ 2) 0 = 1 := by
  have hd1 : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := funext fun s ↦ by simp
  have hd2 : deriv (fun s : ℝ ↦ 2 * s) 0 = 2 := by simp
  rw [leafTangencyCurvature_apply, hd1, hd2, deriv_id']
  norm_num

/-- Distinct-curvature witness: `s ↦ (s, 2 * s^2)` has `leafTangencyCurvature` equal to `2` at `0`.
-/
theorem leafTangencyCurvature_steepParabola :
    leafTangencyCurvature id (fun s : ℝ ↦ 2 * s ^ 2) 0 = 2 := by
  have hd1 : deriv (fun s : ℝ ↦ 2 * s ^ 2) = fun s ↦ 4 * s := funext fun s ↦ by
    have h := ((hasDerivAt_pow 2 s).const_mul 2).deriv
    convert h using 1; ring
  have hd2 : deriv (fun s : ℝ ↦ 4 * s) 0 = 4 := by simp
  rw [leafTangencyCurvature_apply, hd1, hd2, deriv_id']
  norm_num

/-- Positive 2-jet witness: `s ↦ (s + s^2, s^2)` and `s ↦ (s, s^2)` have matching 2-jets at `0`. -/
theorem exists_hasMatchingTwoJetVia_shearParabola :
    ∃ ψ : ℝ → ℝ,
      HasMatchingTwoJetVia (fun s : ℝ ↦ (s + s ^ 2, s ^ 2)) (fun s : ℝ ↦ (s, s ^ 2)) 0 0 ψ := by
  have hsq : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) 0 := contDiffAt_id.pow 2
  have htang : deriv (fun s : ℝ ↦ s ^ 2) 0 = 0 := by simp
  exact exists_hasMatchingTwoJetVia_leafShift (c := id)
    contDiffAt_id hsq contDiffAt_id hsq contDiffAt_id
    (by norm_num) rfl htang htang (by simp) (by simp) rfl

/-- Negative 2-jet witness: `s ↦ (s, s^2)` and `s ↦ (s, 2 * s^2)` do not have matching 2-jets at
`0`. -/
theorem not_exists_hasMatchingTwoJetVia_parabola_steepParabola :
    ¬ ∃ ψ : ℝ → ℝ,
      HasMatchingTwoJetVia (fun s : ℝ ↦ (s, s ^ 2)) (fun s : ℝ ↦ (s, 2 * s ^ 2)) 0 0 ψ := by
  have hsq : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) 0 := contDiffAt_id.pow 2
  have h2sq : ContDiffAt ℝ 2 (fun s : ℝ ↦ 2 * s ^ 2) 0 := contDiffAt_const.mul hsq
  have hiff := exists_hasMatchingTwoJetVia_iff_leafTangencyCurvature_eq
    (t₁ := id) (t₂ := id) contDiffAt_id hsq contDiffAt_id h2sq rfl (by norm_num)
    (by simp) (by simp) (by simp) (by simp)
  change ¬ ∃ ψ : ℝ → ℝ,
    HasMatchingTwoJetVia (fun s : ℝ ↦ (id s, s ^ 2)) (fun s : ℝ ↦ (id s, 2 * s ^ 2)) 0 0 ψ
  rw [hiff, leafTangencyCurvature_parabola, leafTangencyCurvature_steepParabola]
  norm_num

/-- Negative 2-jet witness: a discontinuous jump curve fails `HasMatchingTwoJetVia` at `0`,
ruling out totalized-derivative false positives. -/
theorem not_hasMatchingTwoJetVia_jump (γ₂ : ℝ → ℝ × ℝ) (s₂ : ℝ) (ψ : ℝ → ℝ) :
    ¬ HasMatchingTwoJetVia (fun s : ℝ ↦ if s = 0 then ((0 : ℝ), (0 : ℝ)) else (s, 100))
      γ₂ 0 s₂ ψ := by
  rintro ⟨hcd, _⟩
  have hcont : ContinuousAt (fun s : ℝ ↦ if s = 0 then ((0 : ℝ), (0 : ℝ)) else (s, 100)) 0 :=
    hcd.continuousAt
  have hsnd : ContinuousAt (fun s : ℝ ↦ if s = 0 then (0 : ℝ) else 100) 0 := by
    have hfun : (fun s : ℝ ↦ if s = 0 then (0 : ℝ) else 100) =
        Prod.snd ∘ (fun s : ℝ ↦ if s = 0 then ((0 : ℝ), (0 : ℝ)) else (s, 100)) := by
      funext s; simp only [Function.comp_apply]; split_ifs <;> rfl
    rw [hfun]
    exact continuousAt_snd.comp hcont
  have hlim : Filter.Tendsto (fun s : ℝ ↦ if s = 0 then (0 : ℝ) else (100 : ℝ))
      (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    simpa using hsnd.tendsto.mono_left nhdsWithin_le_nhds
  have h100 : Filter.Tendsto (fun s : ℝ ↦ if s = 0 then (0 : ℝ) else (100 : ℝ))
      (𝓝[≠] 0) (𝓝 (100 : ℝ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [Set.mem_compl_singleton_iff.mp hs])
  have heq : (0 : ℝ) = 100 := tendsto_nhds_unique hlim h100
  norm_num at heq

end Witnesses

end Dynamics

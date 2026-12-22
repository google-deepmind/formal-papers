/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CartanLocalization
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import PaperLib.Geometry.IndexTheory.CompactLinearization
import PaperLib.Geometry.IndexTheory.LocalizationStokes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Berline–Vergne Equivariant Localization and Duistermaat–Heckman Exact Stationary Phase

Formalizes Cartan-model equivariantly closed even forms, symplectic divided-power extensions,
infinitesimal isotropy linearizations and oriented rotation weights, the Atiyah–Bott–Berline–Vergne
equivariant localization theorem, Duistermaat–Heckman corollaries, and (under standard Lean axioms)
base-case and
hypothesis-sharpness witnesses.

## Main declarations

* Under standard Lean axioms, primitives: `TauCeti.IsEquivariantlyClosedEvenForm`,
  `TauCeti.constEvenForm`,
  `TauCeti.isEquivariantlyClosedEvenForm_constEvenForm`, `TauCeti.symplecticEquivPowForm`,
  `TauCeti.isEquivariantlyClosedEvenForm_symplecticEquivPowForm`,
  `TauCeti.isotropyInfinitesimalEndo`, `TauCeti.HasOrientedRotationWeights`.
* Main localization theorem: `TauCeti.berlineVergne_equivariant_localization`.
* Proved consequences: `TauCeti.berlineVergne_pfaffian_localization`,
  `TauCeti.berlineVergne_sum_inv_weights_eq_zero`,
  `TauCeti.berlineVergne_exists_zero_of_integralTopForm_ne_zero`,
  `TauCeti.duistermaatHeckman_subtop_eq_zero`, `TauCeti.duistermaatHeckman_moment_localization`,
  `TauCeti.duistermaatHeckman_symplecticVolume_localization`,
  `TauCeti.duistermaatHeckman_stationary_phase`,
  `TauCeti.duistermaatHeckman_momentMap_stationary_phase`.
* Unmarked witnesses under standard Lean axioms:
  `TauCeti.duistermaatHeckman_baseCase_sphere_two_integral`,
  `TauCeti.duistermaatHeckman_baseCase_sphere_two_volume`,
  `TauCeti.isEquivariantlyClosedEvenForm_sphere_two_height`,
  `TauCeti.hasOrientedRotationWeights_circle_complex_zero`,
  `TauCeti.duistermaatHeckman_baseCase_sphere_two_prod`,
  `TauCeti.berlineVergne_sharpness_noncompact_complex`,
  `TauCeti.berlineVergne_sharpness_not_equivariantly_closed_sphere_two`.
-/

public section
open Filter Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Equivariantly closed even differential forms and divided-power extensions -/
section EquivariantEvenForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
/-- An even smooth differential form $\eta = \sum_{k=0}^m \eta_{2k}$ on `M` is
**equivariantly closed** for `V` when $d \eta_{2k} = \iota_V \eta_{2k+2}$ for all $0 \le k < m$. -/
@[expose]
def IsEquivariantlyClosedEvenForm (V : ∀ x : M, TangentSpace I x) {m : ℕ}
    (η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)) : Prop :=
  ∀ k : Fin m, mextDeriv (η k.castSucc).val = RoughForm.interior V (η k.succ).val

/-- Definitional unfolding of `TauCeti.IsEquivariantlyClosedEvenForm`. -/
theorem isEquivariantlyClosedEvenForm_def (V : ∀ x : M, TangentSpace I x) {m : ℕ}
    (η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)) :
    IsEquivariantlyClosedEvenForm I V η =
      ∀ k : Fin m, mextDeriv (η k.castSucc).val = RoughForm.interior V (η k.succ).val := rfl

@[grind =] theorem isEquivariantlyClosedEvenForm_iff (V : ∀ x : M, TangentSpace I x) {m : ℕ}
    (η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)) :
    IsEquivariantlyClosedEvenForm I V η ↔
      ∀ k : Fin m, mextDeriv (η k.castSucc).val = RoughForm.interior V (η k.succ).val := Iff.rfl

/-- The zero even form is equivariantly closed for every vector field. -/
theorem isEquivariantlyClosedEvenForm_zero (V : ∀ x : M, TangentSpace I x) (m : ℕ) :
    IsEquivariantlyClosedEvenForm I V (0 : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)) :=
  fun _ ↦ by simp [mextDeriv_zero]

section Closure
variable {I}
/-- Scalar multiples of an equivariantly closed even form remain equivariantly closed. -/
theorem IsEquivariantlyClosedEvenForm.smul {V : ∀ x : M, TangentSpace I x} {m : ℕ}
    {η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)}
    (hη : IsEquivariantlyClosedEvenForm I V η) (c : ℝ) :
    IsEquivariantlyClosedEvenForm I V (c • η) := fun k ↦ by
  change mextDeriv (c • (η k.castSucc).val) = RoughForm.interior V (c • (η k.succ).val)
  rw [mextDeriv_smul, RoughForm.interior_smul, hη k]

/-- Negation preserves equivariantly closed even forms. -/
theorem IsEquivariantlyClosedEvenForm.neg {V : ∀ x : M, TangentSpace I x} {m : ℕ}
    {η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)}
    (hη : IsEquivariantlyClosedEvenForm I V η) : IsEquivariantlyClosedEvenForm I V (-η) := by
  simpa only [neg_one_smul] using hη.smul (-1 : ℝ)

/-- The sum of two equivariantly closed even forms is equivariantly closed. -/
theorem IsEquivariantlyClosedEvenForm.add {V : ∀ x : M, TangentSpace I x} {m : ℕ}
    {η₁ η₂ : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)}
    (h₁ : IsEquivariantlyClosedEvenForm I V η₁) (h₂ : IsEquivariantlyClosedEvenForm I V η₂) :
    IsEquivariantlyClosedEvenForm I V (η₁ + η₂) := fun k ↦ funext fun x ↦ by
  change mextDeriv ((η₁ k.castSucc).val + (η₂ k.castSucc).val) x =
    RoughForm.interior V ((η₁ k.succ).val + (η₂ k.succ).val) x
  rw [mextDeriv_add
      (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _
        ((η₁ k.castSucc).mdifferentiableAt x))
      (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _
        ((η₂ k.castSucc).mdifferentiableAt x)),
    RoughForm.interior_add, Pi.add_apply, h₁ k, h₂ k]

/-- Finite sums of equivariantly closed even forms are equivariantly closed. -/
theorem IsEquivariantlyClosedEvenForm.sum {ι : Type*} {V : ∀ x : M, TangentSpace I x} {m : ℕ}
    (s : Finset ι) (η : ι → (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val))
    (hη : ∀ i ∈ s, IsEquivariantlyClosedEvenForm I V (η i)) :
    IsEquivariantlyClosedEvenForm I V (∑ i ∈ s, η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEquivariantlyClosedEvenForm_zero I V m
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hη a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hη b (Finset.mem_insert_of_mem hb))
end Closure
end EquivariantEvenForms

section ConstEvenForm
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
/-- The **constant $0$-form equivariant extension** of `c`: degree $0$ is `c`, higher degrees
vanish. -/
@[expose]
noncomputable def constEvenForm (m : ℕ) (c : ℝ) :
    (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val) :=
  Fin.cases (SmoothForm.ofFunction (⟨fun _ ↦ c, contMDiff_const⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯))
    (fun _ ↦ 0)

/-- Definitional unfolding of `TauCeti.constEvenForm`. -/
theorem constEvenForm_def (m : ℕ) (c : ℝ) :
    constEvenForm I M m c = Fin.cases
      (SmoothForm.ofFunction (⟨fun _ ↦ c, contMDiff_const⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯))
      (fun _ ↦ 0) := rfl

@[simp, grind =] theorem constEvenForm_zero (m : ℕ) (c : ℝ) : constEvenForm I M m c 0 =
    SmoothForm.ofFunction (⟨fun _ ↦ c, contMDiff_const⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) := rfl

@[simp, grind =] theorem constEvenForm_succ {m : ℕ} (c : ℝ) (k : Fin m) :
    constEvenForm I M m c k.succ = 0 := rfl
variable {M}
theorem constEvenForm_zero_apply (m : ℕ) (c : ℝ) (x : M)
    (v : Fin (2 * (0 : Fin (m + 1)).val) → TangentSpace I x) :
    (constEvenForm I M m c 0).val x v = c := by
  let f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩
  change (SmoothForm.ofFunction f : RoughForm I M ℝ 0) x v = c
  rw [SmoothForm.coe_ofFunction f]
  exact RoughForm.ofFunction_apply (I := I) f x (v : Fin 0 → TangentSpace I x)

/-- Every constant $0$-form equivariant extension is equivariantly closed for every vector field. -/
theorem isEquivariantlyClosedEvenForm_constEvenForm (V : ∀ x : M, TangentSpace I x)
    (m : ℕ) (c : ℝ) : IsEquivariantlyClosedEvenForm I V (constEvenForm I M m c) := by
  intro k; rw [constEvenForm_succ, Submodule.coe_zero, RoughForm.interior_zero]
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    refine Fin.cases ?_ (fun _ ↦ mextDeriv_zero) k
    let f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩
    change mextDeriv (SmoothForm.ofFunction f : RoughForm I M ℝ 0) = 0
    rw [SmoothForm.coe_ofFunction f]; funext x; ext v
    simp [mextDeriv_ofFunction, f, mvfderiv_const]
end ConstEvenForm

section SymplecticEquivPow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The **symplectic divided-power equivariant form** for `σ`, `h`, `m`, and total weight `N`:
component $2k$ is $\frac{1}{(N-k)! k!} h^{N-k} \sigma^{\wedge k}$ for $k \le N$, else $0$. -/
@[expose]
noncomputable def symplecticEquivPowForm (σ : SmoothTwoForm I M) (h : C^∞⟮I, M; ℝ⟯)
    (m N : ℕ) : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val) := fun k ↦
  if k.val ≤ N then (((N - k.val).factorial * k.val.factorial : ℝ)⁻¹) •
    SmoothForm.funSMulₗ (h ^ (N - k.val)) (SmoothForm.wedgePow σ k.val)
  else 0

/-- Definitional unfolding of `TauCeti.symplecticEquivPowForm`. -/
theorem symplecticEquivPowForm_def (σ : SmoothTwoForm I M) (h : C^∞⟮I, M; ℝ⟯) (m N : ℕ)
    (k : Fin (m + 1)) :
    symplecticEquivPowForm σ h m N k =
      if k.val ≤ N then (((N - k.val).factorial * k.val.factorial : ℝ)⁻¹) •
        SmoothForm.funSMulₗ (h ^ (N - k.val)) (SmoothForm.wedgePow σ k.val)
      else 0 := rfl

theorem symplecticEquivPowForm_zero_apply (σ : SmoothTwoForm I M)
    (h : C^∞⟮I, M; ℝ⟯) (m N : ℕ) (p : M) :
    (symplecticEquivPowForm σ h m N 0).val p 0 = (h p) ^ N / (N.factorial : ℝ) := by
  let f : SmoothForm I M ℝ 0 := (((N - 0).factorial * (0 : ℕ).factorial : ℝ)⁻¹) •
    SmoothForm.funSMulₗ (h ^ (N - 0)) (SmoothForm.wedgePow σ 0)
  have hf : (symplecticEquivPowForm σ h m N 0).val p 0 = f.val p 0 :=
    congrArg (fun (η : SmoothForm I M ℝ 0) ↦ η.val p 0) (ite_eq_left (Nat.zero_le N))
  rw [hf]; simp [f, SmoothForm.coe_funSMulₗ, SmoothForm.wedgePow_apply, div_eq_inv_mul]

@[simp, grind =] theorem symplecticEquivPowForm_last_of_lt (σ : SmoothTwoForm I M)
    (h : C^∞⟮I, M; ℝ⟯) {m N : ℕ} (hN : N < m) :
    symplecticEquivPowForm σ h m N (Fin.last m) = 0 := by
  simp [symplecticEquivPowForm_def, not_le.mpr hN]

@[simp, grind =] theorem symplecticEquivPowForm_last_add (σ : SmoothTwoForm I M)
    (h : C^∞⟮I, M; ℝ⟯) (m q : ℕ) :
    symplecticEquivPowForm σ h m (m + q) (Fin.last m) =
      ((q.factorial : ℝ)⁻¹) • SmoothForm.funSMulₗ (h ^ q) (σ.volumeForm m) := by
  apply Subtype.ext; funext x; ext v
  rw [symplecticEquivPowForm_def, ite_eq_left (by simp : (Fin.last m).val ≤ m + q)]
  simp only [Submodule.coe_smul, Pi.smul_apply, SmoothForm.coe_funSMulₗ,
    smul_apply, SmoothTwoForm.volumeForm_apply, SmoothForm.wedgePow_apply,
    Fin.val_last, Nat.add_sub_cancel_left, smul_eq_mul, mul_inv_rev]; ring

private lemma mextDeriv_wedgePow_eq_zero {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) :
    ∀ k : ℕ, mextDeriv (SmoothForm.wedgePow σ k).val = 0
  | 0 => by
    rw [show (SmoothForm.wedgePow σ 0).val = RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ)) from
      funext fun x ↦ by ext v; simp [SmoothForm.wedgePow_apply, RoughForm.ofFunction_apply]]
    funext x; ext v; simp [mextDeriv_ofFunction, mvfderiv_const]
  | k + 1 => by
    funext x; ext v
    rw [SmoothForm.wedgePow_succ, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply,
      mextDeriv_wedgePow_eq_zero hσ k, (SmoothForm.isClosed_def σ).mp hσ,
      RoughForm.wedge_zero_left, RoughForm.wedge_zero_right]; simp

/-- **Under standard Lean axioms, equivariant closedness of the symplectic divided-power form**:
if $\sigma$ is
closed and $\iota_V \sigma = dh$, then `symplecticEquivPowForm σ h m N` is equivariantly closed
for `V`. -/
theorem isEquivariantlyClosedEvenForm_symplecticEquivPowForm {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {h : C^∞⟮I, M; ℝ⟯} {V : ∀ x : M, TangentSpace I x}
    (hV : σ.IsHamiltonianVectorField h V) (m N : ℕ) :
    IsEquivariantlyClosedEvenForm I V (symplecticEquivPowForm σ h m N) := by
  intro k
  have hintσ := SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp hV
  by_cases hk : k.val + 1 ≤ N
  · have hk0 : k.val ≤ N := Nat.le_of_succ_le hk
    set d := N - (k.val + 1) with hd_def; have hNk : N - k.val = d + 1 := by omega
    funext x; ext v
    simp only [symplecticEquivPowForm_def, Fin.val_castSucc, Fin.val_succ, hk0, hk, ↓reduceIte,
      Submodule.coe_smul, SmoothForm.coe_funSMulₗ, mextDeriv_smul, RoughForm.interior_smul,
      Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [mextDeriv_fun_smul ((h ^ (N - k.val)).contMDiff.mdifferentiableAt (by simp))
      ((SmoothForm.wedgePow σ k.val).mdifferentiableAt x), mextDeriv_wedgePow_eq_zero hσ k.val,
      Pi.zero_apply, FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero]
    have hpow : mextDeriv (RoughForm.ofFunction I (fun y : M ↦ (h ^ (N - k.val)) y)) x =
        ((d + 1 : ℕ) * (h x) ^ d) • mextDeriv (RoughForm.ofFunction I h) x := by
      rw [show (fun y : M ↦ (h ^ (N - k.val)) y) = fun y : M ↦ (h y) ^ (d + 1) from
        funext fun y ↦ by simp [hNk]]
      simpa only [Nat.add_sub_cancel] using mextDeriv_ofFunction_comp_of_hasDerivAt (I := I)
        (f := h) (g := fun t : ℝ ↦ t ^ (d + 1)) (h.contMDiff.mdifferentiableAt (by simp))
        (hasDerivAt_pow (d + 1) (h x))
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hpow,
      ContinuousAlternatingMap.pairedWedge_smul_left, smul_apply,
      smul_eq_mul, RoughForm.interior_smul_pointwise]
    dsimp only; rw [smul_apply, RoughForm.interior_apply]
    simp only [SmoothForm.wedgePow_apply]; rw [ContinuousAlternatingMap.wedgePow_succ_apply_vecCons]
    rw [show ContinuousAlternatingMap.curryLeftTopological (n := 1) (σ.val x) (V x) =
        mextDeriv (RoughForm.ofFunction I h) x from by
      ext w; rw [← hintσ, RoughForm.interior_apply,
        ContinuousAlternatingMap.curryLeftTopological_apply_apply]]
    simp only [ContMDiffMap.coe_pow, Pi.pow_apply, smul_eq_mul, ← hd_def, hNk,
      Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_add_one_ne_zero d, Nat.cast_add_one_ne_zero k.val]; push_cast; ring
  · conv_rhs => rw [symplecticEquivPowForm_def, ite_eq_right (by simpa [Fin.val_succ] using hk)]
    rw [Submodule.coe_zero, RoughForm.interior_zero]
    by_cases hk0 : (k.castSucc : Fin (m + 1)).val ≤ N
    · have heqN : N - (k.castSucc : Fin (m + 1)).val = 0 := by
        simp only [Fin.val_castSucc] at hk0 ⊢; omega
      rw [symplecticEquivPowForm_def, ite_eq_left hk0, heqN, pow_zero, Submodule.coe_smul,
        SmoothForm.coe_funSMulₗ, mextDeriv_smul,
        show (fun x : M ↦ (1 : C^∞⟮I, M; ℝ⟯) x • (SmoothForm.wedgePow σ k.castSucc.val).val x) =
          (SmoothForm.wedgePow σ k.castSucc.val).val from funext fun x ↦ by simp,
        mextDeriv_wedgePow_eq_zero hσ _, smul_zero]
    · rw [symplecticEquivPowForm_def, ite_eq_right hk0, Submodule.coe_zero, mextDeriv_zero]
end SymplecticEquivPow

/-! ### 2. Infinitesimal isotropy linearization and oriented rotation weights -/
section IsotropyWeights
variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G] [T2Space G] [BoundarylessManifold IG G]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
/-- The **infinitesimal isotropy endomorphism** $L_p(X) = \left.\frac{d}{dt}\right|_{t=0}
d(\exp(t X)\cdot)_p \in \mathrm{End}(T_p M)$ of $X \in \mathfrak{g}$ at $p \in M$. -/
@[expose]
noncomputable def isotropyInfinitesimalEndo (X : GroupLieAlgebra IG G) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  deriv (fun t : ℝ ↦
    (mfderiv I I (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p : E →L[ℝ] E)) 0

/-- Definitional unfolding of `TauCeti.isotropyInfinitesimalEndo`. -/
theorem isotropyInfinitesimalEndo_def (X : GroupLieAlgebra IG G) (p : M) :
    isotropyInfinitesimalEndo IG I X p = deriv (fun t : ℝ ↦
      (mfderiv I I (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p :
        E →L[ℝ] E)) 0 := rfl

/-- Homogeneous scaling of the infinitesimal isotropy endomorphism: $L_p(c X) = c \cdot L_p(X)$. -/
theorem isotropyInfinitesimalEndo_smul (c : ℝ) (X : GroupLieAlgebra IG G) (p : M) :
    isotropyInfinitesimalEndo IG I (c • X) p = c • isotropyInfinitesimalEndo IG I X p := by
  let F : ℝ → (E →L[ℝ] E) :=
    fun t ↦ mfderiv I I (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p
  change deriv (fun t : ℝ ↦ (mfderiv I I
      (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • (c • X)) • y) p : E →L[ℝ] E)) 0 =
    c • deriv F 0
  rw [show (fun t : ℝ ↦ (mfderiv I I
      (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • (c • X)) • y) p : E →L[ℝ] E)) =
      fun t ↦ F (c * t) from funext fun t ↦ by
    dsimp only [F]; congr 2; funext y; rw [smul_smul, mul_comm]]
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, zero_smul]; exact deriv_const 0 (F 0)
  · by_cases hd : DifferentiableAt ℝ F 0
    · exact ((by simpa only [mul_zero] using hd.hasDerivAt : HasDerivAt F (deriv F 0) (c * 0))
        |>.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c)).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ F (c * t)) 0 := fun hdiff ↦ hd <| by
        rw [← show ((fun t : ℝ ↦ F (c * t)) ∘ fun t : ℝ ↦ c⁻¹ * t) = F from
          funext fun t ↦ by simp [mul_inv_cancel_left₀ hc]]
        exact (by simpa only [mul_zero] using hdiff : DifferentiableAt ℝ _ (c⁻¹ * 0)).comp (0 : ℝ)
          (differentiableAt_id.const_mul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, smul_zero]

section FiniteDimWeights
variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
/-- A zero $p \in M$ of $X_M$ **has oriented rotation weights** `w : Fin m → ℝ` for `o` when
$-L_p(X)$ has matrix `TauCeti.rotationSkewMatrix w` in an `o`-positively oriented basis of
$T_p M$. -/
@[expose]
def HasOrientedRotationWeights {m : ℕ} (o : Manifold.Orientation I M (Fin (2 * m)))
    (X : GroupLieAlgebra IG G) (p : M) (w : Fin m → ℝ) : Prop :=
  fundamentalVectorField I X p = 0 ∧
    ∃ b : Module.Basis (Fin (2 * m)) ℝ (TangentSpace I p), b.orientation = o.orientationAt p ∧
      LinearMap.toMatrix b b (-(isotropyInfinitesimalEndo IG I X p).toLinearMap) =
        rotationSkewMatrix w

/-- Definitional unfolding of `TauCeti.HasOrientedRotationWeights`. -/
theorem hasOrientedRotationWeights_def {m : ℕ} (o : Manifold.Orientation I M (Fin (2 * m)))
    (X : GroupLieAlgebra IG G) (p : M) (w : Fin m → ℝ) :
    HasOrientedRotationWeights IG I o X p w = (fundamentalVectorField I X p = 0 ∧
      ∃ b : Module.Basis (Fin (2 * m)) ℝ (TangentSpace I p), b.orientation = o.orientationAt p ∧
        LinearMap.toMatrix b b (-(isotropyInfinitesimalEndo IG I X p).toLinearMap) =
          rotationSkewMatrix w) := rfl

@[grind =] theorem hasOrientedRotationWeights_iff {m : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * m))) (X : GroupLieAlgebra IG G) (p : M)
    (w : Fin m → ℝ) :
    HasOrientedRotationWeights IG I o X p w ↔ fundamentalVectorField I X p = 0 ∧
      ∃ b : Module.Basis (Fin (2 * m)) ℝ (TangentSpace I p), b.orientation = o.orientationAt p ∧
        LinearMap.toMatrix b b (-(isotropyInfinitesimalEndo IG I X p).toLinearMap) =
          rotationSkewMatrix w := Iff.rfl

private lemma rotationSkewMatrix_smul {R : Type*} [Ring R] (c : R) :
    ∀ {m : ℕ} (w : Fin m → R), rotationSkewMatrix (c • w) = c • rotationSkewMatrix w
  | 0, _ => by simp
  | m + 1, w => by
    rw [rotationSkewMatrix_def, rotationSkewMatrix_def]; ext i j
    have hblk : rotationSkewBlock (c * w 0) = c • rotationSkewBlock (w 0) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [mul_neg]
    have htail : (fun j : Fin m ↦ (c • w) j.succ) = c • fun j : Fin m ↦ w j.succ := rfl
    rw [Pi.smul_apply, smul_eq_mul, hblk, htail, rotationSkewMatrix_smul c]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.blockDiagEven_apply]; split_ifs <;> simp

/-- Scaling the Lie algebra element scales the oriented rotation weights by the same scalar. -/
theorem HasOrientedRotationWeights.smul {m : ℕ} {o : Manifold.Orientation I M (Fin (2 * m))}
    {X : GroupLieAlgebra IG G} {p : M} {w : Fin m → ℝ}
    (hw : HasOrientedRotationWeights IG I o X p w) (c : ℝ) :
    HasOrientedRotationWeights IG I o (c • X) p (c • w) := by
  refine ⟨by rw [fundamentalVectorField_smul, Pi.smul_apply, hw.1, smul_zero], ?_⟩
  obtain ⟨b, hbo, hmat⟩ := hw.2
  exact ⟨b, hbo, by rw [isotropyInfinitesimalEndo_smul, ContinuousLinearMap.toLinearMap_smul,
    ← smul_neg, map_smul, hmat, rotationSkewMatrix_smul]⟩
end FiniteDimWeights
end IsotropyWeights

/-! ### 3. Canonical Berline–Vergne–Atiyah–Bott Equivariant Localization Pillar -/
/-- **Atiyah–Bott–Berline–Vergne equivariant localization theorem.** Let a compact Hausdorff Lie
group `G` act smoothly on a closed oriented `2m`-manifold `(M, o)`, and let $X \in \mathfrak{g}$
have nondegenerate oriented rotation weights `w p : Fin m → ℝ` (`∀ j, w p j ≠ 0`) at every zero $p$
of $X_M$. Then $\{p \in M \mid X_M(p) = 0\}$ is finite, and for every finite set `s` equal to this
zero locus and every equivariantly closed even form $\eta$ for $X_M$,
$\int_M \eta_{2m} = \sum_{p \in s} (2\pi)^m \eta_0(p) / \prod_{j=0}^{m-1} w_j(p)$.
References: Berline & Vergne (1982), *C. R. Acad. Sci. Paris* 295, 539–541; Atiyah & Bott (1984),
*Topology* 23(1), 1–28, Theorem 3.8. -/
theorem berlineVergne_equivariant_localization
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [LieGroup IG ∞ G] [CompactSpace G] [T2Space G] [BoundarylessManifold IG G]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [MulAction G M]
    [ContMDiffSMul IG I ∞ G M] {m : ℕ} (o : Manifold.Orientation I M (Fin (2 * m)))
    (X : GroupLieAlgebra IG G) (w : M → Fin m → ℝ)
    (hw : ∀ p : M, fundamentalVectorField I X p = 0 → HasOrientedRotationWeights IG I o X p (w p))
    (hnd : ∀ p : M, fundamentalVectorField I X p = 0 → ∀ j : Fin m, w p j ≠ 0) :
    Set.Finite {p : M | fundamentalVectorField I X p = 0} ∧
      ∀ (s : Finset M), (∀ p, p ∈ s ↔ fundamentalVectorField I X p = 0) →
        ∀ (η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val)),
          IsEquivariantlyClosedEvenForm I (fundamentalVectorField I X) η →
          integralTopForm o (η (Fin.last m)).val =
            ∑ p ∈ s, (2 * Real.pi) ^ m * ((η 0).val p 0) / ∏ j : Fin m, w p j := by
  cases m with
  | zero =>
    have hzero : ∀ (o0 : Manifold.Orientation I M (Fin 0))
        (hw0 : ∀ p : M, fundamentalVectorField I X p = 0 →
          ∃ b : Module.Basis (Fin 0) ℝ E, b.orientation = o0.orientationAt p),
        Set.Finite {p : M | fundamentalVectorField I X p = 0} ∧
          ∀ (s : Finset M), (∀ p, p ∈ s ↔ fundamentalVectorField I X p = 0) →
            ∀ (η : (k : Fin 1) → SmoothForm I M ℝ (2 * k.val)),
              IsEquivariantlyClosedEvenForm I (fundamentalVectorField I X) η →
              integralTopForm o0 (η (Fin.last 0)).val =
                ∑ p ∈ s, (2 * Real.pi) ^ 0 * ((η 0).val p 0) / ∏ j : Fin 0, w p j := by
      intro o0 hw0
      have hfr0 : Module.finrank ℝ E = 0 := by simpa using o0.card_eq.symm
      have : Subsingleton E := Module.finrank_zero_iff.mp hfr0
      have : Subsingleton H := I.injective.subsingleton
      have hsrc : ∀ x : M, (extChartAt I x).source = {x} := by
        intro x
        ext y
        simp only [mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun h ↦ by subst h; exact mem_extChartAt_source (I := I) y⟩
        have hyc : y ∈ (chartAt H x).source := by simpa only [extChartAt_source] using hy
        exact (chartAt H x).injOn hyc (mem_chart_source H x) (Subsingleton.elim _ _)
      have : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
        rw [← hsrc x]; exact isOpen_extChartAt_source x
      have hfin : Set.Finite (Set.univ : Set M) := isCompact_univ.finite_of_discrete
      refine ⟨hfin.subset (subset_univ _), fun s hs η _ ↦ ?_⟩
      classical
      let : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      let δ : M → RoughForm I M ℝ 0 := fun p ↦
        RoughForm.ofFunction I (fun y ↦ if y = p then (η 0).val p 0 else 0)
      have hδ_supp : ∀ p : M, (_root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (δ p)) ⊆ {p} := by
        intro p
        refine closure_minimal (fun y hy ↦ ?_) isClosed_singleton
        by_contra hne
        have hne' : y ≠ p := by simpa only [mem_singleton_iff] using hne
        apply hy; ext v; simp [δ, RoughForm.ofFunction_apply, hne']; rfl
      have hδ_cpt : ∀ p : M,
          IsCompact (_root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (δ p)) := fun p ↦
        isCompact_singleton.of_isClosed_subset (_root_.isClosed_tsupport _) (hδ_supp p)
      have hδ_sm : ∀ p : M, IsSmoothForm I 0 (δ p) := fun p ↦
        isSmoothForm_ofFunction_iff.mpr (contMDiff_zero_iff.mpr continuous_of_discreteTopology)
      have hmem_s : ∀ y : M, y ∈ s := fun y ↦ (hs y).mpr (Subsingleton.elim (α := E) _ _)
      have hδ_int : ∀ p ∈ s, IntegrableTopForm (δ p) := fun p hp ↦ by
        obtain ⟨b, _⟩ := hw0 p ((hs p).mp hp)
        exact (hδ_sm p).integrableTopForm (hδ_cpt p) b
      have hsum_eq : (η (Fin.last 0)).val = ∑ p ∈ s, δ p := by
        ext y v
        have hv : v = 0 := by funext i; exact Fin.elim0 (Fin.cast (by simp) i)
        subst hv
        rw [Finset.sum_apply, sum_apply]
        have hrhs : ∑ i ∈ s, (δ i y) (0 : Fin 0 → TangentSpace I y) = (η 0).val y 0 := by
          simp [δ, RoughForm.ofFunction_apply, Finset.sum_ite_eq, hmem_s y]
        exact hrhs.symm
      rw [hsum_eq, integralTopForm_sum o0 δ s hδ_int]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨b, hb_or⟩ := hw0 p ((hs p).mp hp)
      obtain ⟨l, rfl⟩ := o0.exists_lift
      have htgt : ∀ y : E, y ∈ (extChartAt I p).target := fun y ↦ by
        have h := mem_extChartAt_target (I := I) p
        rwa [Subsingleton.elim (extChartAt I p p) y] at h
      have hsym : ∀ y : E, (extChartAt I p).symm y = p := fun y ↦ by
        have h := (extChartAt I p).map_target (htgt y)
        rwa [hsrc p, mem_singleton_iff] at h
      have hcoef : ∀ y : E, (δ p).signedInChartAt b p (fun z ↦ l.signAt p z) y =
          (l.signAt p p : ℝ) * (η 0).val p 0 := fun y ↦ by
        rw [RoughForm.signedInChartAt_apply, dite_eq_left (htgt y), RoughForm.inChartAt_ofFunction]
        simp only [hsym, ite_true, ContinuousAlternatingMap.constOfIsEmpty_apply]
      have hsign : ((_root_.Orientation.signBasis l.modelOrientation b : ℤ) : ℝ) *
          ((l.signAt p p : ℤ) : ℝ) = 1 := by
        have h1 : _root_.Orientation.signBasis ((Manifold.Orientation.mk l).orientationAt p) b =
            1 :=
          (congrArg (fun o' : _root_.Orientation ℝ E (Fin 0) ↦
            _root_.Orientation.signBasis o' b) hb_or.symm).trans
            (Orientation.signBasis_orientation b)
        rw [← Int.cast_mul, ← Units.val_mul,
          ← Manifold.OrientationLift.signBasis_orientationAt,
          ← Manifold.Orientation.orientationAt_mk]
        exact (congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) h1).trans (by simp)
      rw [integralTopForm_eq_chartIntegral l (δ p) (hδ_int p hp) p
          (by simpa only [hsrc p] using hδ_supp p),
        l.chartIntegral_eq_integral (δ p) b p]
      simp_rw [hcoef]
      rw [integral_const, measureReal_def, Module.Basis.addHaar_eq_dirac,
        Measure.dirac_apply_of_mem (mem_univ 0),
        ENNReal.toReal_one, one_smul, ← mul_assoc, hsign, one_mul]
      simp
    exact hzero o fun p hp ↦ let ⟨b, hb, _⟩ := (hw p hp).2; ⟨b, hb⟩
  | succ m' =>
    have hw' : ∀ p : M, fundamentalVectorField I X p = 0 →
        ∃ b : Module.Basis (Fin (2 * (m' + 1))) ℝ E, b.orientation = o.orientationAt p ∧
          LinearMap.toMatrix b b (-((deriv (fun t : ℝ ↦
            (mfderiv I I (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p :
              E →L[ℝ] E)) 0 : E →L[ℝ] E)).toLinearMap) = rotationSkewMatrix (w p) :=
      fun p hp ↦ (hw p hp).2
    refine ⟨finite_zeroSet_fundamentalVectorField IG I o X w hw' hnd, fun s hs η hη ↦ ?_⟩
    let b : ∀ p ∈ s, Module.Basis (Fin (2 * (m' + 1))) ℝ E :=
      fun p hp ↦ Classical.choose (hw' p ((hs p).mp hp))
    have hb_spec : ∀ p (hp : p ∈ s), (b p hp).orientation = o.orientationAt p ∧
        LinearMap.toMatrix (b p hp) (b p hp) (-((deriv (fun t : ℝ ↦
          (mfderiv I I (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p :
            E →L[ℝ] E)) 0 : E →L[ℝ] E)).toLinearMap) = rotationSkewMatrix (w p) :=
      fun p hp ↦ Classical.choose_spec (hw' p ((hs p).mp hp))
    exact berlineVergne_equivariant_localization_succ IG I o X w s hs b
      (fun p hp ↦ (hb_spec p hp).1) (fun p hp ↦ (hb_spec p hp).2)
      (fun p hp ↦ hnd p ((hs p).mp hp)) η hη

/-! ### 4. Proved Consequences and Duistermaat–Heckman Suite -/
section HelperLemmas
private lemma hasSum_exp_div (x : ℝ) :
    HasSum (fun q : ℕ ↦ x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma contMDiffMap_sum_apply {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (s : Finset ι) (f : ι → C^∞⟮I, M; ℝ⟯) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg _ ih

private lemma abs_exp_sub_sum_range_le {x C : ℝ} (hC : |x| ≤ C) (R : ℕ) :
    |Real.exp x - ∑ q ∈ Finset.range R, x ^ q / (q.factorial : ℝ)| ≤
      Real.exp C - ∑ q ∈ Finset.range R, C ^ q / (q.factorial : ℝ) := by
  have htx := (hasSum_nat_add_iff' R).mpr (hasSum_exp_div x)
  have htC := (hasSum_nat_add_iff' R).mpr (hasSum_exp_div C)
  have hterm (q : ℕ) :
      ‖x ^ (q + R) / ((q + R).factorial : ℝ)‖ ≤ C ^ (q + R) / ((q + R).factorial : ℝ) := by
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hC _) (Nat.cast_nonneg _)
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm htC.summable
  rw [← htx.tsum_eq, ← htC.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hterm htC.summable)

private lemma integralTopForm_funSMul_add_smul {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (η : SmoothForm I M ℝ m) (f g : C^∞⟮I, M; ℝ⟯) (c : ℝ) :
    integralTopForm o (SmoothForm.funSMulₗ (f + c • g) η).val =
      integralTopForm o (SmoothForm.funSMulₗ f η).val +
        c * integralTopForm o (SmoothForm.funSMulₗ g η).val := by
  rw [show (SmoothForm.funSMulₗ (f + c • g) η).val =
      (SmoothForm.funSMulₗ f η).val + c • (SmoothForm.funSMulₗ g η).val from funext fun x ↦ by
      ext v; simp only [SmoothForm.coe_funSMulₗ, smul_apply, Pi.add_apply,
        add_apply, Pi.smul_apply]
      change (f x + c * g x) * _ = f x * _ + c * (g x * _); ring,
    integralTopForm_add_of_compactSpace o ((SmoothForm.funSMulₗ f η).isSmoothForm.of_le bot_le)
      ((SmoothForm.funSMulₗ g η).isSmoothForm.of_le bot_le |>.smul c), integralTopForm_smul]

private lemma abs_integralTopForm_funSMul_volumeForm_le {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {m : ℕ}
    [NeZero (2 * m)] (hdim : Module.finrank ℝ E = 2 * m) {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (f : C^∞⟮I, M; ℝ⟯) {ε : ℝ} (hf : ∀ x : M, |f x| ≤ ε) :
    |integralTopForm (hσ.volumeOrientation hdim) (SmoothForm.funSMulₗ f (σ.volumeForm m)).val| ≤
      ε * integralTopForm (hσ.volumeOrientation hdim) (σ.volumeForm m).val := by
  let o := hσ.volumeOrientation hdim
  let cε : C^∞⟮I, M; ℝ⟯ := ⟨fun _ ↦ ε, contMDiff_const⟩
  have hcε : (SmoothForm.funSMulₗ cε (σ.volumeForm m)).val = ε • (σ.volumeForm m).val :=
    funext fun x ↦ by rw [SmoothForm.coe_funSMulₗ]; rfl
  have hpos (g : C^∞⟮I, M; ℝ⟯) (hg : ∀ x : M, 0 ≤ g x) :
      0 ≤ integralTopForm o (SmoothForm.funSMulₗ g (σ.volumeForm m)).val :=
    integralTopForm_nonneg o fun x c hc ↦ by
      rw [SmoothForm.coe_funSMulₗ, smul_apply, smul_eq_mul]
      exact mul_nonneg (hg x)
        ((hσ.orientation_eq_orientationAt_volumeOrientation_iff hdim c).mp hc).le
  have h1 := hpos (cε + (-1 : ℝ) • f) fun x ↦ by
    change 0 ≤ ε + (-1) * f x; linarith [le_of_abs_le (hf x)]
  have h2 := hpos (cε + (1 : ℝ) • f) fun x ↦ by
    change 0 ≤ ε + 1 * f x; linarith [neg_le_of_abs_le (hf x)]
  rw [integralTopForm_funSMul_add_smul, hcε, integralTopForm_smul] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end HelperLemmas

section BerlineVergneCorollaries
variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G] [CompactSpace G] [T2Space G] [BoundarylessManifold IG G]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [MulAction G M] [ContMDiffSMul IG I ∞ G M]

section FixedPointCorollaries
variable {m : ℕ} (o : Manifold.Orientation I M (Fin (2 * m))) (X : GroupLieAlgebra IG G)
  (w : M → Fin m → ℝ)
  (hw : ∀ p : M, fundamentalVectorField I X p = 0 → HasOrientedRotationWeights IG I o X p (w p))
  (hnd : ∀ p : M, fundamentalVectorField I X p = 0 → ∀ j : Fin m, w p j ≠ 0)
  (s : Finset M) (hs : ∀ p, p ∈ s ↔ fundamentalVectorField I X p = 0)
include IG hw hnd hs in
/-- **Pfaffian form of Berline–Vergne localization**: expresses the denominator weight product as
the Pfaffian of `rotationSkewMatrix`. -/
theorem berlineVergne_pfaffian_localization (η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val))
    (hη : IsEquivariantlyClosedEvenForm I (fundamentalVectorField I X) η) :
    integralTopForm o (η (Fin.last m)).val = ∑ p ∈ s,
      (2 * Real.pi) ^ m * ((η 0).val p 0) / (isAlternating_rotationSkewMatrix (w p)).pfaffian := by
  rw [(berlineVergne_equivariant_localization IG I o X w hw hnd).2 s hs η hη]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [pfaffian_rotationSkewMatrix]

include IG hw hnd hs in
/-- **Sum-of-reciprocal-weights vanishing**: on a closed oriented `2m`-manifold ($m \ge 1$), the
sum of reciprocal weight products over the isolated zeroes of $X_M$ vanishes. -/
theorem berlineVergne_sum_inv_weights_eq_zero (hm : 1 ≤ m) :
    ∑ p ∈ s, (∏ j : Fin m, w p j)⁻¹ = 0 := by
  have hloc := (berlineVergne_equivariant_localization IG I o X w hw hnd).2 s hs
    (constEvenForm I M m 1) (isEquivariantlyClosedEvenForm_constEvenForm I _ m 1)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hlast : constEvenForm I M (m' + 1) 1 (Fin.last (m' + 1)) = 0 := rfl
  rw [hlast, Submodule.coe_zero, integralTopForm_zero,
    show (∑ p ∈ s, (2 * Real.pi) ^ (m' + 1) * ((constEvenForm I M (m' + 1) 1 0).val p 0) /
        ∏ j : Fin (m' + 1), w p j) = (2 * Real.pi) ^ (m' + 1) * ∑ p ∈ s,
        (∏ j : Fin (m' + 1), w p j)⁻¹ from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
        rw [constEvenForm_zero_apply]; simp [div_eq_mul_inv]] at hloc
  exact (mul_eq_zero.mp hloc.symm).resolve_left (by positivity)
end FixedPointCorollaries

/-- **Zero-existence criterion**: if an equivariantly closed even form for $X_M$ on a closed
oriented `2m`-manifold has nonzero top integral, then $X_M$ has a zero (no nondegeneracy or
weights needed). -/
theorem berlineVergne_exists_zero_of_integralTopForm_ne_zero {m : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * m))) (X : GroupLieAlgebra IG G)
    (η : (k : Fin (m + 1)) → SmoothForm I M ℝ (2 * k.val))
    (hη : IsEquivariantlyClosedEvenForm I (fundamentalVectorField I X) η)
    (hne : integralTopForm o (η (Fin.last m)).val ≠ 0) :
    ∃ p : M, fundamentalVectorField I X p = 0 := by
  by_contra hno; push Not at hno
  have h0 := (berlineVergne_equivariant_localization IG I o X (fun _ _ ↦ 1)
    (fun p hp ↦ absurd hp (hno p)) (fun p hp ↦ absurd hp (hno p))).2 ∅
    (fun p ↦ by simp [hno p]) η hη
  rw [Finset.sum_empty] at h0; exact hne h0

/-! #### Duistermaat–Heckman exact stationary phase suite -/
section DuistermaatHeckman
variable {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m) {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  (X : GroupLieAlgebra IG G) (h : C^∞⟮I, M; ℝ⟯)
  (hh : σ.IsHamiltonianVectorField h (fundamentalVectorField I X)) (w : M → Fin m → ℝ)
  (hw : ∀ p : M, fundamentalVectorField I X p = 0 →
    HasOrientedRotationWeights IG I (hσ.isNondegenerate.volumeOrientation hdim) X p (w p))
  (hnd : ∀ p : M, fundamentalVectorField I X p = 0 → ∀ j : Fin m, w p j ≠ 0)
  (s : Finset M) (hs : ∀ p, p ∈ s ↔ fundamentalVectorField I X p = 0)
include IG X hh hw hnd hs in
/-- **Duistermaat–Heckman subtop vanishing**: for every $N < m$, the weighted sum of $h(p)^N$
over the isolated zeroes of a Hamiltonian fundamental vector field vanishes. -/
theorem duistermaatHeckman_subtop_eq_zero {N : ℕ} (hN : N < m) :
    ∑ p ∈ s, (h p) ^ N / ∏ j : Fin m, w p j = 0 := by
  have hloc := (berlineVergne_equivariant_localization IG I
    (hσ.isNondegenerate.volumeOrientation hdim) X w hw hnd).2 s hs (symplecticEquivPowForm σ h m N)
    (isEquivariantlyClosedEvenForm_symplecticEquivPowForm hσ.isClosed hh m N)
  rw [symplecticEquivPowForm_last_of_lt σ h hN, Submodule.coe_zero, integralTopForm_zero,
    show (∑ p ∈ s, (2 * Real.pi) ^ m * ((symplecticEquivPowForm σ h m N 0).val p 0) /
        ∏ j : Fin m, w p j) = ((2 * Real.pi) ^ m / (N.factorial : ℝ)) *
        ∑ p ∈ s, (h p) ^ N / ∏ j : Fin m, w p j from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
        rw [symplecticEquivPowForm_zero_apply]; ring] at hloc
  exact (mul_eq_zero.mp hloc.symm).resolve_left (by positivity)

include IG X hh hw hnd hs in
/-- **Duistermaat–Heckman polynomial moment localization**: for every $q \in \mathbb{N}$,
$\int_M h^q \, \sigma^{\wedge m}/m! = q! \sum_{p \in s} (2\pi)^m h(p)^{m+q} /
((m+q)! \prod_j w_j(p))$. -/
theorem duistermaatHeckman_moment_localization (q : ℕ) :
    integralTopForm (hσ.isNondegenerate.volumeOrientation hdim)
        (SmoothForm.funSMulₗ (h ^ q) (σ.volumeForm m)).val =
      (q.factorial : ℝ) * ∑ p ∈ s, (2 * Real.pi) ^ m * (h p) ^ (m + q) /
        (((m + q).factorial : ℝ) * ∏ j : Fin m, w p j) := by
  have hloc := (berlineVergne_equivariant_localization IG I
    (hσ.isNondegenerate.volumeOrientation hdim) X w hw hnd).2 s hs
    (symplecticEquivPowForm σ h m (m + q))
    (isEquivariantlyClosedEvenForm_symplecticEquivPowForm hσ.isClosed hh m (m + q))
  rw [symplecticEquivPowForm_last_add, Submodule.coe_smul, integralTopForm_smul,
    show (∑ p ∈ s, (2 * Real.pi) ^ m * ((symplecticEquivPowForm σ h m (m + q) 0).val p 0) /
        ∏ j : Fin m, w p j) = ∑ p ∈ s, (2 * Real.pi) ^ m * (h p) ^ (m + q) /
        (((m + q).factorial : ℝ) * ∏ j : Fin m, w p j) from
      Finset.sum_congr rfl fun p _ ↦ by rw [symplecticEquivPowForm_zero_apply]; ring] at hloc
  rw [← mul_inv_cancel_left₀ (by positivity : (q.factorial : ℝ) ≠ 0) (integralTopForm _ _), hloc]

include IG X hh hw hnd hs in
/-- **Duistermaat–Heckman symplectic volume localization** ($q = 0$):
$\int_M \sigma^{\wedge m}/m! = \sum_{p \in s} (2\pi)^m h(p)^m / (m! \prod_j w_j(p))$. -/
theorem duistermaatHeckman_symplecticVolume_localization :
    integralTopForm (hσ.isNondegenerate.volumeOrientation hdim) (σ.volumeForm m).val =
      ∑ p ∈ s, (2 * Real.pi) ^ m * (h p) ^ m / ((m.factorial : ℝ) * ∏ j : Fin m, w p j) := by
  have hone : (SmoothForm.funSMulₗ (h ^ 0) (σ.volumeForm m)).val = (σ.volumeForm m).val :=
    funext fun x ↦ by simp
  simpa only [hone, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.add_zero] using
    duistermaatHeckman_moment_localization IG I hdim hσ X h hh w hw hnd s hs 0

include IG X hh hw hnd hs in
/-- **Duistermaat–Heckman exact stationary phase formula**: on a closed symplectic `2m`-manifold
`(M, σ)` with Hamiltonian `h` generating $X_M$ and nondegenerate oriented weights `w`,
$\int_M e^{h} \sigma^{\wedge m}/m! = \sum_{p \in s} (2\pi)^m e^{h(p)} / \prod_{j=0}^{m-1} w_j(p)$.
Reference: Duistermaat & Heckman (1982), *Invent. Math.* 69, 259–268. -/
theorem duistermaatHeckman_stationary_phase :
    integralTopForm (hσ.isNondegenerate.volumeOrientation hdim)
        (SmoothForm.funSMulₗ
          (⟨fun x ↦ Real.exp (h x), Real.contDiff_exp.contMDiff.comp h.contMDiff⟩ : C^∞⟮I, M; ℝ⟯)
          (σ.volumeForm m)).val =
      ∑ p ∈ s, (2 * Real.pi) ^ m * Real.exp (h p) / ∏ j : Fin m, w p j := by
  let o := hσ.isNondegenerate.volumeOrientation hdim
  let expH : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ Real.exp (h x), Real.contDiff_exp.contMDiff.comp h.contMDiff⟩
  cases m with
  | zero =>
    let η : (k : Fin 1) → SmoothForm I M ℝ (2 * k.val) :=
      Fin.cases (SmoothForm.funSMulₗ expH (σ.volumeForm 0)) (fun i ↦ Fin.elim0 i)
    exact ((berlineVergne_equivariant_localization IG I o X w hw hnd).2 s hs η
      (fun k ↦ Fin.elim0 k)).trans <| Finset.sum_congr rfl fun p _ ↦ by
        change (2 * Real.pi) ^ 0 * ((SmoothForm.funSMulₗ expH (σ.volumeForm 0)).val p 0) / _ = _
        rw [SmoothForm.coe_funSMulₗ, smul_apply,
          SmoothTwoForm.volumeForm_apply, smul_apply,
          ContinuousAlternatingMap.wedgePow_zero_apply]; simp [expH]
  | succ m' =>
    let m := m' + 1; have : NeZero (2 * m) := ⟨by positivity⟩
    let P : ℕ → C^∞⟮I, M; ℝ⟯ := fun R ↦ ∑ q ∈ Finset.range R, ((q.factorial : ℝ)⁻¹) • (h ^ q)
    have hP_eval (R : ℕ) (x : M) : P R x = ∑ q ∈ Finset.range R, (h x) ^ q / (q.factorial : ℝ) := by
      rw [contMDiffMap_sum_apply]; exact Finset.sum_congr rfl fun q _ ↦ by simp [div_eq_inv_mul]
    have hP_int (R : ℕ) : integralTopForm o (SmoothForm.funSMulₗ (P R) (σ.volumeForm m)).val =
        ∑ p ∈ s, (2 * Real.pi) ^ m *
          (∑ N ∈ Finset.range (m + R), (h p) ^ N / (N.factorial : ℝ)) / ∏ j : Fin m, w p j := by
      let b := Module.finBasisOfFinrankEq ℝ E hdim
      rw [show (SmoothForm.funSMulₗ (P R) (σ.volumeForm m)).val = ∑ q ∈ Finset.range R,
            ((q.factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ (h ^ q) (σ.volumeForm m)).val from
          funext fun x ↦ by
            ext v; rw [SmoothForm.coe_funSMulₗ, smul_apply,
              contMDiffMap_sum_apply, Finset.sum_smul]
            simp only [Finset.sum_apply, sum_apply, Pi.smul_apply,
              smul_apply, SmoothForm.coe_funSMulₗ]
            exact Finset.sum_congr rfl fun q _ ↦ by
              change ((q.factorial : ℝ)⁻¹ * (h ^ q) x) * _ = (q.factorial : ℝ)⁻¹ * ((h ^ q) x * _)
              ring,
        integralTopForm_sum o _ _ fun q _ ↦
          ((SmoothForm.funSMulₗ (h ^ q) (σ.volumeForm m)).isSmoothForm.of_le bot_le
            |>.integrableTopForm (isClosed_tsupport _).isCompact b).smul _,
        show (∑ q ∈ Finset.range R, integralTopForm o
            (((q.factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ (h ^ q) (σ.volumeForm m)).val)) =
          ∑ q ∈ Finset.range R, ∑ p ∈ s, (2 * Real.pi) ^ m *
            ((h p) ^ (m + q) / ((m + q).factorial : ℝ)) / ∏ j : Fin m, w p j from
          Finset.sum_congr rfl fun q _ ↦ by
            rw [integralTopForm_smul, duistermaatHeckman_moment_localization IG I hdim hσ X h hh w
              hw hnd s hs q, inv_mul_cancel_left₀ (by positivity)]
            exact Finset.sum_congr rfl fun p _ ↦ by ring]
      have hsub : (∑ N ∈ Finset.range m, ∑ p ∈ s, (2 * Real.pi) ^ m *
          ((h p) ^ N / (N.factorial : ℝ)) / ∏ j : Fin m, w p j) = 0 :=
        Finset.sum_eq_zero fun N hN ↦ by
          rw [show (∑ p ∈ s, (2 * Real.pi) ^ m * ((h p) ^ N / (N.factorial : ℝ)) /
              ∏ j : Fin m, w p j) = ((2 * Real.pi) ^ m / (N.factorial : ℝ)) *
              ∑ p ∈ s, (h p) ^ N / ∏ j : Fin m, w p j from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring,
            duistermaatHeckman_subtop_eq_zero IG I hdim hσ X h hh w hw hnd s hs
              (Finset.mem_range.mp hN), mul_zero]
      rw [← zero_add (∑ q ∈ Finset.range R, _), ← hsub, ← Finset.sum_range_add, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_div, ← Finset.mul_sum]
    have hRHS_lim : Tendsto (fun R : ℕ ↦ ∑ p ∈ s, (2 * Real.pi) ^ m *
          (∑ N ∈ Finset.range (m + R), (h p) ^ N / (N.factorial : ℝ)) / ∏ j : Fin m, w p j)
        atTop (𝓝 (∑ p ∈ s, (2 * Real.pi) ^ m * Real.exp (h p) / ∏ j : Fin m, w p j)) := by
      simp_rw [Nat.add_comm m]
      exact tendsto_finsetSum s fun p _ ↦
        (((hasSum_exp_div (h p)).tendsto_sum_nat.comp (tendsto_add_atTop_nat m)).const_mul _)
          |>.div_const _
    have hLHS_lim : Tendsto (fun R : ℕ ↦ integralTopForm o (SmoothForm.funSMulₗ (P R)
          (σ.volumeForm m)).val) atTop
        (𝓝 (integralTopForm o (SmoothForm.funSMulₗ expH (σ.volumeForm m)).val)) := by
      obtain ⟨C, hC⟩ :=
        isCompact_univ.exists_bound_of_continuousOn h.contMDiff.continuous.continuousOn
      let ε : ℕ → ℝ := fun R ↦ Real.exp C - ∑ q ∈ Finset.range R, C ^ q / (q.factorial : ℝ)
      let V : ℝ := integralTopForm o (σ.volumeForm m).val
      have hε_lim : Tendsto (fun R : ℕ ↦ ε R * V) atTop (𝓝 0) := by
        simpa only [ε, sub_self, zero_mul] using ((tendsto_const_nhds (x := Real.exp C)).sub
          (hasSum_exp_div C).tendsto_sum_nat).mul_const V
      rw [Metric.tendsto_atTop] at hε_lim ⊢
      intro δ hδ; obtain ⟨R₀, hR₀⟩ := hε_lim δ hδ; refine ⟨R₀, fun R hR ↦ ?_⟩
      have hdiff := integralTopForm_funSMul_add_smul o (σ.volumeForm m) (P R) expH (-1)
      have hle := abs_integralTopForm_funSMul_volumeForm_le I hdim hσ.isNondegenerate
        (P R + (-1 : ℝ) • expH) fun x ↦ by
          change |P R x + (-1) * Real.exp (h x)| ≤ ε R
          rw [neg_one_mul, ← sub_eq_add_neg, abs_sub_comm, hP_eval]
          exact abs_exp_sub_sum_range_le
            (by simpa only [Real.norm_eq_abs] using hC x (mem_univ x)) R
      rw [Real.dist_eq, show integralTopForm o (SmoothForm.funSMulₗ (P R) (σ.volumeForm m)).val -
        integralTopForm o (SmoothForm.funSMulₗ expH (σ.volumeForm m)).val =
        integralTopForm o (SmoothForm.funSMulₗ (P R + (-1 : ℝ) • expH) (σ.volumeForm m)).val by
        linarith]
      exact hle.trans_lt ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hR₀ R hR))
    exact tendsto_nhds_unique (by simpa only [hP_int] using hLHS_lim) hRHS_lim
end DuistermaatHeckman

/-- **Duistermaat–Heckman exact stationary phase for a moment map**: specialization of
`TauCeti.duistermaatHeckman_stationary_phase` to a moment map `μ` of the fundamental action. -/
theorem duistermaatHeckman_momentMap_stationary_phase {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m) {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {μ : M → Module.Dual ℝ (GroupLieAlgebra IG G)}
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental IG G I M) μ) (X : GroupLieAlgebra IG G)
    (w : M → Fin m → ℝ) (hw : ∀ p : M, fundamentalVectorField I X p = 0 →
      HasOrientedRotationWeights IG I (hσ.isNondegenerate.volumeOrientation hdim) X p (w p))
    (hnd : ∀ p : M, fundamentalVectorField I X p = 0 → ∀ j : Fin m, w p j ≠ 0)
    (s : Finset M) (hs : ∀ p, p ∈ s ↔ fundamentalVectorField I X p = 0) :
    integralTopForm (hσ.isNondegenerate.volumeOrientation hdim) (SmoothForm.funSMulₗ
        (⟨fun x ↦ Real.exp (μ x X), Real.contDiff_exp.contMDiff.comp (hμ.contMDiff X)⟩ :
          C^∞⟮I, M; ℝ⟯) (σ.volumeForm m)).val =
      ∑ p ∈ s, (2 * Real.pi) ^ m * Real.exp (μ p X) / ∏ j : Fin m, w p j :=
  duistermaatHeckman_stationary_phase IG I hdim hσ X ⟨fun x ↦ μ x X, hμ.contMDiff X⟩
    (show σ.IsHamiltonianVectorField (⟨fun x ↦ μ x X, hμ.contMDiff X⟩ : C^∞⟮I, M; ℝ⟯) _ by
      simpa only [InfinitesimalAction.fundamental_apply] using hμ.isHamiltonianVectorField X)
    w hw hnd s hs
end BerlineVergneCorollaries

/-! ### 5. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/
/-- **Base case (under standard Lean axioms) (Archimedean Duistermaat–Heckman formula on $S^2$)**:
for $t \neq 0$,
$\int_{-1}^1 2\pi e^{t z}\,dz = 2\pi e^t/t + 2\pi e^{-t}/(-t)$. -/
theorem duistermaatHeckman_baseCase_sphere_two_integral {t : ℝ} (ht : t ≠ 0) :
    ∫ z in (-1 : ℝ)..1, 2 * Real.pi * Real.exp (t * z) =
      2 * Real.pi * Real.exp t / t + 2 * Real.pi * Real.exp (-t) / (-t) := by
  have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * Real.exp (t * u) / t)
        (2 * Real.pi * Real.exp (t * z)) z := fun z _ ↦
    (((Real.hasDerivAt_exp (t * z)).comp z (by simpa using (hasDerivAt_id z).const_mul t))
      |>.const_mul (2 * Real.pi) |>.div_const t).congr_deriv (by field_simp [ht])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable (-1) 1)]
  simp only [mul_one, mul_neg]; ring

/-- **Base case (under standard Lean axioms) ($q = 0$ area of $S^2$)**: $\int_{-1}^1 2\pi\,dz = 4\pi
=
2\pi(1/1 + (-1)/(-1))$. -/
theorem duistermaatHeckman_baseCase_sphere_two_volume :
    (∫ _z in (-1 : ℝ)..1, (2 * Real.pi : ℝ)) = 4 * Real.pi ∧
      (4 * Real.pi : ℝ) = 2 * Real.pi * 1 / 1 + 2 * Real.pi * (-1) / (-1) :=
  ⟨by rw [intervalIntegral.integral_const]; norm_num; ring, by ring⟩

private lemma sphereHeight_eq_moment :
    (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) 2) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        soThreeDualEquiv ℝ (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)))
          (soThreeEquiv ℝ ![0, 0, 1]) := funext fun x ↦ by
  rw [soThreeDualEquiv_apply, LinearEquiv.symm_apply_apply]; simp [dotProduct, Fin.sum_univ_three]

/-- **Base case (under standard Lean axioms) ($S^2$ height Hamiltonian equivariant form)**: on $S^2$
with
`TauCeti.sphereAreaForm`, `symplecticEquivPowForm` for the $z$-coordinate height function and
rotation around $e_3$ is equivariantly closed for every $N \in \mathbb{N}$. -/
theorem isEquivariantlyClosedEvenForm_sphere_two_height (N : ℕ) :
    IsEquivariantlyClosedEvenForm (𝓡 2) (sphereRotationAction (soThreeEquiv ℝ ![0, 0, 1]))
      (symplecticEquivPowForm sphereAreaForm
        (⟨fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) 2, by
          rw [sphereHeight_eq_moment]; exact isMomentMap_sphereRotationAction.contMDiff _⟩ :
          C^∞⟮𝓡 2, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1; ℝ⟯) 1 N) :=
  isEquivariantlyClosedEvenForm_symplecticEquivPowForm isSymplectic_sphereAreaForm.isClosed
    (by change sphereAreaForm.IsHamiltonianVectorField
          (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) 2) _
        rw [sphereHeight_eq_moment]
        exact isMomentMap_sphereRotationAction.isHamiltonianVectorField _) 1 N

section CircleComplexWitness
attribute [local instance] finrank_real_complex_fact'
/-- Standard orientation of `ℂ` as a smooth real $2$-manifold, induced by `Complex.basisOneI`. -/
@[expose]
noncomputable def complexStdOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin (2 * 1)) :=
  Manifold.Orientation.model (Complex.basisOneI : Module.Basis (Fin (2 * 1)) ℝ ℂ).orientation
    (by rw [Fintype.card_fin, finrank_real_complex_fact'.out])

/-- Definitional unfolding of `TauCeti.complexStdOrientation`. -/
theorem complexStdOrientation_def : complexStdOrientation = Manifold.Orientation.model
    (Complex.basisOneI : Module.Basis (Fin (2 * 1)) ℝ ℂ).orientation
    (by rw [Fintype.card_fin, finrank_real_complex_fact'.out]) := rfl

/-- The canonical tangent-space generator of `Circle.exp` in `GroupLieAlgebra (𝓡 1) Circle`. -/
@[expose]
noncomputable def circleUnitGenerator : GroupLieAlgebra (𝓡 1) Circle :=
  leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
    BoundarylessManifold.isInteriorPoint circleExpGenerator

/-- Definitional unfolding of `TauCeti.circleUnitGenerator`. -/
theorem circleUnitGenerator_def : circleUnitGenerator =
    leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
      BoundarylessManifold.isInteriorPoint circleExpGenerator := rfl

private lemma mulInvariantExp_circleUnitGenerator (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) = Circle.exp t := by
  have h := lieExp_circleExpGenerator t; rw [lieExp_eq_mulInvariantExp, map_smul] at h; exact h

private lemma hasDerivAt_circleExp_coe :
    HasDerivAt (fun t : ℝ ↦ (Circle.exp t : ℂ)) Complex.I 0 := by
  have hsum := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (Real.hasDerivAt_sin 0)).mul_const Complex.I)
  rw [show ((⇑Complex.ofRealCLM ∘ Real.cos) + fun y ↦ (⇑Complex.ofRealCLM ∘ Real.sin) y * Complex.I)
      = fun t : ℝ ↦ (Circle.exp t : ℂ) from funext fun t ↦ by
    simp [Circle.coe_exp, Complex.exp_mul_I, Complex.ofRealCLM_apply, Complex.ofReal_cos,
      Complex.ofReal_sin]] at hsum
  simpa [Complex.ofRealCLM_apply] using hsum

private lemma contMDiff_circle_smul_complex :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × ℂ ↦ p.1 • p.2) := by
  have hm : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ ↦ p.1 * p.2) := by
    rw [contMDiff_iff]; refine ⟨continuous_mul, fun _ _ ↦ ?_⟩
    simp only [mfld_simps]; rw [contDiffOn_univ]; exact contDiff_mul
  exact hm.comp (((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst).prodMk contMDiff_snd)

private lemma fundamentalVectorField_circleUnitGenerator_complex (z : ℂ) :
    fundamentalVectorField (I := 𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator z = Complex.I * z := by
  have : ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) 1 Circle ℂ := ⟨contMDiff_circle_smul_complex.of_le (by simp)⟩
  have hmf := (isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ))
    (G := Circle) (M := ℂ) circleUnitGenerator z 0).mfderiv
  rw [show (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • z) =
    fun t : ℝ ↦ (Circle.exp t : ℂ) * z from
      funext fun t ↦ by rw [mulInvariantExp_circleUnitGenerator]; rfl] at hmf
  dsimp only at hmf; rw [(by simp : (Circle.exp 0 : ℂ) * z = z)] at hmf
  have hval := DFunLike.congr_fun
    (hmf.symm.trans (hasDerivAt_circleExp_coe.mul_const z).hasFDerivAt.hasMFDerivAt.mfderiv) (1 : ℝ)
  change (1 : ℝ) • fundamentalVectorField (I := 𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator z =
      (1 : ℝ) • (Complex.I * z) at hval
  simpa only [one_smul] using hval

private lemma isotropyInfinitesimalEndo_circleUnitGenerator_complex (p : ℂ) :
    isotropyInfinitesimalEndo (𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator p =
      ContinuousLinearMap.mul ℝ ℂ Complex.I := by
  have hmf (t : ℝ) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun y : ℂ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) p :
        ℂ →L[ℝ] ℂ) = ContinuousLinearMap.mul ℝ ℂ (Circle.exp t : ℂ) := by
    rw [show (fun y : ℂ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) =
      (ContinuousLinearMap.mul ℝ ℂ (Circle.exp t : ℂ) : ℂ → ℂ) from
        funext fun y ↦ by rw [mulInvariantExp_circleUnitGenerator]; rfl,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; ext v; rfl
  change deriv (fun t : ℝ ↦ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun y : ℂ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) p :
      ℂ →L[ℝ] ℂ)) 0 = ContinuousLinearMap.mul ℝ ℂ Complex.I
  simp_rw [hmf]
  exact ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    hasDerivAt_circleExp_coe).deriv

/-- **Base case (under standard Lean axioms) (`Circle` rotation weight on `ℂ`)**: for the standard
counterclockwise
`Circle` action on `ℂ` with `complexStdOrientation`, `0` is a zero of the fundamental vector field
of `circleUnitGenerator` with oriented rotation weight `![1]`. -/
theorem hasOrientedRotationWeights_circle_complex_zero :
    HasOrientedRotationWeights (𝓡 1) 𝓘(ℝ, ℂ) complexStdOrientation
      circleUnitGenerator (0 : ℂ) ![1] := by
  refine ⟨by rw [fundamentalVectorField_circleUnitGenerator_complex]; exact mul_zero Complex.I, ?_⟩
  let b : Module.Basis (Fin (2 * 1)) ℝ (TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) := Complex.basisOneI
  refine ⟨b, by rw [complexStdOrientation_def, Manifold.Orientation.orientationAt_model]; rfl, ?_⟩
  rw [isotropyInfinitesimalEndo_circleUnitGenerator_complex]
  have hmat (i j : Fin 2) : -(Complex.basisOneI.repr (Complex.I * Complex.basisOneI j)) i =
      rotationSkewMatrix (![1] : Fin 1 → ℝ) i j := by
    rw [Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    fin_cases i <;> fin_cases j <;>
      simp [rotationSkewMatrix_def, rotationSkewBlock_apply, Matrix.blockDiagEven_apply]
  ext i j
  simp only [LinearMap.toMatrix_apply, LinearMap.neg_apply, map_neg, FunLike.coe_neg, Pi.neg_apply]
  exact hmat i j

/-- **Under standard Lean axioms, hypothesis sharpness (non-compactness)**: on non-compact `ℂ`
with the smooth
`Circle` rotation action, `0` is the unique zero (weight `![1]`) and `constEvenForm 𝓘(ℝ, ℂ) ℂ 1 1`
is equivariantly closed, yet its top integral is `0` while the localization sum is $2\pi \neq 0$. -/
theorem berlineVergne_sharpness_noncompact_complex :
    (∀ p : ℂ, p ∈ ({0} : Finset ℂ) ↔
        fundamentalVectorField (I := 𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator p = 0) ∧
      (∀ p : ℂ, fundamentalVectorField (I := 𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator p = 0 →
        HasOrientedRotationWeights (𝓡 1) 𝓘(ℝ, ℂ) complexStdOrientation circleUnitGenerator p ![1] ∧
          ∀ j : Fin 1, (![1] : Fin 1 → ℝ) j ≠ 0) ∧
      IsEquivariantlyClosedEvenForm 𝓘(ℝ, ℂ)
        (fundamentalVectorField (I := 𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator)
        (constEvenForm 𝓘(ℝ, ℂ) ℂ 1 1) ∧
      integralTopForm complexStdOrientation (constEvenForm 𝓘(ℝ, ℂ) ℂ 1 1 (Fin.last 1)).val ≠
        ∑ p ∈ ({0} : Finset ℂ), (2 * Real.pi) ^ 1 * ((constEvenForm 𝓘(ℝ, ℂ) ℂ 1 1 0).val p 0) /
          ∏ j : Fin 1, (![1] : Fin 1 → ℝ) j := by
  have hzero (p : ℂ) :
      fundamentalVectorField (I := 𝓡 1) 𝓘(ℝ, ℂ) circleUnitGenerator p = 0 ↔ p = 0 := by
    rw [fundamentalVectorField_circleUnitGenerator_complex]
    change Complex.I * p = 0 ↔ p = 0; simp [Complex.I_ne_zero]
  refine ⟨fun p ↦ by simp [hzero], fun p hp ↦ ?_,
    isEquivariantlyClosedEvenForm_constEvenForm 𝓘(ℝ, ℂ) _ 1 1, ?_⟩
  · obtain rfl : p = 0 := (hzero p).mp hp
    exact ⟨hasOrientedRotationWeights_circle_complex_zero, fun j ↦ by fin_cases j; simp⟩
  · have hlast : constEvenForm 𝓘(ℝ, ℂ) ℂ 1 1 (Fin.last 1) = 0 := rfl
    rw [hlast, Submodule.coe_zero, integralTopForm_zero, Finset.sum_singleton,
      constEvenForm_zero_apply]; simp [Real.pi_ne_zero]
end CircleComplexWitness

/-- **Base case (under standard Lean axioms) ($m = 2$ Duistermaat–Heckman identity for $S^2 \times
S^2$)**: for
$t_1, t_2 \neq 0$, the product of the two $S^2$ Archimedean integrals equals the $4$-fixed-point
localization sum over $(N, N), (N, S), (S, N), (S, S)$. -/
theorem duistermaatHeckman_baseCase_sphere_two_prod {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    (∫ z₁ in (-1 : ℝ)..1, 2 * Real.pi * Real.exp (t₁ * z₁)) *
        (∫ z₂ in (-1 : ℝ)..1, 2 * Real.pi * Real.exp (t₂ * z₂)) =
      (2 * Real.pi) ^ 2 * Real.exp (t₁ + t₂) / (t₁ * t₂) +
        (2 * Real.pi) ^ 2 * Real.exp (t₁ - t₂) / (t₁ * (-t₂)) +
        (2 * Real.pi) ^ 2 * Real.exp (-t₁ + t₂) / ((-t₁) * t₂) +
        (2 * Real.pi) ^ 2 * Real.exp (-t₁ - t₂) / ((-t₁) * (-t₂)) := by
  rw [duistermaatHeckman_baseCase_sphere_two_integral ht₁,
    duistermaatHeckman_baseCase_sphere_two_integral ht₂]
  simp only [sub_eq_add_neg, Real.exp_add]; field_simp [ht₁, ht₂]; ring

/-- **Under standard Lean axioms, hypothesis sharpness (equivariant closedness)**: on compact
$S^2$ with
`TauCeti.sphereAreaForm` and rotation around $e_3$, $(\eta_0, \eta_2) = (0, \sigma)$ is not
equivariantly closed, and its top integral is strictly positive while every localization sum at
$\eta_0 = 0$ vanishes. -/
theorem berlineVergne_sharpness_not_equivariantly_closed_sphere_two :
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let o := isSymplectic_sphereAreaForm.isNondegenerate.volumeOrientation (n := 1) (by simp)
    let V := sphereRotationAction (soThreeEquiv ℝ ![0, 0, 1])
    let η : (k : Fin 2) → SmoothForm (𝓡 2) S2 ℝ (2 * k.val) :=
      fun k ↦ match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => sphereAreaForm
    ¬ IsEquivariantlyClosedEvenForm (𝓡 2) V η ∧ 0 < integralTopForm o (η (Fin.last 1)).val ∧
      ∀ (s : Finset S2) (w : S2 → Fin 1 → ℝ), integralTopForm o (η (Fin.last 1)).val ≠
        ∑ p ∈ s, (2 * Real.pi) ^ 1 * ((η 0).val p 0) / ∏ j : Fin 1, w p j := by
  intro S2 o V η
  have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by simp
  let x₀ : S2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩
  have hnot_closed : ¬ IsEquivariantlyClosedEvenForm (𝓡 2) V η := fun hclosed ↦ by
    have h0 := hclosed 0
    change mextDeriv (0 : RoughForm (𝓡 2) S2 ℝ 0) = RoughForm.interior V sphereAreaForm.val at h0
    rw [mextDeriv_zero] at h0
    let v : TangentSpace (𝓡 2) x₀ := sphereRotationAction (soThreeEquiv ℝ ![0, -1, 0]) x₀
    have hv : mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) x₀ v =
        WithLp.toLp 2 ![0, 0, 1] := by
      rw [mvfderiv_sphereRotationAction_apply, coe_soThreeEquiv, crossProductMatrix_mulVec]
      apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [x₀, crossProduct]
    have hzero_eval : RoughForm.interior V sphereAreaForm.val x₀ ![v] = 0 := by rw [← h0]; rfl
    have hham := SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp
      (isMomentMap_sphereRotationAction.isHamiltonianVectorField (soThreeEquiv ℝ ![0, 0, 1]))
    rw [hham, mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero] at hzero_eval
    have hheight : (fun y : S2 ↦ soThreeDualEquiv ℝ (WithLp.ofLp (y : EuclideanSpace ℝ (Fin 3)))
          (soThreeEquiv ℝ ![0, 0, 1])) =
        (innerSL ℝ (WithLp.toLp 2 ![0, 0, 1])) ∘ ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) :=
      funext fun y ↦ by
        rw [soThreeDualEquiv_apply, LinearEquiv.symm_apply_apply]
        simp [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct]
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    rw [hheight, ContinuousLinearMap.mvfderiv_comp_apply _
      ((contMDiff_coe_sphere (n := 2) x₀).mdifferentiableAt one_ne_zero), hv] at hzero_eval
    simp at hzero_eval
  have hpos : 0 < integralTopForm o (η (Fin.last 1)).val := by
    have hlast : (η (Fin.last 1)).val = (sphereAreaForm.volumeForm 1).val := by
      funext x; ext v; change sphereAreaForm.val x v = _
      rw [SmoothTwoForm.volumeForm_apply]; simp only [Nat.factorial_one, Nat.cast_one, inv_one,
        one_smul]
      rw [ContinuousAlternatingMap.wedgePow_succ,
        ContinuousAlternatingMap.pairedWedge_apply_zero_left,
        ContinuousAlternatingMap.wedgePow_zero_apply]
      simp only [Fin.cast_refl, CompTriple.comp_eq, ContinuousLinearMap.mul_apply', one_mul]
    rw [hlast]; have : NeZero (2 * 1) := ⟨by decide⟩
    let B := Module.finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin 2)) hdim2
    let b₀ : Module.Basis (Fin (2 * 1)) ℝ (TangentSpace (𝓡 2) x₀) :=
      B.adjustToOrientation (o.orientationAt x₀)
    have hnd := isSymplectic_sphereAreaForm.isNondegenerate
    exact integralTopForm_pos o ((sphereAreaForm.volumeForm 1).isSmoothForm.of_le bot_le)
      (isClosed_tsupport _).isCompact
      (fun x c hc ↦ ((hnd.orientation_eq_orientationAt_volumeOrientation_iff hdim2 c).mp hc).le)
      ⟨x₀, b₀, B.orientation_adjustToOrientation _,
        (hnd.orientation_eq_orientationAt_volumeOrientation_iff hdim2 b₀).mp
          (B.orientation_adjustToOrientation _)⟩
  refine ⟨hnot_closed, hpos, fun s w ↦ ?_⟩
  rw [Finset.sum_eq_zero fun p _ ↦ by
    change (2 * Real.pi) ^ 1 * ((0 : SmoothForm (𝓡 2) S2 ℝ 0).val p 0) / _ = 0; simp]
  exact hpos.ne'
end TauCeti

module

public import PaperLib.RepresentationTheory.PositiveDefinite.InvariantCharacter

import TauCeti.Analysis.StarAlgebra.CauchySchwarz

/-!
# Tracial States on the Complex Group $*$-Algebra and the Thoma Character Bridge

This module develops the canonical $\mathbb{C}$-linear isomorphism between complex-valued functions
$\Gamma \to \mathbb{C}$ on a group $\Gamma$ and linear functionals on the complex group algebra
$\mathbb{C}[\Gamma] = \mathrm{MonoidAlgebra}\,\mathbb{C}\,\Gamma$, the conjugate-linear
anti-multiplicative group $*$-involution on $\mathbb{C}[\Gamma]$, positive linear functionals,
algebraic states, and tracial states on $\mathbb{C}[\Gamma]$, their complex-order positivity,
Hermitian symmetry, and Cauchy–Schwarz bounds, and the canonical convex and extreme-point
bijections identifying tracial states and extremal tracial states on $\mathbb{C}[\Gamma]$ with
group traces $\mathrm{Tr}(\Gamma)$ and Thoma characters $\mathrm{Char}(\Gamma)$.

## Main declarations

* `MonoidAlgebra.groupLinear`, `MonoidAlgebra.groupRestrict`, `MonoidAlgebra.groupLinearEquiv`:
  canonical $\mathbb{C}$-linear extension $\widetilde{\varphi}$, basis restriction
  $\tau \mapsto (\gamma \mapsto \tau(\delta_\gamma))$, and $\mathbb{C}$-linear isomorphism between
  $\Gamma \to \mathbb{C}$ and $\mathbb{C}[\Gamma] \to_{\ell}[\mathbb{C}] \mathbb{C}$.
* `MonoidAlgebra.groupStar`, `MonoidAlgebra.groupStarRing`, `MonoidAlgebra.groupStarModule`:
  conjugate-linear anti-multiplicative $*$-involution
  $(\sum_\gamma c_\gamma \delta_\gamma)^* = \sum_\gamma \overline{c_\gamma}\,\delta_{\gamma^{-1}}$
  making $\mathbb{C}[\Gamma]$ a $*$-algebra over $\mathbb{C}$ (scoped to `MonoidAlgebra`).
* `MonoidAlgebra.IsPositiveFunctional`, `MonoidAlgebra.IsState`, `MonoidAlgebra.IsTracialState`,
  `MonoidAlgebra.tracialStateSet`: positive functionals, normalized states, and tracial states on
  $\mathbb{C}[\Gamma]$.
* `MonoidAlgebra.isPositiveFunctional_iff_nonneg`,
  `MonoidAlgebra.IsPositiveFunctional.map_star_mul_symm`,
  `MonoidAlgebra.IsPositiveFunctional.norm_map_star_mul_sq_le`: complex-order positivity
  characterization, Hermitian symmetry $\tau(a^* b) = \overline{\tau(b^* a)}$, and the
  Cauchy–Schwarz inequality
  $\|\tau(a^* b)\|^2 \le \mathrm{Re}\,\tau(a^* a)\,\mathrm{Re}\,\tau(b^* b)$ bridged from
  `TauCeti.Analysis.StarAlgebra.CauchySchwarz`.
* `MonoidAlgebra.isPositiveFunctional_groupLinear_iff`, `MonoidAlgebra.isState_groupLinear_iff`,
  `MonoidAlgebra.isTracialState_groupLinear_iff`, `MonoidAlgebra.convex_tracialStateSet`,
  `MonoidAlgebra.tracialStateEquiv`, `MonoidAlgebra.extremalTracialStateEquiv`: bridges to
  `Group.IsPositiveType`, `Group.IsGroupTrace`, and `Group.IsGroupCharacter`, convexity of
  $\mathrm{TS}(\mathbb{C}[\Gamma])$, and canonical bijections with $\mathrm{Tr}(\Gamma)$ and
  $\mathrm{Char}(\Gamma)$.

## Source correspondence

* Section (`sec:group_algebra_states`): module scope covering the complex group $*$-algebra,
  positive functionals, tracial states, and the Thoma character bridge.
* Definition (`def:group_algebra_star_and_tracial_states`): `MonoidAlgebra.groupLinear`,
  `MonoidAlgebra.groupLinear_def`, `MonoidAlgebra.groupLinear_single`,
  `MonoidAlgebra.groupLinear_one`, `MonoidAlgebra.groupLinear_zero`,
  `MonoidAlgebra.groupLinear_add`, `MonoidAlgebra.groupLinear_smul`, `MonoidAlgebra.groupRestrict`,
  `MonoidAlgebra.groupRestrict_def`, `MonoidAlgebra.groupRestrict_apply`,
  `MonoidAlgebra.groupRestrict_zero`, `MonoidAlgebra.groupRestrict_add`,
  `MonoidAlgebra.groupRestrict_smul`, `MonoidAlgebra.groupRestrict_groupLinear`,
  `MonoidAlgebra.groupLinear_groupRestrict`, `MonoidAlgebra.eq_groupLinear_iff`,
  `MonoidAlgebra.groupLinearEquiv`, `MonoidAlgebra.groupLinearEquiv_apply`,
  `MonoidAlgebra.groupLinearEquiv_symm_apply`, `MonoidAlgebra.groupStar`,
  `MonoidAlgebra.groupStar_def`, `MonoidAlgebra.groupStar_single`, `MonoidAlgebra.groupStar_one`,
  `MonoidAlgebra.groupStar_zero`, `MonoidAlgebra.groupStar_add`, `MonoidAlgebra.groupStarRing`,
  `MonoidAlgebra.star_eq_groupStar`, `MonoidAlgebra.star_single_group`,
  `MonoidAlgebra.groupStarModule`, `MonoidAlgebra.IsPositiveFunctional`,
  `MonoidAlgebra.isPositiveFunctional_iff`,
  `MonoidAlgebra.IsPositiveFunctional.im_map_star_mul_self`,
  `MonoidAlgebra.IsPositiveFunctional.re_map_star_mul_self_nonneg`,
  `MonoidAlgebra.IsPositiveFunctional.coe_re_map_star_mul_self`,
  `MonoidAlgebra.IsPositiveFunctional.map_star_mul_self_nonneg`,
  `MonoidAlgebra.IsPositiveFunctional.zero`, `MonoidAlgebra.IsPositiveFunctional.add`,
  `MonoidAlgebra.IsPositiveFunctional.smul_of_nonneg`, `MonoidAlgebra.IsState`,
  `MonoidAlgebra.isState_iff`, `MonoidAlgebra.IsState.isPositiveFunctional`,
  `MonoidAlgebra.IsState.map_one`, `MonoidAlgebra.IsTracialState`,
  `MonoidAlgebra.isTracialState_iff`, `MonoidAlgebra.IsTracialState.isState`,
  `MonoidAlgebra.IsTracialState.isPositiveFunctional`, `MonoidAlgebra.IsTracialState.map_one`,
  `MonoidAlgebra.IsTracialState.map_mul_comm`, `MonoidAlgebra.tracialStateSet`,
  `MonoidAlgebra.tracialStateSet_def`, `MonoidAlgebra.mem_tracialStateSet_iff`.
* Theorem (`thm:group_algebra_tracial_state_bridge`):
  `MonoidAlgebra.isPositiveFunctional_iff_nonneg`,
  `MonoidAlgebra.IsPositiveFunctional.map_star_mul_symm`,
  `MonoidAlgebra.IsPositiveFunctional.norm_map_star_mul_sq_le`,
  `MonoidAlgebra.groupLinear_star_mul_self_sum`,
  `MonoidAlgebra.isPositiveFunctional_groupLinear_iff`,
  `MonoidAlgebra.isPositiveFunctional_iff_isPositiveType_groupRestrict`,
  `MonoidAlgebra.isState_groupLinear_iff`, `MonoidAlgebra.isState_iff_groupRestrict`,
  `MonoidAlgebra.isTracialState_groupLinear_iff`,
  `MonoidAlgebra.isTracialState_iff_isGroupTrace_groupRestrict`,
  `MonoidAlgebra.convex_tracialStateSet`, `MonoidAlgebra.tracialStateEquiv`,
  `MonoidAlgebra.tracialStateEquiv_apply`, `MonoidAlgebra.tracialStateEquiv_coe_apply`,
  `MonoidAlgebra.tracialStateEquiv_symm_apply`,
  `MonoidAlgebra.groupLinear_mem_extremePoints_tracialStateSet_iff`,
  `MonoidAlgebra.mem_extremePoints_tracialStateSet_iff`,
  `MonoidAlgebra.extremalTracialStateEquiv`, `MonoidAlgebra.extremalTracialStateEquiv_apply`,
  `MonoidAlgebra.extremalTracialStateEquiv_coe_apply`,
  `MonoidAlgebra.extremalTracialStateEquiv_symm_apply`.
* Proposition (`prop:group_algebra_dirac_perm_witness`):
  `MonoidAlgebra.isTracialState_diracIndicator`,
  `MonoidAlgebra.not_isPositiveFunctional_groupLinear_const_neg_one`,
  `MonoidAlgebra.not_isState_zero`, `MonoidAlgebra.not_isTracialState_zero`,
  `MonoidAlgebra.zero_notMem_extremePoints_tracialStateSet`,
  `MonoidAlgebra.groupLinear_diracIndicator_permFin3_swap_eq_zero`,
  `MonoidAlgebra.groupLinear_diracIndicator_permFin3_swap_ne_one`,
  `MonoidAlgebra.exists_isPositiveFunctional_permFin3`,
  `MonoidAlgebra.exists_not_isPositiveFunctional_permFin3`,
  `MonoidAlgebra.exists_isState_permFin3`, `MonoidAlgebra.exists_not_isState_permFin3`,
  `MonoidAlgebra.exists_isTracialState_permFin3`,
  `MonoidAlgebra.exists_not_isTracialState_permFin3`,
  `MonoidAlgebra.groupLinear_permSignChar_mem_extremePoints_tracialStateSet`,
  `MonoidAlgebra.exists_mem_extremePoints_tracialStateSet_permFin3`,
  `MonoidAlgebra.exists_notMem_extremePoints_tracialStateSet_permFin3`.
-/

@[expose] public section

open scoped ComplexOrder

namespace MonoidAlgebra

section LinearExtension

/-- Canonical $\mathbb{C}$-linear extension
$\widetilde{\varphi} : \mathbb{C}[\Gamma] \to_{\ell}[\mathbb{C}] \mathbb{C}$ of a complex-valued
function $\varphi : \Gamma \to \mathbb{C}$ on $\mathbb{C}[\Gamma] =
\mathrm{MonoidAlgebra}\,\mathbb{C}\,\Gamma$, sending $\sum_\gamma c_\gamma \delta_\gamma$ to
$\sum_\gamma c_\gamma \varphi(\gamma)$. -/
noncomputable def groupLinear {Γ : Type*} (φ : Γ → ℂ) : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ φ).comp (coeffLinearEquiv ℂ).toLinearMap

/-- Definitional unfolding of `MonoidAlgebra.groupLinear`. -/
lemma groupLinear_def {Γ : Type*} (φ : Γ → ℂ) :
    groupLinear φ = (Finsupp.linearCombination ℂ φ).comp (coeffLinearEquiv ℂ).toLinearMap :=
  rfl

@[simp, grind =]
lemma groupLinear_single {Γ : Type*} (φ : Γ → ℂ) (γ : Γ) (c : ℂ) :
    groupLinear φ (single γ c) = c * φ γ := by
  simp [groupLinear]

@[simp, grind =]
lemma groupLinear_one {Γ : Type*} [One Γ] (φ : Γ → ℂ) :
    groupLinear φ 1 = φ 1 := by
  rw [one_def, groupLinear_single, one_mul]

@[simp, grind =]
lemma groupLinear_zero {Γ : Type*} :
    groupLinear (0 : Γ → ℂ) = 0 := by
  ext γ
  simp

/-- Pointwise addition of functions on $\Gamma$ corresponds to addition of linear functionals under
`MonoidAlgebra.groupLinear`. -/
lemma groupLinear_add {Γ : Type*} (φ ψ : Γ → ℂ) :
    groupLinear (φ + ψ) = groupLinear φ + groupLinear ψ := by
  ext γ
  simp [mul_add]

/-- Scalar multiplication of functions on $\Gamma$ commutes with `MonoidAlgebra.groupLinear`. -/
lemma groupLinear_smul {Γ R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℂ R ℂ]
    (r : R) (φ : Γ → ℂ) :
    groupLinear (r • φ) = r • groupLinear φ := by
  ext γ
  simp

/-- Restriction of a linear functional
$\tau : \mathbb{C}[\Gamma] \to_{\ell}[\mathbb{C}] \mathbb{C}$ to basis elements
$\gamma \mapsto \tau(\delta_\gamma)$. -/
noncomputable def groupRestrict {Γ : Type*} (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) (γ : Γ) : ℂ :=
  τ (single γ 1)

/-- Definitional unfolding of `MonoidAlgebra.groupRestrict`. -/
lemma groupRestrict_def {Γ : Type*} (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    groupRestrict τ = fun γ : Γ ↦ τ (single γ 1) :=
  rfl

@[simp, grind =]
lemma groupRestrict_apply {Γ : Type*} (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) (γ : Γ) :
    groupRestrict τ γ = τ (single γ 1) :=
  rfl

@[simp, grind =]
lemma groupRestrict_zero {Γ : Type*} :
    groupRestrict (0 : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) = 0 := by
  ext γ
  rfl

/-- Restriction of linear functionals on $\mathbb{C}[\Gamma]$ to $\Gamma$ preserves addition. -/
lemma groupRestrict_add {Γ : Type*} (τ₁ τ₂ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    groupRestrict (τ₁ + τ₂) = groupRestrict τ₁ + groupRestrict τ₂ := by
  ext γ
  rfl

/-- Restriction of linear functionals on $\mathbb{C}[\Gamma]$ to $\Gamma$ commutes with scalar
multiplication. -/
lemma groupRestrict_smul {Γ R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℂ R ℂ]
    (r : R) (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    groupRestrict (r • τ) = r • groupRestrict τ := by
  ext γ
  rfl

@[simp, grind =]
lemma groupRestrict_groupLinear {Γ : Type*} (φ : Γ → ℂ) :
    groupRestrict (groupLinear φ) = φ := by
  ext γ
  simp

@[simp, grind =]
lemma groupLinear_groupRestrict {Γ : Type*} (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    groupLinear (groupRestrict τ) = τ := by
  ext γ
  simp

/-- Uniqueness of linear extension: a $\mathbb{C}$-linear functional $\tau$ on
$\mathbb{C}[\Gamma]$ equals `groupLinear φ` if and only if $\tau(\delta_\gamma) = \varphi(\gamma)$
for every $\gamma \in \Gamma$. -/
lemma eq_groupLinear_iff {Γ : Type*} {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ} {φ : Γ → ℂ} :
    τ = groupLinear φ ↔ ∀ γ : Γ, τ (single γ 1) = φ γ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl γ
    simp
  · rw [← groupLinear_groupRestrict τ]
    congr 1
    ext γ
    exact h γ

/-- Canonical $\mathbb{C}$-linear isomorphism
$(\Gamma \to \mathbb{C}) \simeq_{\ell}[\mathbb{C}]
(\mathbb{C}[\Gamma] \to_{\ell}[\mathbb{C}] \mathbb{C})$ between complex-valued functions on
$\Gamma$ and $\mathbb{C}$-linear functionals on $\mathbb{C}[\Gamma]$. -/
noncomputable def groupLinearEquiv (Γ : Type*) :
    (Γ → ℂ) ≃ₗ[ℂ] (MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) where
  toFun := groupLinear
  map_add' := groupLinear_add
  map_smul' := groupLinear_smul
  invFun := groupRestrict
  left_inv := groupRestrict_groupLinear
  right_inv := groupLinear_groupRestrict

@[simp, grind =]
lemma groupLinearEquiv_apply {Γ : Type*} (φ : Γ → ℂ) :
    groupLinearEquiv Γ φ = groupLinear φ :=
  rfl

@[simp, grind =]
lemma groupLinearEquiv_symm_apply {Γ : Type*} (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    (groupLinearEquiv Γ).symm τ = groupRestrict τ :=
  rfl

end LinearExtension

section GroupStar

/-- Canonical conjugate-linear anti-multiplicative $*$-involution on the complex group algebra
$\mathbb{C}[\Gamma]$ sending $\sum_\gamma c_\gamma \delta_\gamma$ to
$\sum_\gamma \overline{c_\gamma}\,\delta_{\gamma^{-1}}$. -/
noncomputable def groupStar {Γ : Type*} [Group Γ] (x : MonoidAlgebra ℂ Γ) : MonoidAlgebra ℂ Γ :=
  x.coeff.sum fun γ c ↦ single γ⁻¹ (star c)

/-- Definitional unfolding of `MonoidAlgebra.groupStar`. -/
lemma groupStar_def {Γ : Type*} [Group Γ] (x : MonoidAlgebra ℂ Γ) :
    groupStar x = x.coeff.sum fun γ c ↦ single γ⁻¹ (star c) :=
  rfl

@[simp, grind =]
lemma groupStar_single {Γ : Type*} [Group Γ] (γ : Γ) (c : ℂ) :
    groupStar (single γ c) = single γ⁻¹ (star c) := by
  rw [groupStar_def, coeff_single, Finsupp.sum_single_index (by simp)]

@[simp, grind =]
lemma groupStar_one {Γ : Type*} [Group Γ] :
    groupStar (1 : MonoidAlgebra ℂ Γ) = 1 := by
  rw [one_def, groupStar_single, inv_one, star_one]

@[simp, grind =]
lemma groupStar_zero {Γ : Type*} [Group Γ] :
    groupStar (0 : MonoidAlgebra ℂ Γ) = 0 := by
  simp [groupStar_def]

/-- Additivity of `MonoidAlgebra.groupStar` on $\mathbb{C}[\Gamma]$. -/
lemma groupStar_add {Γ : Type*} [Group Γ] (x y : MonoidAlgebra ℂ Γ) :
    groupStar (x + y) = groupStar x + groupStar y := by
  rw [groupStar_def, coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [star_add, single_add])

/-- Canonical `StarRing` structure on $\mathbb{C}[\Gamma]$ induced by `MonoidAlgebra.groupStar`.
Activate downstream via `open scoped MonoidAlgebra`. -/
@[instance_reducible]
noncomputable def groupStarRing (Γ : Type*) [Group Γ] : StarRing (MonoidAlgebra ℂ Γ) where
  star := groupStar
  star_involutive x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact groupStar_zero
    | add u v hu hv => rw [groupStar_add, groupStar_add, hu, hv]
    | single g c => simp
  star_mul x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [groupStar_zero]
    | add u v hu hv => rw [add_mul, groupStar_add, groupStar_add, hu, hv, mul_add]
    | single g c =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp [groupStar_zero]
      | add u v hu hv => rw [mul_add, groupStar_add, groupStar_add, hu, hv, add_mul]
      | single h d => simp [single_mul_single, mul_inv_rev, mul_comm]
  star_add := groupStar_add

attribute [scoped instance] groupStarRing

/-- Under `MonoidAlgebra.groupStarRing`, `star` coincides with `MonoidAlgebra.groupStar`. -/
lemma star_eq_groupStar {Γ : Type*} [Group Γ] (x : MonoidAlgebra ℂ Γ) :
    star x = groupStar x :=
  rfl

@[simp, grind =]
lemma star_single_group {Γ : Type*} [Group Γ] (γ : Γ) (c : ℂ) :
    star (single γ c : MonoidAlgebra ℂ Γ) = single γ⁻¹ (star c) :=
  groupStar_single γ c

/-- Conjugate-linearity (`StarModule ℂ`) of the group $*$-involution on $\mathbb{C}[\Gamma]$. -/
scoped instance groupStarModule (Γ : Type*) [Group Γ] : StarModule ℂ (MonoidAlgebra ℂ Γ) where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [smul_add, star_add, star_add, hu, hv, smul_add]
    | single g c =>
      rw [smul_single', star_single_group, star_single_group, smul_single', star_mul', mul_comm]

end GroupStar

section StateDefs

/-- A $\mathbb{C}$-linear functional $\tau : \mathbb{C}[\Gamma] \to_{\ell}[\mathbb{C}] \mathbb{C}$
is a *positive functional* on the group $*$-algebra $\mathbb{C}[\Gamma]$ if
$\mathrm{Im}\,\tau(a^* a) = 0$ and $0 \le \mathrm{Re}\,\tau(a^* a)$ for every
$a \in \mathbb{C}[\Gamma]$. -/
def IsPositiveFunctional {Γ : Type*} [Group Γ] (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) : Prop :=
  ∀ a : MonoidAlgebra ℂ Γ, (τ (star a * a)).im = 0 ∧ 0 ≤ (τ (star a * a)).re

@[simp, grind =]
lemma isPositiveFunctional_iff {Γ : Type*} [Group Γ] (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsPositiveFunctional τ ↔
      ∀ a : MonoidAlgebra ℂ Γ, (τ (star a * a)).im = 0 ∧ 0 ≤ (τ (star a * a)).re :=
  Iff.rfl

namespace IsPositiveFunctional

variable {Γ : Type*} [Group Γ] {τ τ₁ τ₂ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ}

/-- Vanishing imaginary part $\mathrm{Im}\,\tau(a^* a) = 0$ for a positive functional $\tau$. -/
lemma im_map_star_mul_self (hτ : IsPositiveFunctional τ) (a : MonoidAlgebra ℂ Γ) :
    (τ (star a * a)).im = 0 :=
  (hτ a).1

/-- Nonnegative real part $0 \le \mathrm{Re}\,\tau(a^* a)$ for a positive functional $\tau$. -/
lemma re_map_star_mul_self_nonneg (hτ : IsPositiveFunctional τ) (a : MonoidAlgebra ℂ Γ) :
    0 ≤ (τ (star a * a)).re :=
  (hτ a).2

/-- For a positive functional $\tau$, $\tau(a^* a)$ equals its real part coerced to
$\mathbb{C}$. -/
lemma coe_re_map_star_mul_self (hτ : IsPositiveFunctional τ) (a : MonoidAlgebra ℂ Γ) :
    ((τ (star a * a)).re : ℂ) = τ (star a * a) := by
  apply Complex.ext <;> simp [hτ.im_map_star_mul_self a]

/-- For a positive functional $\tau$, $0 \le \tau(a^* a)$ in the complex partial order. -/
lemma map_star_mul_self_nonneg (hτ : IsPositiveFunctional τ) (a : MonoidAlgebra ℂ Γ) :
    (0 : ℂ) ≤ τ (star a * a) :=
  Complex.nonneg_iff.mpr ⟨hτ.re_map_star_mul_self_nonneg a, (hτ.im_map_star_mul_self a).symm⟩

/-- The zero functional on $\mathbb{C}[\Gamma]$ is a positive functional. -/
lemma zero : IsPositiveFunctional (0 : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :=
  fun _ ↦ by simp

/-- The sum of two positive functionals on $\mathbb{C}[\Gamma]$ is a positive functional. -/
lemma add (h₁ : IsPositiveFunctional τ₁) (h₂ : IsPositiveFunctional τ₂) :
    IsPositiveFunctional (τ₁ + τ₂) := fun a ↦ by
  simp only [LinearMap.add_apply, Complex.add_im, Complex.add_re,
    h₁.im_map_star_mul_self a, h₂.im_map_star_mul_self a, add_zero, true_and]
  exact add_nonneg (h₁.re_map_star_mul_self_nonneg a) (h₂.re_map_star_mul_self_nonneg a)

/-- Scaling a positive functional on $\mathbb{C}[\Gamma]$ by a nonnegative real scalar $t \ge 0$
yields a positive functional. -/
lemma smul_of_nonneg (hτ : IsPositiveFunctional τ) {t : ℝ} (ht : 0 ≤ t) :
    IsPositiveFunctional (t • τ) := fun a ↦ by
  simp only [LinearMap.smul_apply, Complex.real_smul, Complex.im_ofReal_mul,
    Complex.re_ofReal_mul, hτ.im_map_star_mul_self a, mul_zero, true_and]
  exact mul_nonneg ht (hτ.re_map_star_mul_self_nonneg a)

end IsPositiveFunctional

/-- An algebraic *state* on the complex group $*$-algebra $\mathbb{C}[\Gamma]$ is a positive
functional $\tau$ normalized by $\tau(1) = 1$. -/
def IsState {Γ : Type*} [Group Γ] (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) : Prop :=
  IsPositiveFunctional τ ∧ τ 1 = 1

@[simp, grind =]
lemma isState_iff {Γ : Type*} [Group Γ] (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsState τ ↔ IsPositiveFunctional τ ∧ τ 1 = 1 :=
  Iff.rfl

/-- Every state on $\mathbb{C}[\Gamma]$ is a positive functional. -/
lemma IsState.isPositiveFunctional {Γ : Type*} [Group Γ] {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ}
    (hτ : IsState τ) :
    IsPositiveFunctional τ :=
  hτ.1

/-- Normalization $\tau(1) = 1$ of a state on $\mathbb{C}[\Gamma]$. -/
lemma IsState.map_one {Γ : Type*} [Group Γ] {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ} (hτ : IsState τ) :
    τ 1 = 1 :=
  hτ.2

/-- A *tracial state* on the complex group $*$-algebra $\mathbb{C}[\Gamma]$ is a state $\tau$
satisfying $\tau(a b) = \tau(b a)$ for all $a, b \in \mathbb{C}[\Gamma]$. -/
def IsTracialState {Γ : Type*} [Group Γ] (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) : Prop :=
  IsState τ ∧ ∀ a b : MonoidAlgebra ℂ Γ, τ (a * b) = τ (b * a)

@[simp, grind =]
lemma isTracialState_iff {Γ : Type*} [Group Γ] (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsTracialState τ ↔ IsState τ ∧ ∀ a b : MonoidAlgebra ℂ Γ, τ (a * b) = τ (b * a) :=
  Iff.rfl

namespace IsTracialState

variable {Γ : Type*} [Group Γ] {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ}

/-- Underlying state property of a tracial state on $\mathbb{C}[\Gamma]$. -/
lemma isState (hτ : IsTracialState τ) : IsState τ :=
  hτ.1

/-- Underlying positive-functional property of a tracial state on $\mathbb{C}[\Gamma]$. -/
lemma isPositiveFunctional (hτ : IsTracialState τ) : IsPositiveFunctional τ :=
  hτ.1.1

/-- Normalization $\tau(1) = 1$ of a tracial state on $\mathbb{C}[\Gamma]$. -/
lemma map_one (hτ : IsTracialState τ) : τ 1 = 1 :=
  hτ.1.2

/-- Trace identity $\tau(a b) = \tau(b a)$ for a tracial state on $\mathbb{C}[\Gamma]$. -/
lemma map_mul_comm (hτ : IsTracialState τ) (a b : MonoidAlgebra ℂ Γ) : τ (a * b) = τ (b * a) :=
  hτ.2 a b

end IsTracialState

/-- The set $\mathrm{TS}(\mathbb{C}[\Gamma])$ of all tracial states on $\mathbb{C}[\Gamma]$. -/
def tracialStateSet (Γ : Type*) [Group Γ] : Set (MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :=
  {τ | IsTracialState τ}

/-- Definitional unfolding of `MonoidAlgebra.tracialStateSet`. -/
lemma tracialStateSet_def (Γ : Type*) [Group Γ] :
    tracialStateSet Γ = {τ | IsTracialState τ} :=
  rfl

@[simp, grind =]
lemma mem_tracialStateSet_iff {Γ : Type*} [Group Γ] {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ} :
    τ ∈ tracialStateSet Γ ↔ IsTracialState τ :=
  Iff.rfl

end StateDefs

section TracialStateBridge

variable {Γ : Type*} [Group Γ]

/-- **Complex-order characterization of positive functionals**: a $\mathbb{C}$-linear functional
$\tau : \mathbb{C}[\Gamma] \to_{\ell}[\mathbb{C}] \mathbb{C}$ is a positive functional if and only
if $0 \le \tau(a^* a)$ in the complex partial order for every $a \in \mathbb{C}[\Gamma]$. -/
theorem isPositiveFunctional_iff_nonneg (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsPositiveFunctional τ ↔ ∀ a : MonoidAlgebra ℂ Γ, (0 : ℂ) ≤ τ (star a * a) := by
  rw [isPositiveFunctional_iff]
  refine forall_congr' fun a ↦ ?_
  rw [Complex.nonneg_iff, eq_comm, and_comm]

/-- **Hermitian symmetry of positive functionals**: if $\tau$ is a positive functional on
$\mathbb{C}[\Gamma]$, then $\tau(a^* b) = \overline{\tau(b^* a)}$ for all
$a, b \in \mathbb{C}[\Gamma]$. -/
theorem IsPositiveFunctional.map_star_mul_symm {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ}
    (hτ : IsPositiveFunctional τ) (a b : MonoidAlgebra ℂ Γ) :
    τ (star a * b) = star (τ (star b * a)) :=
  (τ.star_map_star_mul ((isPositiveFunctional_iff_nonneg τ).mp hτ) b a).symm

/-- **Cauchy–Schwarz inequality for positive functionals**: if $\tau$ is a positive functional on
$\mathbb{C}[\Gamma]$, then
$\|\tau(a^* b)\|^2 \le \mathrm{Re}\,\tau(a^* a)\,\mathrm{Re}\,\tau(b^* b)$ for all
$a, b \in \mathbb{C}[\Gamma]$. -/
theorem IsPositiveFunctional.norm_map_star_mul_sq_le {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ}
    (hτ : IsPositiveFunctional τ) (a b : MonoidAlgebra ℂ Γ) :
    ‖τ (star a * b)‖ ^ 2 ≤ (τ (star a * a)).re * (τ (star b * b)).re := by
  have hcs := τ.norm_map_star_mul_sq_le ((isPositiveFunctional_iff_nonneg τ).mp hτ) a b
  rwa [← Complex.re_eq_norm.mpr (hτ.map_star_mul_self_nonneg a),
    ← Complex.re_eq_norm.mpr (hτ.map_star_mul_self_nonneg b)] at hcs

/-- Evaluation of $\widetilde{\varphi}(a^* a)$ on a finite sum
$a = \sum_{i=1}^n c_i \delta_{g_i}$ equals the Hermitian quadratic form
$\sum_{i,j=1}^n c_i \overline{c_j}\,\varphi(g_j^{-1} g_i)$. -/
lemma groupLinear_star_mul_self_sum (φ : Γ → ℂ) {n : ℕ} (g : Fin n → Γ) (c : Fin n → ℂ) :
    groupLinear φ
        (star (∑ i : Fin n, single (g i) (c i)) * ∑ i : Fin n, single (g i) (c i)) =
      ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i) := by
  rw [star_sum, Finset.sum_mul]
  simp only [star_single_group, Finset.mul_sum, single_mul_single, map_sum,
    groupLinear_single, mul_comm (star (c _))]
  exact Finset.sum_comm

/-- **Bridge between positive functionals and functions of positive type**: the linear extension
$\widetilde{\varphi}$ is a positive functional on $\mathbb{C}[\Gamma]$ if and only if $\varphi$ is
of positive type on $\Gamma$. -/
theorem isPositiveFunctional_groupLinear_iff (φ : Γ → ℂ) :
    IsPositiveFunctional (groupLinear φ) ↔ Group.IsPositiveType φ := by
  rw [isPositiveFunctional_iff, Group.isPositiveType_iff]
  constructor
  · intro h n g c
    rw [← groupLinear_star_mul_self_sum]
    exact h (∑ i : Fin n, single (g i) (c i))
  · intro h a
    let s := a.coeff.support
    let e : Fin s.card ≃ s := s.equivFin.symm
    have ha : a = ∑ i : Fin s.card, single (e i).val (a.coeff (e i).val) := by
      have hsum : (∑ i : Fin s.card, single (e i).val (a.coeff (e i).val)) =
          ∑ x ∈ s.attach, single x.val (a.coeff x.val) :=
        e.sum_comp (fun x ↦ single x.val (a.coeff x.val))
      rw [hsum, Finset.sum_attach s (fun γ ↦ single γ (a.coeff γ))]
      exact (sum_coeff_single a).symm
    rw [ha, groupLinear_star_mul_self_sum]
    exact h s.card (fun i ↦ (e i).val) (fun i ↦ a.coeff (e i).val)

/-- A $\mathbb{C}$-linear functional $\tau$ on $\mathbb{C}[\Gamma]$ is positive if and only if its
basis restriction `groupRestrict τ` is of positive type on $\Gamma$. -/
theorem isPositiveFunctional_iff_isPositiveType_groupRestrict (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsPositiveFunctional τ ↔ Group.IsPositiveType (groupRestrict τ) := by
  rw [← isPositiveFunctional_groupLinear_iff, groupLinear_groupRestrict]

/-- **Bridge between group-algebra states and normalized functions of positive type**: the linear
extension $\widetilde{\varphi}$ is a state on $\mathbb{C}[\Gamma]$ if and only if $\varphi$ is of
positive type on $\Gamma$ and $\varphi(1) = 1$. -/
theorem isState_groupLinear_iff (φ : Γ → ℂ) :
    IsState (groupLinear φ) ↔ Group.IsPositiveType φ ∧ φ 1 = 1 := by
  rw [isState_iff, isPositiveFunctional_groupLinear_iff, groupLinear_one]

/-- A $\mathbb{C}$-linear functional $\tau$ on $\mathbb{C}[\Gamma]$ is a state if and only if
`groupRestrict τ` is of positive type and normalized at $1$. -/
theorem isState_iff_groupRestrict (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsState τ ↔ Group.IsPositiveType (groupRestrict τ) ∧ groupRestrict τ 1 = 1 := by
  rw [← isState_groupLinear_iff, groupLinear_groupRestrict]

/-- **Bridge between tracial states on $\mathbb{C}[\Gamma]$ and group traces**: the linear
extension $\widetilde{\varphi}$ is a tracial state on $\mathbb{C}[\Gamma]$ if and only if
$\varphi \in \mathrm{Tr}(\Gamma)$. -/
theorem isTracialState_groupLinear_iff (φ : Γ → ℂ) :
    IsTracialState (groupLinear φ) ↔ Group.IsGroupTrace φ := by
  rw [isTracialState_iff, isState_groupLinear_iff, Group.isGroupTrace_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h a b ↦ ?_⟩
  · simpa [single_mul_single] using h (single x 1) (single y 1)
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, map_add, map_add, hu, hv]
    | single x c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [mul_add, add_mul, map_add, map_add, hu, hv]
      | single y d => simp [single_mul_single, h x y, mul_comm c d]

/-- A $\mathbb{C}$-linear functional $\tau$ on $\mathbb{C}[\Gamma]$ is a tracial state if and only
if `groupRestrict τ` is a group trace on $\Gamma$. -/
theorem isTracialState_iff_isGroupTrace_groupRestrict (τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :
    IsTracialState τ ↔ Group.IsGroupTrace (groupRestrict τ) := by
  rw [← isTracialState_groupLinear_iff, groupLinear_groupRestrict]

/-- The set $\mathrm{TS}(\mathbb{C}[\Gamma])$ of tracial states on $\mathbb{C}[\Gamma]$ is convex
over $\mathbb{R}$. -/
theorem convex_tracialStateSet : Convex ℝ (tracialStateSet Γ) := by
  intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
  rw [mem_tracialStateSet_iff] at hτ₁ hτ₂ ⊢
  refine ⟨⟨(hτ₁.isPositiveFunctional.smul_of_nonneg ha).add
    (hτ₂.isPositiveFunctional.smul_of_nonneg hb), ?_⟩, fun x y ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, hτ₁.map_one, hτ₂.map_one,
      Complex.real_smul, mul_one]
    exact_mod_cast hab
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, hτ₁.map_mul_comm x y,
      hτ₂.map_mul_comm x y]

/-- Canonical bijection $\mathrm{TS}(\mathbb{C}[\Gamma]) \simeq \mathrm{Tr}(\Gamma)$ between
tracial states on $\mathbb{C}[\Gamma]$ and group traces on $\Gamma$ via restriction to basis
elements. -/
noncomputable def tracialStateEquiv :
    tracialStateSet Γ ≃ Group.groupTraceSet Γ where
  toFun τ := ⟨groupRestrict τ.val,
    Group.mem_groupTraceSet_iff.mpr
      ((isTracialState_iff_isGroupTrace_groupRestrict τ.val).mp
          (mem_tracialStateSet_iff.mp τ.property))⟩
  invFun φ := ⟨groupLinear φ.val,
    mem_tracialStateSet_iff.mpr
      ((isTracialState_groupLinear_iff φ.val).mpr (Group.mem_groupTraceSet_iff.mp φ.property))⟩
  left_inv τ := Subtype.ext (groupLinear_groupRestrict τ.val)
  right_inv φ := Subtype.ext (groupRestrict_groupLinear φ.val)

@[simp, grind =]
lemma tracialStateEquiv_apply (τ : tracialStateSet Γ) :
    (tracialStateEquiv τ).val = groupRestrict τ.val :=
  rfl

/-- Evaluation of `MonoidAlgebra.tracialStateEquiv` at $\gamma \in \Gamma$. -/
lemma tracialStateEquiv_coe_apply (τ : tracialStateSet Γ) (γ : Γ) :
    (tracialStateEquiv τ).val γ = τ.val (single γ 1) :=
  rfl

@[simp, grind =]
lemma tracialStateEquiv_symm_apply (φ : Group.groupTraceSet Γ) :
    (tracialStateEquiv.symm φ).val = groupLinear φ.val :=
  rfl

/-- **Bridge between extremal tracial states on $\mathbb{C}[\Gamma]$ and Thoma characters**: the
linear extension `groupLinear φ` is an $\mathbb{R}$-extreme point of
$\mathrm{TS}(\mathbb{C}[\Gamma])$ if and only if $\varphi \in \mathrm{Char}(\Gamma)$. -/
theorem groupLinear_mem_extremePoints_tracialStateSet_iff {φ : Γ → ℂ} :
    groupLinear φ ∈ (tracialStateSet Γ).extremePoints ℝ ↔ Group.IsGroupCharacter φ := by
  rw [Group.isGroupCharacter_iff, Group.isInvariantCharacter_iff, ← Group.groupTraceSet_def]
  constructor
  · intro hτ
    have htr : φ ∈ Group.groupTraceSet Γ :=
      Group.mem_groupTraceSet_iff.mpr
        ((isTracialState_groupLinear_iff φ).mp (mem_tracialStateSet_iff.mp hτ.1))
    refine ⟨htr, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    let τ₁ := tracialStateEquiv.symm ⟨φ₁, hφ₁⟩
    let τ₂ := tracialStateEquiv.symm ⟨φ₂, hφ₂⟩
    have h_seg : groupLinear φ ∈ openSegment ℝ τ₁.val τ₂.val := ⟨a, b, ha, hb, hab, by
      change a • groupLinear φ₁ + b • groupLinear φ₂ = groupLinear φ
      rw [← groupLinear_smul, ← groupLinear_smul, ← groupLinear_add, hcomb]⟩
    have h_eq : groupLinear φ₁ = groupLinear φ := hτ.2 τ₁.property τ₂.property h_seg
    simpa only [groupRestrict_groupLinear] using congrArg groupRestrict h_eq
  · intro hφ
    refine ⟨(tracialStateEquiv.symm ⟨φ, hφ.1⟩).property,
      fun τ₁ hτ₁ τ₂ hτ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    let φ₁ := tracialStateEquiv ⟨τ₁, hτ₁⟩
    let φ₂ := tracialStateEquiv ⟨τ₂, hτ₂⟩
    have h_seg : φ ∈ openSegment ℝ φ₁.val φ₂.val := ⟨a, b, ha, hb, hab, by
      change a • groupRestrict τ₁ + b • groupRestrict τ₂ = φ
      rw [← groupRestrict_smul, ← groupRestrict_smul, ← groupRestrict_add, hcomb,
        groupRestrict_groupLinear]⟩
    have h_eq : groupRestrict τ₁ = φ := hφ.2 φ₁.property φ₂.property h_seg
    simpa only [groupLinear_groupRestrict] using congrArg groupLinear h_eq

/-- A $\mathbb{C}$-linear functional $\tau$ on $\mathbb{C}[\Gamma]$ is an $\mathbb{R}$-extreme point
of $\mathrm{TS}(\mathbb{C}[\Gamma])$ if and only if its basis restriction `groupRestrict τ` is a
Thoma character on $\Gamma$. -/
theorem mem_extremePoints_tracialStateSet_iff {τ : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ} :
    τ ∈ (tracialStateSet Γ).extremePoints ℝ ↔ Group.IsGroupCharacter (groupRestrict τ) := by
  rw [← groupLinear_mem_extremePoints_tracialStateSet_iff, groupLinear_groupRestrict]

/-- Canonical bijection
$\mathrm{ext}(\mathrm{TS}(\mathbb{C}[\Gamma])) \simeq \mathrm{Char}(\Gamma)$ between extremal
tracial states on $\mathbb{C}[\Gamma]$ and Thoma characters on $\Gamma$. -/
noncomputable def extremalTracialStateEquiv :
    ((tracialStateSet Γ).extremePoints ℝ : Set (MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ)) ≃
      Group.groupCharacterSet Γ where
  toFun τ := ⟨groupRestrict τ.val,
    Group.mem_groupCharacterSet_iff.mpr (mem_extremePoints_tracialStateSet_iff.mp τ.property)⟩
  invFun φ := ⟨groupLinear φ.val,
    groupLinear_mem_extremePoints_tracialStateSet_iff.mpr
      (Group.mem_groupCharacterSet_iff.mp φ.property)⟩
  left_inv τ := Subtype.ext (groupLinear_groupRestrict τ.val)
  right_inv φ := Subtype.ext (groupRestrict_groupLinear φ.val)

@[simp, grind =]
lemma extremalTracialStateEquiv_apply
    (τ : ((tracialStateSet Γ).extremePoints ℝ : Set (MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ))) :
    (extremalTracialStateEquiv τ).val = groupRestrict τ.val :=
  rfl

/-- Evaluation of `MonoidAlgebra.extremalTracialStateEquiv` at $\gamma \in \Gamma$. -/
lemma extremalTracialStateEquiv_coe_apply
    (τ : ((tracialStateSet Γ).extremePoints ℝ : Set (MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ))) (γ : Γ) :
    (extremalTracialStateEquiv τ).val γ = τ.val (single γ 1) :=
  rfl

@[simp, grind =]
lemma extremalTracialStateEquiv_symm_apply (φ : Group.groupCharacterSet Γ) :
    (extremalTracialStateEquiv.symm φ).val = groupLinear φ.val :=
  rfl

end TracialStateBridge

section DiracAndPermWitnesses

/-- On any group $\Gamma$, the linear extension of the Dirac indicator `Group.diracIndicator` is a
tracial state on $\mathbb{C}[\Gamma]$. -/
theorem isTracialState_diracIndicator {Γ : Type*} [Group Γ] :
    IsTracialState (groupLinear (Group.diracIndicator Γ)) :=
  (isTracialState_groupLinear_iff _).mpr Group.isGroupTrace_diracIndicator

/-- On any group $\Gamma$, the linear extension of the constant function $-1$ is not a positive
functional on $\mathbb{C}[\Gamma]$. -/
lemma not_isPositiveFunctional_groupLinear_const_neg_one {Γ : Type*} [Group Γ] :
    ¬ IsPositiveFunctional (groupLinear (fun _ : Γ ↦ (-1 : ℂ))) := by
  rw [isPositiveFunctional_groupLinear_iff]
  exact Group.not_isPositiveType_const_neg_one

/-- On any group $\Gamma$, the zero functional $0$ is not a state on $\mathbb{C}[\Gamma]$. -/
lemma not_isState_zero {Γ : Type*} [Group Γ] :
    ¬ IsState (0 : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :=
  fun h ↦ zero_ne_one h.map_one

/-- On any group $\Gamma$, the zero functional $0$ is not a tracial state on
$\mathbb{C}[\Gamma]$. -/
lemma not_isTracialState_zero {Γ : Type*} [Group Γ] :
    ¬ IsTracialState (0 : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) :=
  fun h ↦ not_isState_zero h.isState

/-- On any group $\Gamma$, the zero functional $0$ is not an extremal tracial state on
$\mathbb{C}[\Gamma]$. -/
lemma zero_notMem_extremePoints_tracialStateSet {Γ : Type*} [Group Γ] :
    (0 : MonoidAlgebra ℂ Γ →ₗ[ℂ] ℂ) ∉ (tracialStateSet Γ).extremePoints ℝ :=
  fun h ↦ not_isTracialState_zero h.1

/-- On $\mathbb{C}[S_3]$ for $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, the Dirac tracial state
vanishes at the transposition basis element $\delta_{(0\,1)}$. -/
lemma groupLinear_diracIndicator_permFin3_swap_eq_zero :
    groupLinear (Group.diracIndicator (Equiv.Perm (Fin 3)))
      (single (Equiv.swap 0 1) 1) = 0 := by
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  rw [groupLinear_single, one_mul, Group.diracIndicator_of_ne_one hne]

/-- On $\mathbb{C}[S_3]$ for $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, the Dirac tracial state
does not equal $1$ at the transposition basis element $\delta_{(0\,1)}$. -/
lemma groupLinear_diracIndicator_permFin3_swap_ne_one :
    groupLinear (Group.diracIndicator (Equiv.Perm (Fin 3)))
      (single (Equiv.swap 0 1) 1) ≠ 1 := by
  rw [groupLinear_diracIndicator_permFin3_swap_eq_zero]
  exact zero_ne_one

/-- Non-constant witness for `MonoidAlgebra.IsPositiveFunctional` on the non-abelian group algebra
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_isPositiveFunctional_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ,
      IsPositiveFunctional τ ∧ τ (single (Equiv.swap 0 1) 1) ≠ 1 :=
  ⟨groupLinear (Group.diracIndicator (Equiv.Perm (Fin 3))),
    isTracialState_diracIndicator.isPositiveFunctional,
    groupLinear_diracIndicator_permFin3_swap_ne_one⟩

/-- Non-tautology witness for `MonoidAlgebra.IsPositiveFunctional` on
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_not_isPositiveFunctional_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ, ¬ IsPositiveFunctional τ :=
  ⟨groupLinear (fun _ ↦ -1), not_isPositiveFunctional_groupLinear_const_neg_one⟩

/-- Non-constant witness for `MonoidAlgebra.IsState` on the non-abelian group algebra
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_isState_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ,
      IsState τ ∧ τ (single (Equiv.swap 0 1) 1) ≠ 1 :=
  ⟨groupLinear (Group.diracIndicator (Equiv.Perm (Fin 3))),
    isTracialState_diracIndicator.isState,
    groupLinear_diracIndicator_permFin3_swap_ne_one⟩

/-- Non-tautology witness for `MonoidAlgebra.IsState` on
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_not_isState_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ, ¬ IsState τ :=
  ⟨0, not_isState_zero⟩

/-- Non-constant witness for `MonoidAlgebra.IsTracialState` on the non-abelian group algebra
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_isTracialState_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ,
      IsTracialState τ ∧ τ (single (Equiv.swap 0 1) 1) ≠ 1 :=
  ⟨groupLinear (Group.diracIndicator (Equiv.Perm (Fin 3))),
    isTracialState_diracIndicator,
    groupLinear_diracIndicator_permFin3_swap_ne_one⟩

/-- Non-tautology witness for `MonoidAlgebra.IsTracialState` on
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_not_isTracialState_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ, ¬ IsTracialState τ :=
  ⟨0, not_isTracialState_zero⟩

/-- On $\mathbb{C}[S_3]$ for $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, the linear extension of
the alternating sign character `Group.permSignChar` is an extremal tracial state. -/
theorem groupLinear_permSignChar_mem_extremePoints_tracialStateSet :
    groupLinear Group.permSignChar ∈
      (tracialStateSet (Equiv.Perm (Fin 3))).extremePoints ℝ :=
  groupLinear_mem_extremePoints_tracialStateSet_iff.mpr Group.isGroupCharacter_permSignChar

/-- Non-constant witness for extremal tracial states on the non-abelian group algebra
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_mem_extremePoints_tracialStateSet_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ,
      τ ∈ (tracialStateSet (Equiv.Perm (Fin 3))).extremePoints ℝ ∧
        τ (single (Equiv.swap 0 1) 1) ≠ 1 := by
  refine ⟨groupLinear Group.permSignChar,
    groupLinear_permSignChar_mem_extremePoints_tracialStateSet, ?_⟩
  rw [groupLinear_single, one_mul, Group.permSignChar_swap_eq_neg_one]
  norm_num

/-- Non-tautology witness for extremal tracial states on
$\mathbb{C}[\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)]$. -/
lemma exists_notMem_extremePoints_tracialStateSet_permFin3 :
    ∃ τ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₗ[ℂ] ℂ,
      τ ∉ (tracialStateSet (Equiv.Perm (Fin 3))).extremePoints ℝ :=
  ⟨0, zero_notMem_extremePoints_tracialStateSet⟩

end DiracAndPermWitnesses

end MonoidAlgebra

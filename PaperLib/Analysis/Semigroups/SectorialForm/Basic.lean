/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import PaperLib.Analysis.Semigroups.CommutingPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Closed Accretive Sesquilinear Forms and Kato's First Representation Theorem
Foundational theory of densely defined, accretive, continuous, closed sesquilinear forms on a
complex Hilbert space `H`, following Kato's First Representation Theorem and Ouhabaz's treatment
of sectorial forms and associated contraction semigroups.

In Mathlib's `InnerProductSpace ℂ H` convention, `⟪x, y⟫_ℂ` is conjugate-linear in the first
argument and linear in the second. Accordingly, a sesquilinear form `a.form` is bundled as
`a.domain →ₗ[ℂ] a.domain →ₗ⋆[ℂ] ℂ` (linear in the first argument, conjugate-linear in the second),
so the operator representation reads `a.form u ψ = ⟪(ψ : H), L u⟫_ℂ` for `u ∈ D(L)` and
`ψ ∈ D(a)`.

## Main declarations

* `PaperLib.SectorialForm.ClosedAccretiveForm`: densely defined, accretive, continuous, closed
  sesquilinear form on a complex Hilbert space `H`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.formNormSq`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formNorm`, `PaperLib.SectorialForm.FormHilbert`:
  the form norm and complete Hilbert space structure on `a.domain`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.adjoint`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.adjoint_adjoint`: adjoint sesquilinear form
  `a*(u, v) = star (a(v, u))` and its involutivity.
* `PaperLib.SectorialForm.ClosedAccretiveForm.shift`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.IsCoercive`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isCoercive_shift`: nonnegative scalar shifts and
  coercivity.
* `PaperLib.SectorialForm.ClosedAccretiveForm.operator`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.resolvent`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.dense_operator_domain`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isClosed_operator`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isMDissipative_neg_operator`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.adjoint_resolvent`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.operator_adjoint_eq`: Kato's First Representation
  Theorem.
* `PaperLib.SectorialForm.ClosedAccretiveForm.semigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isComplexLinear_semigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.semigroup_generator_eq`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.complexGenerator_semigroup_eq`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.adjoint_semigroup_apply`: associated complex-linear
  contraction semigroup and adjoint semigroup identification.
* `PaperLib.SectorialForm.ClosedAccretiveForm.isSectorialOfAngle_operator_of_isCoercive`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isSectorialOfAngle_operator`: sectoriality of
  `a.operator` at angle `Real.arctan (a.continuityConst * (1 + δ⁻¹)) < π / 2` (coercive case)
  and `π / 2`.
* `PaperLib.SectorialForm.identityForm`, `PaperLib.SectorialForm.zeroForm`: nontrivial witnesses
  on `ℂ`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  doi:10.1007/978-3-642-66282-9.
* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton University Press, 2005,
  doi:10.1515/9781400826483.
* T. Kato, *Nonlinear semigroups and evolution equations*, J. Math. Soc. Japan (1967),
  doi:10.2969/jmsj/01940508.
* E. M. Ouhabaz, *Invariance of closed convex sets and domination criteria for semigroups*,
  Potential Anal. (1996), doi:10.1007/bf00275797.
* Anna Muranova, *$m$-sectorial discrete Laplacians and recurrence of complex-weighted graphs*,
  arXiv:2606.16554 (2026) (CC BY 4.0). -/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.SectorialForm

/-! ### Private complex inner-product helpers -/

section Helpers

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

private lemma dense_eq_of_inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : Submodule ℂ H} (hs : Dense (s : Set H)) {v₁ v₂ : H}
    (h : ∀ ψ : s, ⟪(ψ : H), v₁⟫_ℂ = ⟪(ψ : H), v₂⟫_ℂ) : v₁ = v₂ :=
  hs.eq_of_inner_left ℂ fun ψ hψ ↦ by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h ⟨ψ, hψ⟩)

private lemma complex_eq_of_conjLinear_re_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F G : V →ₗ⋆[ℂ] ℂ} (h : ∀ ψ : V, (F ψ).re = (G ψ).re) (ψ : V) : F ψ = G ψ := by
  apply Complex.ext
  · exact h ψ
  · have hI := h (Complex.I • ψ)
    simp only [map_smulₛₗ, Complex.conj_I, smul_eq_mul, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg] at hI
    exact hI

end Helpers

/-! ### Closed accretive sesquilinear forms -/

/-- A densely defined, accretive, continuous, closed sesquilinear form on a complex Hilbert space
`H`. The form `form : domain →ₗ[ℂ] domain →ₗ⋆[ℂ] ℂ` is linear in its first argument and
conjugate-linear in its second argument. -/
structure ClosedAccretiveForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The form domain, a dense complex subspace of `H`. -/
  domain : Submodule ℂ H
  /-- Density of the form domain in `H`. -/
  dense_domain : Dense (domain : Set H)
  /-- The sesquilinear form, linear in the first argument and conjugate-linear in the second. -/
  form : domain →ₗ[ℂ] domain →ₗ⋆[ℂ] ℂ
  /-- Accretivity: `Re a(u, u) ≥ 0` for all `u ∈ D(a)`. -/
  accretive : ∀ u : domain, 0 ≤ (form u u).re
  /-- Continuity constant `M > 0` for `|a(u, v)| ≤ M ‖u‖_a ‖v‖_a`. -/
  continuityConst : ℝ
  /-- Positivity of the continuity constant. -/
  continuityConst_pos : 0 < continuityConst
  /-- Continuity bound with respect to the form norm `‖u‖_a = √(Re a(u, u) + ‖u‖²)`. -/
  continuous_bound : ∀ u v : domain,
    ‖form u v‖ ≤
      continuityConst * Real.sqrt ((form u u).re + ‖(u : H)‖ ^ 2) *
        Real.sqrt ((form v v).re + ‖(v : H)‖ ^ 2)
  /-- Completeness of `domain` under the squared form norm `Re a(u, u) + ‖u‖²`. -/
  isClosed_form : ∀ u : ℕ → domain,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (form (u m - u n) (u m - u n)).re + ‖((u m - u n : domain) : H)‖ ^ 2 < ε) →
    ∃ v : domain, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (form (u n - v) (u n - v)).re + ‖((u n - v : domain) : H)‖ ^ 2 < ε

namespace ClosedAccretiveForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The squared form norm `‖u‖_a² = Re a(u, u) + ‖u‖²` on `a.domain`. -/
def formNormSq (a : ClosedAccretiveForm H) (u : a.domain) : ℝ :=
  (a.form u u).re + ‖(u : H)‖ ^ 2

theorem formNormSq_def (a : ClosedAccretiveForm H) (u : a.domain) :
    a.formNormSq u = (a.form u u).re + ‖(u : H)‖ ^ 2 := by rfl

lemma formNormSq_nonneg (a : ClosedAccretiveForm H) (u : a.domain) : 0 ≤ a.formNormSq u :=
  add_nonneg (a.accretive u) (sq_nonneg _)

lemma norm_sq_le_formNormSq (a : ClosedAccretiveForm H) (u : a.domain) :
    ‖(u : H)‖ ^ 2 ≤ a.formNormSq u :=
  le_add_of_nonneg_left (a.accretive u)

lemma re_form_le_formNormSq (a : ClosedAccretiveForm H) (u : a.domain) :
    (a.form u u).re ≤ a.formNormSq u :=
  le_add_of_nonneg_right (sq_nonneg _)

/-- The form norm `‖u‖_a = √(Re a(u, u) + ‖u‖²)` on `a.domain`. -/
def formNorm (a : ClosedAccretiveForm H) (u : a.domain) : ℝ :=
  Real.sqrt (a.formNormSq u)

theorem formNorm_def (a : ClosedAccretiveForm H) (u : a.domain) :
    a.formNorm u = Real.sqrt (a.formNormSq u) := by rfl

lemma formNorm_nonneg (a : ClosedAccretiveForm H) (u : a.domain) : 0 ≤ a.formNorm u :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma formNorm_sq (a : ClosedAccretiveForm H) (u : a.domain) :
    a.formNorm u ^ 2 = a.formNormSq u :=
  Real.sq_sqrt (a.formNormSq_nonneg u)

lemma norm_le_formNorm (a : ClosedAccretiveForm H) (u : a.domain) :
    ‖(u : H)‖ ≤ a.formNorm u := by
  have hsq : ‖(u : H)‖ ^ 2 ≤ a.formNorm u ^ 2 := by
    rw [a.formNorm_sq]; exact a.norm_sq_le_formNormSq u
  nlinarith [norm_nonneg (u : H), a.formNorm_nonneg u]

lemma norm_form_le (a : ClosedAccretiveForm H) (u v : a.domain) :
    ‖a.form u v‖ ≤ a.continuityConst * a.formNorm u * a.formNorm v :=
  a.continuous_bound u v

end ClosedAccretiveForm

/-! ### The form Hilbert space `FormHilbert a` -/

/-- Wrapper equipping `a.domain` with the complete Hilbert space inner product
`⟪u, v⟫_a = (a(v, u) + star (a(u, v))) / 2 + ⟪u, v⟫_H`, whose induced norm is `a.formNorm`. -/
@[ext]
structure FormHilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : ClosedAccretiveForm H) where
  /-- The underlying element of the form domain `a.domain`. -/
  val : a.domain

namespace FormHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {a : ClosedAccretiveForm H}

instance : AddCommGroup (FormHilbert a) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := FormHilbert.ext (add_assoc _ _ _)
  zero_add _ := FormHilbert.ext (zero_add _)
  add_zero _ := FormHilbert.ext (add_zero _)
  add_comm _ _ := FormHilbert.ext (add_comm _ _)
  neg_add_cancel _ := FormHilbert.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FormHilbert.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormHilbert.ext (zero_nsmul _)
  nsmul_succ _ _ := FormHilbert.ext (succ_nsmul _ _)
  zsmul_zero' _ := FormHilbert.ext (zero_zsmul _)
  zsmul_succ' _ _ := FormHilbert.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := FormHilbert.ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℂ (FormHilbert a) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := FormHilbert.ext (one_smul _ _)
  mul_smul _ _ _ := FormHilbert.ext (mul_smul _ _ _)
  smul_zero _ := FormHilbert.ext (smul_zero _)
  smul_add _ _ _ := FormHilbert.ext (smul_add _ _ _)
  add_smul _ _ _ := FormHilbert.ext (add_smul _ _ _)
  zero_smul _ := FormHilbert.ext (zero_smul _ _)

@[simp, grind =] lemma val_zero : (0 : FormHilbert a).val = 0 := rfl

@[simp, grind =] lemma val_add (u v : FormHilbert a) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] lemma val_neg (u : FormHilbert a) : (-u).val = -u.val := rfl

@[simp, grind =] lemma val_sub (u v : FormHilbert a) : (u - v).val = u.val - v.val := rfl

@[simp, grind =] lemma val_smul (c : ℂ) (u : FormHilbert a) : (c • u).val = c • u.val := rfl

/-- The Hermitian inner product on `FormHilbert a`. -/
def formInner (u v : FormHilbert a) : ℂ :=
  (a.form v.val u.val + star (a.form u.val v.val)) / 2 + ⟪(u.val : H), (v.val : H)⟫_ℂ

lemma re_formInner_self (u : FormHilbert a) :
    (formInner u u).re = a.formNormSq u.val := by
  rw [formInner, ClosedAccretiveForm.formNormSq_def, Complex.add_re, Complex.div_ofNat_re,
    Complex.add_re, Complex.star_def, Complex.conj_re, re_inner_self_eq_norm_sq]
  ring

/-- The `InnerProductSpace.Core` structure underlying `FormHilbert a`. -/
@[instance_reducible]
def formCore (a : ClosedAccretiveForm H) : InnerProductSpace.Core ℂ (FormHilbert a) where
  inner := formInner
  conj_inner_symm u v := by
    simp only [formInner, map_add, map_div₀, map_ofNat, inner_conj_symm, Complex.star_def,
      starRingEnd_self_apply]; ring
  re_inner_nonneg u := by
    rw [RCLike.re_to_complex, re_formInner_self]; exact a.formNormSq_nonneg u.val
  add_left u v w := by
    simp only [formInner, val_add, map_add, LinearMap.add_apply, Submodule.coe_add,
      inner_add_left, star_add]; ring
  smul_left u v c := by
    simp only [formInner, val_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      Submodule.coe_smul, inner_smul_left, star_mul', RCLike.star_def, RingHom.id_apply]; ring
  definite u hu := by
    have hre : a.formNormSq u.val = 0 := by rw [← re_formInner_self, hu, Complex.zero_re]
    have hsq : ‖(u.val : H)‖ ^ 2 ≤ 0 := hre ▸ a.norm_sq_le_formNormSq u.val
    have hn : ‖(u.val : H)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (u.val : H)]) (norm_nonneg _)
    exact FormHilbert.ext (Subtype.ext (norm_eq_zero.mp hn))

instance instNormedAddCommGroup : NormedAddCommGroup (FormHilbert a) :=
  (formCore a).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℂ (FormHilbert a) :=
  let _ := formCore a
  { toInner := (formCore a).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)).norm_smul_le
    norm_sq_eq_re_inner u := by
      change (Real.sqrt (RCLike.re (formInner u u))) ^ 2 = RCLike.re (formInner u u)
      rw [RCLike.re_to_complex, re_formInner_self]
      exact Real.sq_sqrt (a.formNormSq_nonneg u.val)
    conj_inner_symm := (formCore a).conj_inner_symm
    add_left := (formCore a).add_left
    smul_left := (formCore a).smul_left }

@[grind =]
theorem inner_def (u v : FormHilbert a) :
    ⟪u, v⟫_ℂ = (a.form v.val u.val + star (a.form u.val v.val)) / 2 +
      ⟪(u.val : H), (v.val : H)⟫_ℂ := by rfl

@[simp, grind =]
theorem norm_eq_formNorm (u : FormHilbert a) : ‖u‖ = a.formNorm u.val := by
  change Real.sqrt (RCLike.re (formInner u u)) = Real.sqrt (a.formNormSq u.val)
  rw [RCLike.re_to_complex, re_formInner_self]

theorem norm_sq_eq_formNormSq (u : FormHilbert a) : ‖u‖ ^ 2 = a.formNormSq u.val := by
  rw [norm_eq_formNorm, a.formNorm_sq]

theorem norm_val_le (u : FormHilbert a) : ‖(u.val : H)‖ ≤ ‖u‖ := by
  rw [norm_eq_formNorm]; exact a.norm_le_formNorm u.val

instance instCompleteSpace : CompleteSpace (FormHilbert a) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (a.form ((u m).val - (u n).val) ((u m).val - (u n).val)).re +
        ‖(((u m).val - (u n).val : a.domain) : H)‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : ‖u m - u n‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN m hm n hn
    have hsq : ‖u m - u n‖ ^ 2 < ε :=
      (by nlinarith [norm_nonneg (u m - u n)] : ‖u m - u n‖ ^ 2 < (Real.sqrt ε) ^ 2).trans_eq
        (Real.sq_sqrt hε.le)
    simpa [norm_sq_eq_formNormSq, ClosedAccretiveForm.formNormSq_def] using hsq
  obtain ⟨v, hv⟩ := a.isClosed_form (fun n ↦ (u n).val) hc
  refine ⟨⟨v⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hv (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq_formNorm, ClosedAccretiveForm.formNorm_def]
  exact (Real.sqrt_lt' hε).mpr (hN n hn)

/-- Continuous 1-Lipschitz inclusion of `FormHilbert a` into the ambient Hilbert space `H`. -/
def toH (a : ClosedAccretiveForm H) : FormHilbert a →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : H)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using u.norm_val_le)

@[simp, grind =]
theorem toH_apply (u : FormHilbert a) : toH a u = (u.val : H) := by rfl

end FormHilbert

/-! ### Adjoint form, scalar shift, and coercivity -/

namespace ClosedAccretiveForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint sesquilinear form `a*(u, v) = star (a(v, u))` on the same domain `a.domain`. -/
@[expose]
def adjoint (a : ClosedAccretiveForm H) : ClosedAccretiveForm H where
  domain := a.domain
  dense_domain := a.dense_domain
  form :=
    { toFun := fun u ↦
        { toFun := fun v ↦ star (a.form v u)
          map_add' := fun v₁ v₂ ↦ by simp [map_add]
          map_smul' := fun c v ↦ by simp [map_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
      map_smul' := fun c u ↦ by ext v; simp [map_smulₛₗ] }
  accretive u := by simpa only [LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def,
    Complex.conj_re] using a.accretive u
  continuityConst := a.continuityConst
  continuityConst_pos := a.continuityConst_pos
  continuous_bound u v := by
    have h := a.continuous_bound v u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def, Complex.norm_conj,
      Complex.conj_re]
    linarith
  isClosed_form u hu := by
    have hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        (a.form (u m - u n) (u m - u n)).re + ‖((u m - u n : a.domain) : H)‖ ^ 2 < ε := by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def, Complex.conj_re] using hu
    obtain ⟨v, hv⟩ := a.isClosed_form u hc
    exact ⟨v, by simpa only [LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def,
      Complex.conj_re] using hv⟩

@[simp, grind =]
theorem adjoint_domain (a : ClosedAccretiveForm H) : a.adjoint.domain = a.domain := rfl

@[grind =]
theorem adjoint_form_apply (a : ClosedAccretiveForm H) (u v : a.adjoint.domain) :
    a.adjoint.form u v = star (a.form v u) := rfl

@[simp, grind =]
theorem adjoint_continuityConst (a : ClosedAccretiveForm H) :
    a.adjoint.continuityConst = a.continuityConst := rfl

/-- Taking the adjoint of a closed accretive form is an involution. -/
@[simp, grind =]
theorem adjoint_adjoint (a : ClosedAccretiveForm H) : a.adjoint.adjoint = a := by
  rcases a with ⟨dom, hdense, f, hacc, c, hc, hcont, hcl⟩
  dsimp only [adjoint]
  congr 1
  exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ star_star (f u v)

/-- The nonnegative scalar shift `a_κ(u, v) = a(u, v) + κ ⟪v, u⟫_ℂ` for `κ ≥ 0`. -/
@[expose]
def shift (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ) : ClosedAccretiveForm H where
  domain := a.domain
  dense_domain := a.dense_domain
  form :=
    { toFun := fun u ↦
        { toFun := fun v ↦ a.form u v + (κ : ℂ) * ⟪(v : H), (u : H)⟫_ℂ
          map_add' := fun v₁ v₂ ↦ by simp only [map_add, Submodule.coe_add, inner_add_left]; ring
          map_smul' := fun c v ↦ by
            simp only [map_smulₛₗ, Submodule.coe_smul, inner_smul_left, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
          Submodule.coe_add, inner_add_right]; ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
          Submodule.coe_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  accretive u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.re_ofReal_mul,
      re_inner_self_eq_norm_sq]
    exact add_nonneg (a.accretive u) (mul_nonneg hκ (sq_nonneg _))
  continuityConst := a.continuityConst + κ
  continuityConst_pos := by linarith [a.continuityConst_pos]
  continuous_bound u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.re_ofReal_mul,
      re_inner_self_eq_norm_sq]
    set nu' := Real.sqrt ((a.form u u).re + κ * ‖(u : H)‖ ^ 2 + ‖(u : H)‖ ^ 2)
    set nv' := Real.sqrt ((a.form v v).re + κ * ‖(v : H)‖ ^ 2 + ‖(v : H)‖ ^ 2)
    have hnu : a.formNorm u ≤ nu' :=
      Real.sqrt_le_sqrt (by rw [formNormSq_def]; nlinarith [sq_nonneg ‖(u : H)‖])
    have hnv : a.formNorm v ≤ nv' :=
      Real.sqrt_le_sqrt (by rw [formNormSq_def]; nlinarith [sq_nonneg ‖(v : H)‖])
    have hu : ‖(u : H)‖ ≤ nu' := (a.norm_le_formNorm u).trans hnu
    have hv : ‖(v : H)‖ ≤ nv' := (a.norm_le_formNorm v).trans hnv
    have h1 : ‖a.form u v‖ ≤ a.continuityConst * nu' * nv' := by
      have h0 := a.norm_form_le u v
      have hmul : a.formNorm u * a.formNorm v ≤ nu' * nv' :=
        mul_le_mul hnu hnv (a.formNorm_nonneg v) (Real.sqrt_nonneg _)
      have hmul' := mul_le_mul_of_nonneg_left hmul a.continuityConst_pos.le
      linarith
    have h2 : ‖(κ : ℂ) * ⟪(v : H), (u : H)⟫_ℂ‖ ≤ κ * nu' * nv' := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
      calc κ * ‖⟪(v : H), (u : H)⟫_ℂ‖ ≤ κ * (‖(v : H)‖ * ‖(u : H)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hκ
        _ ≤ κ * (nv' * nu') :=
            mul_le_mul_of_nonneg_left (mul_le_mul hv hu (norm_nonneg _) (Real.sqrt_nonneg _)) hκ
        _ = κ * nu' * nv' := by ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  isClosed_form u hu := by
    have h1κ : 0 < 1 + κ := by linarith
    have hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        (a.form (u m - u n) (u m - u n)).re + ‖((u m - u n : a.domain) : H)‖ ^ 2 < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.re_ofReal_mul,
        re_inner_self_eq_norm_sq] at h
      nlinarith [sq_nonneg ‖((u m - u n : a.domain) : H)‖]
    obtain ⟨v, hv⟩ := a.isClosed_form u hc
    refine ⟨v, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hv (ε / (1 + κ)) (div_pos hε h1κ)
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.re_ofReal_mul,
      re_inner_self_eq_norm_sq]
    have hlt := (lt_div_iff₀ h1κ).mp (hN n hn)
    nlinarith [a.accretive (u n - v), sq_nonneg ‖((u n - v : a.domain) : H)‖]

@[simp, grind =]
theorem shift_domain (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ) :
    (a.shift hκ).domain = a.domain := rfl

@[grind =]
theorem shift_form_apply (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ)
    (u v : (a.shift hκ).domain) :
    (a.shift hκ).form u v = a.form u v + (κ : ℂ) * ⟪(v : H), (u : H)⟫_ℂ := rfl

/-- Coercivity of a closed accretive form with coercivity constant `δ > 0`:
`δ ‖u‖² ≤ Re a(u, u)` for all `u ∈ a.domain`. -/
def IsCoercive (a : ClosedAccretiveForm H) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ u : a.domain, δ * ‖(u : H)‖ ^ 2 ≤ (a.form u u).re

@[grind =]
lemma isCoercive_iff (a : ClosedAccretiveForm H) (δ : ℝ) :
    a.IsCoercive δ ↔ 0 < δ ∧ ∀ u : a.domain, δ * ‖(u : H)‖ ^ 2 ≤ (a.form u u).re := by rfl

/-- Shifting a closed accretive form by `κ > 0` produces a `κ`-coercive form. -/
theorem isCoercive_shift (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 < κ) :
    (a.shift hκ.le).IsCoercive κ := by
  refine ⟨hκ, fun u ↦ ?_⟩
  rw [shift_form_apply, Complex.add_re, Complex.re_ofReal_mul, re_inner_self_eq_norm_sq]
  linarith [a.accretive u]

@[grind =]
theorem isCoercive_adjoint_iff (a : ClosedAccretiveForm H) (δ : ℝ) :
    a.adjoint.IsCoercive δ ↔ a.IsCoercive δ := by
  simp only [isCoercive_iff, adjoint_form_apply, Complex.star_def, Complex.conj_re]
  rfl

/-! ### Kato's First Representation Theorem -/

/-- The domain of the operator associated with `a` via Kato's First Representation Theorem. -/
@[expose] def operatorDomain (a : ClosedAccretiveForm H) : Submodule ℂ H where
  carrier := {u : H | ∃ hu : u ∈ a.domain, ∃ v : H,
    ∀ ψ : a.domain, a.form ⟨u, hu⟩ ψ = ⟪(ψ : H), v⟫_ℂ}
  zero_mem' := ⟨a.domain.zero_mem, 0, fun ψ ↦ by
    change a.form 0 ψ = ⟪(ψ : H), 0⟫_ℂ; simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, v₁, hv₁⟩ ⟨hu₂, v₂, hv₂⟩
    refine ⟨a.domain.add_mem hu₁ hu₂, v₁ + v₂, fun ψ ↦ ?_⟩
    have hadd : (⟨u₁ + u₂, a.domain.add_mem hu₁ hu₂⟩ : a.domain) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
    rw [hadd, map_add, LinearMap.add_apply, hv₁ ψ, hv₂ ψ, inner_add_right]
  smul_mem' := by
    rintro c u ⟨hu, v, hv⟩
    refine ⟨a.domain.smul_mem c hu, c • v, fun ψ ↦ ?_⟩
    have hsmul : (⟨c • u, a.domain.smul_mem c hu⟩ : a.domain) = c • ⟨u, hu⟩ := rfl
    rw [hsmul, map_smul, LinearMap.smul_apply, hv ψ, inner_smul_right, smul_eq_mul]

/-- The unbounded operator `L : H →ₗ.[ℂ] H` associated with a closed accretive form `a` by Kato's
First Representation Theorem: `u ∈ D(L)` iff `u ∈ D(a)` and there exists `v ∈ H` such that
`a(u, ψ) = ⟪ψ, v⟫_ℂ` for all `ψ ∈ D(a)`, in which case `L u = v`. -/
def operator (a : ClosedAccretiveForm H) : H →ₗ.[ℂ] H where
  domain := a.operatorDomain
  toFun :=
    { toFun := fun u ↦ Classical.choose (Classical.choose_spec u.property)
      map_add' := fun u₁ u₂ ↦ dense_eq_of_inner_right a.dense_domain fun ψ ↦ by
        have h1 := Classical.choose_spec (Classical.choose_spec u₁.property) ψ
        have h2 := Classical.choose_spec (Classical.choose_spec u₂.property) ψ
        have h12 := Classical.choose_spec (Classical.choose_spec (u₁ + u₂).property) ψ
        have hmk : (⟨(u₁ + u₂).val, Classical.choose (u₁ + u₂).property⟩ : a.domain) =
            ⟨u₁.val, Classical.choose u₁.property⟩ + ⟨u₂.val, Classical.choose u₂.property⟩ :=
          Subtype.ext (Submodule.coe_add u₁ u₂)
        rw [← h12, hmk, map_add, LinearMap.add_apply, h1, h2, inner_add_right]
      map_smul' := fun c u ↦ dense_eq_of_inner_right a.dense_domain fun ψ ↦ by
        have h1 := Classical.choose_spec (Classical.choose_spec u.property) ψ
        have hc := Classical.choose_spec (Classical.choose_spec (c • u).property) ψ
        have hmk : (⟨(c • u).val, Classical.choose (c • u).property⟩ : a.domain) =
            c • ⟨u.val, Classical.choose u.property⟩ :=
          Subtype.ext (Submodule.coe_smul c u)
        rw [← hc, RingHom.id_apply, hmk, map_smul, LinearMap.smul_apply, h1, inner_smul_right,
          smul_eq_mul] }

theorem mem_operator_domain_iff (a : ClosedAccretiveForm H) (u : H) :
    u ∈ a.operator.domain ↔
      ∃ hu : u ∈ a.domain, ∃ v : H, ∀ ψ : a.domain, a.form ⟨u, hu⟩ ψ = ⟪(ψ : H), v⟫_ℂ := by rfl

theorem operator_domain_le (a : ClosedAccretiveForm H) : a.operator.domain ≤ a.domain :=
  fun _ hu ↦ Classical.choose hu

/-- Defining identity of Kato's associated operator: `a(u, ψ) = ⟪ψ, L u⟫_ℂ` for `u ∈ D(L)` and
`ψ ∈ D(a)`. -/
theorem form_eq_inner_operator (a : ClosedAccretiveForm H) (u : a.operator.domain)
    (ψ : a.domain) :
    a.form ⟨u.val, a.operator_domain_le u.property⟩ ψ = ⟪(ψ : H), a.operator u⟫_ℂ :=
  Classical.choose_spec (Classical.choose_spec u.property) ψ

theorem operator_apply_eq (a : ClosedAccretiveForm H) (u : a.operator.domain) {v : H}
    (hv : ∀ ψ : a.domain, a.form ⟨u.val, a.operator_domain_le u.property⟩ ψ = ⟪(ψ : H), v⟫_ℂ) :
    a.operator u = v :=
  dense_eq_of_inner_right a.dense_domain fun ψ ↦
    (a.form_eq_inner_operator u ψ).symm.trans (hv ψ)

theorem re_inner_operator_nonneg (a : ClosedAccretiveForm H) (u : a.operator.domain) :
    0 ≤ (⟪(u : H), a.operator u⟫_ℂ).re := by
  rw [← a.form_eq_inner_operator u ⟨u.val, a.operator_domain_le u.property⟩]; exact a.accretive _

theorem re_inner_operator_ge_of_isCoercive (a : ClosedAccretiveForm H) {δ : ℝ}
    (ha : a.IsCoercive δ) (u : a.operator.domain) :
    δ * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), a.operator u⟫_ℂ).re := by
  rw [← a.form_eq_inner_operator u ⟨u.val, a.operator_domain_le u.property⟩]
  exact ha.2 ⟨u.val, a.operator_domain_le u.property⟩

/-! ### Lax–Milgram resolvent construction -/

/-- Real continuous bilinear form `(u, v) ↦ Re(ζ (a(u, v) - z ⟪v, u⟫_ℂ))` on `FormHilbert a`. -/
private def rotatedRealBilin (a : ClosedAccretiveForm H) (z ζ : ℂ) :
    FormHilbert a →L[ℝ] FormHilbert a →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun (u : FormHilbert a) ↦
        ({ toFun := fun (v : FormHilbert a) ↦
            (ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ)).re
           map_add' := fun v₁ v₂ ↦ by
            simp only [FormHilbert.val_add, map_add, Submodule.coe_add, inner_add_left,
              mul_add, Complex.add_re]; ring
           map_smul' := fun (r : ℝ) (v : FormHilbert a) ↦ by
            change (ζ * (a.form u.val ((r : ℂ) • v.val) +
              (-z) * ⟪((r : ℂ) • v.val : H), (u.val : H)⟫_ℂ)).re = _
            simp only [map_smulₛₗ, Complex.conj_ofReal, inner_smul_left, smul_eq_mul,
              RingHom.id_apply]
            rw [show ζ * ((r : ℂ) * a.form u.val v.val +
                  (-z) * ((r : ℂ) * ⟪(v.val : H), (u.val : H)⟫_ℂ)) =
                (r : ℂ) * (ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ))
              by ring, Complex.re_ofReal_mul] } : FormHilbert a →ₗ[ℝ] ℝ)
       map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, FormHilbert.val_add,
          map_add, Submodule.coe_add, inner_add_right, mul_add, Complex.add_re]; ring
       map_smul' := fun (r : ℝ) (u : FormHilbert a) ↦ by
        ext v
        change (ζ * (a.form ((r : ℂ) • u.val) v.val +
          (-z) * ⟪(v.val : H), ((r : ℂ) • u.val : H)⟫_ℂ)).re =
          r * (ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ)).re
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right, smul_eq_mul]
        rw [show ζ * ((r : ℂ) * a.form u.val v.val +
              (-z) * ((r : ℂ) * ⟪(v.val : H), (u.val : H)⟫_ℂ)) =
            (r : ℂ) * (ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ))
          by ring, Complex.re_ofReal_mul] } : FormHilbert a →ₗ[ℝ] FormHilbert a →ₗ[ℝ] ℝ)
    (‖ζ‖ * (a.continuityConst + ‖z‖))
    (fun (u v : FormHilbert a) ↦ by
      change |(ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ)).re| ≤ _
      calc |(ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ)).re|
          ≤ ‖ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖ζ‖ * ‖a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ‖ := norm_mul _ _
        _ ≤ ‖ζ‖ * (‖a.form u.val v.val‖ + ‖(-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖ζ‖ * (a.continuityConst * ‖u‖ * ‖v‖ + ‖z‖ * (‖v‖ * ‖u‖)) := by
            gcongr
            · simpa only [FormHilbert.norm_eq_formNorm] using a.norm_form_le u.val v.val
            · rw [norm_mul, norm_neg]
              gcongr
              exact (norm_inner_le_norm _ _).trans
                (mul_le_mul v.norm_val_le u.norm_val_le (norm_nonneg _) (norm_nonneg _))
        _ = ‖ζ‖ * (a.continuityConst + ‖z‖) * ‖u‖ * ‖v‖ := by ring)

private lemma rotatedRealBilin_apply (a : ClosedAccretiveForm H) (z ζ : ℂ) (u v : FormHilbert a) :
    a.rotatedRealBilin z ζ u v =
      (ζ * (a.form u.val v.val + (-z) * ⟪(v.val : H), (u.val : H)⟫_ℂ)).re := rfl

private lemma rotatedRealBilin_diag_ge (a : ClosedAccretiveForm H)
    {z ζ : ℂ} {c₁ c₂ : ℝ} (h1 : ∀ u : a.domain, c₁ * (a.form u u).re ≤ (ζ * a.form u u).re)
    (h2 : c₂ ≤ (ζ * (-z)).re) (u : FormHilbert a) :
    min c₁ c₂ * ‖u‖ ^ 2 ≤ a.rotatedRealBilin z ζ u u := by
  rw [rotatedRealBilin_apply, FormHilbert.norm_sq_eq_formNormSq, formNormSq_def, mul_add, mul_add,
    Complex.add_re, ← mul_assoc, inner_self_eq_ofReal_norm_sq, mul_comm (ζ * -z),
    Complex.re_ofReal_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (a.accretive u.val)).trans (h1 u.val))
    ((mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg _)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))

private lemma isCoercive_rotatedRealBilin (a : ClosedAccretiveForm H)
    {z ζ : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ u : a.domain, c₁ * (a.form u u).re ≤ (ζ * a.form u u).re)
    (h2 : c₂ ≤ (ζ * (-z)).re) :
    _root_.IsCoercive (a.rotatedRealBilin z ζ) :=
  ⟨min c₁ c₂, lt_min hc₁ hc₂, fun u ↦ by
    rw [mul_assoc, ← sq]; exact a.rotatedRealBilin_diag_ge h1 h2 u⟩

/-- Lax–Milgram solver for `(z • I - L) u = f` under a complex rotation `ζ` making
`Re (ζ (a(u, u) - z ‖u‖²))` strictly coercive on `FormHilbert a`. -/
private theorem exists_isResolventAt_of_rotated_coercive (a : ClosedAccretiveForm H)
    {z ζ : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ u : a.domain, c₁ * (a.form u u).re ≤ (ζ * a.form u u).re)
    (h2 : c₂ ≤ (ζ * (-z)).re) :
    ∃ R : H →L[ℂ] H, LinearPMap.IsResolventAt a.operator z R := by
  let _ : InnerProductSpace ℝ (FormHilbert a) :=
    InnerProductSpace.rclikeToReal ℂ (FormHilbert a)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, Complex.zero_re] at h2; linarith
  have hB_coerc : _root_.IsCoercive (a.rotatedRealBilin z ζ) :=
    a.isCoercive_rotatedRealBilin hc₁ hc₂ h1 h2
  let rhs : H → StrongDual ℝ (FormHilbert a) := fun f ↦
    LinearMap.mkContinuous
      ({ toFun := fun (v : FormHilbert a) ↦ (ζ * ⟪(v.val : H), -f⟫_ℂ).re
         map_add' := fun v₁ v₂ ↦ by
          simp only [FormHilbert.val_add, Submodule.coe_add, inner_add_left, mul_add,
            Complex.add_re]
         map_smul' := fun (r : ℝ) (v : FormHilbert a) ↦ by
          change (ζ * ⟪((r : ℂ) • v.val : H), -f⟫_ℂ).re = _
          simp only [inner_smul_left, Complex.conj_ofReal, smul_eq_mul, RingHom.id_apply]
          rw [show ζ * ((r : ℂ) * ⟪(v.val : H), -f⟫_ℂ) = (r : ℂ) * (ζ * ⟪(v.val : H), -f⟫_ℂ)
            by ring, Complex.re_ofReal_mul] } : FormHilbert a →ₗ[ℝ] ℝ)
      (‖ζ‖ * ‖f‖)
      (fun (v : FormHilbert a) ↦ by
        change |(ζ * ⟪(v.val : H), -f⟫_ℂ).re| ≤ ‖ζ‖ * ‖f‖ * ‖v‖
        calc |(ζ * ⟪(v.val : H), -f⟫_ℂ).re|
            ≤ ‖ζ * ⟪(v.val : H), -f⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ = ‖ζ‖ * ‖⟪(v.val : H), -f⟫_ℂ‖ := norm_mul _ _
          _ ≤ ‖ζ‖ * (‖(v.val : H)‖ * ‖-f‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ ‖ζ‖ * (‖v‖ * ‖f‖) := by rw [norm_neg]; gcongr; exact v.norm_val_le
          _ = ‖ζ‖ * ‖f‖ * ‖v‖ := by ring)
  let sol : H → FormHilbert a := fun f ↦ hB_coerc.solutionOfFunctional (rhs f)
  have hsol_var : ∀ (f : H) (ψ : a.domain),
      a.form (sol f).val ψ + (-z) * ⟪(ψ : H), ((sol f).val : H)⟫_ℂ = ⟪(ψ : H), -f⟫_ℂ := by
    intro f ψ
    have hre : ∀ φ : a.domain,
        (ζ * (a.form (sol f).val φ + (-z) * ⟪(φ : H), ((sol f).val : H)⟫_ℂ)).re =
          (ζ * ⟪(φ : H), -f⟫_ℂ).re := fun φ ↦
      hB_coerc.apply_solutionOfFunctional_eq (rhs f) ⟨φ⟩
    let F : a.domain →ₗ⋆[ℂ] ℂ :=
      { toFun := fun φ ↦ ζ * (a.form (sol f).val φ + (-z) * ⟪(φ : H), ((sol f).val : H)⟫_ℂ)
        map_add' := fun φ₁ φ₂ ↦ by simp only [map_add, Submodule.coe_add, inner_add_left]; ring
        map_smul' := fun c φ ↦ by
          simp only [map_smulₛₗ, Submodule.coe_smul, inner_smul_left, smul_eq_mul]; ring }
    let G : a.domain →ₗ⋆[ℂ] ℂ :=
      { toFun := fun φ ↦ ζ * ⟪(φ : H), -f⟫_ℂ
        map_add' := fun φ₁ φ₂ ↦ by simp only [Submodule.coe_add, inner_add_left, mul_add]
        map_smul' := fun c φ ↦ by
          simp only [Submodule.coe_smul, inner_smul_left, smul_eq_mul]; ring }
    exact mul_left_cancel₀ hζ0 (complex_eq_of_conjLinear_re_eq hre ψ : F ψ = G ψ)
  have hsol_uniq : ∀ (f : H) (u : a.domain),
      (∀ ψ : a.domain, a.form u ψ + (-z) * ⟪(ψ : H), (u : H)⟫_ℂ = ⟪(ψ : H), -f⟫_ℂ) →
      (⟨u⟩ : FormHilbert a) = sol f := fun f u hu ↦
    hB_coerc.eq_solutionOfFunctional fun v ↦ by
      rw [rotatedRealBilin_apply, hu v.val]; rfl
  have hsol_bound : ∀ f : H, ‖((sol f).val : H)‖ ≤ (‖ζ‖ / min c₁ c₂) * ‖f‖ := by
    intro f
    have hmc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    have hhi : rhs f (sol f) ≤ ‖ζ‖ * ‖f‖ * ‖sol f‖ := by
      have hnr : ‖rhs f‖ ≤ ‖ζ‖ * ‖f‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
      exact (le_abs_self _).trans
        (((rhs f).le_opNorm (sol f)).trans (mul_le_mul_of_nonneg_right hnr (norm_nonneg _)))
    have hco : min c₁ c₂ * ‖sol f‖ ^ 2 ≤ ‖ζ‖ * ‖f‖ * ‖sol f‖ :=
      (a.rotatedRealBilin_diag_ge h1 h2 (sol f)).trans
        ((hB_coerc.apply_solutionOfFunctional_eq (rhs f) (sol f)).trans_le hhi)
    refine (sol f).norm_val_le.trans ?_
    rcases eq_or_lt_of_le (norm_nonneg (sol f)) with h0 | hpos
    · rw [← h0]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hmc]; nlinarith
  let R : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun f ↦ ((sol f).val : H)
      map_add' := fun f₁ f₂ ↦ (congrArg (fun w : FormHilbert a ↦ (w.val : H)) <|
        hsol_uniq (f₁ + f₂) ((sol f₁).val + (sol f₂).val) fun ψ ↦ by
          simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right, neg_add]
          linear_combination hsol_var f₁ ψ + hsol_var f₂ ψ).symm
      map_smul' := fun c f ↦ (congrArg (fun w : FormHilbert a ↦ (w.val : H)) <|
        hsol_uniq (c • f) (c • (sol f).val) fun ψ ↦ by
          simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right,
            smul_eq_mul, inner_neg_right]
          have h := congrArg (c * ·) (hsol_var f ψ)
          simp only [inner_neg_right] at h
          linear_combination h).symm }
    (‖ζ‖ / min c₁ c₂) hsol_bound
  have hmem : ∀ f : H, R f ∈ a.operator.domain := fun f ↦
    ⟨(sol f).val.property, z • ((sol f).val : H) - f, fun ψ ↦ by
      have h := hsol_var f ψ
      rw [inner_neg_right] at h
      change a.form (sol f).val ψ = ⟪(ψ : H), z • ((sol f).val : H) - f⟫_ℂ
      rw [inner_sub_right, inner_smul_right]
      linear_combination h⟩
  refine ⟨R, ⟨hmem, fun f ↦ ?_, fun u ↦ ?_⟩⟩
  · have hL : a.operator ⟨R f, hmem f⟩ = z • R f - f :=
      a.operator_apply_eq ⟨R f, hmem f⟩ fun ψ ↦ by
        have h := hsol_var f ψ
        rw [inner_neg_right] at h
        change a.form (sol f).val ψ = ⟪(ψ : H), z • ((sol f).val : H) - f⟫_ℂ
        rw [inner_sub_right, inner_smul_right]
        linear_combination h
    rw [hL, sub_sub_cancel]
  · exact (congrArg (fun w : FormHilbert a ↦ (w.val : H)) <|
      hsol_uniq (z • (u : H) - a.operator u) ⟨u.val, a.operator_domain_le u.property⟩ fun ψ ↦ by
        rw [a.form_eq_inner_operator u ψ, neg_sub, inner_sub_right, inner_smul_right]; ring).symm

theorem neg_ofReal_mem_resolventSet_operator (a : ClosedAccretiveForm H) {lam : ℝ}
    (hlam : 0 < lam) : -(lam : ℂ) ∈ a.operator.continuousResolventSet := by
  obtain ⟨_, hR⟩ := a.exists_isResolventAt_of_rotated_coercive (z := -(lam : ℂ)) (ζ := 1)
    one_pos hlam (fun _ ↦ by simp) (by simp)
  exact hR.mem_continuousResolventSet

/-- The positive-shift resolvent `(L + λ I)⁻¹ : H →L[ℂ] H` for `λ > 0`. -/
def resolvent (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam) : H →L[ℂ] H :=
  -(Classical.choose ((LinearPMap.mem_continuousResolventSet_iff).mp
    (a.neg_ofReal_mem_resolventSet_operator hlam)))

theorem isResolventAt_neg_resolvent (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt a.operator (-(lam : ℂ)) (-(a.resolvent hlam)) := by
  rw [resolvent, neg_neg]
  exact Classical.choose_spec ((LinearPMap.mem_continuousResolventSet_iff).mp
    (a.neg_ofReal_mem_resolventSet_operator hlam))

theorem resolvent_eq_neg_operator_resolvent (a : ClosedAccretiveForm H) {lam : ℝ}
    (hlam : 0 < lam) : a.resolvent hlam = -(a.operator.resolvent (-(lam : ℂ))) := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (a.isResolventAt_neg_resolvent hlam), neg_neg]

theorem resolvent_mem_operator_domain (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) : a.resolvent hlam f ∈ a.operator.domain := by
  simpa only [neg_apply, map_neg, neg_neg] using
    (a.isResolventAt_neg_resolvent hlam).mem_domain (-f)

theorem resolvent_mem_domain (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    a.resolvent hlam f ∈ a.domain :=
  a.operator_domain_le (a.resolvent_mem_operator_domain hlam f)

/-- Operator identity `(L + λ I) R_λ f = f` for the form resolvent. -/
theorem operator_resolvent_add_smul (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) :
    a.operator ⟨a.resolvent hlam f, a.resolvent_mem_operator_domain hlam f⟩ +
      (lam : ℂ) • a.resolvent hlam f = f := by
  have h := (a.isResolventAt_neg_resolvent hlam).smul_sub_apply (-f)
  simp only [neg_apply, map_neg, neg_neg, neg_smul] at h
  have h' := congrArg Neg.neg h
  simp only [neg_sub, sub_neg_eq_add, neg_neg] at h'
  exact h'

/-- Variational characterization of the form resolvent:
`a(R_λ f, ψ) + λ ⟪ψ, R_λ f⟫_ℂ = ⟪ψ, f⟫_ℂ` for all `ψ ∈ D(a)`. -/
theorem form_resolvent_add_smul_inner (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) (ψ : a.domain) :
    a.form ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩ ψ +
      (lam : ℂ) * ⟪(ψ : H), a.resolvent hlam f⟫_ℂ = ⟪(ψ : H), f⟫_ℂ := by
  rw [a.form_eq_inner_operator ⟨a.resolvent hlam f, a.resolvent_mem_operator_domain hlam f⟩ ψ,
    ← inner_smul_right, ← inner_add_right, a.operator_resolvent_add_smul hlam f]

/-- Left-inverse identity `R_λ (L u + λ u) = u` for `u ∈ D(L)`. -/
theorem resolvent_operator_add_smul (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam)
    (u : a.operator.domain) :
    a.resolvent hlam (a.operator u + (lam : ℂ) • (u : H)) = (u : H) := by
  have h := (a.isResolventAt_neg_resolvent hlam).apply_smul_sub u
  simp only [neg_apply, neg_smul] at h
  have hsub : -((lam : ℂ) • (u : H)) - a.operator u = -(a.operator u + (lam : ℂ) • (u : H)) := by
    abel
  rwa [hsub, map_neg, neg_neg] at h

private lemma norm_resolvent_le_of_lower (a : ClosedAccretiveForm H) {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hlow : ∀ u : a.domain, c * ‖(u : H)‖ ^ 2 ≤ (a.form u u).re) :
    ‖a.resolvent hlam‖ ≤ (lam + c)⁻¹ := by
  have hpos : 0 < lam + c := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun f ↦ ?_
  set u := a.resolvent hlam f
  have hvar : (a.form ⟨u, a.resolvent_mem_domain hlam f⟩
      ⟨u, a.resolvent_mem_domain hlam f⟩).re + lam * ‖u‖ ^ 2 = (⟪u, f⟫_ℂ).re := by
    have h := congrArg Complex.re
      (a.form_resolvent_add_smul_inner hlam f ⟨u, a.resolvent_mem_domain hlam f⟩)
    simpa only [u, Complex.add_re, Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] using h
  have hle : (lam + c) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖f‖ := by
    calc (lam + c) * ‖u‖ ^ 2 = c * ‖u‖ ^ 2 + lam * ‖u‖ ^ 2 := by ring
      _ ≤ (a.form ⟨u, a.resolvent_mem_domain hlam f⟩
            ⟨u, a.resolvent_mem_domain hlam f⟩).re + lam * ‖u‖ ^ 2 := by
          gcongr; exact hlow ⟨u, a.resolvent_mem_domain hlam f⟩
      _ = (⟪u, f⟫_ℂ).re := hvar
      _ ≤ ‖⟪u, f⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖f‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hu
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hpos]; nlinarith

/-- Contraction resolvent bound `‖(L + λ I)⁻¹‖ ≤ λ⁻¹` for all `λ > 0`. -/
theorem norm_resolvent_le (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam) :
    ‖a.resolvent hlam‖ ≤ lam⁻¹ := by
  simpa only [add_zero] using
    a.norm_resolvent_le_of_lower hlam le_rfl fun u ↦ by simpa using a.accretive u

/-- Strengthened resolvent bound `‖(L + λ I)⁻¹‖ ≤ (λ + δ)⁻¹` when `a` is `δ`-coercive. -/
theorem norm_resolvent_le_of_isCoercive (a : ClosedAccretiveForm H) {δ : ℝ}
    (ha : a.IsCoercive δ) {lam : ℝ} (hlam : 0 < lam) :
    ‖a.resolvent hlam‖ ≤ (lam + δ)⁻¹ :=
  a.norm_resolvent_le_of_lower hlam ha.1.le ha.2

/-- Closedness of the associated operator `a.operator`. -/
theorem isClosed_operator (a : ClosedAccretiveForm H) : a.operator.IsClosed :=
  (a.isResolventAt_neg_resolvent one_pos).isClosed

/-- Density of `a.operator.domain` inside `FormHilbert a`. -/
theorem dense_operator_domain_formHilbert (a : ClosedAccretiveForm H) :
    Dense {u : FormHilbert a | (u.val : H) ∈ a.operator.domain} := by
  let M : Submodule ℂ (FormHilbert a) :=
    { carrier := {u : FormHilbert a | (u.val : H) ∈ a.operator.domain}
      zero_mem' := a.operator.domain.zero_mem
      add_mem' := fun hu hv ↦ a.operator.domain.add_mem hu hv
      smul_mem' := fun c _ hu ↦ a.operator.domain.smul_mem c hu }
  change Dense (M : Set (FormHilbert a))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  let _ : InnerProductSpace ℝ (FormHilbert a) :=
    InnerProductSpace.rclikeToReal ℂ (FormHilbert a)
  let _ : InnerProductSpace ℝ (FormHilbert a.adjoint) :=
    InnerProductSpace.rclikeToReal ℂ (FormHilbert a.adjoint)
  have hBstar : _root_.IsCoercive (a.adjoint.rotatedRealBilin (-1) 1) :=
    a.adjoint.isCoercive_rotatedRealBilin one_pos one_pos (fun _ ↦ by simp) (by simp)
  let e : FormHilbert a.adjoint ≃ₗᵢ[ℝ] FormHilbert a :=
    { toFun := fun u ↦ ⟨u.val⟩
      invFun := fun u ↦ ⟨u.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun u ↦ by
        rw [FormHilbert.norm_eq_formNorm, FormHilbert.norm_eq_formNorm, formNorm_def, formNorm_def,
          formNormSq_def, formNormSq_def]
        exact congrArg Real.sqrt (congrArg (· + ‖(u.val : H)‖ ^ 2) (by
          change (a.form u.val u.val).re = (a.adjoint.form u.val u.val).re
          rw [adjoint_form_apply, Complex.star_def, Complex.conj_re])) }
  let φ : StrongDual ℝ (FormHilbert a.adjoint) :=
    (InnerProductSpace.toDual ℝ (FormHilbert a) x).comp e.toLinearIsometry.toContinuousLinearMap
  let w : FormHilbert a.adjoint := hBstar.solutionOfFunctional φ
  have hw_eq : ∀ u : FormHilbert a.adjoint,
      (a.form u.val w.val).re + (⟪(w.val : H), (u.val : H)⟫_ℂ).re = (⟪x, e u⟫_ℂ).re := by
    intro u
    have h := hBstar.apply_solutionOfFunctional_eq φ u
    rw [rotatedRealBilin_apply, one_mul, neg_neg, one_mul, Complex.add_re, adjoint_form_apply,
      Complex.star_def, Complex.conj_re] at h
    have hsymm : (⟪(u.val : H), (w.val : H)⟫_ℂ).re = (⟪(w.val : H), (u.val : H)⟫_ℂ).re := by
      rw [← inner_conj_symm (w.val : H), Complex.conj_re]
    rw [hsymm] at h
    simpa only [φ, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, InnerProductSpace.toDual_apply_apply,
      real_inner_eq_re_inner, RCLike.re_to_complex] using h
  let u₀ : FormHilbert a.adjoint :=
    ⟨⟨a.resolvent one_pos (w.val : H), a.resolvent_mem_domain one_pos _⟩⟩
  have hφu₀ : (⟪x, e u₀⟫_ℂ).re = 0 := by
    have h0 : ⟪e u₀, x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal M x).mp hx (e u₀) (a.resolvent_mem_operator_domain one_pos _)
    rw [← inner_conj_symm, h0, map_zero, Complex.zero_re]
  have hw_norm : ‖(w.val : H)‖ ^ 2 = 0 := by
    have hvar := congrArg Complex.re (a.form_resolvent_add_smul_inner one_pos (w.val : H) w.val)
    simp only [Complex.add_re, Complex.ofReal_one, one_mul, re_inner_self_eq_norm_sq] at hvar
    have h0 := hw_eq u₀
    rw [hφu₀] at h0
    have h0' : (a.form ⟨a.resolvent one_pos (w.val : H), a.resolvent_mem_domain one_pos _⟩
        w.val).re + (⟪(w.val : H), a.resolvent one_pos (w.val : H)⟫_ℂ).re = 0 := h0
    linarith
  have hw0 : w = 0 := FormHilbert.ext (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm)))
  have hx0 : ‖x‖ ^ 2 = 0 := by
    have h := hw_eq (e.symm x)
    have hz : a.form (e.symm x).val w.val = 0 := by
      rw [hw0, FormHilbert.val_zero]; exact map_zero (a.form (e.symm x).val)
    rw [hz, Complex.zero_re, hw0, FormHilbert.val_zero, Submodule.coe_zero, inner_zero_left,
      Complex.zero_re, add_zero, LinearIsometryEquiv.apply_symm_apply,
      re_inner_self_eq_norm_sq] at h
    exact h.symm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)

/-- Density of `a.operator.domain` in `H`. -/
theorem dense_operator_domain (a : ClosedAccretiveForm H) :
    Dense (a.operator.domain : Set H) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hvD, hvy⟩ := Metric.mem_closure_iff.mp (a.dense_domain y) (ε / 2) (half_pos hε)
  obtain ⟨u, huL, huv⟩ := Metric.mem_closure_iff.mp
    (a.dense_operator_domain_formHilbert ⟨⟨v, hvD⟩⟩) (ε / 2) (half_pos hε)
  refine ⟨(u.val : H), huL, ?_⟩
  have h1 : dist (u.val : H) v ≤ dist u ⟨⟨v, hvD⟩⟩ := by
    rw [dist_eq_norm, dist_eq_norm]; exact (u - ⟨⟨v, hvD⟩⟩).norm_val_le
  calc dist y (u.val : H) ≤ dist y v + dist v (u.val : H) := dist_triangle _ _ _
    _ = dist y v + dist (u.val : H) v := by rw [dist_comm v]
    _ < ε / 2 + ε / 2 := add_lt_add hvy (h1.trans_lt (by simpa [dist_comm] using huv))
    _ = ε := add_halves ε

private lemma dense_neg_operator_restrictScalars_domain (a : ClosedAccretiveForm H) :
    Dense (((-a.operator).restrictScalars ℝ).domain : Set H) := by
  have hset : (((-a.operator).restrictScalars ℝ).domain : Set H) = (a.operator.domain : Set H) := by
    ext x; exact LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)
  rw [hset]
  exact a.dense_operator_domain

/-- `-a.operator` (restricted to real scalars) is m-dissipative on `H`. -/
theorem isMDissipative_neg_operator (a : ClosedAccretiveForm H) :
    TauCeti.Semigroups.IsMDissipative ((-a.operator).restrictScalars ℝ) := by
  have hdiss : TauCeti.Semigroups.IsDissipative ((-a.operator).restrictScalars ℝ) := by
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    refine (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun u ↦ ?_
    have huL : (u : H) ∈ a.operator.domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mp u.property
    rw [real_inner_eq_re_inner, RCLike.re_to_complex, LinearPMap.restrictScalars_apply,
      LinearPMap.neg_apply, inner_neg_left, Complex.neg_re, neg_nonpos, ← inner_conj_symm,
      Complex.conj_re]
    exact a.re_inner_operator_nonneg ⟨u.val, huL⟩
  refine hdiss.isMDissipative one_pos fun f ↦
    ⟨⟨a.resolvent one_pos f,
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr
        (a.resolvent_mem_operator_domain one_pos f)⟩, ?_⟩
  dsimp only
  rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, one_smul, sub_neg_eq_add, add_comm]
  simpa only [Complex.ofReal_one, one_smul] using a.operator_resolvent_add_smul one_pos f

/-! ### Adjoint resolvent and adjoint operator -/

/-- The Hilbert-space adjoint of the resolvent of `a` is the resolvent of `a.adjoint`. -/
theorem adjoint_resolvent (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousLinearMap.adjoint (a.resolvent hlam) = a.adjoint.resolvent hlam := by
  ext g
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  set u := a.resolvent hlam f
  set v := a.adjoint.resolvent hlam g
  have h1 := a.form_resolvent_add_smul_inner hlam f ⟨v, a.adjoint.resolvent_mem_domain hlam g⟩
  have h2 := congrArg (starRingEnd ℂ)
    (a.adjoint.form_resolvent_add_smul_inner hlam g ⟨u, a.resolvent_mem_domain hlam f⟩)
  simp only [adjoint_form_apply, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm,
    Complex.star_def, starRingEnd_self_apply] at h2
  exact h2.symm.trans h1

omit [CompleteSpace H] in
private lemma linearPMap_eq_of_isResolventAt {A B : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (hA : LinearPMap.IsResolventAt A z R) (hB : LinearPMap.IsResolventAt B z R) : A = B := by
  refine LinearPMap.ext ?_ fun x hxA hxB ↦ ?_
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h : x = R (z • x - A ⟨x, hx⟩) := (hA.apply_smul_sub ⟨x, hx⟩).symm
      rw [h]; exact hB.mem_domain _
    · have h : x = R (z • x - B ⟨x, hx⟩) := (hB.apply_smul_sub ⟨x, hx⟩).symm
      rw [h]; exact hA.mem_domain _
  · set y := z • x - A ⟨x, hxA⟩
    have hxR : x = R y := (hA.apply_smul_sub ⟨x, hxA⟩).symm
    have hAy : A ⟨R y, hA.mem_domain y⟩ = z • R y - y :=
      (sub_eq_of_eq_add' (eq_add_of_sub_eq (hA.smul_sub_apply y))).symm
    have hBy : B ⟨R y, hB.mem_domain y⟩ = z • R y - y :=
      (sub_eq_of_eq_add' (eq_add_of_sub_eq (hB.smul_sub_apply y))).symm
    rw [congrArg A (Subtype.ext hxR : (⟨x, hxA⟩ : A.domain) = ⟨R y, hA.mem_domain y⟩),
      congrArg B (Subtype.ext hxR : (⟨x, hxB⟩ : B.domain) = ⟨R y, hB.mem_domain y⟩), hAy, hBy]

/-- Kato's adjoint identification: the Hilbert-space adjoint of `a.operator` is the operator
associated with `a.adjoint`. -/
theorem operator_adjoint_eq (a : ClosedAccretiveForm H) :
    a.operator.adjoint = a.adjoint.operator := by
  have hR1 : LinearPMap.IsResolventAt a.operator.adjoint (-((1 : ℝ) : ℂ))
      (-(a.adjoint.resolvent one_pos)) := by
    have h := (LinearPMap.isResolventAt_adjoint_iff a.dense_operator_domain
      a.isClosed_operator).mpr (a.isResolventAt_neg_resolvent one_pos)
    simpa only [map_neg, Complex.conj_ofReal, a.adjoint_resolvent one_pos] using h
  exact linearPMap_eq_of_isResolventAt hR1 (a.adjoint.isResolventAt_neg_resolvent one_pos)

/-- Inner-product adjoint pairing between `a.operator` and `a.adjoint.operator`. -/
theorem inner_operator_eq_inner_adjoint_operator (a : ClosedAccretiveForm H)
    (u : a.operator.domain) (v : a.adjoint.operator.domain) :
    ⟪(v : H), a.operator u⟫_ℂ = ⟪a.adjoint.operator v, (u : H)⟫_ℂ := by
  have h1 := a.form_eq_inner_operator u ⟨v.val, a.adjoint.operator_domain_le v.property⟩
  have h2 := congrArg (starRingEnd ℂ)
    (a.adjoint.form_eq_inner_operator v ⟨u.val, a.operator_domain_le u.property⟩)
  simp only [adjoint_form_apply, inner_conj_symm, Complex.star_def, starRingEnd_self_apply] at h2
  exact h1.symm.trans h2

/-! ### Associated contraction semigroup -/

/-- The strongly continuous contraction semigroup generated by `-a.operator`. -/
def semigroup (a : ClosedAccretiveForm H) : TauCeti.Semigroups.ContractionSemigroup H :=
  a.isMDissipative_neg_operator.yosidaLimitSemigroup a.dense_neg_operator_restrictScalars_domain

/-- The real infinitesimal generator of `a.semigroup` is `(-a.operator).restrictScalars ℝ`. -/
theorem semigroup_generator_eq (a : ClosedAccretiveForm H) :
    a.semigroup.toStronglyContinuousSemigroup.generator = (-a.operator).restrictScalars ℝ :=
  a.isMDissipative_neg_operator.yosidaLimitSemigroup_generator
    a.dense_neg_operator_restrictScalars_domain

/-- The contraction semigroup `a.semigroup` is complex linear. -/
theorem isComplexLinear_semigroup (a : ClosedAccretiveForm H) :
    a.semigroup.toStronglyContinuousSemigroup.IsComplexLinear :=
  a.semigroup.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    a.semigroup_generator_eq

/-- The complex generator of `a.semigroup` is `-a.operator`. -/
theorem complexGenerator_semigroup_eq (a : ClosedAccretiveForm H) :
    a.semigroup.toStronglyContinuousSemigroup.complexGenerator a.isComplexLinear_semigroup =
      -a.operator :=
  a.semigroup.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    a.isComplexLinear_semigroup a.semigroup_generator_eq

/-- The real resolvent of the generator of `a.semigroup` at `λ > 0` equals
`(a.resolvent hlam).restrictScalars ℝ`. -/
theorem generator_resolvent_eq_resolvent (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent a.semigroup.toStronglyContinuousSemigroup.generator lam =
      (a.resolvent hlam).restrictScalars ℝ := by
  rw [a.semigroup_generator_eq]
  refine LinearPMap.resolvent_eq_of_isResolventAt
    ⟨fun f ↦ (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr
        (a.resolvent_mem_operator_domain hlam f), fun f ↦ ?_, fun u ↦ ?_⟩
  · change lam • a.resolvent hlam f -
      ((-a.operator).restrictScalars ℝ)
        ⟨a.resolvent hlam f, (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr
          (a.resolvent_mem_operator_domain hlam f)⟩ = f
    rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, sub_neg_eq_add, add_comm,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact a.operator_resolvent_add_smul hlam f
  · have huL : (u : H) ∈ a.operator.domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mp u.property
    change a.resolvent hlam (lam • (u : H) - ((-a.operator).restrictScalars ℝ) u) = (u : H)
    rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, sub_neg_eq_add, add_comm,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact a.resolvent_operator_add_smul hlam ⟨u.val, huL⟩

/-- The complex Hilbert-space adjoint of `a.semigroup t` is `a.adjoint.semigroup t`. -/
theorem adjoint_semigroup_apply (a : ClosedAccretiveForm H) (t : ℝ≥0) :
    ContinuousLinearMap.adjoint
        (a.semigroup.toStronglyContinuousSemigroup.complexLinearOperator
          a.isComplexLinear_semigroup t) =
      a.adjoint.semigroup.toStronglyContinuousSemigroup.complexLinearOperator
        a.adjoint.isComplexLinear_semigroup t := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let S := a.semigroup.toStronglyContinuousSemigroup
  let Sadj := a.adjoint.semigroup.toStronglyContinuousSemigroup
  have hpair : ∀ (v : H) (hv : v ∈ a.adjoint.operator.domain) (u : H) (hu : u ∈ S.domain),
      ⟪S.generator ⟨u, S.generator_domain.symm ▸ hu⟩, v⟫_ℝ =
        ⟪u, -a.adjoint.operator ⟨v, hv⟩⟫_ℝ := by
    intro v hv u hu
    have hu_dom : u ∈ ((-a.operator).restrictScalars ℝ).domain := by
      rwa [← a.semigroup_generator_eq, S.generator_domain]
    have huL : u ∈ a.operator.domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mp hu_dom
    have hSu : S.generator ⟨u, S.generator_domain.symm ▸ hu⟩ = -a.operator ⟨u, huL⟩ := by
      rw [LinearPMap.congr_fun a.semigroup_generator_eq (S.generator_domain.symm ▸ hu) hu_dom,
        LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
    rw [hSu, real_inner_eq_re_inner, real_inner_eq_re_inner, RCLike.re_to_complex,
      RCLike.re_to_complex, inner_neg_left, inner_neg_right, Complex.neg_re, Complex.neg_re,
      ← inner_conj_symm (a.operator ⟨u, huL⟩) v, Complex.conj_re,
      a.inner_operator_eq_inner_adjoint_operator ⟨u, huL⟩ ⟨v, hv⟩,
      ← inner_conj_symm u (a.adjoint.operator ⟨v, hv⟩), Complex.conj_re]
  have hdom_le :
      ((-a.adjoint.operator).restrictScalars ℝ).domain ≤ S.hilbertAdjoint.generator.domain := by
    intro v hv
    have hvL : v ∈ a.adjoint.operator.domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.adjoint.operator)).mp hv
    rw [S.hilbertAdjoint.generator_domain, S.mem_hilbertAdjoint_domain_iff]
    exact ⟨-a.adjoint.operator ⟨v, hvL⟩, fun u hu ↦ hpair v hvL u hu⟩
  have hgen_val : ∀ (v : H) (hv₁ : v ∈ ((-a.adjoint.operator).restrictScalars ℝ).domain)
      (hv₂ : v ∈ S.hilbertAdjoint.generator.domain),
      ((-a.adjoint.operator).restrictScalars ℝ) ⟨v, hv₁⟩ =
        S.hilbertAdjoint.generator ⟨v, hv₂⟩ := by
    intro v hv₁ hv₂
    have hvL : v ∈ a.adjoint.operator.domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.adjoint.operator)).mp hv₁
    have hv_dom : v ∈ S.hilbertAdjoint.domain := by rwa [S.hilbertAdjoint.generator_domain] at hv₂
    have hval := S.hilbertAdjoint_generator_eq_of_forall_inner hv_dom
      (z := -a.adjoint.operator ⟨v, hvL⟩) (fun u hu ↦ hpair v hvL u hu)
    rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
    exact hval.symm
  have hgen_eq : Sadj.generator = S.hilbertAdjoint.generator := by
    rw [a.adjoint.semigroup_generator_eq]
    have hsurj := a.adjoint.isMDissipative_neg_operator.smul_sub_surjective one_pos
    have hinj := (TauCeti.Semigroups.ContractionSemigroup.isMDissipative_generator
      a.semigroup.hilbertAdjoint).isDissipative.smul_sub_injective one_pos
    refine LinearPMap.ext ?_ hgen_val
    refine le_antisymm hdom_le fun y hy ↦ ?_
    obtain ⟨x, hx⟩ := hsurj ((1 : ℝ) • y - S.hilbertAdjoint.generator ⟨y, hy⟩)
    have hxB : x.val ∈ S.hilbertAdjoint.generator.domain := hdom_le x.property
    have hdom_eq : a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator =
        S.hilbertAdjoint.generator := by
      rw [TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint_toStronglyContinuousSemigroup]
    let x' : a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator.domain :=
      ⟨x.val, hdom_eq.symm ▸ hxB⟩
    let y' : a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator.domain :=
      ⟨y, hdom_eq.symm ▸ hy⟩
    have heq : (1 : ℝ) • (x' : H) -
        a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator x' =
        (1 : ℝ) • (y' : H) -
        a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator y' := by
      rw [LinearPMap.congr_fun hdom_eq x'.property hxB, LinearPMap.congr_fun hdom_eq y'.property hy,
        ← hgen_val x.val x.property hxB]
      exact hx
    have hxy : x.val = y := congrArg Subtype.val (hinj heq)
    exact hxy ▸ x.property
  have hsemi_eq : Sadj = S.hilbertAdjoint :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq hgen_eq
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  have hre : ∀ w : H,
      (⟪ContinuousLinearMap.adjoint
          (S.complexLinearOperator a.isComplexLinear_semigroup t) x, w⟫_ℂ).re =
        (⟪Sadj.complexLinearOperator a.adjoint.isComplexLinear_semigroup t x, w⟫_ℂ).re := fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left,
      S.complexLinearOperator_apply a.isComplexLinear_semigroup t w,
      Sadj.complexLinearOperator_apply a.adjoint.isComplexLinear_semigroup t x,
      ← RCLike.re_to_complex, ← real_inner_eq_re_inner, ← RCLike.re_to_complex,
      ← real_inner_eq_re_inner, hsemi_eq, S.inner_hilbertAdjoint_left t x w]
  apply Complex.ext
  · exact hre y
  · have hI := hre (Complex.I • y)
    simp only [inner_smul_right, Complex.I_mul_re, neg_inj] at hI
    exact hI

/-! ### Sectoriality of `a.operator` -/

private lemma re_rot_mul (r s : ℝ) (w : ℂ) :
    (((r : ℂ) + (s : ℂ) * Complex.I) * w).re = r * w.re - s * w.im := by
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma norm_rot (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) :
    ‖(r : ℂ) + (s : ℂ) * Complex.I‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [← sq, ← sq, h, Real.sqrt_one]

private lemma sin_sub_ge_min_sin {ω θ φ : ℝ} (hω0 : 0 < ω) (hωθ : ω < θ) (hθφ : θ ≤ φ)
    (hφπ : φ ≤ Real.pi) :
    min (Real.sin (θ - ω)) (Real.sin ω) ≤ Real.sin (φ - ω) := by
  rcases le_or_gt (φ - ω) (Real.pi / 2) with hle | hgt
  · exact (min_le_left _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith))
  · rw [← Real.sin_pi_sub (φ - ω)]
    exact (min_le_right _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))

/-- **Sectoriality in the coercive case**: if `a` is `δ`-coercive, then `a.operator` is sectorial
of angle `ω = Real.arctan (a.continuityConst * (1 + δ⁻¹)) < π / 2`. -/
theorem isSectorialOfAngle_operator_of_isCoercive (a : ClosedAccretiveForm H) {δ : ℝ}
    (ha : a.IsCoercive δ) :
    a.operator.IsSectorialOfAngle (Real.arctan (a.continuityConst * (1 + δ⁻¹))) := by
  set M' : ℝ := a.continuityConst * (1 + δ⁻¹)
  set ω : ℝ := Real.arctan M'
  have hM'_pos : 0 < M' := mul_pos a.continuityConst_pos (by positivity [ha.1])
  have hω0 : 0 < ω := Real.arctan_pos.mpr hM'_pos
  have hω_lt_half : ω < Real.pi / 2 := Real.arctan_lt_pi_div_two M'
  have hωπ : ω < Real.pi := hω_lt_half.trans (by linarith [Real.pi_pos])
  have htan : Real.tan ω = M' := Real.tan_arctan M'
  have hcosω : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo ⟨by linarith, hω_lt_half⟩
  have hsinω : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hωπ
  have hnum : ∀ u : a.domain, |(a.form u u).im| ≤ Real.tan ω * (a.form u u).re := fun u ↦ by
    have hnorm : ‖a.form u u‖ ≤ a.continuityConst * ((a.form u u).re + ‖(u : H)‖ ^ 2) := by
      have h := a.norm_form_le u u
      rwa [mul_assoc, ← sq, a.formNorm_sq, formNormSq_def] at h
    have hu_sq : ‖(u : H)‖ ^ 2 ≤ δ⁻¹ * (a.form u u).re := by
      rw [inv_mul_eq_div, le_div_iff₀ ha.1, mul_comm]; exact ha.2 u
    calc |(a.form u u).im| ≤ ‖a.form u u‖ := Complex.abs_im_le_norm _
      _ ≤ a.continuityConst * ((a.form u u).re + δ⁻¹ * (a.form u u).re) :=
          hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add_right hu_sq _)
            a.continuityConst_pos.le)
      _ = Real.tan ω * (a.form u u).re := by rw [htan]; ring
  have hspec : a.operator.spectrum ⊆ Complex.closedSector ω := by
    intro z hz
    by_contra hnot
    rw [Complex.mem_closedSector_iff, not_or, not_le] at hnot
    obtain ⟨hz0, harg⟩ := hnot
    set α : ℝ := max 0 (Real.pi / 2 - (|z.arg| + ω) / 2)
    have hα0 : 0 ≤ α := le_max_left _ _
    have hα_lt : α < Real.pi / 2 - ω := max_lt (by linarith) (by linarith)
    have hsum_gt : Real.pi / 2 < |z.arg| + α := by
      have h := le_max_right (0 : ℝ) (Real.pi / 2 - (|z.arg| + ω) / 2); linarith
    have hsum_lt : |z.arg| + α < Real.pi + Real.pi / 2 := by
      linarith [Complex.abs_arg_le_pi z]
    have hcos_sum_neg : Real.cos (|z.arg| + α) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hsum_gt hsum_lt
    have hc1 : 0 < Real.cos (ω + α) / Real.cos ω :=
      div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) hcosω
    have hc2 : 0 < ‖z‖ * (-Real.cos (|z.arg| + α)) :=
      mul_pos (norm_pos_iff.mpr hz0) (neg_pos.mpr hcos_sum_neg)
    have hcos_id : Real.cos α - Real.sin α * Real.tan ω = Real.cos (ω + α) / Real.cos ω := by
      rw [Real.tan_eq_sin_div_cos, Real.cos_add]; field_simp [hcosω.ne']
    have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
    let σ : ℝ := if 0 ≤ z.arg then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    have hσ_sin : σ * Real.sin z.arg = Real.sin |z.arg| := by
      dsimp only [σ]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Real.sin_neg]
    set ζ : ℂ := (Real.cos α : ℂ) + ((σ * Real.sin α : ℝ) : ℂ) * Complex.I
    obtain ⟨_, hR⟩ := a.exists_isResolventAt_of_rotated_coercive (z := z) (ζ := ζ) hc1 hc2
      (fun u ↦ by
        rw [re_rot_mul, ← hcos_id, sub_mul]
        have h1 : σ * Real.sin α * (a.form u u).im ≤
            Real.sin α * (Real.tan ω * (a.form u u).re) := by
          calc σ * Real.sin α * (a.form u u).im
              ≤ |σ * Real.sin α * (a.form u u).im| := le_abs_self _
            _ = Real.sin α * |(a.form u u).im| := by
                rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hsinα]
            _ ≤ Real.sin α * (Real.tan ω * (a.form u u).re) :=
                mul_le_mul_of_nonneg_left (hnum u) hsinα
        linarith)
      (by
        rw [re_rot_mul, Complex.neg_re, Complex.neg_im, ← Complex.norm_mul_cos_arg z,
          ← Complex.norm_mul_sin_arg z, Real.cos_add, Real.cos_abs]
        have : Real.cos α * -(‖z‖ * Real.cos z.arg) - σ * Real.sin α * -(‖z‖ * Real.sin z.arg) =
            ‖z‖ * -(Real.cos z.arg * Real.cos α - (σ * Real.sin z.arg) * Real.sin α) := by ring
        rw [this, hσ_sin])
    exact (a.operator.mem_spectrum_iff z).mp hz hR.mem_continuousResolventSet
  refine (LinearPMap.isSectorialOfAngle_iff _ _).mpr
    ⟨hω0.le, hωπ, a.isClosed_operator, a.dense_operator_domain, hspec, fun θ hωθ hθπ ↦ ?_⟩
  set c : ℝ := min (Real.sin (θ - ω)) (Real.sin ω)
  have hc : 0 < c := lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hsinω
  refine ⟨c⁻¹, inv_pos.mpr hc, fun z hz ↦ ?_⟩
  have hz_res : z ∈ a.operator.continuousResolventSet := by
    by_contra hnot
    exact hz (Complex.closedSector_mono hωθ.le (hspec ((a.operator.mem_spectrum_iff z).mpr hnot)))
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  obtain ⟨_, harg⟩ := hz
  have hR := LinearPMap.isResolventAt_resolvent hz_res
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun f ↦ ?_
  set u := a.operator.resolvent z f
  have huL : u ∈ a.operator.domain := hR.mem_domain f
  have huD : u ∈ a.domain := a.operator_domain_le huL
  have hinner : -⟪u, f⟫_ℂ = a.form ⟨u, huD⟩ ⟨u, huD⟩ + (-z) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hR.smul_sub_apply f, inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq,
      ← a.form_eq_inner_operator ⟨u, huL⟩ ⟨u, huD⟩]; ring
  let σ : ℝ := if 0 ≤ z.arg then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sin : σ * Real.sin z.arg = Real.sin |z.arg| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Real.sin_neg]
  set ζ₀ : ℂ := (Real.sin ω : ℂ) + ((σ * Real.cos ω : ℝ) : ℂ) * Complex.I
  have hζ₀ : ‖ζ₀‖ = 1 := norm_rot (Real.sin ω) (σ * Real.cos ω) (by
    rw [mul_pow, hσ_sq, one_mul, Real.sin_sq_add_cos_sq])
  have ha_nn : 0 ≤ (ζ₀ * a.form ⟨u, huD⟩ ⟨u, huD⟩).re := by
    rw [re_rot_mul]
    have h1 : σ * Real.cos ω * (a.form ⟨u, huD⟩ ⟨u, huD⟩).im ≤
        Real.sin ω * (a.form ⟨u, huD⟩ ⟨u, huD⟩).re := by
      calc σ * Real.cos ω * (a.form ⟨u, huD⟩ ⟨u, huD⟩).im
          ≤ |σ * Real.cos ω * (a.form ⟨u, huD⟩ ⟨u, huD⟩).im| := le_abs_self _
        _ = Real.cos ω * |(a.form ⟨u, huD⟩ ⟨u, huD⟩).im| := by
            rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hcosω.le]
        _ ≤ Real.cos ω * (Real.tan ω * (a.form ⟨u, huD⟩ ⟨u, huD⟩).re) :=
            mul_le_mul_of_nonneg_left (hnum ⟨u, huD⟩) hcosω.le
        _ = Real.sin ω * (a.form ⟨u, huD⟩ ⟨u, huD⟩).re := by
            rw [Real.tan_eq_sin_div_cos]; field_simp [hcosω.ne']
    linarith
  have hz_re : (ζ₀ * (-z)).re = ‖z‖ * Real.sin (|z.arg| - ω) := by
    rw [re_rot_mul, Complex.neg_re, Complex.neg_im, ← Complex.norm_mul_cos_arg z,
      ← Complex.norm_mul_sin_arg z, Real.sin_sub, Real.cos_abs]
    have : Real.sin ω * -(‖z‖ * Real.cos z.arg) - σ * Real.cos ω * -(‖z‖ * Real.sin z.arg) =
        ‖z‖ * ((σ * Real.sin z.arg) * Real.cos ω - Real.cos z.arg * Real.sin ω) := by ring
    rw [this, hσ_sin]
  have hcomb : (ζ₀ * (-⟪u, f⟫_ℂ)).re =
      (ζ₀ * a.form ⟨u, huD⟩ ⟨u, huD⟩).re + (ζ₀ * (-z)).re * ‖u‖ ^ 2 := by
    rw [show ζ₀ * (-⟪u, f⟫_ℂ) = ζ₀ * a.form ⟨u, huD⟩ ⟨u, huD⟩ + ((‖u‖ ^ 2 : ℝ) : ℂ) * (ζ₀ * (-z))
      by rw [hinner]; ring, Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hsin_le : c ≤ Real.sin (|z.arg| - ω) :=
    sin_sub_ge_min_sin hω0 hωθ harg.le (Complex.abs_arg_le_pi z)
  have hrot : ‖z‖ * c * ‖u‖ ^ 2 ≤ ‖u‖ * ‖f‖ := by
    calc ‖z‖ * c * ‖u‖ ^ 2 ≤ ‖z‖ * Real.sin (|z.arg| - ω) * ‖u‖ ^ 2 := by gcongr
      _ ≤ (ζ₀ * a.form ⟨u, huD⟩ ⟨u, huD⟩).re + (ζ₀ * (-z)).re * ‖u‖ ^ 2 := by
          rw [hz_re]; linarith
      _ = (ζ₀ * (-⟪u, f⟫_ℂ)).re := hcomb.symm
      _ ≤ ‖ζ₀ * (-⟪u, f⟫_ℂ)‖ := Complex.re_le_norm _
      _ = ‖⟪u, f⟫_ℂ‖ := by rw [norm_mul, hζ₀, one_mul, norm_neg]
      _ ≤ ‖u‖ * ‖f‖ := norm_inner_le_norm _ _
  rw [smul_apply, norm_smul]
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hu_pos
  · rw [← h0, mul_zero]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hc]; nlinarith

/-- **Sectoriality in the general accretive case**: for any closed accretive form `a`,
`a.operator` is sectorial of angle `π / 2`. -/
theorem isSectorialOfAngle_operator (a : ClosedAccretiveForm H) :
    a.operator.IsSectorialOfAngle (Real.pi / 2) := by
  have hspec : a.operator.spectrum ⊆ Complex.closedSector (Real.pi / 2) := by
    intro z hz
    by_contra hnot
    rw [Complex.mem_closedSector_iff, not_or, not_le] at hnot
    obtain ⟨hz0, harg⟩ := hnot
    have hcos_neg : Real.cos z.arg < 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt harg
        ((Complex.abs_arg_le_pi z).trans_lt (by linarith [Real.pi_pos]))
    have hre_neg : z.re < 0 := by
      rw [← Complex.norm_mul_cos_arg z]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz0) hcos_neg
    obtain ⟨_, hR⟩ := a.exists_isResolventAt_of_rotated_coercive (z := z) (ζ := 1)
      one_pos (neg_pos.mpr hre_neg) (fun _ ↦ by simp) (by simp)
    exact (a.operator.mem_spectrum_iff z).mp hz hR.mem_continuousResolventSet
  refine (LinearPMap.isSectorialOfAngle_iff _ _).mpr
    ⟨by positivity, by linarith [Real.pi_pos], a.isClosed_operator, a.dense_operator_domain,
      hspec, fun θ hθ1 hθ2 ↦ ?_⟩
  set c : ℝ := -Real.cos θ
  have hc : 0 < c :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [Real.pi_pos]))
  refine ⟨c⁻¹, inv_pos.mpr hc, fun z hz ↦ ?_⟩
  have hz_res : z ∈ a.operator.continuousResolventSet := by
    by_contra hnot
    exact hz (Complex.closedSector_mono hθ1.le (hspec ((a.operator.mem_spectrum_iff z).mpr hnot)))
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  obtain ⟨_, harg⟩ := hz
  have hcos_le : Real.cos z.arg ≤ Real.cos θ := by
    rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Complex.abs_arg_le_pi z) harg.le
  have hre_le : ‖z‖ * c ≤ -z.re := by
    rw [← Complex.norm_mul_cos_arg z]
    have h := mul_le_mul_of_nonneg_left hcos_le (norm_nonneg z)
    dsimp only [c]; linarith
  have hR := LinearPMap.isResolventAt_resolvent hz_res
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun f ↦ ?_
  set u := a.operator.resolvent z f
  have huL : u ∈ a.operator.domain := hR.mem_domain f
  have huD : u ∈ a.domain := a.operator_domain_le huL
  have hinner : (-⟪u, f⟫_ℂ).re =
      (a.form ⟨u, huD⟩ ⟨u, huD⟩).re + (-z.re) * ‖u‖ ^ 2 := by
    have h : -⟪u, f⟫_ℂ = a.form ⟨u, huD⟩ ⟨u, huD⟩ + ((‖u‖ ^ 2 : ℝ) : ℂ) * (-z) := by
      rw [← hR.smul_sub_apply f, inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq,
        ← a.form_eq_inner_operator ⟨u, huL⟩ ⟨u, huD⟩]; ring
    rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.neg_re, mul_comm]
  have hbound : ‖z‖ * c * ‖u‖ ^ 2 ≤ ‖u‖ * ‖f‖ := by
    calc ‖z‖ * c * ‖u‖ ^ 2 ≤ (-z.re) * ‖u‖ ^ 2 := by gcongr
      _ ≤ (a.form ⟨u, huD⟩ ⟨u, huD⟩).re + (-z.re) * ‖u‖ ^ 2 :=
          le_add_of_nonneg_left (a.accretive _)
      _ = (-⟪u, f⟫_ℂ).re := hinner.symm
      _ ≤ ‖-⟪u, f⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪u, f⟫_ℂ‖ := norm_neg _
      _ ≤ ‖u‖ * ‖f‖ := norm_inner_le_norm _ _
  rw [smul_apply, norm_smul]
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hu_pos
  · rw [← h0, mul_zero]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hc]; nlinarith

end ClosedAccretiveForm

/-! ### Non-vacuity witnesses on `ℂ` -/

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Positive coercive witness: the standard inner-product form `a(u, v) = u * star v` on `ℂ`. -/
def identityForm : ClosedAccretiveForm ℂ where
  domain := ⊤
  dense_domain := by simpa only [Submodule.top_coe] using (dense_univ : Dense (Set.univ : Set ℂ))
  form :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (u : ℂ) * star (v : ℂ)
          map_add' := fun v₁ v₂ ↦ by simp [mul_add]
          map_smul' := fun c v ↦ by simp [mul_left_comm] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_mul]
      map_smul' := fun c u ↦ by ext v; simp [mul_assoc] }
  accretive u := by
    change 0 ≤ ((u : ℂ) * star (u : ℂ)).re
    rw [re_mul_star_self]; positivity
  continuityConst := 1
  continuityConst_pos := one_pos
  continuous_bound u v := by
    change ‖(u : ℂ) * star (v : ℂ)‖ ≤
      1 * Real.sqrt (((u : ℂ) * star (u : ℂ)).re + ‖(u : ℂ)‖ ^ 2) *
        Real.sqrt (((v : ℂ) * star (v : ℂ)).re + ‖(v : ℂ)‖ ^ 2)
    rw [one_mul, norm_mul, norm_star, re_mul_star_self, re_mul_star_self]
    have h1 : ‖(u : ℂ)‖ ≤ Real.sqrt (‖(u : ℂ)‖ ^ 2 + ‖(u : ℂ)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg (u : ℂ))).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(u : ℂ)‖]))
    have h2 : ‖(v : ℂ)‖ ≤ Real.sqrt (‖(v : ℂ)‖ ^ 2 + ‖(v : ℂ)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg (v : ℂ))).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(v : ℂ)‖]))
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  isClosed_form u hu := by
    have hc : CauchySeq fun n ↦ ((u n : (⊤ : Submodule ℂ ℂ)) : ℂ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h : (((u m - u n : (⊤ : Submodule ℂ ℂ)) : ℂ) *
          star ((u m - u n : (⊤ : Submodule ℂ ℂ)) : ℂ)).re +
          ‖((u m - u n : (⊤ : Submodule ℂ ℂ)) : ℂ)‖ ^ 2 < ε ^ 2 := hN m hm n hn
      rw [re_mul_star_self, Submodule.coe_sub] at h
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((u m : ℂ) - (u n : ℂ))]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v, Submodule.mem_top⟩, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (Real.sqrt (ε / 2))
      (Real.sqrt_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    change (((u n - ⟨v, Submodule.mem_top⟩ : (⊤ : Submodule ℂ ℂ)) : ℂ) *
      star ((u n - ⟨v, Submodule.mem_top⟩ : (⊤ : Submodule ℂ ℂ)) : ℂ)).re +
      ‖((u n - ⟨v, Submodule.mem_top⟩ : (⊤ : Submodule ℂ ℂ)) : ℂ)‖ ^ 2 < ε
    rw [re_mul_star_self, Submodule.coe_sub]
    have hd : ‖(u n : ℂ) - v‖ < Real.sqrt (ε / 2) := by simpa [dist_eq_norm] using hN n hn
    have hsq : ‖(u n : ℂ) - v‖ ^ 2 < ε / 2 :=
      (by nlinarith [norm_nonneg ((u n : ℂ) - v)] :
        ‖(u n : ℂ) - v‖ ^ 2 < (Real.sqrt (ε / 2)) ^ 2).trans_eq (Real.sq_sqrt (half_pos hε).le)
    linarith

/-- Positive witness: `identityForm` is `1`-coercive on `ℂ`. -/
theorem isCoercive_identityForm : identityForm.IsCoercive 1 := by
  refine ⟨one_pos, fun u ↦ ?_⟩
  change 1 * ‖(u : ℂ)‖ ^ 2 ≤ ((u : ℂ) * star (u : ℂ)).re
  rw [one_mul, re_mul_star_self]

/-- Zero accretive form on `ℂ`, serving as a non-coercive witness. -/
def zeroForm : ClosedAccretiveForm ℂ where
  domain := ⊤
  dense_domain := by simpa only [Submodule.top_coe] using (dense_univ : Dense (Set.univ : Set ℂ))
  form := 0
  accretive _ := by simp
  continuityConst := 1
  continuityConst_pos := one_pos
  continuous_bound _ _ := by
    simp only [LinearMap.zero_apply, norm_zero, Complex.zero_re, zero_add, norm_nonneg,
      Real.sqrt_sq, one_mul]
    positivity
  isClosed_form u hu := by
    have hc : CauchySeq fun n ↦ ((u n : (⊤ : Submodule ℂ ℂ)) : ℂ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      simp only [LinearMap.zero_apply, Complex.zero_re, zero_add, Submodule.coe_sub] at h
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((u m : ℂ) - (u n : ℂ))]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v, Submodule.mem_top⟩, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [LinearMap.zero_apply, Complex.zero_re, zero_add, Submodule.coe_sub]
    have hd : ‖(u n : ℂ) - v‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN n hn
    calc ‖(u n : ℂ) - v‖ ^ 2 < (Real.sqrt ε) ^ 2 := by nlinarith [norm_nonneg ((u n : ℂ) - v)]
      _ = ε := Real.sq_sqrt hε.le

/-- Negative witness: `zeroForm` is not coercive for any `δ : ℝ`. -/
theorem not_isCoercive_zeroForm (δ : ℝ) : ¬ zeroForm.IsCoercive δ := by
  rintro ⟨hδ, hle⟩
  have h1 := hle ⟨1, Submodule.mem_top⟩
  change δ * ‖(1 : ℂ)‖ ^ 2 ≤ ((0 : ℂ)).re at h1
  simp only [norm_one, one_pow, mul_one, Complex.zero_re] at h1
  linarith

end PaperLib.SectorialForm

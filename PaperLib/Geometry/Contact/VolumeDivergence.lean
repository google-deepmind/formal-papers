module

public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Contact Volume Forms, Conformal Rescaling, and Liouville Volume Divergence

On a smooth manifold $M$ modeled on a real normed space $E$, a smooth one-form
$\alpha \in \Omega^1(M)$ determines in each degree $1 + 2n$ the unnormalized contact top form
$\Upsilon_{\alpha, n} = \alpha \wedge (d\alpha)^n$ (`TauCeti.SmoothForm.contactTopForm`) and the
normalized contact volume form $\Omega_{\alpha, n} = \frac{1}{n!}\,\alpha \wedge (d\alpha)^n$
(`TauCeti.SmoothForm.contactVolumeForm`). When $\dim E = 2n + 1$, $\alpha$ is a contact form if and
only if $\Omega_{\alpha, n}$ vanishes nowhere
(`TauCeti.SmoothForm.isContactForm_iff_contactVolumeForm_apply_ne_zero`).

1. **Conformal rescaling, Reeb contraction, and Darboux--Reeb normalization**: in arbitrary
   dimension, $a \wedge (l \wedge a + B)^n = a \wedge B^n$, yielding
   $(\Omega_{f\alpha, n})_x = f(x)^{n + 1} (\Omega_{\alpha, n})_x$ for $C^1$ functions $f$; in
   finite dimension, Reeb contraction recovers $(d\alpha)^n$ and $\frac{1}{n!}(d\alpha)^n$, and
   Darboux--Reeb frames evaluate to $n!$ and $1$.
2. **Contact Liouville divergence and Reeb invariance**: along the maximal flow $\varphi_t$ of the
   contact Hamiltonian vector field $X_f$ of a $C^3$ function $f$ on a boundaryless contact
   manifold, pullback rescales $\Omega_{\alpha, n}$ by
   $\exp\bigl((n + 1)\int_0^t (R_\alpha f)(\varphi_s x)\,ds\bigr)$ and
   $\mathcal{L}_{X_f}\Omega_{\alpha, n} = (n + 1)(R_\alpha f)\,\Omega_{\alpha, n}$; in dimension
   $2n + 1$, volume preservation is equivalent to $R_\alpha f = 0$ and to strict contactomorphism
   flows, and $R_\alpha$ is divergence-free.

Global Stokes positivity and de Rham non-exactness obstructions on closed contact manifolds are
developed in `PaperLib.Geometry.Contact.Cohomology`.

## Main declarations

- `ContinuousAlternatingMap.pairedWedge_wedgePow_add_pairedWedge_left`,
  `ContinuousAlternatingMap.pairedWedge_wedgePow_add_pairedWedge_right`,
  `TauCeti.SmoothForm.contactTopForm`, `TauCeti.SmoothForm.contactVolumeForm`,
  `TauCeti.SmoothForm.contactVolumeForm_eq_wedge_volumeForm`,
  `TauCeti.SmoothForm.isContactForm_iff_contactVolumeForm_apply_ne_zero`.
- `TauCeti.SmoothForm.contactTopForm_smul`, `TauCeti.SmoothForm.contactVolumeForm_smul`,
  `TauCeti.SmoothForm.contactVolumeForm_neg`,
  `TauCeti.SmoothForm.contactTopForm_apply_of_eq_smul`,
  `TauCeti.SmoothForm.contactVolumeForm_apply_of_eq_smul`.
- `TauCeti.SmoothForm.IsContactForm.kerSymplecticFormAt`,
  `TauCeti.SmoothForm.IsContactForm.interior_reebVectorField_contactTopForm`,
  `TauCeti.SmoothForm.IsContactForm.interior_reebVectorField_contactVolumeForm`,
  `TauCeti.SmoothForm.IsContactForm.contactTopForm_apply_reebVectorField_darbouxBasis`,
  `TauCeti.SmoothForm.IsContactForm.contactVolumeForm_apply_reebVectorField_darbouxBasis`.
- `TauCeti.SmoothForm.IsContactHamiltonianVectorField.mpullback_flowOf_contactTopForm_apply`,
  `TauCeti.SmoothForm.IsContactHamiltonianVectorField.mpullback_flowOf_contactVolumeForm_apply`,
  `TauCeti.SmoothForm.IsContactHamiltonianVectorField.mlieDerivForm_contactTopForm`,
  `TauCeti.SmoothForm.IsContactHamiltonianVectorField.mlieDerivForm_contactVolumeForm`,
  `TauCeti.SmoothForm.IsContactHamiltonianVectorField.mlieDerivForm_contactVolumeForm_eq_zero_iff`,
  `TauCeti.SmoothForm.IsContactHamiltonianVectorField.mpullback_flowOf_contactVolumeForm_eq_iff`.
- `TauCeti.SmoothForm.IsContactForm.mlieDerivForm_reebVectorField_contactTopForm`,
  `TauCeti.SmoothForm.IsContactForm.mlieDerivForm_reebVectorField_contactVolumeForm`,
  `TauCeti.SmoothForm.IsContactForm.mpullback_flowOf_reebVectorField_contactVolumeForm_apply`,
  `TauCeti.mlieDerivForm_standardContactForm_z_ne_zero`,
  `TauCeti.mlieDerivForm_standardContactForm_x_eq_zero`.

## References

* R. Azuaje, *Contact canonoid maps and their conserved and dissipated quantities*,
  arXiv:2609.18661 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology

/-! ### Linear wedge-power cancellation along a covector -/

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem pairedWedge_self_one_eq_zero (a : E [⋀^Fin 1]→L[ℝ] ℝ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a =
      0 := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, pairedWedge_apply_one_one]
  simp [mul_comm]

private theorem pairedWedge_pairedWedge_right_eq_zero {k : ℕ} (ψ : E [⋀^Fin k]→L[ℝ] ℝ)
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ψ a) a =
      0 := by
  ext v
  have hassoc := pairedWedge_assoc
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun x y z ↦ by simp [mul_assoc]) ψ a a v
  rw [hassoc, pairedWedge_self_one_eq_zero, pairedWedge_zero_right]
  rfl

/-- Wedging a continuous real one-form $a$ on the left annihilates every $l \wedge a$ summand inside
the $n$-th wedge power $(l \wedge a + B)^n$: $a \wedge (l \wedge a + B)^n = a \wedge B^n$. -/
theorem pairedWedge_wedgePow_add_pairedWedge_left (a l : E [⋀^Fin 1]→L[ℝ] ℝ)
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      ((pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ l a +
        B).wedgePow n) =
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      (B.wedgePow n) := by
  induction n with
  | zero =>
    ext v
    simp [wedgePow_zero_apply]
  | succ m ih =>
    set μ := ContinuousLinearMap.mul ℝ ℝ
    have hμ := μ.continuous₂
    set P := (pairedWedge μ hμ l a + B).wedgePow m
    rw [wedgePow_succ, wedgePow_succ, pairedWedge_add_right, pairedWedge_add_right]
    have hkill : pairedWedge μ hμ a (pairedWedge μ hμ P (pairedWedge μ hμ l a)) = 0 := by
      ext v
      rw [pairedWedge_comm hμ (fun x y ↦ mul_comm x y) a
        (pairedWedge μ hμ P (pairedWedge μ hμ l a)) v]
      have hassoc : pairedWedge μ hμ P (pairedWedge μ hμ l a) =
          pairedWedge μ hμ (pairedWedge μ hμ P l) a := by
        ext u
        have ha := pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ (fun x y z ↦ mul_assoc x y z) P l a
          (u ∘ Fin.cast (Nat.add_assoc (2 * m) 1 1))
        simp only [Function.comp_def, Fin.cast_eq_self] at ha
        exact ha.symm
      rw [hassoc, pairedWedge_pairedWedge_right_eq_zero, FunLike.coe_zero, Pi.zero_apply,
        smul_zero, FunLike.coe_zero, Pi.zero_apply]
    rw [hkill, zero_add]
    ext v
    have ha1 := pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ (fun x y z ↦ mul_assoc x y z) a P B
      (v ∘ Fin.cast (Nat.add_assoc 1 (2 * m) 2))
    have ha2 := pairedWedge_assoc μ μ μ μ hμ hμ hμ hμ (fun x y z ↦ mul_assoc x y z) a
      (B.wedgePow m) B (v ∘ Fin.cast (Nat.add_assoc 1 (2 * m) 2))
    simp only [Function.comp_def, Fin.cast_eq_self] at ha1 ha2
    rw [← ha1, ih, ha2]

/-- Symmetric form of `pairedWedge_wedgePow_add_pairedWedge_left` for $(B + l \wedge a)^n$. -/
theorem pairedWedge_wedgePow_add_pairedWedge_right (a l : E [⋀^Fin 1]→L[ℝ] ℝ)
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      ((B + pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        l a).wedgePow n) =
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      (B.wedgePow n) := by
  rw [add_comm B, pairedWedge_wedgePow_add_pairedWedge_left]

end ContinuousAlternatingMap

/-! ### Normalized contact volume forms and conformal rescaling -/

namespace TauCeti.SmoothForm

section DefinitionsAndRescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The unnormalized contact top form $\Upsilon_{\alpha, n} = \alpha \wedge (d\alpha)^n$ of degree
$1 + 2n$ associated to a smooth one-form $\alpha$ on $M$. -/
def contactTopForm (α : SmoothForm I M ℝ 1) (n : ℕ) : SmoothForm I M ℝ (1 + 2 * n) :=
  wedge α ((mextDerivₗ I 1 α).wedgePow n)

/-- Definitional unfolding of `contactTopForm` as $\alpha \wedge (d\alpha)^n$. -/
theorem contactTopForm_def (α : SmoothForm I M ℝ 1) (n : ℕ) :
    α.contactTopForm n = wedge α ((mextDerivₗ I 1 α).wedgePow n) :=
  rfl

/-- The normalized contact volume form
$\Omega_{\alpha, n} = \frac{1}{n!}\,\alpha \wedge (d\alpha)^n$ of degree $1 + 2n$ associated to a
smooth one-form $\alpha$ on $M$. -/
def contactVolumeForm (α : SmoothForm I M ℝ 1) (n : ℕ) : SmoothForm I M ℝ (1 + 2 * n) :=
  ((n.factorial : ℝ)⁻¹) • α.contactTopForm n

/-- Definitional unfolding of `contactVolumeForm` as $\frac{1}{n!}\,\Upsilon_{\alpha, n}$. -/
theorem contactVolumeForm_def (α : SmoothForm I M ℝ 1) (n : ℕ) :
    α.contactVolumeForm n = ((n.factorial : ℝ)⁻¹) • α.contactTopForm n :=
  rfl

/-- Pointwise evaluation formula for $\Upsilon_{\alpha, n}$ at $x \in M$. -/
@[simp, grind =]
theorem contactTopForm_apply (α : SmoothForm I M ℝ 1) (n : ℕ) (x : M) :
    (α.contactTopForm n).val x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.val x) ((mextDeriv α.val x).wedgePow n) := by
  rw [contactTopForm, coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    wedgePow_apply, mextDerivₗ_apply]

/-- Pointwise evaluation formula for $\Omega_{\alpha, n}$ at $x \in M$. -/
@[simp, grind =]
theorem contactVolumeForm_apply (α : SmoothForm I M ℝ 1) (n : ℕ) (x : M) :
    (α.contactVolumeForm n).val x =
      ((n.factorial : ℝ)⁻¹) •
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.val x) ((mextDeriv α.val x).wedgePow n) := by
  rw [contactVolumeForm, Submodule.coe_smul, Pi.smul_apply, contactTopForm_apply]

/-- In degree $n = 0$, the unnormalized contact top form $\Upsilon_{\alpha, 0}$ is $\alpha$. -/
@[simp]
theorem contactTopForm_zero (α : SmoothForm I M ℝ 1) : α.contactTopForm 0 = α := by
  apply Subtype.ext
  ext x v
  rw [contactTopForm_apply]
  change (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.val x) ((mextDeriv α.val x).wedgePow 0)) v =
      α.val x v
  rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.wedgePow_zero_apply, mul_one]

/-- In degree $n = 0$, the normalized contact volume form $\Omega_{\alpha, 0}$ is $\alpha$. -/
@[simp]
theorem contactVolumeForm_zero (α : SmoothForm I M ℝ 1) : α.contactVolumeForm 0 = α := by
  rw [contactVolumeForm, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, contactTopForm_zero]

/-- Rescaling $\alpha$ by a constant $c \in \mathbb{R}$ multiplies $\Upsilon_{\alpha, n}$ by
$c^{n + 1}$. -/
@[simp]
theorem contactTopForm_smul (c : ℝ) (α : SmoothForm I M ℝ 1) (n : ℕ) :
    (c • α).contactTopForm n = (c ^ (n + 1)) • α.contactTopForm n := by
  apply Subtype.ext
  funext x
  rw [contactTopForm_apply, Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
    contactTopForm_apply, mextDeriv_smul, Pi.smul_apply,
    ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.wedgePow_smul,
    ContinuousAlternatingMap.pairedWedge_smul_right, smul_smul, ← pow_succ']

/-- Rescaling $\alpha$ by a constant $c \in \mathbb{R}$ multiplies $\Omega_{\alpha, n}$ by
$c^{n + 1}$. -/
@[simp]
theorem contactVolumeForm_smul (c : ℝ) (α : SmoothForm I M ℝ 1) (n : ℕ) :
    (c • α).contactVolumeForm n = (c ^ (n + 1)) • α.contactVolumeForm n := by
  rw [contactVolumeForm, contactTopForm_smul, smul_comm, ← contactVolumeForm]

/-- Reversing the coorientation ($\alpha \mapsto -\alpha$) multiplies $\Upsilon_{\alpha, n}$ by
$(-1)^{n + 1}$. -/
@[simp]
theorem contactTopForm_neg (α : SmoothForm I M ℝ 1) (n : ℕ) :
    (-α).contactTopForm n = (-1 : ℝ) ^ (n + 1) • α.contactTopForm n := by
  rw [← neg_one_smul ℝ α, contactTopForm_smul]

/-- Reversing the coorientation ($\alpha \mapsto -\alpha$) multiplies $\Omega_{\alpha, n}$ by
$(-1)^{n + 1}$. -/
@[simp]
theorem contactVolumeForm_neg (α : SmoothForm I M ℝ 1) (n : ℕ) :
    (-α).contactVolumeForm n = (-1 : ℝ) ^ (n + 1) • α.contactVolumeForm n := by
  rw [← neg_one_smul ℝ α, contactVolumeForm_smul]

private theorem pairedWedge_wedgePow_mextDeriv_of_eventuallyEq_smul
    {α : SmoothForm I M ℝ 1} {β : RoughForm I M ℝ 1} {f : M → ℝ} {x : M} (n : ℕ)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hβ : ∀ᶠ y in 𝓝 x, β y = f y • α.val y) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (β x) ((mextDeriv β x).wedgePow n) =
      (f x) ^ (n + 1) • (α.contactTopForm n).val x := by
  have hβx : β x = f x • α.val x := hβ.self_of_nhds
  have hdβ : mextDeriv β x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (mextDeriv (RoughForm.ofFunction I f) x)
          (α.val x) +
        f x • mextDeriv α.val x := by
    rw [mextDeriv_congr_of_eventuallyEq hβ]
    ext v
    have hv : (![v 0, v 1] : Fin 2 → TangentSpace I x) = v := by ext i; fin_cases i <;> rfl
    rw [← hv, mextDeriv_fun_smul hf (α.mdifferentiableAt x), add_apply,
      smul_apply, smul_eq_mul, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply']
    rfl
  rw [hβx, hdβ, ContinuousAlternatingMap.pairedWedge_smul_left,
    ContinuousAlternatingMap.pairedWedge_wedgePow_add_pairedWedge_left,
    ContinuousAlternatingMap.wedgePow_smul, ContinuousAlternatingMap.pairedWedge_smul_right,
    smul_smul, ← pow_succ', contactTopForm_apply]

/-- Local conformal rescaling of $\Upsilon_{\alpha, n}$: if $\beta = f \alpha$ near $x$ for a
function $f$ of class $C^1$ at $x$, then
$(\Upsilon_{\beta, n})_x = f(x)^{n + 1} (\Upsilon_{\alpha, n})_x$. -/
theorem contactTopForm_apply_of_eventuallyEq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ} {x : M}
    (n : ℕ) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x) (hβ : ∀ᶠ y in 𝓝 x, β.val y = f y • α.val y) :
    (β.contactTopForm n).val x = (f x) ^ (n + 1) • (α.contactTopForm n).val x := by
  rw [contactTopForm_apply]
  exact pairedWedge_wedgePow_mextDeriv_of_eventuallyEq_smul n (hf.mdifferentiableAt one_ne_zero) hβ

/-- Global conformal rescaling of $\Upsilon_{\alpha, n}$: if $\beta = f \alpha$ everywhere for a
$C^1$ function $f : M \to \mathbb{R}$, then
$(\Upsilon_{\beta, n})_x = f(x)^{n + 1} (\Upsilon_{\alpha, n})_x$. -/
theorem contactTopForm_apply_of_eq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ} (n : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hβ : ∀ y, β.val y = f y • α.val y) (x : M) :
    (β.contactTopForm n).val x = (f x) ^ (n + 1) • (α.contactTopForm n).val x :=
  contactTopForm_apply_of_eventuallyEq_smul n (hf x) (Eventually.of_forall hβ)

/-- Local conformal rescaling of $\Omega_{\alpha, n}$: if $\beta = f \alpha$ near $x$ for a
function $f$ of class $C^1$ at $x$, then
$(\Omega_{\beta, n})_x = f(x)^{n + 1} (\Omega_{\alpha, n})_x$. -/
theorem contactVolumeForm_apply_of_eventuallyEq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ}
    {x : M} (n : ℕ) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x)
    (hβ : ∀ᶠ y in 𝓝 x, β.val y = f y • α.val y) :
    (β.contactVolumeForm n).val x = (f x) ^ (n + 1) • (α.contactVolumeForm n).val x := by
  rw [contactVolumeForm, Submodule.coe_smul, Pi.smul_apply,
    contactTopForm_apply_of_eventuallyEq_smul n hf hβ, smul_comm, contactVolumeForm,
    Submodule.coe_smul, Pi.smul_apply]

/-- Global conformal rescaling of $\Omega_{\alpha, n}$: if $\beta = f \alpha$ everywhere for a
$C^1$ function $f : M \to \mathbb{R}$, then
$(\Omega_{\beta, n})_x = f(x)^{n + 1} (\Omega_{\alpha, n})_x$. -/
theorem contactVolumeForm_apply_of_eq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ} (n : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hβ : ∀ y, β.val y = f y • α.val y) (x : M) :
    (β.contactVolumeForm n).val x = (f x) ^ (n + 1) • (α.contactVolumeForm n).val x :=
  contactVolumeForm_apply_of_eventuallyEq_smul n (hf x) (Eventually.of_forall hβ)

end DefinitionsAndRescaling

section SmoothRelation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized contact volume form $\Omega_{\alpha, n}$ is the wedge product of $\alpha$ with
the symplectic volume form $\frac{1}{n!}(d\alpha)^n$ of $d\alpha$. -/
theorem contactVolumeForm_eq_wedge_volumeForm (α : SmoothForm I M ℝ 1) (n : ℕ) :
    α.contactVolumeForm n = wedge α (SmoothTwoForm.volumeForm (mextDerivₗ I 1 α) n) := by
  apply Subtype.ext
  funext x
  rw [contactVolumeForm_apply, coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothTwoForm.volumeForm_apply, mextDerivₗ_apply,
    ContinuousAlternatingMap.pairedWedge_smul_right]

end SmoothRelation

/-! ### Contact volume criterion, Reeb contraction, and Darboux--Reeb normalization -/

section FiniteDimensionalC2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The symplectic form on the contact hyperplane $\ker(\alpha_x)$ induced by restricting
$d\alpha_x$, defined for any contact form $\alpha$ on a smooth manifold. -/
def IsContactForm.kerSymplecticFormAt {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (x : M) :
    SymplecticForm (α.kerDistribution x) where
  toBilinForm := ((mextDerivₗ I 1 α).bilinFormAt x).restrict (α.kerDistribution x)
  isAlt v := (isAlt_bilinFormAt (mextDerivₗ I 1 α) x) v.val
  nondegenerate := by
    rw [kerDistribution_def]
    exact (isContactForm_def.1 hα x).nondegenerate_restrict

/-- Evaluation formula for `kerSymplecticFormAt` in terms of $d\alpha_x$. -/
@[simp, grind =]
theorem IsContactForm.kerSymplecticFormAt_apply {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (x : M) (v w : α.kerDistribution x) :
    hα.kerSymplecticFormAt x v w = mextDeriv α.val x ![v.val, w.val] := by
  simp [kerSymplecticFormAt]

variable [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1} {n : ℕ}

/-- On a manifold of dimension $2n + 1$, a smooth one-form $\alpha$ is a contact form if and only
if its unnormalized contact top form $\Upsilon_{\alpha, n}$ vanishes nowhere. -/
theorem isContactForm_iff_contactTopForm_apply_ne_zero (hn : finrank ℝ E = 2 * n + 1)
    (α : SmoothForm I M ℝ 1) :
    α.IsContactForm ↔ ∀ x, (α.contactTopForm n).val x ≠ 0 :=
  isContactForm_iff_wedge_wedgePow_apply_ne_zero hn α

/-- On a manifold of dimension $2n + 1$, a smooth one-form $\alpha$ is a contact form if and only
if its normalized contact volume form $\Omega_{\alpha, n}$ vanishes nowhere. -/
theorem isContactForm_iff_contactVolumeForm_apply_ne_zero (hn : finrank ℝ E = 2 * n + 1)
    (α : SmoothForm I M ℝ 1) :
    α.IsContactForm ↔ ∀ x, (α.contactVolumeForm n).val x ≠ 0 := by
  rw [isContactForm_iff_contactTopForm_apply_ne_zero hn]
  refine forall_congr' fun x ↦ ?_
  rw [contactVolumeForm, Submodule.coe_smul, Pi.smul_apply,
    smul_ne_zero_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero))]

/-- The unnormalized contact top form of a contact form on a $(2n + 1)$-manifold vanishes
nowhere. -/
theorem IsContactForm.contactTopForm_apply_ne_zero (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    (α.contactTopForm n).val x ≠ 0 :=
  (isContactForm_iff_contactTopForm_apply_ne_zero hn α).1 hα x

/-- The normalized contact volume form of a contact form on a $(2n + 1)$-manifold vanishes
nowhere. -/
theorem IsContactForm.contactVolumeForm_apply_ne_zero (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    (α.contactVolumeForm n).val x ≠ 0 :=
  (isContactForm_iff_contactVolumeForm_apply_ne_zero hn α).1 hα x

/-- Pointwise Reeb contraction of $\Upsilon_{\alpha, n}$: inserting $R_\alpha(x)$ into
$\Upsilon_{\alpha, n}$ on any tuple $w$ of $2n$ tangent vectors recovers $(d\alpha_x)^n(w)$. -/
theorem IsContactForm.contactTopForm_apply_reebVectorField_vecCons (hα : α.IsContactForm)
    (n : ℕ) (x : M) (w : Fin (2 * n) → TangentSpace I x) :
    (α.contactTopForm n).val x
      (Matrix.vecCons (α.reebVectorField x) w ∘ Fin.cast (Nat.add_comm 1 (2 * n))) =
      ((mextDerivₗ I 1 α).wedgePow n).val x w := by
  rw [contactTopForm_apply, wedgePow_apply, mextDerivₗ_apply]
  cases n with
  | zero =>
    have h0 : Matrix.vecCons (α.reebVectorField x) w ∘ Fin.cast (Nat.add_comm 1 0) =
        ![α.reebVectorField x] := by ext i; fin_cases i; rfl
    rw [h0, ContinuousAlternatingMap.pairedWedge_apply_zero_right,
      ContinuousLinearMap.mul_apply', hα.apply_reebVectorField, one_mul,
      ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
  | succ m =>
    have hcons : Matrix.vecCons (α.reebVectorField x) w ∘ Fin.cast (Nat.add_comm 1 (2 * (m + 1))) =
        Matrix.vecCons (α.reebVectorField x)
          (w ∘ Fin.cast (show 1 + (2 * m + 1) = 2 * (m + 1) by omega)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Function.comp_apply]
        have hj : Fin.cast (Nat.add_comm 1 (2 * (m + 1))) j.succ =
            (Fin.cast (show 1 + (2 * m + 1) = 2 * (m + 1) by omega) j).succ :=
          Fin.ext (by simp)
        rw [hj, Matrix.cons_val_succ, Matrix.cons_val_succ]
        rfl
    rw [hcons, ← ContinuousAlternatingMap.curryLeftTopological_apply_apply (n := 1 + (2 * m + 1)),
      ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := 2 * m + 1),
      ContinuousAlternatingMap.curryLeftTopological_wedgePow_succ_eq_zero (mextDeriv α.val x) m
        (hα.mextDeriv_reebVectorField_left x),
      ContinuousAlternatingMap.pairedWedge_zero_right, FunLike.coe_zero,
      Pi.zero_apply, smul_zero, add_zero, ContinuousAlternatingMap.pairedWedge_apply_zero_left,
      ContinuousLinearMap.mul_apply']
    have h0 : ContinuousAlternatingMap.curryLeftTopological (n := 0) (α.val x)
        (α.reebVectorField x) 0 = 1 := by
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
      have hv : Matrix.vecCons (α.reebVectorField x) (0 : Fin 0 → TangentSpace I x) =
          ![α.reebVectorField x] := by ext i; fin_cases i; rfl
      rw [hv, hα.apply_reebVectorField]
    rw [h0, one_mul]
    congr 1

/-- Interior contraction of $\Upsilon_{\alpha, n}$ (transported to degree $2n + 1$) with the Reeb
vector field $R_\alpha$ equals $(d\alpha)^n$. -/
theorem IsContactForm.interior_reebVectorField_contactTopForm (hα : α.IsContactForm) (n : ℕ) :
    RoughForm.interior α.reebVectorField
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (2 * n)) (α.contactTopForm n)).val =
      ((mextDerivₗ I 1 α).wedgePow n).val := by
  ext x w
  rw [RoughForm.interior_apply, SmoothForm.cast_apply]
  exact hα.contactTopForm_apply_reebVectorField_vecCons n x w

/-- Pointwise Reeb contraction of $\Omega_{\alpha, n}$: inserting $R_\alpha(x)$ into
$\Omega_{\alpha, n}$ recovers $\frac{1}{n!}(d\alpha_x)^n$. -/
theorem IsContactForm.contactVolumeForm_apply_reebVectorField_vecCons (hα : α.IsContactForm)
    (n : ℕ) (x : M) (w : Fin (2 * n) → TangentSpace I x) :
    (α.contactVolumeForm n).val x
      (Matrix.vecCons (α.reebVectorField x) w ∘ Fin.cast (Nat.add_comm 1 (2 * n))) =
      ((n.factorial : ℝ)⁻¹) * ((mextDerivₗ I 1 α).wedgePow n).val x w := by
  rw [contactVolumeForm, Submodule.coe_smul, Pi.smul_apply, smul_apply,
    hα.contactTopForm_apply_reebVectorField_vecCons, smul_eq_mul]

/-- Darboux--Reeb normalization of $\Upsilon_{\alpha, n}$: on an augmented Darboux--Reeb tuple
$(R_\alpha(x), q_1, p_1, \dots, q_n, p_n)$ associated to a Darboux basis $b$ of
$(\ker \alpha_x, d\alpha_x)$, $\Upsilon_{\alpha, n}$ takes the value $n!$. -/
theorem IsContactForm.contactTopForm_apply_reebVectorField_darbouxBasis (hα : α.IsContactForm)
    {x : M} {b : Basis (Fin n × Fin 2) ℝ (α.kerDistribution x)}
    (hb : (hα.kerSymplecticFormAt x).IsDarbouxBasis b) :
    (α.contactTopForm n).val x
      (Matrix.vecCons (α.reebVectorField x)
        (fun r : Fin (2 * n) ↦ (b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))).val) ∘
        Fin.cast (Nat.add_comm 1 (2 * n))) = n.factorial := by
  rw [hα.contactTopForm_apply_reebVectorField_vecCons, wedgePow_apply, mextDerivₗ_apply]
  exact ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv (mextDeriv α.val x)
    (fun p ↦ (b p).val)
    (fun i j ↦ by rw [← hα.kerSymplecticFormAt_apply, hb.apply_fst_fst])
    (fun i j ↦ by rw [← hα.kerSymplecticFormAt_apply, hb.apply_fst_snd])

/-- Darboux--Reeb normalization of $\Omega_{\alpha, n}$: on an augmented Darboux--Reeb tuple
$(R_\alpha(x), q_1, p_1, \dots, q_n, p_n)$ associated to a Darboux basis $b$ of
$(\ker \alpha_x, d\alpha_x)$, $\Omega_{\alpha, n}$ takes the value $1$. -/
theorem IsContactForm.contactVolumeForm_apply_reebVectorField_darbouxBasis (hα : α.IsContactForm)
    {x : M} {b : Basis (Fin n × Fin 2) ℝ (α.kerDistribution x)}
    (hb : (hα.kerSymplecticFormAt x).IsDarbouxBasis b) :
    (α.contactVolumeForm n).val x
      (Matrix.vecCons (α.reebVectorField x)
        (fun r : Fin (2 * n) ↦ (b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))).val) ∘
        Fin.cast (Nat.add_comm 1 (2 * n))) = 1 := by
  rw [contactVolumeForm, Submodule.coe_smul, Pi.smul_apply, smul_apply,
    hα.contactTopForm_apply_reebVectorField_darbouxBasis hb, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

end FiniteDimensionalC2

section FiniteDimensionalSmooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}

/-- Interior contraction of $\Omega_{\alpha, n}$ (transported to degree $2n + 1$) with the Reeb
vector field $R_\alpha$ equals $\frac{1}{n!}(d\alpha)^n$. -/
theorem IsContactForm.interior_reebVectorField_contactVolumeForm
    (hα : α.IsContactForm) (n : ℕ) :
    RoughForm.interior α.reebVectorField
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (2 * n)) (α.contactVolumeForm n)).val =
      (SmoothTwoForm.volumeForm (mextDerivₗ I 1 α) n).val := by
  ext x w
  rw [RoughForm.interior_apply, SmoothForm.cast_apply,
    hα.contactVolumeForm_apply_reebVectorField_vecCons, SmoothTwoForm.volumeForm_apply,
    mextDerivₗ_apply, smul_apply, wedgePow_apply, mextDerivₗ_apply,
    smul_eq_mul]

end FiniteDimensionalSmooth

/-! ### Contact Liouville volume divergence formula and Reeb invariance -/

section VolumeDivergenceAndFlows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1} {f : M → ℝ} {X : (x : M) → TangentSpace I x} {n : ℕ}

namespace IsContactHamiltonianVectorField

/-- Along the maximal flow $\varphi_t$ of the contact Hamiltonian vector field $X$ of a $C^3$
function $f$, wherever $(t, x)$ lies in the flow domain, $\varphi_t$ pulls $\Upsilon_{\alpha, n}$
back at $x$ to $\exp\bigl((n + 1)\int_0^t (R_\alpha f)(\varphi_s x)\,ds\bigr)
(\Upsilon_{\alpha, n})_x$. -/
theorem mpullback_flowOf_contactTopForm_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (n : ℕ)
    {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain X) :
    TauCeti.mpullback I I (flowOf X t) (α.contactTopForm n).val x =
      Real.exp ((n + 1 : ℝ) * ∫ s in 0..t,
        mvfderiv I f (flowOf X s x) (α.reebVectorField (flowOf X s x))) •
        (α.contactTopForm n).val x := by
  have hX2 : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX.contMDiff hα (by simp) (by norm_num [hf])
  have hX1 := hX2.of_le one_le_two
  have hφ : ContMDiffAt I I 2 (flowOf X t) x :=
    contMDiffAt_flowOf_comp (n := 2) one_le_two hX2 contMDiffAt_const contMDiffAt_id hx
  have hα1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α.val y)) (flowOf X t x) :=
    (α.contMDiff.of_le (by simp)) _
  have hp : TauCeti.mpullback I I (flowOf X t) (α.contactTopForm n).val x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (TauCeti.mpullback I I (flowOf X t) α.val x)
        ((mextDeriv (TauCeti.mpullback I I (flowOf X t) α.val) x).wedgePow n) := by
    have hpull_x {k : ℕ} (η : RoughForm I M ℝ k) :
        TauCeti.mpullback I I (flowOf X t) η x =
          (η (flowOf X t x)).compContinuousLinearMap (mfderiv I I (flowOf X t) x) :=
      ContinuousAlternatingMap.ext fun w ↦ by
        rw [TauCeti.mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          Function.comp_def]
    rw [hpull_x, contactTopForm_apply,
      ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
      ← hpull_x, ← hpull_x, mpullback_mextDeriv_at hφ hα1]
  have hopen : ∀ᶠ y in 𝓝 x, (t, y) ∈ flowDomain X :=
    ((isOpen_flowDomain hX1).preimage (continuous_const.prodMk continuous_id)).mem_nhds hx
  let g : M → ℝ := fun y ↦ Real.exp (∫ s in 0..t,
    mvfderiv I f (flowOf X s y) (α.reebVectorField (flowOf X s y)))
  have hev : ∀ᶠ y in 𝓝 x, TauCeti.mpullback I I (flowOf X t) α.val y = g y • α.val y :=
    hopen.mono fun y hy ↦ hX.mpullback_flowOf_apply hα hf hy
  let β : RoughForm I M ℝ 1 := TauCeti.mpullback I I (flowOf X t) α.val
  have hβd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x :=
    (((α.contMDiff _).of_le (m := 1) (by simp)).mpullback_form hφ le_rfl).mdifferentiableAt
      one_ne_zero
  have hgeval : (fun y ↦
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)).symm (β y))
        (α.reebVectorField y)) =ᶠ[𝓝 x] g := by
    filter_upwards [hev] with y hy
    have hvec : (fun _ : Fin 1 ↦ α.reebVectorField y) = ![α.reebVectorField y] := by
      ext i; fin_cases i; rfl
    change (β y) (fun _ : Fin 1 ↦ α.reebVectorField y) = g y
    rw [hvec, show β y = TauCeti.mpullback I I (flowOf X t) α.val y from rfl, hy,
      smul_apply, smul_eq_mul, hα.apply_reebVectorField, mul_one]
  have hgd : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := by
    have h1 : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y
          ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)).symm
            (β y))) x :=
      mdifferentiableAt_ofSubsingleton_iff.mp (by simpa using hβd)
    have happ := h1.clm_bundle_apply ((hα.contMDiff_reebVectorField x).mdifferentiableAt (by simp))
    rw [mdifferentiableAt_section_iff] at happ
    have happ' : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y ↦ ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)).symm
          (β y)) (α.reebVectorField y)) x := by
      simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using happ
    exact happ'.congr_of_eventuallyEq hgeval.symm
  rw [hp, pairedWedge_wedgePow_mextDeriv_of_eventuallyEq_smul n hgd hev]
  congr 1
  simp only [g, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- Along the maximal flow $\varphi_t$ of the contact Hamiltonian vector field $X$ of a $C^3$
function $f$, wherever $(t, x)$ lies in the flow domain, $\varphi_t$ pulls $\Omega_{\alpha, n}$
back at $x$ to $\exp\bigl((n + 1)\int_0^t (R_\alpha f)(\varphi_s x)\,ds\bigr)
(\Omega_{\alpha, n})_x$. -/
theorem mpullback_flowOf_contactVolumeForm_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (n : ℕ)
    {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain X) :
    TauCeti.mpullback I I (flowOf X t) (α.contactVolumeForm n).val x =
      Real.exp ((n + 1 : ℝ) * ∫ s in 0..t,
        mvfderiv I f (flowOf X s x) (α.reebVectorField (flowOf X s x))) •
        (α.contactVolumeForm n).val x := by
  rw [contactVolumeForm, Submodule.coe_smul, TauCeti.mpullback_smul, Pi.smul_apply,
    Pi.smul_apply, hX.mpullback_flowOf_contactTopForm_apply hα hf n hx, smul_comm]

/-- Pointwise contact Liouville divergence formula for $\Upsilon_{\alpha, n}$:
$(\mathcal{L}_{X_f} \Upsilon_{\alpha, n})_x = (n + 1)(R_\alpha f)(x) (\Upsilon_{\alpha, n})_x$. -/
theorem mlieDerivForm_contactTopForm_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (n : ℕ) (x : M) :
    mlieDerivForm X (α.contactTopForm n).val x =
      ((n + 1 : ℝ) * mvfderiv I f x (α.reebVectorField x)) • (α.contactTopForm n).val x := by
  have hX2 : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX.contMDiff hα (by simp) (by norm_num [hf])
  have hX1 := hX2.of_le one_le_two
  have hd := hasDerivAt_mpullback_flowOf_zero hX1 x ((α.contactTopForm n).mdifferentiable x)
  let U : Set ℝ := {s | (s, x) ∈ flowDomain X}
  have hU_open : IsOpen U :=
    (isOpen_flowDomain hX1).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hIcc⟩ : ∃ δ > 0, Icc (-δ) δ ⊆ U := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 (mem_flowDomain_zero (hX1 x))
    refine ⟨r / 2, half_pos hr, fun s hs ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let h : ℝ → ℝ := fun s ↦ mvfderiv I f (flowOf X s x) (α.reebVectorField (flowOf X s x))
  have hh_cont : ContinuousOn h U := by
    have hRf : Continuous fun y ↦ mvfderiv I f y (α.reebVectorField y) :=
      ((ContMDiff.contMDiff_mvfderiv_apply hf (m := 0) (by norm_num)).comp
        (hα.contMDiff_reebVectorField.of_le (by simp))).continuous
    exact hRf.comp_continuousOn (isMIntegralCurveOn_flowOf hX1 x).continuousOn
  have hle : -δ ≤ δ := by linarith
  let h' : ℝ → ℝ := fun u ↦ h (projIcc (-δ) δ hle u)
  have hh' : Continuous h' :=
    (hh_cont.mono hIcc).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun _ ↦ Subtype.mem _
  have hint_deriv : HasDerivAt (fun t ↦ ∫ s in 0..t, h' s) (h' 0) 0 :=
    (hh'.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp ((n + 1 : ℝ) * ∫ s in 0..t, h' s))
      ((n + 1 : ℝ) * h' 0) 0 := by
    simpa [intervalIntegral.integral_same] using (hint_deriv.const_mul (n + 1 : ℝ)).exp
  let ω₀ : E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ := (α.contactTopForm n).val x
  have hsmul_deriv : HasDerivAt (F := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (fun t ↦ Real.exp ((n + 1 : ℝ) * ∫ s in 0..t, h' s) • ω₀)
      (((n + 1 : ℝ) * h' 0) • ω₀) 0 :=
    hexp_deriv.smul_const ω₀
  have heq : (fun t ↦ TauCeti.mpullback I I (flowOf X t) (α.contactTopForm n).val x) =ᶠ[𝓝 0]
      fun t ↦ Real.exp ((n + 1 : ℝ) * ∫ s in 0..t, h' s) • ω₀ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    have htIcc : t ∈ Icc (-δ) δ := Ioo_subset_Icc_self ht
    change TauCeti.mpullback I I (flowOf X t) (α.contactTopForm n).val x =
      Real.exp ((n + 1 : ℝ) * ∫ s in 0..t, h' s) • (α.contactTopForm n).val x
    rw [hX.mpullback_flowOf_contactTopForm_apply hα hf n (hIcc htIcc)]
    have hint_eq : ∫ s in 0..t, h s = ∫ s in 0..t, h' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hsIcc := ordConnected_Icc.uIcc_subset ⟨neg_nonpos.mpr hδ.le, hδ.le⟩ htIcc hs
        simp [h', projIcc_of_mem hle hsIcc]
    rw [hint_eq]
  have h0 : h' 0 = mvfderiv I f x (α.reebVectorField x) := by
    dsimp only [h', h]
    rw [projIcc_of_mem hle ⟨neg_nonpos.mpr hδ.le, hδ.le⟩, flowOf_zero]
  change mlieDerivForm X (α.contactTopForm n).val x =
    ((n + 1 : ℝ) * mvfderiv I f x (α.reebVectorField x)) • ω₀
  rw [← h0]
  exact (hd.congr_of_eventuallyEq heq.symm).unique hsmul_deriv

/-- Contact Liouville volume divergence formula for $\Upsilon_{\alpha, n}$:
$\mathcal{L}_{X_f} \Upsilon_{\alpha, n} = (n + 1)(R_\alpha f)\,\Upsilon_{\alpha, n}$. -/
theorem mlieDerivForm_contactTopForm (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (n : ℕ) :
    mlieDerivForm X (α.contactTopForm n).val =
      fun x ↦ ((n + 1 : ℝ) * mvfderiv I f x (α.reebVectorField x)) • (α.contactTopForm n).val x :=
  funext (hX.mlieDerivForm_contactTopForm_apply hα hf n)

/-- Pointwise contact Liouville divergence formula for $\Omega_{\alpha, n}$:
$(\mathcal{L}_{X_f} \Omega_{\alpha, n})_x = (n + 1)(R_\alpha f)(x) (\Omega_{\alpha, n})_x$. -/
theorem mlieDerivForm_contactVolumeForm_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (n : ℕ) (x : M) :
    mlieDerivForm X (α.contactVolumeForm n).val x =
      ((n + 1 : ℝ) * mvfderiv I f x (α.reebVectorField x)) • (α.contactVolumeForm n).val x := by
  rw [contactVolumeForm, Submodule.coe_smul, mlieDerivForm_smul, Pi.smul_apply,
    Pi.smul_apply, hX.mlieDerivForm_contactTopForm_apply hα hf n x, smul_comm]

/-- Contact Liouville volume divergence formula for $\Omega_{\alpha, n}$:
$\mathcal{L}_{X_f} \Omega_{\alpha, n} = (n + 1)(R_\alpha f)\,\Omega_{\alpha, n}$. -/
theorem mlieDerivForm_contactVolumeForm (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (n : ℕ) :
    mlieDerivForm X (α.contactVolumeForm n).val =
      fun x ↦ ((n + 1 : ℝ) * mvfderiv I f x (α.reebVectorField x)) •
        (α.contactVolumeForm n).val x :=
  funext (hX.mlieDerivForm_contactVolumeForm_apply hα hf n)

/-- On a boundaryless contact manifold of dimension $2n + 1$, the contact Hamiltonian vector field
$X_f$ of a $C^3$ function $f$ has vanishing Lie derivative on $\Omega_{\alpha, n}$ if and only if
$R_\alpha f = 0$ everywhere. -/
theorem mlieDerivForm_contactVolumeForm_eq_zero_iff (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hn : finrank ℝ E = 2 * n + 1) :
    mlieDerivForm X (α.contactVolumeForm n).val = 0 ↔
      ∀ x, mvfderiv I f x (α.reebVectorField x) = 0 := by
  rw [hX.mlieDerivForm_contactVolumeForm hα hf n, funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Pi.zero_apply, smul_eq_zero, or_iff_left (hα.contactVolumeForm_apply_ne_zero hn x),
    mul_eq_zero, or_iff_right (by positivity)]

/-- On a boundaryless contact manifold of dimension $2n + 1$, $\mathcal{L}_{X_f}\Omega_{\alpha, n}
= 0$ if and only if the maximal flow of $X_f$ preserves $\alpha$ wherever defined. -/
theorem mlieDerivForm_contactVolumeForm_eq_zero_iff_mpullback_flowOf_eq (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hn : finrank ℝ E = 2 * n + 1) :
    mlieDerivForm X (α.contactVolumeForm n).val = 0 ↔
      ∀ t x, (t, x) ∈ flowDomain X → TauCeti.mpullback I I (flowOf X t) α.val x = α.val x :=
  (hX.mlieDerivForm_contactVolumeForm_eq_zero_iff hα hf hn).trans
    (hX.mpullback_flowOf_apply_eq_self_iff hα hf).symm

/-- On a boundaryless contact manifold of dimension $2n + 1$, the maximal flow of $X_f$ preserves
$\Omega_{\alpha, n}$ wherever defined if and only if $R_\alpha f = 0$ everywhere. -/
theorem mpullback_flowOf_contactVolumeForm_eq_iff (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hn : finrank ℝ E = 2 * n + 1) :
    (∀ t x, (t, x) ∈ flowDomain X →
        TauCeti.mpullback I I (flowOf X t) (α.contactVolumeForm n).val x =
          (α.contactVolumeForm n).val x) ↔
      ∀ x, mvfderiv I f x (α.reebVectorField x) = 0 := by
  have hX2 : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX.contMDiff hα (by simp) (by norm_num [hf])
  have hX1 := hX2.of_le one_le_two
  constructor
  · intro hflow
    rw [← hX.mlieDerivForm_contactVolumeForm_eq_zero_iff hα hf hn]
    funext x
    have hd := hasDerivAt_mpullback_flowOf_zero hX1 x ((α.contactVolumeForm n).mdifferentiable x)
    have hconst : (fun s ↦
        TauCeti.mpullback I I (flowOf X s) (α.contactVolumeForm n).val x) =ᶠ[𝓝 0]
        fun _ ↦ (α.contactVolumeForm n).val x := by
      filter_upwards [((isOpen_flowDomain hX1).preimage
        (continuous_id.prodMk continuous_const)).mem_nhds
        (mem_flowDomain_zero (hX1 x))] with s hs
      exact hflow s x hs
    exact (hd.congr_of_eventuallyEq hconst.symm).unique
      (hasDerivAt_const (F := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ) (0 : ℝ)
        ((α.contactVolumeForm n).val x))
  · intro hRf t x hx
    rw [hX.mpullback_flowOf_contactVolumeForm_apply hα hf n hx]
    simp [hRf]

/-- Along a complete contact Hamiltonian vector field $X_f$ of a $C^3$ function $f$, the global
flow rescales $\Omega_{\alpha, n}$ at $(t, x)$ by
$\exp\bigl((n + 1)\int_0^t (R_\alpha f)(\psi_s x)\,ds\bigr)$. -/
theorem mpullback_globalFlow_contactVolumeForm_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hc : IsCompleteVectorField X) (n : ℕ) (t : ℝ) (x : M) :
    TauCeti.mpullback I I
        (globalFlow X (hX.contMDiff hα (n := 1) (by simp) (hf.of_le (by norm_num))) hc t)
        (α.contactVolumeForm n).val x =
      Real.exp ((n + 1 : ℝ) * ∫ s in 0..t,
        mvfderiv I f (globalFlow X (hX.contMDiff hα (n := 1) (by simp) (hf.of_le (by norm_num)))
          hc s x) (α.reebVectorField (globalFlow X
            (hX.contMDiff hα (n := 1) (by simp) (hf.of_le (by norm_num))) hc s x))) •
        (α.contactVolumeForm n).val x := by
  rw [← flowOf_eq_globalFlow]
  exact hX.mpullback_flowOf_contactVolumeForm_apply hα hf n (hc.mem_flowDomain t x)

end IsContactHamiltonianVectorField

/-- **Liouville's Theorem for Reeb Flows** (unnormalized form):
$\mathcal{L}_{R_\alpha} \Upsilon_{\alpha, n} = 0$. -/
theorem IsContactForm.mlieDerivForm_reebVectorField_contactTopForm (hα : α.IsContactForm)
    (n : ℕ) :
    mlieDerivForm α.reebVectorField (α.contactTopForm n).val = 0 := by
  have hX : α.IsContactHamiltonianVectorField 1 α.reebVectorField :=
    hα.contactHamiltonianVectorField_one ▸
      hα.isContactHamiltonianVectorField_contactHamiltonianVectorField 1
  rw [hX.mlieDerivForm_contactTopForm hα contMDiff_const n]
  funext x
  simp [Pi.one_def, mvfderiv_const]

/-- **Liouville's Theorem for Reeb Flows** (normalized form):
$\mathcal{L}_{R_\alpha} \Omega_{\alpha, n} = 0$. -/
theorem IsContactForm.mlieDerivForm_reebVectorField_contactVolumeForm (hα : α.IsContactForm)
    (n : ℕ) :
    mlieDerivForm α.reebVectorField (α.contactVolumeForm n).val = 0 := by
  rw [contactVolumeForm, Submodule.coe_smul, mlieDerivForm_smul,
    hα.mlieDerivForm_reebVectorField_contactTopForm, smul_zero]

/-- The maximal flow of $R_\alpha$ preserves $\Upsilon_{\alpha, n}$ wherever defined. -/
theorem IsContactForm.mpullback_flowOf_reebVectorField_contactTopForm_apply
    (hα : α.IsContactForm) (n : ℕ) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain α.reebVectorField) :
    TauCeti.mpullback I I (flowOf α.reebVectorField t) (α.contactTopForm n).val x =
      (α.contactTopForm n).val x := by
  have hX : α.IsContactHamiltonianVectorField 1 α.reebVectorField :=
    hα.contactHamiltonianVectorField_one ▸
      hα.isContactHamiltonianVectorField_contactHamiltonianVectorField 1
  rw [hX.mpullback_flowOf_contactTopForm_apply hα contMDiff_const n hx]
  simp [Pi.one_def, mvfderiv_const]

/-- The maximal flow of $R_\alpha$ preserves $\Omega_{\alpha, n}$ wherever defined. -/
theorem IsContactForm.mpullback_flowOf_reebVectorField_contactVolumeForm_apply
    (hα : α.IsContactForm) (n : ℕ) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain α.reebVectorField) :
    TauCeti.mpullback I I (flowOf α.reebVectorField t) (α.contactVolumeForm n).val x =
      (α.contactVolumeForm n).val x := by
  rw [contactVolumeForm, Submodule.coe_smul, TauCeti.mpullback_smul, Pi.smul_apply,
    hα.mpullback_flowOf_reebVectorField_contactTopForm_apply n hx, ← Pi.smul_apply]

/-- When $R_\alpha$ is complete, every time-$t$ map of its global flow preserves
$\Omega_{\alpha, n}$. -/
theorem IsContactForm.mpullback_globalFlow_reebVectorField_contactVolumeForm
    (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField) (n : ℕ) (t : ℝ) :
    TauCeti.mpullback I I (globalFlow α.reebVectorField
      (hα.contMDiff_reebVectorField.of_le (by simp)) hc t) (α.contactVolumeForm n).val =
      (α.contactVolumeForm n).val := by
  funext x
  rw [← flowOf_eq_globalFlow]
  exact hα.mpullback_flowOf_reebVectorField_contactVolumeForm_apply n (hc.mem_flowDomain t x)

end VolumeDivergenceAndFlows

end TauCeti.SmoothForm

/-! ### Concrete domain-authentic divergence witnesses on $\mathbb{R}^3$ -/

namespace TauCeti

section StandardThreeSpaceWitnesses

/-- On $(\mathbb{R}^3, dz - x\,dy)$, the vertical coordinate $f(x, y, z) = z$ satisfies
$R_\alpha(z) = 1$. -/
theorem mvfderiv_snd_snd_reebVectorField_standardContactForm (p : ℝ × ℝ × ℝ) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p
      (standardContactForm.reebVectorField p) = 1 := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  rw [reebVectorField_standardContactForm, mvfderiv_eq_fderiv, hd.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_snd', standardReebField_snd_snd]

/-- On $(\mathbb{R}^3, dz - x\,dy)$, the horizontal coordinate $f(x, y, z) = x$ satisfies
$R_\alpha(x) = 0$. -/
theorem mvfderiv_fst_reebVectorField_standardContactForm (p : ℝ × ℝ × ℝ) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ × ℝ ↦ q.1) p
      (standardContactForm.reebVectorField p) = 0 := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  rw [reebVectorField_standardContactForm, mvfderiv_eq_fderiv, hd.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply, ContinuousLinearMap.coe_fst', standardReebField_fst]

/-- Non-volume-preserving contact Hamiltonian witness on $(\mathbb{R}^3, dz - x\,dy)$: for
$f(x, y, z) = z$, $\mathcal{L}_{X_z} \Omega_{\alpha, 1} = 2\,\Omega_{\alpha, 1} \neq 0$. -/
theorem mlieDerivForm_standardContactForm_z_ne_zero :
    mlieDerivForm (standardContactForm.contactHamiltonianVectorField fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      (standardContactForm.contactVolumeForm 1).val ≠ 0 := by
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff
  have hdim : finrank ℝ (ℝ × ℝ × ℝ) = 2 * 1 + 1 := by simp [Module.finrank_prod]
  have hX :=
    isContactForm_standardContactForm.isContactHamiltonianVectorField_contactHamiltonianVectorField
      (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
  rw [ne_eq,
    hX.mlieDerivForm_contactVolumeForm_eq_zero_iff isContactForm_standardContactForm hf hdim,
    not_forall]
  exact ⟨(0, 0, 0),
    by rw [mvfderiv_snd_snd_reebVectorField_standardContactForm]; exact one_ne_zero⟩

/-- Volume-preserving contact Hamiltonian witness on $(\mathbb{R}^3, dz - x\,dy)$: for
$f(x, y, z) = x$, $\mathcal{L}_{X_x} \Omega_{\alpha, 1} = 0$. -/
theorem mlieDerivForm_standardContactForm_x_eq_zero :
    mlieDerivForm (standardContactForm.contactHamiltonianVectorField fun q : ℝ × ℝ × ℝ ↦ q.1)
      (standardContactForm.contactVolumeForm 1).val = 0 := by
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) 3 (fun q : ℝ × ℝ × ℝ ↦ q.1) :=
    contDiff_fst.contMDiff
  have hdim : finrank ℝ (ℝ × ℝ × ℝ) = 2 * 1 + 1 := by simp [Module.finrank_prod]
  have hX :=
    isContactForm_standardContactForm.isContactHamiltonianVectorField_contactHamiltonianVectorField
      (fun q : ℝ × ℝ × ℝ ↦ q.1)
  rw [hX.mlieDerivForm_contactVolumeForm_eq_zero_iff isContactForm_standardContactForm hf hdim]
  exact mvfderiv_fst_reebVectorField_standardContactForm

end StandardThreeSpaceWitnesses

end TauCeti

module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import TauCeti.NumberTheory.ModularForms.FiniteDimensional
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.NumberTheory.ModularForms.BoundedAtCusp
import TauCeti.NumberTheory.ModularForms.DirectSum
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.Bounds
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Quasimodular Forms and the Kaneko–Zagier Structure Theorem

Functions on $\mathbb{H}$ whose weight-$k$ slash transforms under $\Gamma \le
\mathrm{SL}_2(\mathbb{Z})$ expand as degree-$\le p$ polynomials in the connection $1$-cocycle
$\Lambda_\gamma(\tau) = (2\pi i)^{-1} \gamma_{1,0} / (\gamma_{1,0}\tau + \gamma_{1,1})$ with
holomorphic, cusp-bounded components form $\widetilde{M}_k^{\le p}(\Gamma)$. We prove the cocycle
and $E_2$ slash laws, algebraic and differential closure ($D$ and $\partial_{k - p}$), Zariski
density and witness uniqueness on finite-index subgroups, the Kaneko–Zagier isomorphism
$\prod_{j=0}^p M_{k - 2j}(\Gamma_{\mathbb{R}}) \simeq \widetilde{M}_k^{\le p}(\Gamma)$, weight
directness, and the free differential algebra $\mathbb{C}[E_2, E_4, E_6]$.

## Main declarations
- `ModularForm.slAutomorphicDefect`, `ModularForm.IsQuasiModularWitness`,
  `ModularForm.quasiModularSubmodule`, `ModularForm.quasiModularDepthZeroEquiv`,
  `ModularForm.serreDerivative_mem_quasiModularSubmodule`: cocycle, witnesses, subspaces, and
  depth-preserving Serre derivative.
- `ModularForm.E2_mem_quasiModularSubmodule`, `ModularForm.E2_notMem_quasiModularSubmodule_zero`,
  `ModularForm.mvPolynomial_eq_zero_of_forall_mem_eval_denom`,
  `ModularForm.IsQuasiModularWitness.unique`: $E_2$ separation, Zariski density, and uniqueness.
- `ModularForm.kanekoZagierEquiv`, `ModularForm.finrank_quasiModularSubmodule`,
  `ModularForm.eq_zero_of_sum_mem_quasiModularSubmodule`, `ModularForm.evalE₂E₄E₆`,
  `ModularForm.evalE₂E₄E₆_injective`, `ModularForm.range_evalE₂E₄E₆_toSubmodule_eq_iSup`,
  `ModularForm.normalizedDerivOfComplex_mem_range_evalE₂E₄E₆`: Kaneko–Zagier decomposition,
  dimension formula, weight directness, and $\mathbb{C}[E_2, E_4, E_6]$.
-/

public noncomputable section
open UpperHalfPlane hiding I
open Real Complex Matrix.SpecialLinearGroup ModularGroup EisensteinSeries OnePoint Derivative
open scoped Manifold MatrixGroups ModularForm Polynomial Topology

namespace ModularForm

/-! ### 1. Automorphic $\mathrm{SL}_2(\mathbb{Z})$ Connection Cocycle -/
section ConnectionCocycle
/-- The normalized connection factor
$\Lambda_\gamma(\tau) = (2\pi i)^{-1} \gamma_{1,0} / (\gamma_{1,0}\tau + \gamma_{1,1})$. -/
def slAutomorphicDefect (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := (2 * π * I)⁻¹ * ((γ 1 0 : ℂ) / denom γ τ)

/-- Explicit function-level definition of `ModularForm.slAutomorphicDefect`. -/
theorem slAutomorphicDefect_def (γ : SL(2, ℤ)) :
    slAutomorphicDefect γ = fun τ : ℍ ↦ (2 * π * I)⁻¹ * ((γ 1 0 : ℂ) / denom γ τ) := (rfl)

/-- Pointwise formula for `ModularForm.slAutomorphicDefect`. -/
@[simp, grind =] theorem slAutomorphicDefect_apply (γ : SL(2, ℤ)) (τ : ℍ) :
    slAutomorphicDefect γ τ = (2 * π * I)⁻¹ * ((γ 1 0 : ℂ) / denom γ τ) := (rfl)

/-- Slash defect comparison $D_2(\gamma) = -4\pi^2 \Lambda_\gamma$. -/
theorem D2_eq_neg_four_pi_sq_smul_slAutomorphicDefect (γ : SL(2, ℤ)) :
    D2 γ = -(4 * π ^ 2 : ℂ) • slAutomorphicDefect γ := by
  ext τ; have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsq : -4 * (π : ℂ) ^ 2 * (2 * (π : ℂ) * I)⁻¹ = 2 * (π : ℂ) * I := mul_right_cancel₀ h2piI
    (by rw [mul_assoc, inv_mul_cancel₀ h2piI, mul_one]; linear_combination -4 * (π : ℂ) ^ 2 * I_sq)
  simp only [D2, slAutomorphicDefect_apply, Pi.smul_apply, smul_eq_mul, ← neg_mul, ← mul_assoc,
    hsq, mul_div_assoc]

/-- Inverse scalar relation $\Lambda_\gamma = -(4\pi^2)^{-1} D_2(\gamma)$. -/
theorem slAutomorphicDefect_eq_smul_D2 (γ : SL(2, ℤ)) :
    slAutomorphicDefect γ = (-(4 * π ^ 2 : ℂ)⁻¹) • D2 γ := by
  rw [D2_eq_neg_four_pi_sq_smul_slAutomorphicDefect, smul_smul, neg_mul_neg, inv_mul_cancel₀
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))), one_smul]

/-- Vanishing $\Lambda_1 = 0$ at the identity of $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp] theorem slAutomorphicDefect_one : slAutomorphicDefect 1 = 0 := by
  rw [slAutomorphicDefect_eq_smul_D2, D2_one, smul_zero]

/-- Weight-$2$ right $1$-cocycle law
$\Lambda_{\gamma_1 \gamma_2} = (\Lambda_{\gamma_1} \mid_2 \gamma_2) + \Lambda_{\gamma_2}$. -/
theorem slAutomorphicDefect_mul (γ₁ γ₂ : SL(2, ℤ)) : slAutomorphicDefect (γ₁ * γ₂) =
    (slAutomorphicDefect γ₁ ∣[(2 : ℤ)] γ₂) + slAutomorphicDefect γ₂ := by
  simp only [slAutomorphicDefect_eq_smul_D2, D2_mul, SL_smul_slash, smul_add]

private lemma slAutomorphicDefect_mdiff (γ : SL(2, ℤ)) : MDiff (slAutomorphicDefect γ) := by
  have hD2 : MDiff (D2 γ) := mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
  exact slAutomorphicDefect_eq_smul_D2 γ ▸ hD2.const_smul _

/-- Riccati differential equation $D(\Lambda_\gamma) = -\Lambda_\gamma^2$. -/
theorem normalizedDerivOfComplex_slAutomorphicDefect (γ : SL(2, ℤ)) :
    D (slAutomorphicDefect γ) = -slAutomorphicDefect γ ^ 2 := by
  have hD2 : MDiff (D2 γ) := mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
  rw [slAutomorphicDefect_eq_smul_D2, normalizedDerivOfComplex_smul _ _ hD2,
    normalizedDerivOfComplex_D2, ← slAutomorphicDefect_eq_smul_D2]
  ext τ; rw [Pi.neg_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, slAutomorphicDefect_apply,
    mul_pow, div_pow, inv_pow, show (2 * (π : ℂ) * I) ^ 2 = -(4 * (π : ℂ) ^ 2) by
      linear_combination 4 * (π : ℂ) ^ 2 * I_sq, inv_neg]; ring

private lemma deriv_slAutomorphicDefect_pow (γ : SL(2, ℤ)) (m : ℕ) :
    D (slAutomorphicDefect γ ^ m) = -(m : ℂ) • slAutomorphicDefect γ ^ (m + 1) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, neg_zero, zero_smul]; exact normalizedDerivOfComplex_const 1
  | succ m ih =>
    rw [pow_succ, normalizedDerivOfComplex_mul _ _ ((slAutomorphicDefect_mdiff γ).pow m)
      (slAutomorphicDefect_mdiff γ), ih, normalizedDerivOfComplex_slAutomorphicDefect]
    ext τ; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, Pi.pow_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Weight-$2$ slash transformation $E_2 \mid_2 \gamma = E_2 + 12 \Lambda_\gamma$. -/
theorem E2_slash_eq_add_twelve_smul_slAutomorphicDefect (γ : SL(2, ℤ)) :
    E2 ∣[(2 : ℤ)] γ = E2 + (12 : ℂ) • slAutomorphicDefect γ := by
  rw [E2_slash_action, D2_eq_neg_four_pi_sq_smul_slAutomorphicDefect, smul_smul]
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 / (2 * riemannZeta 2) : ℂ) * -(4 * π ^ 2) = -12 by
    rw [riemannZeta_two]; field_simp; ring]
  ext τ; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma isBoundedAtImInfty_slAutomorphicDefect (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (slAutomorphicDefect γ) :=
  slAutomorphicDefect_eq_smul_D2 γ ▸
    (TauCeti.EisensteinSeries.isBoundedAtImInfty_D2 γ).const_smul_left (-(4 * π ^ 2 : ℂ)⁻¹)
end ConnectionCocycle

/-! ### 2. Quasimodular Component Witnesses, Subspaces, and Differential Closure -/
section QuasiModularSpaces
private lemma isCusp_SL2Z_of_map {Γ : Subgroup SL(2, ℤ)} {c : OnePoint ℝ}
    (hc : IsCusp c (Γ.map (mapGL ℝ))) : IsCusp c 𝒮ℒ :=
  hc.mono (by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩)

private lemma isBoundedAt_const_zero {c : OnePoint ℝ} (x : ℂ) :
    c.IsBoundedAt (Function.const ℍ x) 0 := fun g _ ↦ by
  rw [show (Function.const ℍ x ∣[(0 : ℤ)] g) =
    Function.const ℍ (σ g x * |g.det.val| ^ ((0 : ℤ) - 1)) by ext τ; simp [slash_apply]]
  exact atImInfty.const_boundedAtFilter _

private lemma isBoundedAt_mul {c : OnePoint ℝ} {f g : ℍ → ℂ} {k₁ k₂ : ℤ}
    (hf : c.IsBoundedAt f k₁) (hg : c.IsBoundedAt g k₂) : c.IsBoundedAt (f * g) (k₁ + k₂) :=
  fun γ hγ ↦ by rw [mul_slash]; exact ((hf γ hγ).mul (hg γ hγ)).const_smul_left _

private lemma isBoundedAt_deriv {f : ℍ → ℂ} {k : ℤ} {c : OnePoint ℝ}
    (hc : IsCusp c 𝒮ℒ) (hf : MDiff f) (hb : c.IsBoundedAt f k) : c.IsBoundedAt (D f) (k + 2) := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]; intro σ hσ
  have hbσ := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp hb σ hσ
  rw [show D f ∣[k + 2] σ = D (f ∣[k] σ) + (k : ℂ) • (slAutomorphicDefect σ * (f ∣[k] σ)) by
    ext τ; have hτ := congrFun (normalizedDerivOfComplex_SL_slash (k := k) hf (γ := σ)) τ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      slAutomorphicDefect_apply] at hτ ⊢; linear_combination -hτ]
  exact (isBoundedAtImInfty_normalizedDerivOfComplex (hf.slash k σ) hbσ).add
    (((isBoundedAtImInfty_slAutomorphicDefect σ).mul hbσ).const_smul_left (k : ℂ))

private lemma isBoundedAt_serre {f : ℍ → ℂ} {k : ℤ} {c : OnePoint ℝ}
    (κ : ℂ) (hc : IsCusp c 𝒮ℒ) (hf : MDiff f) (hb : c.IsBoundedAt f k) :
    c.IsBoundedAt (serreDerivative κ f) (k + 2) := by
  rw [show serreDerivative κ f = D f + (-(κ * 12⁻¹)) • (E2 * f) by
    ext; simp [serreDerivative_apply]; ring]
  exact (isBoundedAt_deriv hc hf hb).add (OnePoint.IsBoundedAt.const_smul _
    (add_comm k 2 ▸ isBoundedAt_mul (TauCeti.EisensteinSeries.isBoundedAt_E2 hc) hb))

private lemma deriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normalizedDerivOfComplex_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      normalizedDerivOfComplex_add _ _ (hf a (Finset.mem_insert_self a s))
        (MDifferentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- A family $F = (F_0, \dots, F_p)$ is a *quasimodular component witness* of weight $k$ and depth
$p$ on $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$ for $f : \mathbb{H} \to \mathbb{C}$ if each $F_m$ is
holomorphic and bounded in weight $k - 2m$ at all cusps of $\Gamma_{\mathbb{R}}$, and
$(f \mid_k \gamma)(\tau) = \sum_{m=0}^p F_m(\tau) \Lambda_\gamma(\tau)^m$ on $\Gamma$. -/
def IsQuasiModularWitness (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (p : ℕ)
    (f : ℍ → ℂ) (F : Fin (p + 1) → ℍ → ℂ) : Prop :=
  (∀ m, MDiff (F m)) ∧ (∀ (m) {c}, IsCusp c (Γ.map (mapGL ℝ)) →
    c.IsBoundedAt (F m) (k - 2 * (m : ℤ))) ∧
    (∀ γ ∈ Γ, ∀ τ, (f ∣[k] γ) τ = ∑ m, F m τ * slAutomorphicDefect γ τ ^ (m : ℕ))

/-- Explicit definition of `ModularForm.IsQuasiModularWitness`. -/
theorem isQuasiModularWitness_def (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (p : ℕ)
    (f : ℍ → ℂ) (F : Fin (p + 1) → ℍ → ℂ) : IsQuasiModularWitness Γ k p f F =
      ((∀ m, MDiff (F m)) ∧ (∀ (m) {c}, IsCusp c (Γ.map (mapGL ℝ)) →
        c.IsBoundedAt (F m) (k - 2 * (m : ℤ))) ∧
        (∀ γ ∈ Γ, ∀ τ, (f ∣[k] γ) τ = ∑ m, F m τ * slAutomorphicDefect γ τ ^ (m : ℕ))) := (rfl)

/-- Unfolded equivalence characterizing `ModularForm.IsQuasiModularWitness`. -/
theorem isQuasiModularWitness_iff {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ} : IsQuasiModularWitness Γ k p f F ↔
      (∀ m, MDiff (F m)) ∧ (∀ (m) {c}, IsCusp c (Γ.map (mapGL ℝ)) →
        c.IsBoundedAt (F m) (k - 2 * (m : ℤ))) ∧
        (∀ γ ∈ Γ, ∀ τ, (f ∣[k] γ) τ = ∑ m, F m τ * slAutomorphicDefect γ τ ^ (m : ℕ)) := Iff.rfl

/-- Evaluating a quasimodular component witness at $\gamma = 1$ identifies $F_0 = f$. -/
theorem IsQuasiModularWitness.apply_zero {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness Γ k p f F) : F 0 = f := by
  ext τ; have h1 := hF.2.2 1 Γ.one_mem τ; rw [SlashAction.slash_one, Fin.sum_univ_succ] at h1
  simpa [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
    show F (Fin.succ i) τ * slAutomorphicDefect 1 τ ^ ((Fin.succ i : Fin (p + 1)) : ℕ) = 0 by
      simp [slAutomorphicDefect_apply]] using h1.symm

/-- The zero function admits the zero quasimodular component witness. -/
theorem IsQuasiModularWitness.zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (p : ℕ) :
    IsQuasiModularWitness Γ k p 0 0 := ⟨fun _ _ ↦ mdifferentiableAt_const,
  fun _ _ _ ↦ OnePoint.IsBoundedAt.zero, fun _ _ _ ↦ by simp⟩

/-- Pointwise addition of quasimodular component witnesses. -/
theorem IsQuasiModularWitness.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f₁ f₂ : ℍ → ℂ} {F₁ F₂ : Fin (p + 1) → ℍ → ℂ}
    (h₁ : IsQuasiModularWitness Γ k p f₁ F₁) (h₂ : IsQuasiModularWitness Γ k p f₂ F₂) :
    IsQuasiModularWitness Γ k p (f₁ + f₂) (F₁ + F₂) :=
  ⟨fun m ↦ (h₁.1 m).add (h₂.1 m), fun m _ hc ↦ (h₁.2.1 m hc).add (h₂.2.1 m hc),
    fun γ hγ τ ↦ by simp [SlashAction.add_slash, h₁.2.2 γ hγ τ, h₂.2.2 γ hγ τ, add_mul,
      Finset.sum_add_distrib]⟩

/-- Scalar multiplication of quasimodular component witnesses. -/
theorem IsQuasiModularWitness.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    (c : ℂ) {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness Γ k p f F) :
    IsQuasiModularWitness Γ k p (c • f) (c • F) :=
  ⟨fun m ↦ (hF.1 m).const_smul c, fun m _ hc ↦ OnePoint.IsBoundedAt.const_smul c (hF.2.1 m hc),
    fun γ hγ τ ↦ by simp [SL_smul_slash, hF.2.2 γ hγ τ, mul_assoc, ← Finset.mul_sum]⟩

/-- The $\mathbb{C}$-linear subspace $\widetilde{M}_k^{\le p}(\Gamma) \subseteq (\mathbb{H} \to
\mathbb{C})$ of quasimodular forms of weight $k$ and depth at most $p$ for $\Gamma$. -/
def quasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (p : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∃ F, IsQuasiModularWitness Γ k p f F}
  zero_mem' := ⟨0, IsQuasiModularWitness.zero Γ k p⟩
  add_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ ⟨_, h₁.add h₂⟩
  smul_mem' := fun c _ ⟨_, hF⟩ ↦ ⟨_, hF.smul c⟩

/-- Underlying carrier set of `ModularForm.quasiModularSubmodule`. -/
theorem quasiModularSubmodule_def (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (p : ℕ) :
    (quasiModularSubmodule Γ k p : Set (ℍ → ℂ)) =
      {f | ∃ F, IsQuasiModularWitness Γ k p f F} := (rfl)

/-- Membership in `ModularForm.quasiModularSubmodule` is existence of a quasimodular witness. -/
theorem mem_quasiModularSubmodule_iff {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} : f ∈ quasiModularSubmodule Γ k p ↔ ∃ F, IsQuasiModularWitness Γ k p f F := Iff.rfl

/-- Depth-zero quasimodular forms identify $\mathbb{C}$-linearly with $M_k(\Gamma_{\mathbb{R}})$. -/
def quasiModularDepthZeroEquiv (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    ModularForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ] quasiModularSubmodule Γ k 0 where
  toFun g := ⟨g, fun _ ↦ g, fun _ ↦ g.holo',
    fun m _ hc ↦ by rw [Fin.eq_zero m]; simpa using g.bdd_at_cusps' hc,
    fun γ hγ τ ↦ by
      have hsl : (g : ℍ → ℂ) ∣[k] γ = g := g.slash_action_eq' _ ⟨γ, hγ, rfl⟩; simp [hsl]⟩
  invFun f :=
    { toFun := f.val, holo' := by
        obtain ⟨F, hF⟩ := f.property; have h0 := hF.1 0; rwa [hF.apply_zero] at h0
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩; obtain ⟨F, hF⟩ := f.property; ext τ; have hτ := hF.2.2 γ hγ τ
        rwa [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, hF.apply_zero] at hτ
      bdd_at_cusps' hc := by obtain ⟨F, hF⟩ := f.property; simpa [hF.apply_zero] using hF.2.1 0 hc }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Underlying function of `ModularForm.quasiModularDepthZeroEquiv`. -/
@[simp] theorem quasiModularDepthZeroEquiv_apply (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    (quasiModularDepthZeroEquiv Γ k g : ℍ → ℂ) = ⇑g := (rfl)

/-- Underlying function of the inverse of `ModularForm.quasiModularDepthZeroEquiv`. -/
@[simp] theorem quasiModularDepthZeroEquiv_symm_apply (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f : quasiModularSubmodule Γ k 0) :
    ((quasiModularDepthZeroEquiv Γ k).symm f : ℍ → ℂ) = f.val := (rfl)

/-- Depth-$0$ quasimodular forms coincide with modular forms in $M_k(\Gamma_{\mathbb{R}})$. -/
theorem mem_quasiModularSubmodule_zero_iff {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} :
    f ∈ quasiModularSubmodule Γ k 0 ↔ ∃ g : ModularForm (Γ.map (mapGL ℝ)) k, ⇑g = f :=
  ⟨fun hf ↦ ⟨(quasiModularDepthZeroEquiv Γ k).symm ⟨f, hf⟩, rfl⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ (quasiModularDepthZeroEquiv Γ k g).property⟩

private lemma sum_dite_lt_eq {α : Type*} [AddCommMonoid α] {r s : ℕ} (hrs : r ≤ s)
    (g : Fin (r + 1) → α) :
    (∑ m : Fin (s + 1), if hm : (m : ℕ) < r + 1 then g ⟨m, hm⟩ else 0) = ∑ a, g a := by
  induction s with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs; simp
  | succ s ih =>
    rcases hrs.eq_or_lt with rfl | hlt
    · exact Finset.sum_congr rfl fun m _ ↦ dite_eq_left m.isLt
    · rw [Fin.sum_univ_castSucc, dite_eq_right (by simp; omega), add_zero]
      exact ih (Nat.le_of_lt_succ hlt)

/-- Zero-padding monotonicity $\widetilde{M}_k^{\le p}(\Gamma) \subseteq
\widetilde{M}_k^{\le q}(\Gamma)$ for $p \le q$. -/
theorem mono_depth_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p q : ℕ}
    (hpq : p ≤ q) : quasiModularSubmodule Γ k p ≤ quasiModularSubmodule Γ k q := by
  rintro f ⟨F, hF⟩
  let F' : Fin (q + 1) → ℍ → ℂ := fun m ↦ if hm : (m : ℕ) < p + 1 then F ⟨m, hm⟩ else 0
  refine ⟨F', fun m ↦ ?_, fun m c hc ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · dsimp only [F']; split_ifs with hm; exacts [hF.1 ⟨m, hm⟩, fun _ ↦ mdifferentiableAt_const]
  · dsimp only [F']; split_ifs with hm; exacts [hF.2.1 ⟨m, hm⟩ hc, OnePoint.IsBoundedAt.zero]
  · rw [hF.2.2 γ hγ τ, ← sum_dite_lt_eq hpq (fun a ↦ F a τ * slAutomorphicDefect γ τ ^ (a : ℕ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [F']; split_ifs <;> simp

/-- Product rule $\widetilde{M}_{k_1}^{\le p}(\Gamma) \cdot \widetilde{M}_{k_2}^{\le q}(\Gamma)
\subseteq \widetilde{M}_{k_1 + k_2}^{\le p + q}(\Gamma)$ for quasimodular forms. -/
theorem mul_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {k₁ k₂ : ℤ} {p q : ℕ}
    {f g : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule Γ k₁ p)
    (hg : g ∈ quasiModularSubmodule Γ k₂ q) :
    f * g ∈ quasiModularSubmodule Γ (k₁ + k₂) (p + q) := by
  obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
  let fib : Fin (p + 1) × Fin (q + 1) → Fin (p + q + 1) :=
    fun ab ↦ ⟨(ab.1 : ℕ) + (ab.2 : ℕ), by omega⟩
  refine ⟨fun m ↦ ∑ ab ∈ Finset.filter (fun ab ↦ fib ab = m) Finset.univ, F ab.1 * G ab.2,
    fun m ↦ MDifferentiable.sum fun ab _ ↦ (hF.1 ab.1).mul (hG.1 ab.2),
    fun m c hc ↦ OnePoint.IsBoundedAt.sum fun ab hab ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · have : (ab.1 : ℕ) + (ab.2 : ℕ) = (m : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hab).2
    rw [show k₁ + k₂ - 2 * (m : ℤ) = (k₁ - 2 * (ab.1 : ℤ)) + (k₂ - 2 * (ab.2 : ℤ)) by omega]
    exact isBoundedAt_mul (hF.2.1 ab.1 hc) (hG.2.1 ab.2 hc)
  · rw [mul_slash_SL2, Pi.mul_apply, hF.2.2 γ hγ τ, hG.2.2 γ hγ τ, Finset.sum_mul_sum,
      ← Finset.sum_product']
    change (∑ ab ∈ (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))), _) = _
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fib)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [Finset.sum_apply, Pi.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun ab hab ↦ by
      rw [← congrArg Fin.val (Finset.mem_filter.mp hab).2, pow_add]; ring

private lemma deriv_witness_slash {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ} {f : ℍ → ℂ}
    {F : Fin (p + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness Γ k p f F) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (τ : ℍ) : (D f ∣[k + 2] γ) τ =
      (∑ m : Fin (p + 1), D (F m) τ * slAutomorphicDefect γ τ ^ (m : ℕ)) +
      ∑ m : Fin (p + 1), ((k : ℂ) - (m : ℕ)) * F m τ * slAutomorphicDefect γ τ ^ ((m : ℕ) + 1) := by
  have hf_holo : MDiff f := by have h0 := hF.1 0; rwa [hF.apply_zero] at h0
  have hslash : f ∣[k] γ = ∑ m : Fin (p + 1), F m * slAutomorphicDefect γ ^ (m : ℕ) := by
    ext z; simpa using hF.2.2 γ hγ z
  have h1 : (D f ∣[k + 2] γ) τ =
      D (f ∣[k] γ) τ + (k : ℂ) * slAutomorphicDefect γ τ * (f ∣[k] γ) τ := by
    have hD := congrFun (normalizedDerivOfComplex_SL_slash (k := k) hf_holo (γ := γ)) τ
    simp only [Pi.sub_apply, slAutomorphicDefect_apply] at hD ⊢; linear_combination -hD
  rw [h1, hslash, deriv_finset_sum _ _ fun m _ ↦ (hF.1 m).mul ((slAutomorphicDefect_mdiff γ).pow _)]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [normalizedDerivOfComplex_mul _ _ (hF.1 m) ((slAutomorphicDefect_mdiff γ).pow _),
    deriv_slAutomorphicDefect_pow]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]; ring

/-- Normalized derivative closure $D(\widetilde{M}_k^{\le p}(\Gamma)) \subseteq
\widetilde{M}_{k + 2}^{\le p + 1}(\Gamma)$. -/
theorem normalizedDerivOfComplex_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule Γ k p) :
    D f ∈ quasiModularSubmodule Γ (k + 2) (p + 1) := by
  obtain ⟨F, hF⟩ := hf
  let W : Fin (p + 2) → ℍ → ℂ := Fin.snoc (fun m : Fin (p + 1) ↦ D (F m)) (0 : ℍ → ℂ) +
    Fin.cons (0 : ℍ → ℂ) (fun m : Fin (p + 1) ↦ ((k : ℂ) - (m : ℕ)) • F m)
  refine ⟨W, fun j ↦ MDifferentiable.add (j.lastCases (by rw [Fin.snoc_last]; exact fun _ ↦
      mdifferentiableAt_const) fun m ↦ by rw [Fin.snoc_castSucc]; exact
      normalizedDerivOfComplex_mdifferentiable (hF.1 m))
    (Fin.cases (by rw [Fin.cons_zero]; exact fun _ ↦ mdifferentiableAt_const)
      (fun m ↦ by rw [Fin.cons_succ]; exact (hF.1 m).const_smul _) j),
    fun j c hc ↦ OnePoint.IsBoundedAt.add
      (j.lastCases (by simp [OnePoint.IsBoundedAt.zero]) fun m ↦ by
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        rw [show k + 2 - 2 * (m : ℤ) = (k - 2 * (m : ℤ)) + 2 by ring]
        exact isBoundedAt_deriv (isCusp_SL2Z_of_map hc) (hF.1 m) (hF.2.1 m hc))
      (Fin.cases (by simp [OnePoint.IsBoundedAt.zero]) (fun m ↦ by
        simp only [Fin.cons_succ, Fin.val_succ]
        rw [show k + 2 - 2 * (((m : ℕ) + 1 : ℕ) : ℤ) = k - 2 * (m : ℤ) by push_cast; ring]
        exact OnePoint.IsBoundedAt.const_smul _ (hF.2.1 m hc)) j), fun γ hγ τ ↦ ?_⟩
  rw [deriv_witness_slash hF hγ τ]; simp only [W, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1 <;> symm
  · rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  · rw [Fin.sum_univ_succ]; simp [mul_assoc]

/-- Depth-preserving Serre derivative closure $\partial_{k - p}(\widetilde{M}_k^{\le p}(\Gamma))
\subseteq \widetilde{M}_{k + 2}^{\le p}(\Gamma)$. -/
theorem serreDerivative_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule Γ k p) :
    serreDerivative (k - (p : ℤ)) f ∈ quasiModularSubmodule Γ (k + 2) p := by
  obtain ⟨F, hF⟩ := hf
  let W : Fin (p + 1) → ℍ → ℂ := (fun m ↦ serreDerivative (k - (p : ℤ)) (F m)) +
    Fin.cons (0 : ℍ → ℂ) (fun i : Fin p ↦ ((p : ℂ) - (i : ℕ)) • F i.castSucc)
  refine ⟨W, fun j ↦ (serreDerivative_mdifferentiable _ (hF.1 j)).add
    (Fin.cases (by rw [Fin.cons_zero]; exact fun _ ↦ mdifferentiableAt_const)
      (fun i ↦ by rw [Fin.cons_succ]; exact (hF.1 i.castSucc).const_smul _) j),
    fun j c hc ↦ OnePoint.IsBoundedAt.add
      (by rw [show k + 2 - 2 * (j : ℤ) = (k - 2 * (j : ℤ)) + 2 by ring]; exact
        isBoundedAt_serre _ (isCusp_SL2Z_of_map hc) (hF.1 j) (hF.2.1 j hc))
      (Fin.cases (by simp [OnePoint.IsBoundedAt.zero]) (fun i ↦ by
        simp only [Fin.cons_succ, Fin.val_succ]
        rw [show k + 2 - 2 * (((i : ℕ) + 1 : ℕ) : ℤ) = k - 2 * (i.castSucc : ℤ) by
          simp only [Fin.val_castSucc]; push_cast; ring]
        exact OnePoint.IsBoundedAt.const_smul _ (hF.2.1 i.castSucc hc)) j), fun γ hγ τ ↦ ?_⟩
  set Λ := slAutomorphicDefect γ τ with hΛ
  have hE2f : ((E2 * f) ∣[k + 2] γ) τ =
      (E2 τ + 12 * Λ) * ∑ m : Fin (p + 1), F m τ * Λ ^ (m : ℕ) := by
    rw [add_comm k 2, mul_slash_SL2, E2_slash_eq_add_twelve_smul_slAutomorphicDefect,
      Pi.mul_apply, hF.2.2 γ hγ τ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hΛ]
  rw [show serreDerivative (k - (p : ℤ) : ℂ) f =
      D f - (((k : ℂ) - (p : ℂ)) * 12⁻¹) • (E2 * f) by ext z; simp [serreDerivative_apply]; ring,
    SlashAction.sub_slash, SL_smul_slash, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    deriv_witness_slash hF hγ τ, hE2f, ← hΛ,
    show ((∑ m : Fin (p + 1), D (F m) τ * Λ ^ (m : ℕ)) +
        ∑ m : Fin (p + 1), ((k : ℂ) - (m : ℕ)) * F m τ * Λ ^ ((m : ℕ) + 1)) -
        ((k : ℂ) - (p : ℂ)) * 12⁻¹ * ((E2 τ + 12 * Λ) * ∑ m : Fin (p + 1), F m τ * Λ ^ (m : ℕ)) =
      (∑ m : Fin (p + 1), serreDerivative (k - (p : ℤ) : ℂ) (F m) τ * Λ ^ (m : ℕ)) +
      ∑ m : Fin (p + 1), ((p : ℂ) - (m : ℕ)) * F m τ * Λ ^ ((m : ℕ) + 1) by
      simp only [Finset.mul_sum, serreDerivative_apply, Int.cast_natCast,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    Fin.sum_univ_castSucc (n := p) (f := fun m : Fin (p + 1) ↦
      ((p : ℂ) - (m : ℕ)) * F m τ * Λ ^ ((m : ℕ) + 1))]
  simp only [Fin.val_last, sub_self, zero_mul, add_zero, Fin.val_castSucc, W, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]
  congr 1; rw [Fin.sum_univ_succ]; simp [mul_assoc]

/-- The pair $(E_2, 12)$ witnesses $E_2 \in \widetilde{M}_2^{\le 1}(\Gamma)$. -/
theorem isQuasiModularWitness_E2 (Γ : Subgroup SL(2, ℤ)) :
    IsQuasiModularWitness Γ 2 1 E2 ![E2, Function.const ℍ 12] :=
  ⟨fun m ↦ by fin_cases m; exacts [E2_mdifferentiable, fun _ ↦ mdifferentiableAt_const],
    fun m c hc ↦ by
      fin_cases m; exacts [TauCeti.EisensteinSeries.isBoundedAt_E2 (isCusp_SL2Z_of_map hc),
        by simpa using isBoundedAt_const_zero (c := c) 12],
    fun γ _ τ ↦ by simp [E2_slash_eq_add_twelve_smul_slAutomorphicDefect, Fin.sum_univ_two]⟩

/-- Weight-$2$, depth-$1$ quasimodularity $E_2 \in \widetilde{M}_2^{\le 1}(\Gamma)$. -/
theorem E2_mem_quasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) : E2 ∈ quasiModularSubmodule Γ 2 1 :=
  ⟨![E2, Function.const ℍ 12], isQuasiModularWitness_E2 Γ⟩
end QuasiModularSpaces

/-! ### 3. Parabolic/Lower-Triangular Elements and Polynomial Zariski Density -/
section ZariskiDensity
/-- Every finite-index subgroup $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$ contains upper and lower
elementary transvections of some step $N \ge 1$. -/
theorem exists_transvection_mem_of_finiteIndex (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ N : ℕ, 1 ≤ N ∧ transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (N : ℤ) ∈ Γ ∧
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (N : ℤ) ∈ Γ := by
  have h0 := Subgroup.FiniteIndex.index_ne_zero (H := Γ)
  obtain ⟨N₁, hN₁, -, h₁⟩ := Γ.exists_pow_mem_of_index_ne_zero h0 (transvection zero_ne_one 1)
  obtain ⟨N₂, hN₂, -, h₂⟩ := Γ.exists_pow_mem_of_index_ne_zero h0 (transvection one_ne_zero 1)
  refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_, ?_⟩
  · have h := Γ.pow_mem h₁ N₂; rwa [← pow_mul, transvection_pow, nsmul_one] at h
  · have h := Γ.pow_mem h₂ N₁; rwa [← pow_mul, mul_comm N₂ N₁, transvection_pow, nsmul_one] at h

/-- The product $\gamma_{c, r} = \begin{pmatrix} 1 & 0 \\ cN & 1 \end{pmatrix}
\begin{pmatrix} 1 & rN \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
def lowerUpperProduct (N : ℕ) (c r : ℤ) : SL(2, ℤ) :=
  transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (c * N) *
    transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (r * N)

/-- Explicit transvection-product formula for `ModularForm.lowerUpperProduct`. -/
theorem lowerUpperProduct_def (N : ℕ) (c r : ℤ) : lowerUpperProduct N c r =
    transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (c * N) *
      transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (r * N) := (rfl)

/-- Membership of $\gamma_{c, r}$ in $\Gamma$ from the step-$N$ upper and lower transvections. -/
theorem lowerUpperProduct_mem {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (hu : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (N : ℤ) ∈ Γ)
    (hl : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (N : ℤ) ∈ Γ) (c r : ℤ) :
    lowerUpperProduct N c r ∈ Γ := by
  exact Γ.mul_mem (by simpa [transvection_zpow, zsmul_eq_mul] using Γ.zpow_mem hl c)
    (by simpa [transvection_zpow, zsmul_eq_mul] using Γ.zpow_mem hu r)

/-- The $(1, 0)$-entry of `ModularForm.lowerUpperProduct N c r` equals $c N$. -/
@[simp] theorem lowerUpperProduct_apply_one_zero (N : ℕ) (c r : ℤ) :
    (lowerUpperProduct N c r : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c * N := by
  simp [lowerUpperProduct, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]

/-- The $(1, 1)$-entry of `ModularForm.lowerUpperProduct N c r` equals $c r N^2 + 1$. -/
@[simp] theorem lowerUpperProduct_apply_one_one (N : ℕ) (c r : ℤ) :
    (lowerUpperProduct N c r : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = c * r * N ^ 2 + 1 := by
  simp [lowerUpperProduct, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- On any finite-index subgroup $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$ and $\tau \in \mathbb{H}$,
$\{\Lambda_\gamma(\tau) : \gamma \in \Gamma\}$ is infinite. -/
theorem infinite_range_slAutomorphicDefect (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (τ : ℍ) :
    (Set.range fun γ : Γ ↦ slAutomorphicDefect γ.val τ).Infinite := by
  obtain ⟨N, hN, hu, hl⟩ := exists_transvection_mem_of_finiteIndex Γ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hpi : (2 * (π : ℂ) * I)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  let φ : ℕ → Γ := fun n ↦ ⟨lowerUpperProduct N (n + 1 : ℤ) 0, lowerUpperProduct_mem hu hl _ _⟩
  refine (Set.infinite_range_of_injective (f := fun n ↦ slAutomorphicDefect (φ n).val τ) ?_).mono
    (by rintro _ ⟨n, rfl⟩; exact ⟨φ n, rfl⟩)
  intro m n hmn
  simp only [φ, slAutomorphicDefect_apply, mul_eq_mul_left_iff, hpi, or_false] at hmn
  rw [div_eq_div_iff (denom_ne_zero _ _) (denom_ne_zero _ _)] at hmn
  have hd (c : ℤ) : denom (lowerUpperProduct N c 0) τ = (c * N : ℂ) * τ + 1 := by
    simp [ModularGroup.denom_apply]
  rw [hd, hd] at hmn; simp only [lowerUpperProduct_apply_one_zero, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_one] at hmn
  exact Nat.cast_injective (add_right_cancel (mul_right_cancel₀ hN0 (by linear_combination hmn)))

/-- Non-modularity $E_2 \notin \widetilde{M}_2^{\le 0}(\Gamma)$ on finite-index subgroups
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem E2_notMem_quasiModularSubmodule_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    E2 ∉ quasiModularSubmodule Γ 2 0 := by
  intro hmem; obtain ⟨g, hg⟩ := mem_quasiModularSubmodule_zero_iff.mp hmem
  refine infinite_range_slAutomorphicDefect Γ UpperHalfPlane.I ((Set.finite_singleton 0).subset ?_)
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  have hsl : (E2 ∣[(2 : ℤ)] γ) UpperHalfPlane.I = E2 UpperHalfPlane.I := by
    rw [← hg]; exact congrFun (g.slash_action_eq' _ ⟨γ, hγ, rfl⟩) _
  rw [E2_slash_eq_add_twelve_smul_slAutomorphicDefect, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hsl
  exact Set.mem_singleton_iff.mpr
    ((mul_eq_zero.mp (by linear_combination hsl : (12 : ℂ) * _ = 0)).resolve_left (by norm_num))

/-- Negative witness for `ModularForm.IsQuasiModularWitness`: on any finite-index subgroup
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$, no depth-$0$ family $F$ witnesses weight-$2$
quasimodularity of $E_2$. -/
theorem not_isQuasiModularWitness_E2_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (F : Fin 1 → ℍ → ℂ) : ¬ IsQuasiModularWitness Γ 2 0 E2 F :=
  fun hF ↦ E2_notMem_quasiModularSubmodule_zero Γ ⟨F, hF⟩

private lemma poly_eq_zero_of_injective_eval {P : ℂ[X]} {u : ℕ → ℂ}
    (hu : Function.Injective u) (h : ∀ m, P.eval (u m) = 0) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective hu).mono (by rintro _ ⟨m, rfl⟩; exact h m))

/-- Bivariate polynomial Zariski density along a finite-index subgroup
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$: if $R(\gamma_{1,0}, \gamma_{1,0}\tau + \gamma_{1,1}) = 0$
for all $\gamma \in \Gamma$, then $R = 0$. -/
theorem mvPolynomial_eq_zero_of_forall_mem_eval_denom (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (τ : ℍ) (R : MvPolynomial (Fin 2) ℂ)
    (hR : ∀ γ ∈ Γ, MvPolynomial.aeval ![(γ 1 0 : ℂ), denom γ τ] R = 0) : R = 0 := by
  obtain ⟨N, hN, hu, hl⟩ := exists_transvection_mem_of_finiteIndex Γ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let Q : (MvPolynomial (Fin 1) ℂ)[X] := MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.rename σ R)
  suffices hQ : Q = 0 from (MvPolynomial.renameEquiv ℂ σ).injective
    ((MvPolynomial.finSuccEquiv ℂ 1).injective (by simpa [Q] using hQ) |> fun h ↦ by simpa using h)
  let u : ℕ → ℂ := fun m ↦ (m + 1 : ℕ) * (N : ℂ)
  have hu_inj : Function.Injective u := fun _ _ hm ↦
    Nat.succ_injective (Nat.cast_injective (mul_right_cancel₀ hN0 hm))
  have hQm (m : ℕ) : Q.map (MvPolynomial.eval ![u m]) = 0 := by
    let w : ℕ → ℂ := fun r ↦ u m * τ + (((m + 1 : ℤ) * (r : ℤ) * N ^ 2 + 1 : ℤ) : ℂ)
    have hw_inj : Function.Injective w := fun r₁ r₂ hr ↦ Int.ofNat.inj (mul_left_cancel₀ (by omega)
      (mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (Int.cast_injective
        (by dsimp [w] at hr; push_cast at hr ⊢; linear_combination hr :
          (((m + 1 : ℤ) * (r₁ : ℤ) * N ^ 2 : ℤ) : ℂ) = ((m + 1 : ℤ) * (r₂ : ℤ) * N ^ 2 : ℤ)))))
    refine poly_eq_zero_of_injective_eval hw_inj fun r ↦ ?_
    rw [← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]
    exact (congrArg (fun v ↦ MvPolynomial.eval v R) (by
      ext i; fin_cases i <;> simp [σ, u, w, ModularGroup.denom_apply])).trans
      (hR (lowerUpperProduct N (m + 1 : ℤ) (r : ℤ)) (lowerUpperProduct_mem hu hl _ _))
  refine AddMonoidAlgebra.ext_iff.mpr (DFunLike.ext _ _ fun j ↦ ?_)
  rw [Polynomial.coeff_zero]; apply (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective; rw [map_zero]
  refine poly_eq_zero_of_injective_eval hu_inj fun m ↦ ?_
  rw [Polynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
  exact (congrArg (fun v : Fin 1 → ℂ ↦ MvPolynomial.eval v (Q.coeff j))
    (by ext i; rw [Fin.eq_zero i]; rfl : (fun _ : Fin 1 ↦ u m) = ![u m])).trans
    (by simpa using congrArg (fun p : ℂ[X] ↦ p.coeff j) (hQm m))

private lemma polynomial_eq_zero_of_forall_defect {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (τ : ℍ) (P : ℂ[X]) (hP : ∀ γ : Γ, P.eval (slAutomorphicDefect γ.val τ) = 0) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P
    ((infinite_range_slAutomorphicDefect Γ τ).mono (by rintro _ ⟨γ, rfl⟩; exact hP γ))

/-- Uniqueness of quasimodular component witnesses on finite-index subgroups
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem IsQuasiModularWitness.unique {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} {p : ℕ} {f : ℍ → ℂ} {F G : Fin (p + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness Γ k p f F) (hG : IsQuasiModularWitness Γ k p f G) : F = G := by
  ext m τ
  let P : ℂ[X] := ∑ j : Fin (p + 1), Polynomial.C (F j τ - G j τ) * Polynomial.X ^ (j : ℕ)
  have hm := congrArg (fun q : ℂ[X] ↦ q.coeff (m : ℕ))
    (polynomial_eq_zero_of_forall_defect (Γ := Γ) τ P fun γ ↦ by
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_mul, Finset.sum_sub_distrib, ← hF.2.2 γ.val γ.property τ, ← hG.2.2 γ.val γ.property τ,
            sub_self])
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Polynomial.coeff_zero] at hm
  rw [Finset.sum_eq_single m
    (fun x _ hxm ↦ ite_eq_right (Fin.val_ne_of_ne hxm.symm)) (by simp), ite_eq_left rfl] at hm
  exact sub_eq_zero.mp hm
end ZariskiDensity

/-! ### 4. Kaneko–Zagier Decomposition and the Algebra $\mathbb{C}[E_2, E_4, E_6]$ -/
section KanekoZagier
/-- On a finite-index subgroup $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$, the top component $F_p$ of
any depth-$p$ quasimodular witness is slash-invariant of weight $k - 2p$ under $\Gamma$. -/
theorem IsQuasiModularWitness.top_slash_invariant {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} {p : ℕ} {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness Γ k p f F) {γ₂ : SL(2, ℤ)} (hγ₂ : γ₂ ∈ Γ) :
    F (Fin.last p) ∣[k - 2 * (p : ℤ)] γ₂ = F (Fin.last p) := by
  ext τ; set a : ℂ := denom γ₂ τ ^ (-2 : ℤ) with ha_def
  set b : ℂ := slAutomorphicDefect γ₂ τ with hb_def
  have ha : a ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ₂ τ)
  let P : ℂ[X] := ∑ m : Fin (p + 1),
    (Polynomial.C (F m τ) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (m : ℕ) -
      Polynomial.C ((F m ∣[k - 2 * (m : ℤ)] γ₂) τ) * (Polynomial.C a * Polynomial.X) ^ (m : ℕ))
  have hP0 : P = 0 := polynomial_eq_zero_of_forall_defect (Γ := Γ) (γ₂ • τ) P fun γ₁ ↦ by
    set x := slAutomorphicDefect γ₁.val (γ₂ • τ) with hx_def; change P.eval x = 0
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Finset.sum_sub_distrib]
    have hlhs : ∑ m : Fin (p + 1), F m τ * (a * x + b) ^ (m : ℕ) = (f ∣[k] (γ₁.val * γ₂)) τ := by
      rw [hF.2.2 (γ₁.val * γ₂)
          (Γ.mul_mem γ₁.property hγ₂) τ]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [slAutomorphicDefect_mul, Pi.add_apply, SL_slash_apply, ← ha_def, ← hb_def, ← hx_def,
        mul_comm x a]
    have hrhs : ∑ m : Fin (p + 1), (F m ∣[k - 2 * (m : ℤ)] γ₂) τ * (a * x) ^ (m : ℕ) =
        ((f ∣[k] γ₁.val) ∣[k] γ₂) τ := by
      rw [show f ∣[k] γ₁.val = ∑ m : Fin (p + 1), F m * slAutomorphicDefect γ₁.val ^ (m : ℕ) by
        ext z; simpa using hF.2.2 γ₁.val γ₁.property z, SlashAction.sum_slash, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_rhs => rw [show k = (k - 2 * (m : ℤ)) + (m : ℕ) * (2 : ℤ) by ring,
        mul_slash_SL2, pow_slash_SL2]
      simp only [Pi.mul_apply, Pi.pow_apply, SL_slash_apply, ← ha_def, ← hx_def, mul_comm x a]
    rw [hlhs, hrhs, SlashAction.slash_mul, sub_self]
  have hcp : P.coeff p = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hcp
  have hcoeff1 (m : ℕ) : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ m).coeff p =
      a ^ m * ((b / a) ^ (m - p) * (m.choose p : ℂ)) := by
    rw [show Polynomial.C a * Polynomial.X + Polynomial.C b =
        Polynomial.C a * (Polynomial.X + Polynomial.C (b / a)) by
      rw [mul_add, ← Polynomial.C_mul, mul_div_cancel₀ _ ha],
      mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (s := Finset.univ) (fun (i : Fin p) _ ↦ by
    have hne : p ≠ (i : ℕ) := ne_of_gt i.isLt
    rw [hcoeff1, Fin.val_castSucc, Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero, mul_pow,
      ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]; ring)] at hcp
  simp only [Fin.val_last, zero_add] at hcp
  rw [hcoeff1 p, tsub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one, mul_pow,
    ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ← sub_mul] at hcp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hcp).resolve_right (pow_ne_zero p ha))).symm

private def termWitness {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    (j : Fin (p + 1)) (gj : ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ))) :
    Fin (p + 1) → ℍ → ℂ := fun m ↦ if (m : ℕ) < (j : ℕ) + 1 then
      (((j : ℕ).choose m : ℂ) * (12 : ℂ) ^ (m : ℕ)) • ((gj : ℍ → ℂ) * E2 ^ ((j : ℕ) - (m : ℕ)))
    else 0

private lemma termWitness_isQuasiModularWitness {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    (j : Fin (p + 1)) (gj : ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ))) :
    IsQuasiModularWitness Γ k p ((gj : ℍ → ℂ) * E2 ^ (j : ℕ)) (termWitness j gj) := by
  have hbdd (n : ℕ) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : c.IsBoundedAt (E2 ^ n) (2 * (n : ℤ)) := by
    induction n with
    | zero => simpa using isBoundedAt_const_zero (c := c) 1
    | succ n ih =>
      rw [pow_succ, show (2 * (((n : ℕ) + 1 : ℕ) : ℤ)) = 2 * (n : ℤ) + 2 by omega]
      exact isBoundedAt_mul ih (TauCeti.EisensteinSeries.isBoundedAt_E2 hc)
  refine ⟨fun m ↦ by dsimp [termWitness]; split_ifs; exacts [(gj.holo'.mul
      (E2_mdifferentiable.pow _)).const_smul _, fun _ ↦ mdifferentiableAt_const],
    fun m c hc ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · dsimp [termWitness]; split_ifs with hm
    · rw [show k - 2 * (m : ℤ) = (k - 2 * (j : ℤ)) + 2 * (((j : ℕ) - (m : ℕ) : ℕ) : ℤ) by omega]
      exact OnePoint.IsBoundedAt.const_smul _
        (isBoundedAt_mul (gj.bdd_at_cusps' hc) (hbdd _ (isCusp_SL2Z_of_map hc)))
    · exact OnePoint.IsBoundedAt.zero
  · have hgj : (gj : ℍ → ℂ) ∣[k - 2 * (j : ℤ)] γ = gj := gj.slash_action_eq' _ ⟨γ, hγ, rfl⟩
    have hsl : ((gj : ℍ → ℂ) * E2 ^ (j : ℕ)) ∣[k] γ = (gj : ℍ → ℂ) * (E2 ∣[(2 : ℤ)] γ) ^ (j : ℕ) :=
      by simpa only [show (k - 2 * (j : ℤ)) + (j : ℕ) * (2 : ℤ) = k by ring, pow_slash_SL2, hgj]
        using mul_slash_SL2 (k - 2 * (j : ℤ)) ((j : ℕ) * (2 : ℤ)) γ (gj : ℍ → ℂ) (E2 ^ (j : ℕ))
    rw [hsl, E2_slash_eq_add_twelve_smul_slAutomorphicDefect, Pi.mul_apply, Pi.pow_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm (E2 τ), add_pow,
      ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
      ← sum_dite_lt_eq (Nat.le_of_lt_succ j.isLt) (fun a : Fin ((j : ℕ) + 1) ↦
        gj τ * ((12 * slAutomorphicDefect γ τ) ^ (a : ℕ) * E2 τ ^ ((j : ℕ) - a) *
          ((j : ℕ).choose a : ℂ)))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [termWitness]; split_ifs with hm
    · simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, mul_pow]; ring
    · simp

private def kanekoZagierLinearMap (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (p : ℕ) :
    (∀ j : Fin (p + 1), ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ))) →ₗ[ℂ]
      quasiModularSubmodule Γ k p where
  toFun g := ⟨∑ j : Fin (p + 1), (g j : ℍ → ℂ) * E2 ^ (j : ℕ),
    Submodule.sum_mem _ fun j _ ↦ ⟨termWitness j (g j), termWitness_isQuasiModularWitness j (g j)⟩⟩
  map_add' _ _ := by ext τ; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext τ; simp [Finset.sum_apply, Finset.mul_sum]

private lemma kanekoZagierLinearMap_bijective (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (k : ℤ) (p : ℕ) : Function.Bijective (kanekoZagierLinearMap Γ k p) := by
  refine ⟨?_, ?_⟩
  · induction p generalizing k with
    | zero =>
      intro g₁ g₂ h; ext j τ; rw [Fin.eq_zero j]
      simpa [kanekoZagierLinearMap] using congrFun (congrArg Subtype.val h) τ
    | succ p ih =>
      intro g₁ g₂ h; let d := g₁ - g₂
      have hsum : (∑ j : Fin (p + 2), (d j : ℍ → ℂ) * E2 ^ (j : ℕ)) = 0 := congrArg Subtype.val
        (by rw [map_sub, h, sub_self] : kanekoZagierLinearMap Γ k (p + 1) d = 0)
      have hwit : IsQuasiModularWitness Γ k (p + 1) 0 (∑ j, termWitness j (d j)) := by
        rw [← hsum]; refine ⟨fun m ↦ by
            rw [Finset.sum_apply]
            exact MDifferentiable.sum fun j _ ↦ (termWitness_isQuasiModularWitness j (d j)).1 m,
          fun m _ hc ↦ by
            rw [Finset.sum_apply]
            exact OnePoint.IsBoundedAt.sum fun j _ ↦
              (termWitness_isQuasiModularWitness j (d j)).2.1 m hc, fun γ hγ τ ↦ ?_⟩
        rw [SlashAction.sum_slash, Finset.sum_apply]
        simp_rw [(termWitness_isQuasiModularWitness _ (d _)).2.2 γ hγ τ]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [Finset.sum_apply, Finset.sum_mul]
      have huniq := hwit.unique (IsQuasiModularWitness.zero Γ k (p + 1))
      have hlast : d (Fin.last (p + 1)) = 0 := by
        ext τ; have hτ := congrFun (congrFun huniq (Fin.last (p + 1))) τ
        simp only [Finset.sum_apply, Pi.zero_apply] at hτ
        rw [Finset.sum_eq_single (Fin.last (p + 1))] at hτ
        · simp only [termWitness, Fin.val_last, Nat.lt_succ_self, ite_true, Nat.choose_self,
            Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one, Pi.smul_apply, smul_eq_mul] at hτ
          exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ (by norm_num))
        · intro j _ hj
          have hnot : ¬ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) < (j : ℕ) + 1 := by
            simp only [Fin.val_last]; exact not_lt_of_ge (Nat.succ_le_of_lt
              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne hj)))
          rw [termWitness, ite_eq_right hnot, Pi.zero_apply]
        · simp
      have hd_eq : (fun i : Fin (p + 1) ↦ d i.castSucc) = 0 := ih k ((Subtype.ext <| by
        rw [Fin.sum_univ_castSucc] at hsum
        simpa [kanekoZagierLinearMap, hlast] using hsum).trans (map_zero _).symm)
      exact funext fun j ↦ j.lastCases (sub_eq_zero.mp hlast)
        (fun i ↦ sub_eq_zero.mp (congrFun hd_eq i))
  · induction p generalizing k with
    | zero =>
      rintro ⟨f, hmem⟩; obtain ⟨g0, rfl⟩ := mem_quasiModularSubmodule_zero_iff.mp hmem
      let g : ∀ j : Fin 1, ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ)) :=
        Fin.cons (α := fun j : Fin 1 ↦ ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ)))
          (g0.mcast (by simp) rfl) (fun i : Fin 0 ↦ i.elim0)
      exact ⟨g, Subtype.ext <| by change (∑ j : Fin 1, (g j : ℍ → ℂ) * E2 ^ (j : ℕ)) = g0; simp [g]⟩
    | succ p ih =>
      rintro ⟨f, F, hF⟩
      let M_top : ModularForm (Γ.map (mapGL ℝ)) (k - 2 * ((Fin.last (p + 1) : Fin (p + 2)) : ℤ)) :=
        { toFun := F _, holo' := hF.1 _, bdd_at_cusps' hc := hF.2.1 _ hc
          slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact hF.top_slash_invariant hγ }
      let g_top := ((12 : ℂ)⁻¹ ^ (p + 1)) • M_top
      have htop_wit := termWitness_isQuasiModularWitness (p := p + 1) (Fin.last (p + 1)) g_top
      let f' : ℍ → ℂ := f - (g_top : ℍ → ℂ) * E2 ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ)
      let F' : Fin (p + 2) → ℍ → ℂ := F - termWitness (Fin.last (p + 1)) g_top
      have hF'_last : F' (Fin.last (p + 1)) = 0 := by
        ext τ; simp only [F', Pi.sub_apply, termWitness, Fin.val_last, Nat.lt_succ_self, ite_true,
          Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one, Pi.smul_apply,
          smul_eq_mul, g_top, M_top]
        have h12 : (12 : ℂ) ^ (p + 1) * (12 : ℂ)⁻¹ ^ (p + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        change F _ τ - 12 ^ (p + 1) * ((12 : ℂ)⁻¹ ^ (p + 1) * F _ τ) = 0
        linear_combination -F (Fin.last (p + 1)) τ * h12
      have hF'_init : IsQuasiModularWitness Γ k p f' (fun i : Fin (p + 1) ↦ F' i.castSucc) := by
        have hF'_wit := hF.add (htop_wit.smul (-1 : ℂ))
        have hF'_eq : F' = F + (-1 : ℂ) • termWitness (Fin.last (p + 1)) g_top := by
          ext m τ; simp [F', sub_eq_add_neg]
        refine ⟨fun i ↦ hF'_eq ▸ hF'_wit.1 i.castSucc,
          fun i _ hc ↦ hF'_eq ▸ hF'_wit.2.1 i.castSucc hc, fun γ hγ τ ↦ ?_⟩
        have hd : (f' ∣[k] γ) τ = (f ∣[k] γ) τ -
            (((g_top : ℍ → ℂ) * E2 ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ)) ∣[k] γ) τ := by
          dsimp only [f']; rw [SlashAction.sub_slash, Pi.sub_apply]
        have hsub : (f' ∣[k] γ) τ = ∑ m : Fin (p + 2), F' m τ * slAutomorphicDefect γ τ ^ (m : ℕ) :=
          by rw [hd, hF.2.2 γ hγ τ, htop_wit.2.2 γ hγ τ, ← Finset.sum_sub_distrib]; exact
            Finset.sum_congr rfl fun _ _ ↦ by simp [F', sub_mul]
        rw [hsub, Fin.sum_univ_castSucc, hF'_last]; simp
      obtain ⟨g_init, hg_init⟩ := ih k ⟨f', _, hF'_init⟩
      let g : ∀ j : Fin (p + 2), ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ)) :=
        Fin.snoc (α := fun j : Fin (p + 2) ↦ ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ)))
          g_init g_top
      refine ⟨g, Subtype.ext ?_⟩
      change (∑ j : Fin (p + 2), (g j : ℍ → ℂ) * E2 ^ (j : ℕ)) = f
      rw [Fin.sum_univ_castSucc]; simp only [g, Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last]
      have hgv : (∑ i : Fin (p + 1), (g_init i : ℍ → ℂ) * E2 ^ (i : ℕ)) = f' :=
        congrArg Subtype.val hg_init
      rw [hgv]; dsimp only [f']; abel

/-- **Kaneko–Zagier polynomial decomposition**: for any finite-index subgroup
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$, $(g_0, \dots, g_p) \mapsto \sum_{j=0}^p g_j E_2^j$ defines a
$\mathbb{C}$-linear isomorphism $\prod_{j=0}^p M_{k - 2j}(\Gamma_{\mathbb{R}}) \simeq_{\mathbb{C}}
\widetilde{M}_k^{\le p}(\Gamma)$. -/
def kanekoZagierEquiv (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (p : ℕ) :
    (∀ j : Fin (p + 1), ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ))) ≃ₗ[ℂ]
      quasiModularSubmodule Γ k p :=
  LinearEquiv.ofBijective (kanekoZagierLinearMap Γ k p) (kanekoZagierLinearMap_bijective Γ k p)

/-- Underlying function formula for `ModularForm.kanekoZagierEquiv`. -/
@[simp] theorem kanekoZagierEquiv_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (p : ℕ)
    (g : ∀ j : Fin (p + 1), ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ))) :
    (kanekoZagierEquiv Γ k p g : ℍ → ℂ) = ∑ j : Fin (p + 1), (g j : ℍ → ℂ) * E2 ^ (j : ℕ) := (rfl)

/-- Finite-dimensionality of $\widetilde{M}_k^{\le p}(\Gamma)$ on finite-index subgroups. -/
instance finiteDimensional_quasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (k : ℤ) (p : ℕ) : FiniteDimensional ℂ (quasiModularSubmodule Γ k p) :=
  (kanekoZagierEquiv Γ k p).finiteDimensional

/-- Dimension formula $\dim_{\mathbb{C}} \widetilde{M}_k^{\le p}(\Gamma) =
\sum_{j=0}^p \dim_{\mathbb{C}} M_{k - 2j}(\Gamma_{\mathbb{R}})$. -/
theorem finrank_quasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (p : ℕ) :
    Module.finrank ℂ (quasiModularSubmodule Γ k p) =
      ∑ j : Fin (p + 1), Module.finrank ℂ (ModularForm (Γ.map (mapGL ℝ)) (k - 2 * (j : ℤ))) := by
  rw [(kanekoZagierEquiv Γ k p).symm.finrank_eq, Module.finrank_pi_fintype]

/-- Vanishing $\widetilde{M}_k^{\le p}(\Gamma) = 0$ for $k < 0$ on finite-index subgroups. -/
theorem eq_bot_quasiModularSubmodule_of_neg (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    {k : ℤ} (hk : k < 0) (p : ℕ) : quasiModularSubmodule Γ k p = ⊥ := by
  rw [eq_bot_iff]; intro f hf; obtain ⟨g, hg⟩ := (kanekoZagierEquiv Γ k p).surjective ⟨f, hf⟩
  have hg0 : g = 0 := by ext j τ; simp [isZero_of_neg_weight (by omega : k - 2 * (j : ℤ) < 0) (g j)]
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((hg0 ▸ hg).symm.trans (map_zero _)))

/-- **Linear independence across weights**: if $f_k \in \widetilde{M}_k^{\le p}(\Gamma)$
($0 \le k \le K$) on a finite-index subgroup satisfy $\sum_{k=0}^K f_k = 0$, then $f_k = 0$. -/
theorem eq_zero_of_sum_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {K p : ℕ} {f : ℕ → ℍ → ℂ} (hf : ∀ k ≤ K, f k ∈ quasiModularSubmodule Γ k p)
    (hsum : ∑ k ∈ Finset.range (K + 1), f k = 0) : ∀ k ≤ K, f k = 0 := by
  classical
  have hwit : ∀ k : Fin (K + 1), ∃ F, IsQuasiModularWitness Γ (k : ℤ) p (f k) F :=
    fun k ↦ mem_quasiModularSubmodule_iff.mp (hf k (Nat.lt_succ_iff.mp k.isLt))
  choose F hF using hwit; intro k₀ hk₀; ext τ
  let kFin : Fin (K + 1) := ⟨k₀, Nat.lt_succ_of_le hk₀⟩
  let e : ℕ → ℕ → Fin 2 →₀ ℕ := fun u w ↦ Finsupp.single 0 u + Finsupp.single 1 w
  let c_km : Fin (K + 1) → Fin (p + 1) → ℂ := fun k m ↦ F k m τ * ((2 * (π : ℂ) * I)⁻¹) ^ (m : ℕ)
  let R : MvPolynomial (Fin 2) ℂ := ∑ k : Fin (K + 1), ∑ m : Fin (p + 1),
    MvPolynomial.monomial (e m ((k : ℕ) + p - m)) (c_km k m)
  have hR0 : R = 0 := mvPolynomial_eq_zero_of_forall_mem_eval_denom Γ τ R fun γ hγ ↦ by
    set uγ : ℂ := (γ 1 0 : ℂ) with huγ; set wγ : ℂ := denom γ τ with hwγ
    have hd : wγ ≠ 0 := denom_ne_zero γ τ; change MvPolynomial.aeval ![uγ, wγ] R = 0
    have hexp (k : Fin (K + 1)) (m : Fin (p + 1)) :
        MvPolynomial.aeval ![uγ, wγ] (MvPolynomial.monomial (e m ((k : ℕ) + p - m)) (c_km k m)) =
        c_km k m * (uγ ^ (m : ℕ) * wγ ^ ((k : ℕ) + p - m)) := by
      rw [MvPolynomial.monomial_fin_two, show e m ((k : ℕ) + p - m) 0 = m by simp [e],
        show e m ((k : ℕ) + p - m) 1 = (k : ℕ) + p - m by simp [e]]; simp [mul_assoc]
    simp only [R, map_sum, hexp]
    have hterm (k : Fin (K + 1)) :
        ∑ m : Fin (p + 1), c_km k m * (uγ ^ (m : ℕ) * wγ ^ ((k : ℕ) + p - (m : ℕ))) =
        wγ ^ p * f k (γ • τ) := by
      trans wγ ^ ((k : ℕ) + p) * (f k ∣[(k : ℤ)] γ) τ
      · rw [(hF k).2.2 γ hγ τ, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [slAutomorphicDefect_apply, ← huγ, ← hwγ, mul_pow, div_pow,
          show wγ ^ ((k : ℕ) + p) = wγ ^ ((k : ℕ) + p - (m : ℕ)) * wγ ^ (m : ℕ) by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]]
        dsimp [c_km]; field_simp [hd]
      · rw [SL_slash_apply, ← hwγ, pow_add, zpow_neg, zpow_natCast]; field_simp [hd]
    have hsum_τ := congrFun hsum (γ • τ)
    rw [Finset.sum_apply, Pi.zero_apply, ← Fin.sum_univ_eq_sum_range] at hsum_τ
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, hsum_τ, mul_zero]
  have hc : R.coeff (e 0 (k₀ + p)) = 0 := by rw [hR0]; rfl
  simp only [R, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  have he0 (u w : ℕ) : e u w 0 = u := by simp [e]
  have he1 (u w : ℕ) : e u w 1 = w := by simp [e]
  rw [Finset.sum_eq_single kFin] at hc
  · rw [Finset.sum_eq_single 0] at hc
    · simp only [Fin.val_zero, Nat.sub_zero, kFin, c_km, pow_zero, mul_one, ite_true] at hc
      simpa [kFin, (hF kFin).apply_zero] using hc
    · exact fun m _ hm0 ↦ ite_eq_right fun heq ↦ hm0 (Fin.ext ((he0 _ _).symm.trans
        ((Finsupp.ext_iff.mp heq.symm 0).trans (he0 _ _))))
    · simp
  · intro k _ hk_ne; refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun heq ↦ hk_ne ?_
    have h0 := (he0 _ _).symm.trans ((Finsupp.ext_iff.mp heq.symm 0).trans (he0 _ _))
    have h1 := (he1 _ _).symm.trans ((Finsupp.ext_iff.mp heq.symm 1).trans (he1 _ _))
    rw [h0, Nat.sub_zero] at h1; exact Fin.ext (Nat.add_right_cancel h1)
  · simp

/-- Evaluation $\mathbb{C}$-algebra map $X_0 \mapsto E_2$, $X_1 \mapsto E_4$, $X_2 \mapsto E_6$. -/
def evalE₂E₄E₆ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] (ℍ → ℂ) := MvPolynomial.aeval ![E2, ⇑E₄, ⇑E₆]

/-- Explicit definition of `ModularForm.evalE₂E₄E₆`. -/
theorem evalE₂E₄E₆_def : evalE₂E₄E₆ = MvPolynomial.aeval ![E2, ⇑E₄, ⇑E₆] := (rfl)

/-- Pointwise evaluation formula for `ModularForm.evalE₂E₄E₆`. -/
theorem evalE₂E₄E₆_apply (P : MvPolynomial (Fin 3) ℂ) :
    evalE₂E₄E₆ P = MvPolynomial.aeval ![E2, ⇑E₄, ⇑E₆] P := (rfl)

/-- Image of the generator $X_0$ under `ModularForm.evalE₂E₄E₆` is $E_2$. -/
@[simp, grind =] theorem evalE₂E₄E₆_X_zero : evalE₂E₄E₆ (.X 0) = E2 := MvPolynomial.aeval_X _ 0

/-- Image of the generator $X_1$ under `ModularForm.evalE₂E₄E₆` is $E_4$. -/
@[simp, grind =] theorem evalE₂E₄E₆_X_one : evalE₂E₄E₆ (.X 1) = ⇑E₄ := MvPolynomial.aeval_X _ 1

/-- Image of the generator $X_2$ under `ModularForm.evalE₂E₄E₆` is $E_6$. -/
@[simp, grind =] theorem evalE₂E₄E₆_X_two : evalE₂E₄E₆ (.X 2) = ⇑E₆ := MvPolynomial.aeval_X _ 2

private lemma evalDirectSumAlgHom_comp_evalE₄E₆ :
    (evalDirectSumAlgHom (Γ := 𝒮ℒ)).comp evalE₄E₆ = MvPolynomial.aeval ![⇑E₄, ⇑E₆] :=
  MvPolynomial.algHom_ext fun i ↦ by
    fin_cases i <;> exact (by change evalDirectSumAlgHom (evalE₄E₆ _) = _; simp)

private lemma evalE₂E₄E₆_eq_eval_finSuccEquiv (P : MvPolynomial (Fin 3) ℂ) : evalE₂E₄E₆ P =
    Polynomial.eval E2
      ((MvPolynomial.finSuccEquiv ℂ 2 P).map (MvPolynomial.aeval ![⇑E₄, ⇑E₆]).toRingHom) := by
  let ψ : MvPolynomial (Fin 3) ℂ →+* (ℍ → ℂ) := (Polynomial.evalRingHom E2).comp
    ((Polynomial.mapRingHom (MvPolynomial.aeval ![⇑E₄, ⇑E₆]).toRingHom).comp
      (MvPolynomial.finSuccEquiv ℂ 2).toRingEquiv.toRingHom)
  refine DFunLike.congr_fun (by
    apply MvPolynomial.ringHom_ext
    · intro c; change evalE₂E₄E₆ (algebraMap ℂ _ c) = Polynomial.eval E2 (Polynomial.map _
        ((MvPolynomial.finSuccEquiv ℂ 2) (algebraMap ℂ _ c)))
      rw [evalE₂E₄E₆.commutes, (MvPolynomial.finSuccEquiv ℂ 2).commutes]
      simp [Polynomial.algebraMap_apply]
    · intro i; fin_cases i
      · change evalE₂E₄E₆ (MvPolynomial.X 0) = ψ _; simp [ψ, MvPolynomial.finSuccEquiv_X_zero]
      · change evalE₂E₄E₆ (.X 1) = Polynomial.eval E2 (Polynomial.map _
          ((MvPolynomial.finSuccEquiv ℂ 2) (.X (Fin.succ 0))))
        rw [evalE₂E₄E₆_X_one, MvPolynomial.finSuccEquiv_X_succ]; simp
      · change evalE₂E₄E₆ (.X 2) = Polynomial.eval E2 (Polynomial.map _
          ((MvPolynomial.finSuccEquiv ℂ 2) (.X (Fin.succ 1))))
        rw [evalE₂E₄E₆_X_two, MvPolynomial.finSuccEquiv_X_succ]; simp : evalE₂E₄E₆.toRingHom = ψ) P

/-- **Algebraic independence of $E_2, E_4, E_6$**: `evalE₂E₄E₆` is injective. -/
theorem evalE₂E₄E₆_injective : Function.Injective evalE₂E₄E₆ := by
  refine (injective_iff_map_eq_zero evalE₂E₄E₆).mpr fun P hP ↦ ?_
  classical
  let Q : (MvPolynomial (Fin 2) ℂ)[X] := MvPolynomial.finSuccEquiv ℂ 2 P
  suffices hQ : Q = 0 from (MvPolynomial.finSuccEquiv ℂ 2).injective (by simpa [Q] using hQ)
  let p : ℕ := Q.natDegree
  have hQ_eval : Polynomial.eval E2 (Q.map (MvPolynomial.aeval ![⇑E₄, ⇑E₆]).toRingHom) = 0 := by
    rw [← evalE₂E₄E₆_eq_eval_finSuccEquiv, hP]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le : _ < p + 1),
    ← Fin.sum_univ_eq_sum_range] at hQ_eval
  simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ_eval
  let x : Fin (p + 1) → DirectSum ℤ (ModularForm 𝒮ℒ) := fun j ↦ evalE₄E₆ (Q.coeff j)
  let suppZ : Finset ℤ := Finset.univ.biUnion fun j : Fin (p + 1) ↦ (x j).support
  let K : ℕ := (suppZ.image Int.toNat).sup id + 2 * p
  let g : ∀ k : ℕ, ∀ j : Fin (p + 1),
      ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) ((k : ℤ) - 2 * (j : ℤ)) :=
    fun k j ↦ (x j ((k : ℤ) - 2 * (j : ℤ))).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm
  let f : ℕ → ℍ → ℂ := fun k ↦ (kanekoZagierEquiv ⊤ (k : ℤ) p (g k) : ℍ → ℂ)
  have hxj_nonneg (j : Fin (p + 1)) (n : ℤ) (hn : n ∈ (x j).support) : 0 ≤ n := by
    by_contra hlt; push Not at hlt
    exact (DFinsupp.mem_support_iff.mp hn) (isZero_of_neg_weight hlt (x j n))
  have hxj_le (j : Fin (p + 1)) (n : ℤ) (hn : n ∈ (x j).support) : n.toNat + 2 * (j : ℕ) ≤ K := by
    have h1 : n.toNat ≤ (suppZ.image Int.toNat).sup id := Finset.le_sup (f := id)
      (Finset.mem_image.mpr ⟨n, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hn⟩, rfl⟩)
    have := j.isLt; dsimp [K]; omega
  have hsum_f : ∑ k ∈ Finset.range (K + 1), f k = 0 := by
    simp only [f, kanekoZagierEquiv_apply]; rw [Finset.sum_comm, ← hQ_eval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have haeval_xj : MvPolynomial.aeval ![⇑E₄, ⇑E₆] (Q.coeff j) =
        ∑ n ∈ (x j).support, ((x j n : ModularForm 𝒮ℒ n) : ℍ → ℂ) := by
      rw [← evalDirectSumAlgHom_comp_evalE₄E₆, AlgHom.comp_apply]
      change evalDirectSumAlgHom (x j) = _; conv_lhs => rw [← DirectSum.sum_support_of (x j)]
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ evalDirectSumAlgHom_of n (x j n)
    rw [haeval_xj, ← Finset.sum_mul]; congr 1
    have hsub : (x j).support ⊆
        (Finset.range (K + 1)).image (fun k : ℕ ↦ (k : ℤ) - 2 * (j : ℤ)) := fun n hn ↦ by
      have := hxj_nonneg j n hn; have := hxj_le j n hn
      exact Finset.mem_image.mpr ⟨n.toNat + 2 * (j : ℕ), Finset.mem_range.mpr (by omega), by omega⟩
    symm
    rw [Finset.sum_subset hsub (fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn]; rfl),
      Finset.sum_image fun _ _ _ _ hk ↦ Nat.cast_injective (sub_left_inj.mp hk)]; rfl
  have hf_zero := eq_zero_of_sum_mem_quasiModularSubmodule
    (fun k _ ↦ (kanekoZagierEquiv ⊤ (k : ℤ) p (g k)).property) hsum_f
  have hg_zero (k : ℕ) (hk : k ≤ K) : g k = 0 :=
    (kanekoZagierEquiv ⊤ (k : ℤ) p).injective (Subtype.ext (by simpa [f] using hf_zero k hk))
  refine AddMonoidAlgebra.ext_iff.mpr (DFunLike.ext _ _ fun j ↦ ?_); rw [Polynomial.coeff_zero]
  by_cases hj : j < p + 1
  · let jFin : Fin (p + 1) := ⟨j, hj⟩
    apply evalE₄E₆_injective; rw [map_zero]; change x jFin = 0
    refine DFinsupp.ext fun n ↦ ?_; rw [DirectSum.zero_apply]
    by_cases hn : n ∈ (x jFin).support
    · have := hxj_nonneg jFin n hn
      have hgk := congrFun (hg_zero (n.toNat + 2 * j) (hxj_le jFin n hn)) jFin
      ext τ; have hτ := DFunLike.congr_fun hgk τ
      simp only [g, ModularForm.mcast_apply, Pi.zero_apply, zero_apply] at hτ
      rwa [show ((n.toNat + 2 * j : ℕ) : ℤ) - 2 * (jFin : ℤ) = n by dsimp [jFin]; omega] at hτ
    · exact DFinsupp.notMem_support_iff.mp hn
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [p] at hj; omega)

private lemma mem_iSup_qm (k : ℤ) (p : ℕ) {f : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule ⊤ k p) :
    f ∈ (⨆ (k' : ℤ) (p' : ℕ), quasiModularSubmodule ⊤ k' p' : Submodule ℂ (ℍ → ℂ)) :=
  (le_iSup₂ (f := fun (k' : ℤ) (p' : ℕ) ↦ quasiModularSubmodule ⊤ k' p') k p) hf

private lemma mem_iSup_qm_mul {f₁ f₂ : ℍ → ℂ}
    (h₁ : f₁ ∈ (⨆ (k : ℤ) (p : ℕ), quasiModularSubmodule ⊤ k p : Submodule ℂ (ℍ → ℂ)))
    (h₂ : f₂ ∈ (⨆ (k : ℤ) (p : ℕ), quasiModularSubmodule ⊤ k p : Submodule ℂ (ℍ → ℂ))) :
    f₁ * f₂ ∈ (⨆ (k : ℤ) (p : ℕ), quasiModularSubmodule ⊤ k p : Submodule ℂ (ℍ → ℂ)) := by
  rw [iSup_prod'] at h₁ h₂ ⊢
  refine Submodule.iSup_induction _ (motive := fun x ↦ x * f₂ ∈ _) h₁
    (fun ⟨k₁, p₁⟩ x hx ↦ Submodule.iSup_induction _ (motive := fun y ↦ x * y ∈ _) h₂
      (fun ⟨k₂, p₂⟩ y hy ↦ by
        rw [← iSup_prod']; exact mem_iSup_qm (k₁ + k₂) (p₁ + p₂)
          (mul_mem_quasiModularSubmodule hx hy))
      (by simp) (fun _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact add_mem ih₁ ih₂))
    (by simp) (fun _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact add_mem ih₁ ih₂)

/-- Submodule identity `evalE₂E₄E₆.range.toSubmodule = ⨆ k p, quasiModularSubmodule ⊤ k p`. -/
theorem range_evalE₂E₄E₆_toSubmodule_eq_iSup :
    evalE₂E₄E₆.range.toSubmodule = ⨆ (k : ℤ) (p : ℕ), quasiModularSubmodule ⊤ k p := by
  let S : Submodule ℂ (ℍ → ℂ) := ⨆ (k : ℤ) (p : ℕ), quasiModularSubmodule ⊤ k p
  have hmf : ∀ {w : ℤ} (h : ModularForm 𝒮ℒ w), (h : ℍ → ℂ) ∈ S := fun {w} h ↦
    mem_iSup_qm w 0 (mem_quasiModularSubmodule_zero_iff.mpr
      ⟨h.mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm, rfl⟩)
  change evalE₂E₄E₆.range.toSubmodule = S; apply le_antisymm
  · rintro _ ⟨P, rfl⟩; change evalE₂E₄E₆ P ∈ S
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [evalE₂E₄E₆_apply, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem c (one_coe_eq_one (Γ := 𝒮ℒ) ▸ hmf 1)
    | add _ _ ih₁ ih₂ => rw [map_add]; exact S.add_mem ih₁ ih₂
    | mul_X P i ih =>
      rw [map_mul]; refine mem_iSup_qm_mul ih ?_; fin_cases i
      · simpa [S] using mem_iSup_qm 2 1 (E2_mem_quasiModularSubmodule ⊤)
      · simpa [S] using hmf E₄
      · simpa [S] using hmf E₆
  · refine iSup₂_le fun k p f hf ↦ ?_
    obtain ⟨g, hg⟩ := (kanekoZagierEquiv ⊤ k p).surjective ⟨f, hf⟩
    rw [show f = ∑ j : Fin (p + 1), (g j : ℍ → ℂ) * E2 ^ (j : ℕ) by
      simpa [kanekoZagierEquiv_apply] using (congrArg Subtype.val hg).symm]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    obtain ⟨Q, hQ⟩ := evalE₄E₆_surjective (DirectSum.of (ModularForm 𝒮ℒ) (k - 2 * (j : ℤ))
      ((g j).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ))))
    have hgj_eq : (g j : ℍ → ℂ) = MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q := by
      rw [← evalDirectSumAlgHom_comp_evalE₄E₆, AlgHom.comp_apply, hQ, evalDirectSumAlgHom_of]; rfl
    have hQ3 : evalE₂E₄E₆ (MvPolynomial.rename Fin.succ Q) = MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q := by
      rw [evalE₂E₄E₆_apply, MvPolynomial.aeval_rename]
      exact congrArg (fun v ↦ MvPolynomial.aeval v Q) (by ext i; fin_cases i <;> rfl)
    exact ⟨MvPolynomial.rename Fin.succ Q * MvPolynomial.X 0 ^ (j : ℕ),
      by simp [map_mul, map_pow, hQ3, hgj_eq]⟩

/-- Set-level form of the level-one quasimodular structure theorem. -/
theorem range_evalE₂E₄E₆ : Set.range evalE₂E₄E₆ =
    {f : ℍ → ℂ | f ∈ ⨆ (k : ℤ) (p : ℕ), quasiModularSubmodule ⊤ k p} :=
  congrArg SetLike.coe range_evalE₂E₄E₆_toSubmodule_eq_iSup

private lemma evalE₂E₄E₆_mdiff (Q : MvPolynomial (Fin 3) ℂ) : MDiff (evalE₂E₄E₆ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => rw [evalE₂E₄E₆_apply, MvPolynomial.aeval_C]; exact fun _ ↦ mdifferentiableAt_const
  | add _ _ hA hB => rw [map_add]; exact hA.add hB
  | mul_X _ i hA =>
    rw [map_mul]; refine hA.mul ?_; fin_cases i
    exacts [by simpa using E2_mdifferentiable, by simpa using E₄.holo', by simpa using E₆.holo']

/-- **Differential closure of $\mathbb{C}[E_2, E_4, E_6]$** under $D = (2\pi i)^{-1} d/d\tau$. -/
theorem normalizedDerivOfComplex_mem_range_evalE₂E₄E₆ {f : ℍ → ℂ}
    (hf : f ∈ evalE₂E₄E₆.range) : D f ∈ evalE₂E₄E₆.range := by
  obtain ⟨P, rfl⟩ := hf; change ∃ Q, evalE₂E₄E₆ Q = D (evalE₂E₄E₆ P)
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [evalE₂E₄E₆_apply, MvPolynomial.aeval_C]; change ∃ y, evalE₂E₄E₆ y = D (fun _ ↦ c)
    rw [normalizedDerivOfComplex_const]; exact ⟨0, map_zero _⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁⟩ := ih₁; obtain ⟨Q₂, hQ₂⟩ := ih₂
    exact ⟨Q₁ + Q₂, by rw [map_add, map_add,
      normalizedDerivOfComplex_add _ _ (evalE₂E₄E₆_mdiff P₁) (evalE₂E₄E₆_mdiff P₂), hQ₁, hQ₂]⟩
  | mul_X P i ih =>
    obtain ⟨Q, hQ⟩ := ih
    rw [map_mul, normalizedDerivOfComplex_mul _ _ (evalE₂E₄E₆_mdiff P)
      (evalE₂E₄E₆_mdiff (MvPolynomial.X i)), ← hQ]
    have ⟨R, hR⟩ : ∃ R, evalE₂E₄E₆ R = D (evalE₂E₄E₆ (MvPolynomial.X i)) := by
      fin_cases i
      · exact ⟨(12⁻¹ : ℂ) • (.X 0 ^ 2 - .X 1), by simp [normalizedDerivOfComplex_E₂]⟩
      · exact ⟨(3⁻¹ : ℂ) • (.X 0 * .X 1 - .X 2), by simp [normalizedDerivOfComplex_E₄]⟩
      · exact ⟨(2⁻¹ : ℂ) • (.X 0 * .X 2 - .X 1 ^ 2), by simp [normalizedDerivOfComplex_E₆]⟩
    rw [← hR]; exact ⟨Q * MvPolynomial.X i + P * R, by simp⟩
end KanekoZagier

end ModularForm
end

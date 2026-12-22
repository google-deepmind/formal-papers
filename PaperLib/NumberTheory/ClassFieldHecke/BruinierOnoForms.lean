module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Bruinier–Ono Level-6 Forms, $\Gamma_0(6)$ Cosets, and Orbit Bijection

Foundations (under standard Lean axioms) for Bruinier–Ono level-$6$ binary quadratic forms and
$\Gamma_0(6)$:
1. `IsBruinierOnoForm`, `BruinierOnoForm`, `bruinierOnoSetoid`, `BruinierOnoClassSet`,
   `IsBruinierOnoForm.root`, `scaleUpperHalfPlane`, `bruinierOnoG`, and `bruinierOnoP`, together
   with unconditional $\Gamma_0(6)$-invariance and positive/negative/sharpness witnesses.
2. **Part 1a (Orbit Bijection & Cardinality)**: explicit $12$-coset right transversal
   `gamma0SixCuspRep` of $\Gamma_0(6) \backslash \mathrm{SL}_2(\mathbb{Z})$, Schreier generation
   `gamma0Six_le_subgroup`, the bijection
   `bruinierOnoClassSetEquivOrbit : BruinierOnoClassSet n ≃`
   `orbitRel.Quotient SL(2, ℤ) (posDef (24 * n - 1))`, finiteness `finite_bruinierOnoClassSet`,
   and exact cardinality `nat_card_bruinierOnoClassSet`.
-/

public section

open Finset UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

/-! ### 1. Bruinier–Ono Level-6 Quadratic Forms and Modular Functions -/

section BruinierOno

/-- Bruinier–Ono level-$6$ binary quadratic forms $Q = [a, b, c]$ of parameter $n$: $a > 0$,
$\mathrm{disc}(Q) = 1 - 24n$, $6 \mid a$, and $b \equiv 1 \pmod{12}$ (primitivity omitted, matching
`#(TauCeti.reducedForms (24 * n - 1))`). -/
def IsBruinierOnoForm (n : ℕ) (Q : BinaryQuadraticForm ℤ) : Prop :=
  0 < Q.a ∧ Q.discrim = 1 - 24 * (n : ℤ) ∧ (6 : ℤ) ∣ Q.a ∧ Q.b % 12 = 1

@[simp, grind =] theorem isBruinierOnoForm_iff (n : ℕ) (Q : BinaryQuadraticForm ℤ) :
    IsBruinierOnoForm n Q ↔
      0 < Q.a ∧ Q.discrim = 1 - 24 * (n : ℤ) ∧ (6 : ℤ) ∣ Q.a ∧ Q.b % 12 = 1 :=
  Iff.rfl

/-- Every Bruinier–Ono form of parameter $n \ge 1$ lies in
`BinaryQuadraticForm.posDef (24 * n - 1)`. -/
theorem IsBruinierOnoForm.mem_posDef {n : ℕ} (hn : 1 ≤ n) [NeZero (24 * n - 1)]
    {Q : BinaryQuadraticForm ℤ} (hQ : IsBruinierOnoForm n Q) :
    Q ∈ BinaryQuadraticForm.posDef (24 * n - 1) := by
  rw [BinaryQuadraticForm.mem_posDef]
  exact ⟨by rw [hQ.2.1]; omega, hQ.1⟩

/-- Unconditional $\Gamma_0(6)$-invariance of `IsBruinierOnoForm n` for $n \ge 1$. -/
theorem IsBruinierOnoForm.of_gamma0 {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsBruinierOnoForm n Q) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    IsBruinierOnoForm n (γ • Q) := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have hpos := SubMulAction.smul_mem (BinaryQuadraticForm.posDef (24 * n - 1)) γ (hQ.mem_posDef hn)
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    with ⟨r, hr⟩
  rcases hQ with ⟨_, hdisc, ⟨k, hk⟩, hb12⟩
  refine ⟨(BinaryQuadraticForm.mem_posDef.mp hpos).2,
    (BinaryQuadraticForm.discrim_smul γ Q).trans hdisc, ?_, ?_⟩
  · rw [BinaryQuadraticForm.smul_a, hk, hr]
    exact ⟨k * γ 1 1 ^ 2 - Q.b * r * γ 1 1 + 6 * Q.c * r ^ 2, by ring⟩
  · have hdiff : (γ • Q).b - Q.b =
        12 * (Q.b * γ 0 1 * r - k * γ 0 1 * γ 1 1 - Q.c * γ 0 0 * r) := by
      rw [BinaryQuadraticForm.smul_b]
      linear_combination Q.b * γ.fin_two_mul_sub_mul_eq_one +
        (2 * Q.b * γ 0 1 - 2 * Q.c * γ 0 0) * hr - 2 * γ 0 1 * γ 1 1 * hk
    rw [show (γ • Q).b = Q.b + 12 * (Q.b * γ 0 1 * r - k * γ 0 1 * γ 1 1 - Q.c * γ 0 0 * r)
      by linarith, Int.add_mul_emod_self_left, hb12]

/-- Positive witness: `[6, 1, 1]` satisfies `IsBruinierOnoForm 1`. -/
theorem isBruinierOnoForm_one_witness : IsBruinierOnoForm 1 ⟨6, 1, 1⟩ := by
  simp [IsBruinierOnoForm, BinaryQuadraticForm.discrim_def, discrim]

/-- `[Nontrivial]` positive witness for `IsBruinierOnoForm`. -/
theorem exists_nontrivial_isBruinierOnoForm :
    ∃ (Q₁ Q₂ : BinaryQuadraticForm ℤ), Q₁ ≠ Q₂ ∧ IsBruinierOnoForm 1 Q₁ :=
  ⟨⟨6, 1, 1⟩, ⟨0, 0, 0⟩, fun h ↦ by injection h with ha; omega, isBruinierOnoForm_one_witness⟩

/-- Negative witness: `[1, 1, 6]` fails $6 \mid a$. -/
theorem not_isBruinierOnoForm_one_witness : ¬ IsBruinierOnoForm 1 ⟨1, 1, 6⟩ := by
  simp [IsBruinierOnoForm]

/-- Imprimitive witness at $n = 24$ (under standard Lean axioms): `[30, 25, 10]` satisfies
`IsBruinierOnoForm 24`
with content $5$, confirming `BruinierOnoClassSet n` counts `#(TauCeti.reducedForms (24*n-1))`. -/
theorem isBruinierOnoForm_twentyFour_imprimitive :
    IsBruinierOnoForm 24 ⟨30, 25, 10⟩ ∧ ¬ BinaryQuadraticForm.IsPrimitive ⟨30, 25, 10⟩ := by
  refine ⟨by simp [IsBruinierOnoForm, BinaryQuadraticForm.discrim_def, discrim], ?_⟩
  rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
  decide

/-- Sharpness witness at $n = 0$ (under standard Lean axioms): `[6, 1, 0]` satisfies
`IsBruinierOnoForm 0` with
positive discriminant $1 > 0$, showing $1 \le n$ is needed for positive definiteness. -/
theorem isBruinierOnoForm_zero_indefinite :
    IsBruinierOnoForm 0 ⟨6, 1, 0⟩ ∧ 0 < (⟨6, 1, 0⟩ : BinaryQuadraticForm ℤ).discrim := by
  simp [IsBruinierOnoForm, BinaryQuadraticForm.discrim_def, discrim]

/-- Subtype of Bruinier–Ono level-$6$ quadratic forms for $n \in \mathbb{N}$. -/
@[expose] def BruinierOnoForm (n : ℕ) : Type :=
  {Q : BinaryQuadraticForm ℤ // IsBruinierOnoForm n Q}

/-- Explicit definition of `TauCeti.BruinierOnoForm`. -/
theorem bruinierOnoForm_def (n : ℕ) :
    BruinierOnoForm n = {Q : BinaryQuadraticForm ℤ // IsBruinierOnoForm n Q} := by
  rfl

/-- $\Gamma_0(6)$-equivalence setoid on `BruinierOnoForm n`. -/
@[expose] def bruinierOnoSetoid (n : ℕ) : Setoid (BruinierOnoForm n) where
  r Q₁ Q₂ := ∃ γ ∈ CongruenceSubgroup.Gamma0 6, γ • Q₁.val = Q₂.val
  iseqv :=
    { refl := fun Q ↦ ⟨1, Subgroup.one_mem _, one_smul _ _⟩
      symm := fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, Subgroup.inv_mem _ hγ, by rw [← h, inv_smul_smul]⟩
      trans := fun ⟨γ₁, hγ₁, h₁⟩ ⟨γ₂, hγ₂, h₂⟩ ↦
        ⟨γ₂ * γ₁, Subgroup.mul_mem _ hγ₂ hγ₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- Canonical `Setoid` instance on `BruinierOnoForm n` given by $\Gamma_0(6)$-equivalence. -/
instance instSetoidBruinierOnoForm (n : ℕ) : Setoid (BruinierOnoForm n) :=
  bruinierOnoSetoid n

@[simp, grind =] theorem bruinierOnoSetoid_r_iff (n : ℕ) (Q₁ Q₂ : BruinierOnoForm n) :
    (bruinierOnoSetoid n).r Q₁ Q₂ ↔ ∃ γ ∈ CongruenceSubgroup.Gamma0 6, γ • Q₁.val = Q₂.val :=
  Iff.rfl

/-- Quotient $\mathcal{Q}_n = \Gamma_0(6) \backslash \mathrm{BruinierOnoForm}(n)$. -/
@[expose] def BruinierOnoClassSet (n : ℕ) : Type :=
  Quotient (bruinierOnoSetoid n)

/-- Explicit definition of `TauCeti.BruinierOnoClassSet`. -/
theorem bruinierOnoClassSet_def (n : ℕ) :
    BruinierOnoClassSet n = Quotient (bruinierOnoSetoid n) := by
  rfl

@[simp, grind =] theorem bruinierOnoClassSet_mk_eq_iff (n : ℕ) (Q₁ Q₂ : BruinierOnoForm n) :
    (⟦Q₁⟧ : BruinierOnoClassSet n) = ⟦Q₂⟧ ↔
      ∃ γ ∈ CongruenceSubgroup.Gamma0 6, γ • Q₁.val = Q₂.val :=
  Quotient.eq

/-- Upper half-plane root $\tau_Q = (-b + i\sqrt{24n - 1}) / (2a) \in \mathbb{H}$ of a
Bruinier–Ono form $Q$ ($n \ge 1$), via `TauCeti.BinaryQuadraticForm.root`. -/
noncomputable def IsBruinierOnoForm.root {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsBruinierOnoForm n Q) : ℍ :=
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  BinaryQuadraticForm.root (D := 24 * n - 1) ⟨Q, hQ.mem_posDef hn⟩

/-- Identification of `IsBruinierOnoForm.root` with `TauCeti.BinaryQuadraticForm.root`. -/
theorem IsBruinierOnoForm.root_eq {n : ℕ} (hn : 1 ≤ n) [NeZero (24 * n - 1)]
    {Q : BinaryQuadraticForm ℤ} (hQ : IsBruinierOnoForm n Q) :
    hQ.root hn = BinaryQuadraticForm.root (D := 24 * n - 1) ⟨Q, hQ.mem_posDef hn⟩ := by
  rfl

/-- $\Gamma_0(6)$-equivariance of `IsBruinierOnoForm.root`. -/
theorem IsBruinierOnoForm.root_smul_gamma0 {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsBruinierOnoForm n Q) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    (hQ.of_gamma0 hn hγ).root hn = γ • hQ.root hn := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  rw [IsBruinierOnoForm.root_eq, IsBruinierOnoForm.root_eq, ← BinaryQuadraticForm.root_smul]
  exact congrArg BinaryQuadraticForm.root (Subtype.ext rfl)

/-- Scaling $\tau \in \mathbb{H}$ by a positive natural number $m > 0$. -/
def scaleUpperHalfPlane (m : ℕ) (hm : 0 < m) (τ : ℍ) : ℍ :=
  ⟨(m : ℂ) * (τ : ℂ), by simpa using mul_pos (Nat.cast_pos.mpr hm) τ.im_pos⟩

@[simp, grind =] theorem coe_scaleUpperHalfPlane (m : ℕ) (hm : 0 < m) (τ : ℍ) :
    ((scaleUpperHalfPlane m hm τ : ℍ) : ℂ) = (m : ℂ) * (τ : ℂ) := by
  rfl

/-- Bruinier–Ono weight-$-2$, level-$6$ modular function $G(\tau)$ on $\mathbb{H}$. -/
noncomputable def bruinierOnoG (τ : ℍ) : ℂ :=
  (1 / 2 : ℂ) * (EisensteinSeries.E2 τ -
      2 * EisensteinSeries.E2 (scaleUpperHalfPlane 2 (by decide) τ) -
      3 * EisensteinSeries.E2 (scaleUpperHalfPlane 3 (by decide) τ) +
      6 * EisensteinSeries.E2 (scaleUpperHalfPlane 6 (by decide) τ)) /
    (ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (2 * (τ : ℂ)) ^ 2 *
      ModularForm.eta (3 * (τ : ℂ)) ^ 2 * ModularForm.eta (6 * (τ : ℂ)) ^ 2)

/-- Explicit formula for `TauCeti.bruinierOnoG`. -/
theorem bruinierOnoG_def (τ : ℍ) :
    bruinierOnoG τ = (1 / 2 : ℂ) * (EisensteinSeries.E2 τ -
        2 * EisensteinSeries.E2 (scaleUpperHalfPlane 2 (by decide) τ) -
        3 * EisensteinSeries.E2 (scaleUpperHalfPlane 3 (by decide) τ) +
        6 * EisensteinSeries.E2 (scaleUpperHalfPlane 6 (by decide) τ)) /
      (ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (2 * (τ : ℂ)) ^ 2 *
        ModularForm.eta (3 * (τ : ℂ)) ^ 2 * ModularForm.eta (6 * (τ : ℂ)) ^ 2) := by
  rfl

/-- Non-holomorphic Maass-raised derivative $\mathcal{P}(\tau)$ of `bruinierOnoG`. -/
noncomputable def bruinierOnoP (τ : ℍ) : ℂ :=
  (Complex.I / (2 * (Real.pi : ℂ))) *
    deriv (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) (τ : ℂ) -
  bruinierOnoG τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ))

/-- Explicit formula for `TauCeti.bruinierOnoP`. -/
theorem bruinierOnoP_def (τ : ℍ) :
    bruinierOnoP τ = (Complex.I / (2 * (Real.pi : ℂ))) *
        deriv (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) (τ : ℂ) -
      bruinierOnoG τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ)) := by
  rfl

end BruinierOno

/-! ### 2. $\Gamma_0(6)$ Cosets, Schreier Generators, and Orbit Bijection (Part 1a) -/

section Gamma0SixCosetsAndOrbits

/-- Cusp matrix $\gamma_3 = \begin{pmatrix} 1 & 0 \\ 3 & 1 \end{pmatrix}$ for cusp $1/3$. -/
def cuspMat3 : SL(2, ℤ) := ⟨!![1, 0; 3, 1], by decide⟩

/-- Cusp matrix $\gamma_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ for cusp $1/2$. -/
def cuspMat2 : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

@[simp] theorem coe_cuspMat3 :
    (cuspMat3 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 3, 1] := by rfl

@[simp] theorem coe_cuspMat2 :
    (cuspMat2 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by rfl

/-- Explicit $12$-element right-coset transversal of
$\Gamma_0(6) \backslash \mathrm{SL}_2(\mathbb{Z})$ aligned with the four cusps
($\infty, 0, 1/3, 1/2$ of widths $1, 6, 2, 3$). -/
def gamma0SixCuspRep : Fin 12 → SL(2, ℤ)
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.S * ModularGroup.T
  | 3 => ModularGroup.S * ModularGroup.T ^ 2
  | 4 => ModularGroup.S * ModularGroup.T ^ 3
  | 5 => ModularGroup.S * ModularGroup.T ^ 4
  | 6 => ModularGroup.S * ModularGroup.T ^ 5
  | 7 => cuspMat3
  | 8 => cuspMat3 * ModularGroup.T
  | 9 => cuspMat2
  | 10 => cuspMat2 * ModularGroup.T
  | 11 => cuspMat2 * ModularGroup.T ^ 2

@[simp] theorem gamma0SixCuspRep_zero : gamma0SixCuspRep 0 = 1 := by rfl

/-- Classification of the $12$ right-coset representatives `gamma0SixCuspRep` by the $4$ cusps. -/
theorem gamma0SixCuspRep_eq (i : Fin 12) :
    (i = 0 ∧ gamma0SixCuspRep i = 1) ∨
    (∃ m : ℕ, m < 6 ∧ gamma0SixCuspRep i = ModularGroup.S * ModularGroup.T ^ m) ∨
    (∃ m : ℕ, m < 2 ∧ gamma0SixCuspRep i = cuspMat3 * ModularGroup.T ^ m) ∨
    (∃ m : ℕ, m < 3 ∧ gamma0SixCuspRep i = cuspMat2 * ModularGroup.T ^ m) := by
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨0, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨1, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨2, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨3, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨4, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨5, by decide, by decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨0, by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨0, by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, by decide, by decide⟩))

/-- Parabolic generator $W_6 T W_6^{-1} = \begin{pmatrix} 1 & 0 \\ -6 & 1 \end{pmatrix}$ of
$\Gamma_0(6)$ at cusp $0$. -/
def gamma0SixT6 : SL(2, ℤ) := ⟨!![1, 0; -6, 1], by decide⟩

/-- Parabolic generator $W_2 T W_2^{-1} = \begin{pmatrix} -5 & 2 \\ -18 & 7 \end{pmatrix}$ of
$\Gamma_0(6)$ at cusp $1/3$. -/
def gamma0SixT2 : SL(2, ℤ) := ⟨!![-5, 2; -18, 7], by decide⟩

/-- Parabolic generator $W_3 T W_3^{-1} = \begin{pmatrix} -5 & 3 \\ -12 & 7 \end{pmatrix}$ of
$\Gamma_0(6)$ at cusp $1/2$. -/
def gamma0SixT3 : SL(2, ℤ) := ⟨!![-5, 3; -12, 7], by decide⟩

@[simp] theorem coe_gamma0SixT6 :
    (gamma0SixT6 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -6, 1] := by rfl

@[simp] theorem coe_gamma0SixT2 :
    (gamma0SixT2 : Matrix (Fin 2) (Fin 2) ℤ) = !![-5, 2; -18, 7] := by rfl

@[simp] theorem coe_gamma0SixT3 :
    (gamma0SixT3 : Matrix (Fin 2) (Fin 2) ℤ) = !![-5, 3; -12, 7] := by rfl

private def actS : Fin 12 → Fin 12
  | 0 => 1 | 1 => 0 | 2 => 6 | 3 => 11 | 4 => 7 | 5 => 9
  | 6 => 2 | 7 => 4 | 8 => 10 | 9 => 5 | 10 => 8 | 11 => 3

private def actT : Fin 12 → Fin 12
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6
  | 6 => 1 | 7 => 8 | 8 => 7 | 9 => 10 | 10 => 11 | 11 => 9

private def actTInv : Fin 12 → Fin 12
  | 0 => 0 | 1 => 6 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4
  | 6 => 5 | 7 => 8 | 8 => 7 | 9 => 11 | 10 => 9 | 11 => 10

private lemma schreier_S_mem {H : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (hT : ModularGroup.T ∈ H) (hT6 : gamma0SixT6 ∈ H) (hT2 : gamma0SixT2 ∈ H)
    (hT3 : gamma0SixT3 ∈ H) (i : Fin 12) :
    gamma0SixCuspRep i * ModularGroup.S * (gamma0SixCuspRep (actS i))⁻¹ ∈ H := by
  fin_cases i
  · exact (show gamma0SixCuspRep 0 * ModularGroup.S * (gamma0SixCuspRep 1)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 1 * ModularGroup.S * (gamma0SixCuspRep 0)⁻¹ = -1 by decide) ▸ hneg
  · exact (show gamma0SixCuspRep 2 * ModularGroup.S * (gamma0SixCuspRep 6)⁻¹ =
      ModularGroup.T⁻¹ * gamma0SixT6⁻¹ by decide) ▸ H.mul_mem (H.inv_mem hT) (H.inv_mem hT6)
  · exact (show gamma0SixCuspRep 3 * ModularGroup.S * (gamma0SixCuspRep 11)⁻¹ =
      ModularGroup.T⁻¹ * gamma0SixT3⁻¹ by decide) ▸ H.mul_mem (H.inv_mem hT) (H.inv_mem hT3)
  · exact (show gamma0SixCuspRep 4 * ModularGroup.S * (gamma0SixCuspRep 7)⁻¹ =
      (-1 : SL(2, ℤ)) * gamma0SixT6 by decide) ▸ H.mul_mem hneg hT6
  · exact (show gamma0SixCuspRep 5 * ModularGroup.S * (gamma0SixCuspRep 9)⁻¹ =
      (-1 : SL(2, ℤ)) * gamma0SixT6 by decide) ▸ H.mul_mem hneg hT6
  · exact (show gamma0SixCuspRep 6 * ModularGroup.S * (gamma0SixCuspRep 2)⁻¹ =
      (-1 : SL(2, ℤ)) * gamma0SixT6 * ModularGroup.T by decide) ▸ H.mul_mem (H.mul_mem hneg hT6) hT
  · exact (show gamma0SixCuspRep 7 * ModularGroup.S * (gamma0SixCuspRep 4)⁻¹ =
      gamma0SixT6⁻¹ by decide) ▸ H.inv_mem hT6
  · exact (show gamma0SixCuspRep 8 * ModularGroup.S * (gamma0SixCuspRep 10)⁻¹ =
      (-1 : SL(2, ℤ)) * gamma0SixT2 by decide) ▸ H.mul_mem hneg hT2
  · exact (show gamma0SixCuspRep 9 * ModularGroup.S * (gamma0SixCuspRep 5)⁻¹ =
      gamma0SixT6⁻¹ by decide) ▸ H.inv_mem hT6
  · exact (show gamma0SixCuspRep 10 * ModularGroup.S * (gamma0SixCuspRep 8)⁻¹ =
      gamma0SixT2⁻¹ by decide) ▸ H.inv_mem hT2
  · exact (show gamma0SixCuspRep 11 * ModularGroup.S * (gamma0SixCuspRep 3)⁻¹ =
      (-1 : SL(2, ℤ)) * gamma0SixT2⁻¹ * gamma0SixT6⁻¹ by decide) ▸
      H.mul_mem (H.mul_mem hneg (H.inv_mem hT2)) (H.inv_mem hT6)

private lemma schreier_T_mem {H : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ H)
    (hT6 : gamma0SixT6 ∈ H) (hT2 : gamma0SixT2 ∈ H) (hT3 : gamma0SixT3 ∈ H) (i : Fin 12) :
    gamma0SixCuspRep i * ModularGroup.T * (gamma0SixCuspRep (actT i))⁻¹ ∈ H := by
  fin_cases i
  · exact (show gamma0SixCuspRep 0 * ModularGroup.T * (gamma0SixCuspRep 0)⁻¹ =
      ModularGroup.T by decide) ▸ hT
  · exact (show gamma0SixCuspRep 1 * ModularGroup.T * (gamma0SixCuspRep 2)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 2 * ModularGroup.T * (gamma0SixCuspRep 3)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 3 * ModularGroup.T * (gamma0SixCuspRep 4)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 4 * ModularGroup.T * (gamma0SixCuspRep 5)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 5 * ModularGroup.T * (gamma0SixCuspRep 6)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 6 * ModularGroup.T * (gamma0SixCuspRep 1)⁻¹ =
      gamma0SixT6 by decide) ▸ hT6
  · exact (show gamma0SixCuspRep 7 * ModularGroup.T * (gamma0SixCuspRep 8)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 8 * ModularGroup.T * (gamma0SixCuspRep 7)⁻¹ =
      gamma0SixT2 by decide) ▸ hT2
  · exact (show gamma0SixCuspRep 9 * ModularGroup.T * (gamma0SixCuspRep 10)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 10 * ModularGroup.T * (gamma0SixCuspRep 11)⁻¹ = 1 by decide) ▸
      H.one_mem
  · exact (show gamma0SixCuspRep 11 * ModularGroup.T * (gamma0SixCuspRep 9)⁻¹ =
      gamma0SixT3 by decide) ▸ hT3

private lemma exists_cuspRep_mul_mem {H : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (hT : ModularGroup.T ∈ H) (hT6 : gamma0SixT6 ∈ H) (hT2 : gamma0SixT2 ∈ H)
    (hT3 : gamma0SixT3 ∈ H) (γ : SL(2, ℤ)) :
    (∀ i : Fin 12, ∃ j : Fin 12, gamma0SixCuspRep i * γ * (gamma0SixCuspRep j)⁻¹ ∈ H) ∧
    (∀ i : Fin 12, ∃ j : Fin 12, gamma0SixCuspRep i * γ⁻¹ * (gamma0SixCuspRep j)⁻¹ ∈ H) := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | one => exact ⟨fun i ↦ ⟨i, by simp [H.one_mem]⟩, fun i ↦ ⟨i, by simp [H.one_mem]⟩⟩
  | mem g hg =>
    rcases hg with rfl | rfl
    · refine ⟨fun i ↦ ⟨actS i, schreier_S_mem hneg hT hT6 hT2 hT3 i⟩, fun i ↦ ⟨actS i, ?_⟩⟩
      have h1 : gamma0SixCuspRep i * ModularGroup.S⁻¹ * (gamma0SixCuspRep (actS i))⁻¹ =
          (-1 : SL(2, ℤ)) *
            (gamma0SixCuspRep i * ModularGroup.S * (gamma0SixCuspRep (actS i))⁻¹) := by
        rw [show ModularGroup.S⁻¹ = (-1 : SL(2, ℤ)) * ModularGroup.S by decide]
        ext a b
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact h1 ▸ H.mul_mem hneg (schreier_S_mem hneg hT hT6 hT2 hT3 i)
    · refine ⟨fun i ↦ ⟨actT i, schreier_T_mem hT hT6 hT2 hT3 i⟩, fun i ↦ ⟨actTInv i, ?_⟩⟩
      have hact : actT (actTInv i) = i := by fin_cases i <;> rfl
      have hinv := H.inv_mem (schreier_T_mem hT hT6 hT2 hT3 (actTInv i))
      rw [hact] at hinv
      simpa [mul_assoc] using hinv
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨j, hj⟩ := ih₁.1 i
      obtain ⟨k, hk⟩ := ih₂.1 j
      exact ⟨k, by simpa [mul_assoc] using H.mul_mem hj hk⟩
    · obtain ⟨j, hj⟩ := ih₂.2 i
      obtain ⟨k, hk⟩ := ih₁.2 j
      exact ⟨k, by simpa [mul_inv_rev, mul_assoc] using H.mul_mem hj hk⟩
  | inv g _ ih => exact ⟨ih.2, fun i ↦ by simpa using ih.1 i⟩

private lemma gamma0Six_gens_mem :
    (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 6 ∧
    ModularGroup.T ∈ CongruenceSubgroup.Gamma0 6 ∧
    gamma0SixT6 ∈ CongruenceSubgroup.Gamma0 6 ∧
    gamma0SixT2 ∈ CongruenceSubgroup.Gamma0 6 ∧
    gamma0SixT3 ∈ CongruenceSubgroup.Gamma0 6 := by
  simp only [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨-1, by decide⟩, ⟨-3, by decide⟩, ⟨-2, by decide⟩⟩

/-- Every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ decomposes as $\gamma = h \cdot R_i$ with
$h \in \Gamma_0(6)$ and $i \in \mathrm{Fin}\,12$. -/
theorem exists_mem_gamma0Six_mul_cuspRep (γ : SL(2, ℤ)) :
    ∃ (h : SL(2, ℤ)) (i : Fin 12),
      h ∈ CongruenceSubgroup.Gamma0 6 ∧ γ = h * gamma0SixCuspRep i := by
  rcases gamma0Six_gens_mem with ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨i, hi⟩ := (exists_cuspRep_mul_mem h1 h2 h3 h4 h5 γ).1 0
  exact ⟨γ * (gamma0SixCuspRep i)⁻¹, i, by simpa [gamma0SixCuspRep_zero] using hi, by simp⟩

/-- Schreier generation of $\Gamma_0(6)$ by $-I, T, W_6 T W_6^{-1}, W_2 T W_2^{-1}, W_3 T W_3^{-1}$:
any subgroup of $\mathrm{SL}_2(\mathbb{Z})$ containing these five elements contains $\Gamma_0(6)$.
-/
theorem gamma0Six_le_subgroup {H : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (hT : ModularGroup.T ∈ H) (hT6 : gamma0SixT6 ∈ H) (hT2 : gamma0SixT2 ∈ H)
    (hT3 : gamma0SixT3 ∈ H) : CongruenceSubgroup.Gamma0 6 ≤ H := by
  intro γ hγ
  rcases gamma0Six_gens_mem with ⟨g1, g2, g3, g4, g5⟩
  obtain ⟨j, hj⟩ := (exists_cuspRep_mul_mem (H := H ⊓ CongruenceSubgroup.Gamma0 6)
    ⟨hneg, g1⟩ ⟨hT, g2⟩ ⟨hT6, g3⟩ ⟨hT2, g4⟩ ⟨hT3, g5⟩ γ).1 0
  simp only [gamma0SixCuspRep_zero, one_mul] at hj
  have hRj : gamma0SixCuspRep j ∈ CongruenceSubgroup.Gamma0 6 := by
    have hinv := (CongruenceSubgroup.Gamma0 6).mul_mem
      ((CongruenceSubgroup.Gamma0 6).inv_mem hγ) hj.2
    simpa [mul_assoc] using (CongruenceSubgroup.Gamma0 6).inv_mem hinv
  have hj0 : j = 0 := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd] at hRj
    fin_cases j <;> first | rfl | (exfalso; revert hRj; decide)
  subst hj0
  simpa [gamma0SixCuspRep_zero] using hj.1

/-! #### Part 1a: Orbit Bijection & Exact Cardinality -/

private def cuspRepEntry : Fin 12 → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 1) | 1 => (0, -1, 1, 0) | 2 => (0, -1, 1, 1) | 3 => (0, -1, 1, 2)
  | 4 => (0, -1, 1, 3) | 5 => (0, -1, 1, 4) | 6 => (0, -1, 1, 5) | 7 => (1, 0, 3, 1)
  | 8 => (1, 1, 3, 4) | 9 => (1, 0, 2, 1) | 10 => (1, 1, 2, 3) | 11 => (1, 2, 2, 5)

private def boModCheck (i : Fin 12) (a b c : ℤ) : Bool :=
  let (p, q, r, s) := cuspRepEntry i
  decide ((a * s ^ 2 - b * r * s + c * r ^ 2) % 6 = 0 ∧
    (b * (p * s + q * r) - 2 * a * q * s - 2 * c * p * r) % 12 = 1)

private lemma boModCheck_eq_true_iff (i : Fin 12) (Q : BinaryQuadraticForm ℤ) :
    boModCheck i Q.a Q.b Q.c = true ↔
      (6 : ℤ) ∣ (gamma0SixCuspRep i • Q).a ∧ (gamma0SixCuspRep i • Q).b % 12 = 1 := by
  have he : ((gamma0SixCuspRep i 0 0, gamma0SixCuspRep i 0 1,
      gamma0SixCuspRep i 1 0, gamma0SixCuspRep i 1 1) : ℤ × ℤ × ℤ × ℤ) = cuspRepEntry i := by
    fin_cases i <;> decide
  simp only [boModCheck, ← he, decide_eq_true_eq, BinaryQuadraticForm.smul_a,
    BinaryQuadraticForm.smul_b, Int.dvd_iff_emod_eq_zero]

private lemma existsUnique_boModCheck_fin :
    ∀ (a c : Fin 6) (b : Fin 12), ((b.val : ℤ) ^ 2 - 4 * (a.val : ℤ) * (c.val : ℤ)) % 24 = 1 →
      (Finset.univ.filter fun i : Fin 12 ↦ boModCheck i a.val b.val c.val).card = 1 := by
  decide

private lemma boModCheck_mod (i : Fin 12) (a b c : ℤ) :
    boModCheck i a b c = boModCheck i (a % 6) (b % 12) (c % 6) := by
  rcases h : cuspRepEntry i with ⟨p, q, r, s⟩
  set qa := a / 6; set ra := a % 6
  set qb := b / 12; set rb := b % 12
  set qc := c / 6; set rc := c % 6
  have ha' : a = 6 * qa + ra := (Int.mul_ediv_add_emod a 6).symm
  have hb' : b = 12 * qb + rb := (Int.mul_ediv_add_emod b 12).symm
  have hc' : c = 6 * qc + rc := (Int.mul_ediv_add_emod c 6).symm
  have ha : (a * s ^ 2 - b * r * s + c * r ^ 2) % 6 =
      (ra * s ^ 2 - rb * r * s + rc * r ^ 2) % 6 := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (a * s ^ 2 - b * r * s + c * r ^ 2) - (ra * s ^ 2 - rb * r * s + rc * r ^ 2) =
        6 * (qa * s ^ 2 - 2 * qb * r * s + qc * r ^ 2) by rw [ha', hb', hc']; ring]
    exact Int.mul_emod_right _ _
  have hb : (b * (p * s + q * r) - 2 * a * q * s - 2 * c * p * r) % 12 =
      (rb * (p * s + q * r) - 2 * ra * q * s - 2 * rc * p * r) % 12 := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (b * (p * s + q * r) - 2 * a * q * s - 2 * c * p * r) -
          (rb * (p * s + q * r) - 2 * ra * q * s - 2 * rc * p * r) =
        12 * (qb * (p * s + q * r) - qa * q * s - qc * p * r) by rw [ha', hb', hc']; ring]
    exact Int.mul_emod_right _ _
  simp only [boModCheck, h, ha, hb]

private lemma existsUnique_cuspRep_bo (Q : BinaryQuadraticForm ℤ) (hdisc : Q.discrim % 24 = 1) :
    ∃! i : Fin 12,
      (6 : ℤ) ∣ (gamma0SixCuspRep i • Q).a ∧ (gamma0SixCuspRep i • Q).b % 12 = 1 := by
  set qa := Q.a / 6; set ra := Q.a % 6
  set qb := Q.b / 12; set rb := Q.b % 12
  set qc := Q.c / 6; set rc := Q.c % 6
  have ha0 : 0 ≤ ra := Int.emod_nonneg _ (by decide)
  have ha6 : ra < 6 := Int.emod_lt_of_pos _ (by decide)
  have hb0 : 0 ≤ rb := Int.emod_nonneg _ (by decide)
  have hb12 : rb < 12 := Int.emod_lt_of_pos _ (by decide)
  have hc0 : 0 ≤ rc := Int.emod_nonneg _ (by decide)
  have hc6 : rc < 6 := Int.emod_lt_of_pos _ (by decide)
  let af : Fin 6 := ⟨ra.toNat, by omega⟩
  let bf : Fin 12 := ⟨rb.toNat, by omega⟩
  let cf : Fin 6 := ⟨rc.toNat, by omega⟩
  have haf : (af.val : ℤ) = ra := Int.toNat_of_nonneg ha0
  have hbf : (bf.val : ℤ) = rb := Int.toNat_of_nonneg hb0
  have hcf : (cf.val : ℤ) = rc := Int.toNat_of_nonneg hc0
  have hdisc' : ((bf.val : ℤ) ^ 2 - 4 * (af.val : ℤ) * (cf.val : ℤ)) % 24 = 1 := by
    have ha' : Q.a = 6 * qa + ra := (Int.mul_ediv_add_emod Q.a 6).symm
    have hb' : Q.b = 12 * qb + rb := (Int.mul_ediv_add_emod Q.b 12).symm
    have hc' : Q.c = 6 * qc + rc := (Int.mul_ediv_add_emod Q.c 6).symm
    rw [haf, hbf, hcf, ← hdisc, BinaryQuadraticForm.discrim_def, discrim,
      Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (rb ^ 2 - 4 * ra * rc) - (Q.b ^ 2 - 4 * Q.a * Q.c) =
        24 * (-(6 * qb ^ 2 + qb * rb) + qa * rc + ra * qc + 6 * qa * qc) by
        rw [ha', hb', hc']; ring]
    exact Int.mul_emod_right _ _
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (existsUnique_boModCheck_fin af cf bf hdisc')
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rw [← boModCheck_eq_true_iff, boModCheck_mod]
    change boModCheck i ra rb rc = true
    rw [← haf, ← hbf, ← hcf]
    have hmem : i ∈ Finset.univ.filter fun k : Fin 12 ↦ boModCheck k af.val bf.val cf.val :=
      hi ▸ Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hmem).2
  · dsimp only at hj
    rw [← boModCheck_eq_true_iff, boModCheck_mod] at hj
    change boModCheck j ra rb rc = true at hj
    rw [← haf, ← hbf, ← hcf] at hj
    exact Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Every positive definite binary quadratic form of discriminant $1 - 24n$ ($n \ge 1$) is
$\mathrm{SL}_2(\mathbb{Z})$-equivalent to a Bruinier–Ono level-$6$ form. -/
theorem exists_smul_isBruinierOnoForm {n : ℕ} (hn : 1 ≤ n) [NeZero (24 * n - 1)]
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ BinaryQuadraticForm.posDef (24 * n - 1)) :
    ∃ γ : SL(2, ℤ), IsBruinierOnoForm n (γ • Q) := by
  have hdisc_eq : Q.discrim = 1 - 24 * (n : ℤ) := by
    have h1 := (BinaryQuadraticForm.mem_posDef.mp hQ).1
    omega
  have hdisc24 : Q.discrim % 24 = 1 := by
    rw [hdisc_eq, show (1 - 24 * (n : ℤ)) = 1 + 24 * (-(n : ℤ)) by ring,
      Int.add_mul_emod_self_left]
    decide
  obtain ⟨i, ⟨hdvd, hb12⟩, -⟩ := existsUnique_cuspRep_bo Q hdisc24
  have hpos := SubMulAction.smul_mem
    (BinaryQuadraticForm.posDef (24 * n - 1)) (gamma0SixCuspRep i) hQ
  exact ⟨gamma0SixCuspRep i, (BinaryQuadraticForm.mem_posDef.mp hpos).2,
    (BinaryQuadraticForm.discrim_smul _ _).trans hdisc_eq, hdvd, hb12⟩

/-- If both $Q$ and $\gamma \cdot Q$ are Bruinier–Ono level-$6$ forms ($n \ge 1$),
then $\gamma \in \Gamma_0(6)$. -/
theorem mem_gamma0_of_isBruinierOnoForm_smul {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsBruinierOnoForm n Q) {γ : SL(2, ℤ)} (hγQ : IsBruinierOnoForm n (γ • Q)) :
    γ ∈ CongruenceSubgroup.Gamma0 6 := by
  obtain ⟨h, i, hh, rfl⟩ := exists_mem_gamma0Six_mul_cuspRep γ
  have hdisc24 : Q.discrim % 24 = 1 := by
    rw [hQ.2.1, show (1 - 24 * (n : ℤ)) = 1 + 24 * (-(n : ℤ)) by ring,
      Int.add_mul_emod_self_left]
    decide
  have hiQ : IsBruinierOnoForm n (gamma0SixCuspRep i • Q) := by
    have hinv := hγQ.of_gamma0 hn ((CongruenceSubgroup.Gamma0 6).inv_mem hh)
    rwa [mul_smul, inv_smul_smul] at hinv
  obtain ⟨_, -, huniq⟩ := existsUnique_cuspRep_bo Q hdisc24
  have hi0 : i = 0 := (huniq i ⟨hiQ.2.2.1, hiQ.2.2.2⟩).trans
    (huniq 0 (by simpa [gamma0SixCuspRep_zero] using And.intro hQ.2.2.1 hQ.2.2.2)).symm
  subst hi0
  simpa [gamma0SixCuspRep_zero] using hh

/-- Explicit bijection between `BruinierOnoClassSet n` and the $\mathrm{SL}_2(\mathbb{Z})$-orbits
of positive definite forms of discriminant $1 - 24n$ ($n \ge 1$). -/
noncomputable def bruinierOnoClassSetEquivOrbit {n : ℕ} (hn : 1 ≤ n) [NeZero (24 * n - 1)] :
    BruinierOnoClassSet n ≃
      MulAction.orbitRel.Quotient SL(2, ℤ) (BinaryQuadraticForm.posDef (24 * n - 1)) := by
  refine Equiv.ofBijective (Quotient.lift
      (fun Q : BruinierOnoForm n ↦ (Quotient.mk'' ⟨Q.val, Q.property.mem_posDef hn⟩ :
        MulAction.orbitRel.Quotient SL(2, ℤ) (BinaryQuadraticForm.posDef (24 * n - 1))))
      (fun Q₁ Q₂ ⟨γ, _, hγ⟩ ↦ Quotient.sound' ⟨γ⁻¹, Subtype.ext (by
        change γ⁻¹ • Q₂.val = Q₁.val
        rw [← hγ, inv_smul_smul])⟩)) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun Q₁ Q₂ h ↦ ?_) hq
    obtain ⟨γ, hγ⟩ := Quotient.exact' h
    have hγ' : γ • Q₂.val = Q₁.val := congrArg Subtype.val hγ
    have hmem := mem_gamma0_of_isBruinierOnoForm_smul hn Q₂.property (hγ' ▸ Q₁.property)
    exact (bruinierOnoClassSet_mk_eq_iff n Q₁ Q₂).mpr
      ⟨γ⁻¹, (CongruenceSubgroup.Gamma0 6).inv_mem hmem, by rw [← hγ', inv_smul_smul]⟩
  · refine Quotient.ind fun Q ↦ ?_
    obtain ⟨γ, hγ⟩ := exists_smul_isBruinierOnoForm hn Q.property
    exact ⟨⟦⟨γ • Q.val, hγ⟩⟧, Quotient.sound' ⟨γ, Subtype.ext rfl⟩⟩

/-- For $n \ge 1$, the $\Gamma_0(6)$-class set `BruinierOnoClassSet n` is finite. -/
theorem finite_bruinierOnoClassSet {n : ℕ} (hn : 1 ≤ n) : Finite (BruinierOnoClassSet n) := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  exact Finite.of_equiv _ (bruinierOnoClassSetEquivOrbit hn).symm

/-- For $n \ge 1$, `Nat.card (BruinierOnoClassSet n) = #(reducedForms (24 * n - 1))`. -/
theorem nat_card_bruinierOnoClassSet {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (BruinierOnoClassSet n) = #(reducedForms (24 * n - 1)) := by
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  rw [Nat.card_congr (bruinierOnoClassSetEquivOrbit hn),
    ← Nat.card_eq_of_bijective _
      (BinaryQuadraticForm.orbit_mk_reducedForms_bijective (D := 24 * n - 1)),
    Nat.card_eq_finsetCard]

end Gamma0SixCosetsAndOrbits

end TauCeti
end

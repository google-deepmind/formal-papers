module

public import PaperLib.NumberTheory.DrinfeldModular.AndersonTModule
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Matrix.Mul

/-!
# Biderivations, $\mathrm{Ext}$ Functors, and Duality Representation for Anderson $t$-Modules

Following [Papanikolas–Ramachandran 2003], [Brownawell–Papanikolas 2020], and
[Kędzierski–Krasoń 2024], this module develops the homological extension theory of Anderson
$t$-modules over a finite field $F$ and an $F$-algebra $K$:

1. **Biderivations (`Biderivation`)**: the $F$-vector space $\mathrm{Der}(\Phi, \Psi)$ of
   $F$-linear maps $\delta : F[X] \to \mathrm{Mat}_{e \times d}(K\{\tau\})$ satisfying
   $\delta(ab) = \Psi(a)\delta(b) + \delta(a)\Phi(b)$, together with the canonical $F$-linear
   isomorphism `Biderivation.evalAtXEquiv` ($\delta \mapsto \delta(X)$) onto
   $\mathrm{Mat}_{e \times d}(K\{\tau\})$.
2. **Inner biderivations and $\mathrm{Ext}^1_\tau$ (`innerBideriv`, `ExtOne`)**: inner
   biderivations $\delta^{(U)}_{\Phi,\Psi}(a) = U\Phi_a - \Psi_a U$, the $F$-subspace
   `derInSubmodule`, the quotient $F[X]$-module `ExtOne Φ Ψ`, and functorial field-extension
   pushforward `ExtOne.mapFieldHom`.
3. **Vanishing-differential extensions and duality (`ExtZeroOne`, `RepresentsDual`,
   `RepresentsExtOne`)**: `derZeroSubmodule`, `derZeroInSubmodule`, `ExtZeroOne Φ Ψ`,
   `ExtZeroOne.mapFieldHom`, coherent natural representations `RepresentsDual` and
   `RepresentsExtOne` of $\mathrm{Ext}^1_{0,\tau}(\Phi, C)$ and $\mathrm{Ext}^1_\tau(\Phi, C)$,
   and invariance under $t$-module isomorphisms (`RepresentsDual.ofEquiv`,
   `RepresentsExtOne.ofEquiv`).

## Main declarations

* `DrinfeldModular.Biderivation`, `DrinfeldModular.Biderivation.ofMatrix`,
  `DrinfeldModular.Biderivation.evalAtXEquiv`.
* `DrinfeldModular.innerBideriv`, `DrinfeldModular.derInSubmodule`, `DrinfeldModular.ExtOne`,
  `DrinfeldModular.ExtOne.mapFieldHom`.
* `DrinfeldModular.derZeroSubmodule`, `DrinfeldModular.derZeroInSubmodule`,
  `DrinfeldModular.derInSubmodule_le_derZeroSubmodule`, `DrinfeldModular.ExtZeroOne`,
  `DrinfeldModular.ExtZeroOne.mapFieldHom`.
* `DrinfeldModular.RepresentsDual`, `DrinfeldModular.RepresentsExtOne`,
  `DrinfeldModular.RepresentsDual.ofEquiv`, `DrinfeldModular.RepresentsExtOne.ofEquiv`.

## References

* Dawid E. Kędzierski., Piotr Krasoń, *Duality for t- modules: The Difficult Cases*,
  arXiv:2606.14399 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix TauCeti.OreExtension

namespace DrinfeldModular

universe u v w

section Biderivations

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [CommRing K] [Algebra F K]
variable {θ : K} {d e : ℕ}

/-- An $F$-linear biderivation $\delta : F[X] \to \mathrm{Mat}_{e \times d}(K\{\tau\})$ from
$\Phi$ to $\Psi$, satisfying the product rule $\delta(ab) = \Psi(a)\delta(b) + \delta(a)\Phi(b)$. -/
structure Biderivation (Φ : TModule F K θ d) (Ψ : TModule F K θ e) where
  /-- Underlying $F$-linear map $F[X] \to_F \mathrm{Mat}_{e \times d}(K\{\tau\})$. -/
  toLinearMap : Polynomial F →ₗ[F] Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)
  /-- Biderivation product rule. -/
  map_mul' (a b : Polynomial F) :
    toLinearMap (a * b) = Ψ.eval a * toLinearMap b + toLinearMap a * Φ.eval b

namespace Biderivation

variable {Φ : TModule F K θ d} {Ψ : TModule F K θ e}

instance : FunLike (Biderivation Φ Ψ) (Polynomial F)
    (Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) where
  coe δ := δ.toLinearMap
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    congr
    exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {δ₁ δ₂ : Biderivation Φ Ψ} (h : ∀ a, δ₁ a = δ₂ a) : δ₁ = δ₂ :=
  DFunLike.ext _ _ h

theorem map_mul (δ : Biderivation Φ Ψ) (a b : Polynomial F) :
    δ (a * b) = Ψ.eval a * δ b + δ a * Φ.eval b :=
  δ.map_mul' a b

instance : Zero (Biderivation Φ Ψ) where
  zero := { toLinearMap := 0, map_mul' := by simp }

instance : Add (Biderivation Φ Ψ) where
  add δ₁ δ₂ := ⟨δ₁.toLinearMap + δ₂.toLinearMap, fun a b ↦ by
    change δ₁ (a * b) + δ₂ (a * b) = Ψ.eval a * (δ₁ b + δ₂ b) + (δ₁ a + δ₂ a) * Φ.eval b
    rw [δ₁.map_mul, δ₂.map_mul, Matrix.mul_add, Matrix.add_mul]; abel⟩

instance : Neg (Biderivation Φ Ψ) where
  neg δ := ⟨-δ.toLinearMap, fun a b ↦ by
    change -δ (a * b) = Ψ.eval a * (-δ b) + (-δ a) * Φ.eval b
    rw [δ.map_mul, Matrix.mul_neg, Matrix.neg_mul, neg_add]⟩

instance : Sub (Biderivation Φ Ψ) where
  sub δ₁ δ₂ := ⟨δ₁.toLinearMap - δ₂.toLinearMap, fun a b ↦ by
    change δ₁ (a * b) - δ₂ (a * b) = Ψ.eval a * (δ₁ b - δ₂ b) + (δ₁ a - δ₂ a) * Φ.eval b
    rw [δ₁.map_mul, δ₂.map_mul, Matrix.mul_sub, Matrix.sub_mul]; abel⟩

instance : SMul ℕ (Biderivation Φ Ψ) where
  smul n δ := ⟨n • δ.toLinearMap, fun a b ↦ by
    change n • δ (a * b) = Ψ.eval a * (n • δ b) + (n • δ a) * Φ.eval b
    rw [δ.map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]⟩

instance : SMul ℤ (Biderivation Φ Ψ) where
  smul z δ := ⟨z • δ.toLinearMap, fun a b ↦ by
    change z • δ (a * b) = Ψ.eval a * (z • δ b) + (z • δ a) * Φ.eval b
    rw [δ.map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]⟩

instance : SMul F (Biderivation Φ Ψ) where
  smul c δ := ⟨c • δ.toLinearMap, fun a b ↦ by
    change c • δ (a * b) = Ψ.eval a * (c • δ b) + (c • δ a) * Φ.eval b
    rw [δ.map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]⟩

instance : AddCommGroup (Biderivation Φ Ψ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module F (Biderivation Φ Ψ) :=
  DFunLike.coe_injective.module F ⟨⟨(⇑), rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

@[simp] theorem coe_zero : ⇑(0 : Biderivation Φ Ψ) = 0 := rfl

@[simp] theorem coe_add (δ₁ δ₂ : Biderivation Φ Ψ) : ⇑(δ₁ + δ₂) = ⇑δ₁ + ⇑δ₂ := rfl

@[simp] theorem coe_neg (δ : Biderivation Φ Ψ) : ⇑(-δ) = -⇑δ := rfl

@[simp] theorem coe_sub (δ₁ δ₂ : Biderivation Φ Ψ) : ⇑(δ₁ - δ₂) = ⇑δ₁ - ⇑δ₂ := rfl

@[simp] theorem coe_smul (c : F) (δ : Biderivation Φ Ψ) : ⇑(c • δ) = c • ⇑δ := rfl

@[simp]
theorem map_one (δ : Biderivation Φ Ψ) : δ 1 = 0 := by
  have hΨ : Ψ.eval 1 = 1 := _root_.map_one _
  have hΦ : Φ.eval 1 = 1 := _root_.map_one _
  have h := δ.map_mul 1 1
  rw [mul_one, hΨ, hΦ, Matrix.one_mul, Matrix.mul_one] at h
  exact add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [add_zero, ← h])

@[simp]
theorem map_C (δ : Biderivation Φ Ψ) (c : F) : δ (Polynomial.C c) = 0 := by
  have hC : Polynomial.C c = c • (1 : Polynomial F) := by rw [Polynomial.smul_eq_C_mul, mul_one]
  change δ.toLinearMap (Polynomial.C c) = 0
  rw [hC, δ.toLinearMap.map_smul]
  change c • δ 1 = 0
  rw [map_one, smul_zero]

/-- Two biderivations from $\Phi$ to $\Psi$ agree iff they agree at $X$. -/
theorem ext_atX {δ₁ δ₂ : Biderivation Φ Ψ} (h : δ₁ Polynomial.X = δ₂ Polynomial.X) :
    δ₁ = δ₂ := by
  ext a i j
  have ha : δ₁ a = δ₂ a := by
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      change δ₁.toLinearMap (p + q) = δ₂.toLinearMap (p + q)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      change δ₁.toLinearMap (c • Polynomial.X ^ n) = δ₂.toLinearMap (c • Polynomial.X ^ n)
      rw [δ₁.toLinearMap.map_smul, δ₂.toLinearMap.map_smul]
      congr 1
      change δ₁ (Polynomial.X ^ n) = δ₂ (Polynomial.X ^ n)
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, δ₁.map_mul, δ₂.map_mul, ih, h]
  rw [ha]

private def blockTriEval (Φ : TModule F K θ d) (Ψ : TModule F K θ e)
    (M : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) :
    Polynomial F →ₐ[F] Matrix (Fin e ⊕ Fin d) (Fin e ⊕ Fin d) (FrobeniusSkewPoly F K) :=
  Polynomial.aeval (Matrix.fromBlocks Ψ.atT M 0 Φ.atT)

private lemma blockTriEval_X (Φ : TModule F K θ d) (Ψ : TModule F K θ e)
    (M : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) :
    blockTriEval Φ Ψ M Polynomial.X = Matrix.fromBlocks Ψ.atT M 0 Φ.atT :=
  Polynomial.aeval_X _

private lemma blockTriEval_diag (Φ : TModule F K θ d) (Ψ : TModule F K θ e)
    (M : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) (a : Polynomial F) :
    (blockTriEval Φ Ψ M a).toBlocks₁₁ = Ψ.eval a ∧
      (blockTriEval Φ Ψ M a).toBlocks₂₁ = 0 ∧
      (blockTriEval Φ Ψ M a).toBlocks₂₂ = Φ.eval a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    refine ⟨?_, ?_, ?_⟩
    · change (blockTriEval Φ Ψ M p).toBlocks₁₁ + (blockTriEval Φ Ψ M q).toBlocks₁₁ = _
      rw [hp.1, hq.1]
    · change (blockTriEval Φ Ψ M p).toBlocks₂₁ + (blockTriEval Φ Ψ M q).toBlocks₂₁ = 0
      rw [hp.2.1, hq.2.1, add_zero]
    · change (blockTriEval Φ Ψ M p).toBlocks₂₂ + (blockTriEval Φ Ψ M q).toBlocks₂₂ = _
      rw [hp.2.2, hq.2.2]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    have hpow : ∀ k : ℕ,
        (blockTriEval Φ Ψ M (Polynomial.X ^ k)).toBlocks₁₁ = Ψ.eval (Polynomial.X ^ k) ∧
        (blockTriEval Φ Ψ M (Polynomial.X ^ k)).toBlocks₂₁ = 0 ∧
        (blockTriEval Φ Ψ M (Polynomial.X ^ k)).toBlocks₂₂ = Φ.eval (Polynomial.X ^ k) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, _root_.map_one]
        refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
          simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply]
      | succ m ihm =>
        rw [pow_succ, _root_.map_mul, _root_.map_mul, _root_.map_mul,
          blockTriEval_X, TModule.eval_X, TModule.eval_X]
        refine ⟨?_, ?_, ?_⟩
        · rw [← Matrix.fromBlocks_toBlocks (blockTriEval Φ Ψ M (Polynomial.X ^ m)),
            Matrix.fromBlocks_multiply, ihm.1, ihm.2.1, Matrix.toBlocks_fromBlocks₁₁,
            Matrix.mul_zero, add_zero]
        · rw [← Matrix.fromBlocks_toBlocks (blockTriEval Φ Ψ M (Polynomial.X ^ m)),
            Matrix.fromBlocks_multiply, ihm.2.1, ihm.2.2, Matrix.toBlocks_fromBlocks₂₁,
            Matrix.zero_mul, Matrix.mul_zero, add_zero]
        · rw [← Matrix.fromBlocks_toBlocks (blockTriEval Φ Ψ M (Polynomial.X ^ m)),
            Matrix.fromBlocks_multiply, ihm.2.1, ihm.2.2, Matrix.toBlocks_fromBlocks₂₂,
            Matrix.zero_mul, zero_add]
    rcases hpow n with ⟨h11, h21, h22⟩
    rw [map_smul, map_smul, map_smul]
    exact ⟨by change c • (blockTriEval Φ Ψ M (Polynomial.X ^ n)).toBlocks₁₁ = _; rw [h11],
      by change c • (blockTriEval Φ Ψ M (Polynomial.X ^ n)).toBlocks₂₁ = 0; rw [h21, smul_zero],
      by change c • (blockTriEval Φ Ψ M (Polynomial.X ^ n)).toBlocks₂₂ = _; rw [h22]⟩

/-- Construct the unique biderivation $\delta \in \mathrm{Der}(\Phi, \Psi)$ with $\delta(X) = M$. -/
def ofMatrix (M : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) : Biderivation Φ Ψ where
  toLinearMap :=
    { toFun := fun a ↦ (blockTriEval Φ Ψ M a).toBlocks₁₂
      map_add' := fun a b ↦ by rw [map_add]; ext i j; simp [Matrix.toBlocks₁₂]
      map_smul' := fun c a ↦ by rw [map_smul]; ext i j; simp [Matrix.toBlocks₁₂] }
  map_mul' a b := by
    change (blockTriEval Φ Ψ M (a * b)).toBlocks₁₂ =
      Ψ.eval a * (blockTriEval Φ Ψ M b).toBlocks₁₂ +
        (blockTriEval Φ Ψ M a).toBlocks₁₂ * Φ.eval b
    rw [_root_.map_mul]
    have ha := blockTriEval_diag Φ Ψ M a
    have hb := blockTriEval_diag Φ Ψ M b
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks (blockTriEval Φ Ψ M a),
        ← Matrix.fromBlocks_toBlocks (blockTriEval Φ Ψ M b),
        Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    rw [ha.1, hb.2.2]

@[simp, grind =]
theorem ofMatrix_X (M : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) :
    ofMatrix (Φ := Φ) (Ψ := Ψ) M Polynomial.X = M := by
  change (blockTriEval Φ Ψ M Polynomial.X).toBlocks₁₂ = M
  rw [blockTriEval_X, Matrix.toBlocks_fromBlocks₁₂]

/-- The $F$-linear isomorphism
$\mathrm{Der}(\Phi, \Psi) \simeq_F \mathrm{Mat}_{e \times d}(K\{\tau\})$
given by $\delta \mapsto \delta(X)$. -/
def evalAtXEquiv :
    Biderivation Φ Ψ ≃ₗ[F] Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K) where
  toFun δ := δ Polynomial.X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofMatrix
  left_inv δ := ext_atX (ofMatrix_X (δ Polynomial.X))
  right_inv M := ofMatrix_X M

@[simp, grind =]
theorem evalAtXEquiv_apply (δ : Biderivation Φ Ψ) :
    evalAtXEquiv δ = δ Polynomial.X := by rfl

@[simp, grind =]
theorem evalAtXEquiv_symm_apply (M : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) :
    (evalAtXEquiv (Φ := Φ) (Ψ := Ψ)).symm M = ofMatrix M := by rfl

end Biderivation

/-- The inner biderivation $\delta^{(U)}_{\Phi,\Psi}(a) = U \Phi_a - \Psi_a U$ associated to
$U \in \mathrm{Mat}_{e \times d}(K\{\tau\})$. -/
def innerBideriv {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (U : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) : Biderivation Φ Ψ where
  toLinearMap :=
    { toFun := fun a ↦ U * Φ.eval a - Ψ.eval a * U
      map_add' := fun a b ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c a ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  map_mul' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel

@[simp, grind =]
theorem innerBideriv_apply {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (U : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) (a : Polynomial F) :
    innerBideriv (Φ := Φ) (Ψ := Ψ) U a = U * Φ.eval a - Ψ.eval a * U := by rfl

theorem innerBideriv_X {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (U : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)) :
    innerBideriv (Φ := Φ) (Ψ := Ψ) U Polynomial.X = U * Φ.atT - Ψ.atT * U := by
  simp

/-- The $F$-linear map $U \mapsto \delta^{(U)}_{\Phi,\Psi}$ into $\mathrm{Der}(\Phi, \Psi)$. -/
def innerBiderivHom (Φ : TModule F K θ d) (Ψ : TModule F K θ e) :
    Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K) →ₗ[F] Biderivation Φ Ψ where
  toFun := innerBideriv
  map_add' U V := by ext a; simp [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c U := by ext a; simp [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The $F$-subspace $\mathrm{Der}_{\mathrm{in}}(\Phi, \Psi) \subseteq \mathrm{Der}(\Phi, \Psi)$
of inner biderivations. -/
def derInSubmodule (Φ : TModule F K θ d) (Ψ : TModule F K θ e) :
    Submodule F (Biderivation Φ Ψ) :=
  LinearMap.range (innerBiderivHom Φ Ψ)

theorem mem_derInSubmodule_iff {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    {δ : Biderivation Φ Ψ} :
    δ ∈ derInSubmodule Φ Ψ ↔ ∃ U, δ = innerBideriv U := by
  constructor <;> rintro ⟨U, rfl⟩ <;> exact ⟨U, rfl⟩

theorem mem_derInSubmodule_iff_atX {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    {δ : Biderivation Φ Ψ} :
    δ ∈ derInSubmodule Φ Ψ ↔
      ∃ U : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K),
        δ Polynomial.X = U * Φ.atT - Ψ.atT * U := by
  rw [mem_derInSubmodule_iff]
  constructor
  · rintro ⟨U, rfl⟩; exact ⟨U, innerBideriv_X U⟩
  · rintro ⟨U, hU⟩; exact ⟨U, Biderivation.ext_atX (by simpa using hU)⟩

/-- Left multiplication of a biderivation $\delta \in \mathrm{Der}(\Phi, \Psi)$ by $\Psi(a)$
for $a \in F[X]$, yielding another biderivation in $\mathrm{Der}(\Phi, \Psi)$. -/
def Biderivation.smulPoly {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (a : Polynomial F) (δ : Biderivation Φ Ψ) : Biderivation Φ Ψ :=
  Biderivation.ofMatrix (Ψ.eval a * δ Polynomial.X)

theorem Biderivation.smulPoly_apply {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (a : Polynomial F) (δ : Biderivation Φ Ψ) :
    (δ.smulPoly a) Polynomial.X = Ψ.eval a * δ Polynomial.X :=
  Biderivation.ofMatrix_X _

theorem Biderivation.smulPoly_mem_derInSubmodule {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (a : Polynomial F) {δ : Biderivation Φ Ψ} (hδ : δ ∈ derInSubmodule Φ Ψ) :
    δ.smulPoly a ∈ derInSubmodule Φ Ψ := by
  rw [mem_derInSubmodule_iff_atX] at hδ ⊢
  rcases hδ with ⟨U, hU⟩
  refine ⟨Ψ.eval a * U, ?_⟩
  have hcomm : Ψ.eval a * Ψ.atT = Ψ.atT * Ψ.eval a := by
    rw [← Ψ.eval_X, ← _root_.map_mul, mul_comm a Polynomial.X, _root_.map_mul]
  rw [smulPoly_apply, hU, Matrix.mul_sub, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Ψ.eval a) Ψ.atT U, hcomm, Matrix.mul_assoc]

/-- The extension quotient $\mathrm{Ext}^1_\tau(\Phi, \Psi) =
\mathrm{Der}(\Phi, \Psi) / \mathrm{Der}_{\mathrm{in}}(\Phi, \Psi)$. -/
@[expose] def ExtOne (Φ : TModule F K θ d) (Ψ : TModule F K θ e) : Type (max u v) :=
  Biderivation Φ Ψ ⧸ derInSubmodule Φ Ψ

namespace ExtOne

variable {Φ : TModule F K θ d} {Ψ : TModule F K θ e}

instance : AddCommGroup (ExtOne Φ Ψ) :=
  inferInstanceAs (AddCommGroup (Biderivation Φ Ψ ⧸ derInSubmodule Φ Ψ))

instance : Module F (ExtOne Φ Ψ) :=
  inferInstanceAs (Module F (Biderivation Φ Ψ ⧸ derInSubmodule Φ Ψ))

/-- Quotient projection $\mathrm{Der}(\Phi, \Psi) \to \mathrm{Ext}^1_\tau(\Phi, \Psi)$. -/
@[expose] def mk (δ : Biderivation Φ Ψ) : ExtOne Φ Ψ :=
  Submodule.Quotient.mk δ

theorem mk_eq_mk_iff {δ₁ δ₂ : Biderivation Φ Ψ} :
    mk δ₁ = mk δ₂ ↔ δ₁ - δ₂ ∈ derInSubmodule Φ Ψ :=
  Submodule.Quotient.eq _

@[simp] theorem mk_zero : mk (0 : Biderivation Φ Ψ) = 0 := by rfl

@[simp] theorem mk_add (δ₁ δ₂ : Biderivation Φ Ψ) : mk (δ₁ + δ₂) = mk δ₁ + mk δ₂ := by rfl

@[simp] theorem mk_neg (δ : Biderivation Φ Ψ) : mk (-δ) = -mk δ := by rfl

@[simp] theorem mk_sub (δ₁ δ₂ : Biderivation Φ Ψ) : mk (δ₁ - δ₂) = mk δ₁ - mk δ₂ := by rfl

@[simp] theorem mk_smul (c : F) (δ : Biderivation Φ Ψ) : mk (c • δ) = c • mk δ := by rfl

@[elab_as_elim]
theorem induction_on {motive : ExtOne Φ Ψ → Prop} (x : ExtOne Φ Ψ)
    (h : ∀ δ : Biderivation Φ Ψ, motive (mk δ)) : motive x := by
  induction x using Submodule.Quotient.induction_on with | H δ => exact h δ

instance : Module (Polynomial F) (ExtOne Φ Ψ) where
  smul a := Submodule.mapQ (derInSubmodule Φ Ψ) (derInSubmodule Φ Ψ)
    ({ toFun := fun δ ↦ δ.smulPoly a
       map_add' := fun δ₁ δ₂ ↦ Biderivation.ext_atX (by
         simp [Biderivation.smulPoly_apply, Matrix.mul_add])
       map_smul' := fun c δ ↦ Biderivation.ext_atX (by
         simp [Biderivation.smulPoly_apply, Matrix.mul_smul]) } :
      Biderivation Φ Ψ →ₗ[F] Biderivation Φ Ψ)
    (fun δ hδ ↦ δ.smulPoly_mem_derInSubmodule a hδ)
  one_smul x := induction_on x fun δ ↦ by
    change mk (δ.smulPoly 1) = mk δ
    exact congrArg mk (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply]))
  mul_smul a b x := induction_on x fun δ ↦ by
    change mk (δ.smulPoly (a * b)) = mk ((δ.smulPoly b).smulPoly a)
    exact congrArg mk (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, map_mul, Matrix.mul_assoc]))
  smul_zero a := by
    change mk ((0 : Biderivation Φ Ψ).smulPoly a) = mk 0
    exact congrArg mk (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply]))
  smul_add a x y := induction_on x fun δ₁ ↦ induction_on y fun δ₂ ↦ by
    change mk ((δ₁ + δ₂).smulPoly a) = mk (δ₁.smulPoly a) + mk (δ₂.smulPoly a)
    rw [← mk_add]
    exact congrArg mk (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply, Matrix.mul_add]))
  add_smul a b x := induction_on x fun δ ↦ by
    change mk (δ.smulPoly (a + b)) = mk (δ.smulPoly a) + mk (δ.smulPoly b)
    rw [← mk_add]
    exact congrArg mk (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, map_add, Matrix.add_mul]))
  zero_smul x := induction_on x fun δ ↦ by
    change mk (δ.smulPoly 0) = mk 0
    exact congrArg mk (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply]))

@[simp]
theorem smul_mk (a : Polynomial F) (δ : Biderivation Φ Ψ) :
    a • mk δ = mk (δ.smulPoly a) := by rfl

end ExtOne

/-- The $F$-subspace $\mathrm{Der}_0(\Phi, \Psi) = \{ \delta \in \mathrm{Der}(\Phi, \Psi) \mid
\partial \delta(X) = 0 \}$. -/
def derZeroSubmodule (Φ : TModule F K θ d) (Ψ : TModule F K θ e) :
    Submodule F (Biderivation Φ Ψ) where
  carrier := { δ | (δ Polynomial.X).map (diffConstAlgHom F K) = 0 }
  zero_mem' := by ext i j; simp
  add_mem' ha hb := by
    ext i j
    simp only [Set.mem_ofPred_eq, Biderivation.coe_add, Pi.add_apply, Matrix.map_apply,
      Matrix.add_apply, map_add, Matrix.zero_apply] at ha hb ⊢
    have h1 := congrArg (fun M : Matrix (Fin e) (Fin d) K ↦ M i j) ha
    have h2 := congrArg (fun M : Matrix (Fin e) (Fin d) K ↦ M i j) hb
    simp at h1 h2
    simp [h1, h2]
  smul_mem' c x hx := by
    ext i j
    have h1 := congrArg (fun M : Matrix (Fin e) (Fin d) K ↦ M i j) hx
    simp at h1 ⊢
    simp [h1]

@[simp, grind =]
theorem mem_derZeroSubmodule_iff {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    {δ : Biderivation Φ Ψ} :
    δ ∈ derZeroSubmodule Φ Ψ ↔ (δ Polynomial.X).map (diffConstAlgHom F K) = 0 :=
  Iff.rfl

/-- The inner biderivations with vanishing differential:
$\mathrm{Der}_{0,\mathrm{in}}(\Phi, \Psi) = \mathrm{Der}_{\mathrm{in}}(\Phi, \Psi) \cap
\mathrm{Der}_0(\Phi, \Psi)$. -/
def derZeroInSubmodule (Φ : TModule F K θ d) (Ψ : TModule F K θ e) :
    Submodule F (derZeroSubmodule Φ Ψ) :=
  (derInSubmodule Φ Ψ).comap (derZeroSubmodule Φ Ψ).subtype

/-- When both $\Phi$ and $\Psi$ have no nilpotence, every inner biderivation has vanishing
differential: $\mathrm{Der}_{\mathrm{in}}(\Phi, \Psi) \le \mathrm{Der}_0(\Phi, \Psi)$. -/
theorem derInSubmodule_le_derZeroSubmodule {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    (hΦ : Φ.NoNilpotence) (hΨ : Ψ.NoNilpotence) :
    derInSubmodule Φ Ψ ≤ derZeroSubmodule Φ Ψ := by
  rintro δ hδ
  rw [mem_derInSubmodule_iff_atX] at hδ
  rcases hδ with ⟨U, hU⟩
  rw [mem_derZeroSubmodule_iff, hU]
  have hm :
      (U * Φ.atT - Ψ.atT * U).map (diffConstAlgHom F K) =
        U.map (diffConstAlgHom F K) * Φ.atT.map (diffConstAlgHom F K) -
          Ψ.atT.map (diffConstAlgHom F K) * U.map (diffConstAlgHom F K) := by
    ext i j
    simp [Matrix.sub_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [TModule.noNilpotence_iff] at hΦ hΨ
  rw [hm, hΦ, hΨ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]

/-- The dual extension space $\mathrm{Ext}^1_{0,\tau}(\Phi, \Psi) =
\mathrm{Der}_0(\Phi, \Psi) / \mathrm{Der}_{0,\mathrm{in}}(\Phi, \Psi)$. -/
@[expose] def ExtZeroOne (Φ : TModule F K θ d) (Ψ : TModule F K θ e) : Type (max u v) :=
  derZeroSubmodule Φ Ψ ⧸ derZeroInSubmodule Φ Ψ

namespace ExtZeroOne

variable {Φ : TModule F K θ d} {Ψ : TModule F K θ e}

instance : AddCommGroup (ExtZeroOne Φ Ψ) :=
  inferInstanceAs (AddCommGroup (derZeroSubmodule Φ Ψ ⧸ derZeroInSubmodule Φ Ψ))

instance : Module F (ExtZeroOne Φ Ψ) :=
  inferInstanceAs (Module F (derZeroSubmodule Φ Ψ ⧸ derZeroInSubmodule Φ Ψ))

/-- Quotient projection $\mathrm{Der}_0(\Phi, \Psi) \to \mathrm{Ext}^1_{0,\tau}(\Phi, \Psi)$. -/
@[expose] def mk (δ : derZeroSubmodule Φ Ψ) : ExtZeroOne Φ Ψ :=
  Submodule.Quotient.mk δ

theorem mk_eq_mk_iff {δ₁ δ₂ : derZeroSubmodule Φ Ψ} :
    mk δ₁ = mk δ₂ ↔ δ₁.val - δ₂.val ∈ derInSubmodule Φ Ψ := by
  change Submodule.Quotient.mk δ₁ = Submodule.Quotient.mk δ₂ ↔ _
  rw [Submodule.Quotient.eq]
  rfl

@[simp] theorem mk_zero : mk (0 : derZeroSubmodule Φ Ψ) = 0 := by rfl

@[simp] theorem mk_add (δ₁ δ₂ : derZeroSubmodule Φ Ψ) : mk (δ₁ + δ₂) = mk δ₁ + mk δ₂ := by rfl

@[simp] theorem mk_neg (δ : derZeroSubmodule Φ Ψ) : mk (-δ) = -mk δ := by rfl

@[simp] theorem mk_sub (δ₁ δ₂ : derZeroSubmodule Φ Ψ) : mk (δ₁ - δ₂) = mk δ₁ - mk δ₂ := by rfl

@[simp] theorem mk_smul (c : F) (δ : derZeroSubmodule Φ Ψ) : mk (c • δ) = c • mk δ := by rfl

@[elab_as_elim]
theorem induction_on {motive : ExtZeroOne Φ Ψ → Prop} (x : ExtZeroOne Φ Ψ)
    (h : ∀ δ : derZeroSubmodule Φ Ψ, motive (mk δ)) : motive x := by
  induction x using Submodule.Quotient.induction_on with | H δ => exact h δ

theorem smulPoly_mem_derZeroSubmodule (a : Polynomial F) {δ : Biderivation Φ Ψ}
    (hδ : δ ∈ derZeroSubmodule Φ Ψ) :
    δ.smulPoly a ∈ derZeroSubmodule Φ Ψ := by
  rw [mem_derZeroSubmodule_iff, Biderivation.smulPoly_apply]
  have hm :
      (Ψ.eval a * δ Polynomial.X).map (diffConstAlgHom F K) =
        (Ψ.eval a).map (diffConstAlgHom F K) * (δ Polynomial.X).map (diffConstAlgHom F K) := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hm, hδ, Matrix.mul_zero]

instance : Module (Polynomial F) (ExtZeroOne Φ Ψ) where
  smul a := Submodule.mapQ (derZeroInSubmodule Φ Ψ) (derZeroInSubmodule Φ Ψ)
    ({ toFun := fun δ ↦ ⟨δ.val.smulPoly a, smulPoly_mem_derZeroSubmodule a δ.property⟩
       map_add' := fun δ₁ δ₂ ↦ Subtype.ext (Biderivation.ext_atX (by
         simp [Biderivation.smulPoly_apply, Matrix.mul_add]))
       map_smul' := fun c δ ↦ Subtype.ext (Biderivation.ext_atX (by
         simp [Biderivation.smulPoly_apply, Matrix.mul_smul])) } :
      derZeroSubmodule Φ Ψ →ₗ[F] derZeroSubmodule Φ Ψ)
    (fun δ hδ ↦ by
      change ⟨δ.val.smulPoly a, _⟩ ∈ derZeroInSubmodule Φ Ψ
      exact δ.val.smulPoly_mem_derInSubmodule a hδ)
  one_smul x := induction_on x fun δ ↦ by
    change mk ⟨δ.val.smulPoly 1, _⟩ = mk δ
    exact congrArg mk (Subtype.ext (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply])))
  mul_smul a b x := induction_on x fun δ ↦ by
    change mk ⟨δ.val.smulPoly (a * b), _⟩ = mk ⟨(δ.val.smulPoly b).smulPoly a, _⟩
    exact congrArg mk (Subtype.ext (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, map_mul, Matrix.mul_assoc])))
  smul_zero a := by
    change mk ⟨(0 : Biderivation Φ Ψ).smulPoly a, _⟩ = mk 0
    exact congrArg mk (Subtype.ext (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply])))
  smul_add a x y := induction_on x fun δ₁ ↦ induction_on y fun δ₂ ↦ by
    change mk ⟨(δ₁.val + δ₂.val).smulPoly a, _⟩ = mk _ + mk _
    rw [← mk_add]
    exact congrArg mk (Subtype.ext (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, Matrix.mul_add])))
  add_smul a b x := induction_on x fun δ ↦ by
    change mk ⟨δ.val.smulPoly (a + b), _⟩ = mk _ + mk _
    rw [← mk_add]
    exact congrArg mk (Subtype.ext (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, map_add, Matrix.add_mul])))
  zero_smul x := induction_on x fun δ ↦ by
    change mk ⟨δ.val.smulPoly 0, _⟩ = mk 0
    exact congrArg mk (Subtype.ext (Biderivation.ext_atX (by simp [Biderivation.smulPoly_apply])))

@[simp]
theorem smul_mk (a : Polynomial F) (δ : derZeroSubmodule Φ Ψ) :
    a • mk δ = mk ⟨δ.val.smulPoly a, smulPoly_mem_derZeroSubmodule a δ.property⟩ := by rfl

end ExtZeroOne

/-- Functorial pushforward on $\mathrm{Ext}^1_\tau(\Phi_L, C_L)$ along a $K$-algebra homomorphism
$g : L_1 \to_K L_2$ of fields. -/
def ExtOne.mapFieldHom (Φ : TModule F K θ d) {L₁ L₂ : Type v} [Field L₁] [Algebra F L₁]
    [Algebra K L₁] [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂] [Algebra K L₂]
    [IsScalarTower F K L₂] (g : L₁ →ₐ[K] L₂) :
    ExtOne (Φ.baseChange (Algebra.algHom F K L₁))
      (carlitzTModule F L₁ ((Algebra.algHom F K L₁) θ)).toTModule →ₗ[F]
    ExtOne (Φ.baseChange (Algebra.algHom F K L₂))
      (carlitzTModule F L₂ ((Algebra.algHom F K L₂) θ)).toTModule :=
  Submodule.mapQ _ _
    ({ toFun := fun δ ↦ Biderivation.ofMatrix ((δ Polynomial.X).map
         (baseChangeAlgHom F L₁ (g.restrictScalars F)))
       map_add' := fun δ₁ δ₂ ↦ Biderivation.ext_atX (by
         simp only [Biderivation.coe_add, Pi.add_apply, Biderivation.ofMatrix_X]
         ext i j; simp)
       map_smul' := fun c δ ↦ Biderivation.ext_atX (by
         simp only [Biderivation.coe_smul, Pi.smul_apply, Biderivation.ofMatrix_X]
         ext i j; simp) } :
      Biderivation _ _ →ₗ[F] Biderivation _ _)
    (fun δ hδ ↦ by
      rw [Submodule.mem_comap]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [mem_derInSubmodule_iff_atX] at hδ ⊢
      rcases hδ with ⟨U, hU⟩
      refine ⟨U.map (baseChangeAlgHom F L₁ (g.restrictScalars F)), ?_⟩
      rw [Biderivation.ofMatrix_X, hU]
      have hcomp : ∀ p : FrobeniusSkewPoly F K,
          baseChangeAlgHom F L₁ (g.restrictScalars F)
            (baseChangeAlgHom F K (Algebra.algHom F K L₁) p) =
            baseChangeAlgHom F K (Algebra.algHom F K L₂) p := fun p ↦ by
        refine TauCeti.OreExtension.ext fun n ↦ ?_
        simp only [coeff_baseChangeAlgHom, AlgHom.restrictScalars_apply]
        exact g.commutes (coeff p n)
      have hΦ : ((Φ.baseChange (Algebra.algHom F K L₁)).atT).map
          (baseChangeAlgHom F L₁ (g.restrictScalars F)) =
          (Φ.baseChange (Algebra.algHom F K L₂)).atT := by
        refine Matrix.ext fun i j ↦ ?_
        simp [hcomp]
      have hC : ((carlitzTModule F L₁ ((Algebra.algHom F K L₁) θ)).toTModule.atT).map
          (baseChangeAlgHom F L₁ (g.restrictScalars F)) =
          (carlitzTModule F L₂ ((Algebra.algHom F K L₂) θ)).toTModule.atT := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        simp only [DrinfeldModule.toTModule_atT, Matrix.of_apply, Matrix.map_apply,
          carlitzTModule_atT, map_add, baseChangeAlgHom_C, baseChangeAlgHom_X,
          AlgHom.restrictScalars_apply]
        rw [show g ((Algebra.algHom F K L₁) θ) = (Algebra.algHom F K L₂) θ from g.commutes θ]
      rw [← hΦ, ← hC]
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.sub_apply, Matrix.mul_apply, map_sum, map_mul])

@[simp]
theorem ExtOne.mapFieldHom_mk (Φ : TModule F K θ d) {L₁ L₂ : Type v} [Field L₁] [Algebra F L₁]
    [Algebra K L₁] [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂] [Algebra K L₂]
    [IsScalarTower F K L₂] (g : L₁ →ₐ[K] L₂)
    (δ : Biderivation (Φ.baseChange (Algebra.algHom F K L₁))
      (carlitzTModule F L₁ ((Algebra.algHom F K L₁) θ)).toTModule) :
    ExtOne.mapFieldHom Φ g (ExtOne.mk δ) =
      ExtOne.mk (Biderivation.ofMatrix ((δ Polynomial.X).map
        (baseChangeAlgHom F L₁ (g.restrictScalars F)))) := by rfl

/-- Base change of a $\mathrm{Der}_0$-biderivation into the Carlitz module along a $K$-algebra
homomorphism $g : L_1 \to_K L_2$ remains in $\mathrm{Der}_0$. -/
theorem ExtZeroOne.map_baseChange_mem_derZero (Φ : TModule F K θ d) {L₁ L₂ : Type v} [Field L₁]
    [Algebra F L₁] [Algebra K L₁] [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂]
    [Algebra K L₂] [IsScalarTower F K L₂] (g : L₁ →ₐ[K] L₂)
    (δ : derZeroSubmodule (Φ.baseChange (Algebra.algHom F K L₁))
      (carlitzTModule F L₁ ((Algebra.algHom F K L₁) θ)).toTModule) :
    Biderivation.ofMatrix ((δ.val Polynomial.X).map (baseChangeAlgHom F L₁ (g.restrictScalars F))) ∈
      derZeroSubmodule (Φ.baseChange (Algebra.algHom F K L₂))
        (carlitzTModule F L₂ ((Algebra.algHom F K L₂) θ)).toTModule := by
  rw [mem_derZeroSubmodule_iff, Biderivation.ofMatrix_X]
  ext i j
  have hij := congrArg (fun M : Matrix _ _ L₁ ↦ M i j) δ.property
  simp only [Matrix.map_apply, Matrix.zero_apply] at hij
  simp [diffConstAlgHom_baseChange, hij]

/-- Functorial pushforward on $\mathrm{Ext}^1_{0,\tau}(\Phi_L, C_L)$ along a $K$-algebra
homomorphism $g : L_1 \to_K L_2$ of fields. -/
def ExtZeroOne.mapFieldHom (Φ : TModule F K θ d) {L₁ L₂ : Type v} [Field L₁] [Algebra F L₁]
    [Algebra K L₁] [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂] [Algebra K L₂]
    [IsScalarTower F K L₂] (g : L₁ →ₐ[K] L₂) :
    ExtZeroOne (Φ.baseChange (Algebra.algHom F K L₁))
      (carlitzTModule F L₁ ((Algebra.algHom F K L₁) θ)).toTModule →ₗ[F]
    ExtZeroOne (Φ.baseChange (Algebra.algHom F K L₂))
      (carlitzTModule F L₂ ((Algebra.algHom F K L₂) θ)).toTModule :=
  Submodule.mapQ _ _
    ({ toFun := fun δ ↦ ⟨Biderivation.ofMatrix ((δ.val Polynomial.X).map
         (baseChangeAlgHom F L₁ (g.restrictScalars F))),
         ExtZeroOne.map_baseChange_mem_derZero Φ g δ⟩
       map_add' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by
         simp only [Submodule.coe_add, Biderivation.coe_add, Pi.add_apply, Biderivation.ofMatrix_X]
         ext i j; simp))
       map_smul' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by
         simp only [SetLike.val_smul, Biderivation.coe_smul, Pi.smul_apply, Biderivation.ofMatrix_X]
         ext i j; simp)) } :
      derZeroSubmodule _ _ →ₗ[F] derZeroSubmodule _ _)
    (fun δ hδ ↦ by
      rw [Submodule.mem_comap]
      change Biderivation.ofMatrix _ ∈ derInSubmodule _ _
      have hδ' : δ.val ∈ derInSubmodule _ _ := hδ
      have hmk : ExtOne.mk δ.val = 0 := by
        rw [← ExtOne.mk_zero, ExtOne.mk_eq_mk_iff, sub_zero]; exact hδ'
      have hmap := congrArg (ExtOne.mapFieldHom Φ g) hmk
      rw [ExtOne.mapFieldHom_mk, map_zero, ← ExtOne.mk_zero, ExtOne.mk_eq_mk_iff, sub_zero] at hmap
      exact hmap)

@[simp]
theorem ExtZeroOne.mapFieldHom_mk (Φ : TModule F K θ d) {L₁ L₂ : Type v} [Field L₁]
    [Algebra F L₁] [Algebra K L₁] [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂]
    [Algebra K L₂] [IsScalarTower F K L₂] (g : L₁ →ₐ[K] L₂)
    (δ : derZeroSubmodule (Φ.baseChange (Algebra.algHom F K L₁))
      (carlitzTModule F L₁ ((Algebra.algHom F K L₁) θ)).toTModule) :
    ExtZeroOne.mapFieldHom Φ g (ExtZeroOne.mk δ) =
      ExtZeroOne.mk ⟨Biderivation.ofMatrix ((δ.val Polynomial.X).map
        (baseChangeAlgHom F L₁ (g.restrictScalars F))),
        ExtZeroOne.map_baseChange_mem_derZero Φ g δ⟩ := by
  rfl

/-- Representation of the dual $F[X]$-module functor $\mathrm{Ext}^1_{0,\tau}(\Phi, C)$ by an
Anderson $t$-module $\Phi^\vee$ of dimension $m$ over $K$: a coherent natural family of
$F[X]$-equivariant additive isomorphisms $\Phi^\vee(L) \simeq \mathrm{Ext}^1_{0,\tau}(\Phi_L, C_L)$
over all field extensions $L$ of $K$. -/
def RepresentsDual (Φ : TModule F K θ d) {m : ℕ} (Φdual : TModule F K θ m) : Prop :=
  ∃ e : ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L],
      (Fin m → L) ≃+ ExtZeroOne (Φ.baseChange (Algebra.algHom F K L))
        (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule,
    (∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
      (a : Polynomial F) (v : Fin m → L),
      e L (Φdual.pointAction L a v) = a • e L v) ∧
    (∀ (L₁ L₂ : Type v) [Field L₁] [Algebra F L₁] [Algebra K L₁] [IsScalarTower F K L₁]
      [Field L₂] [Algebra F L₂] [Algebra K L₂] [IsScalarTower F K L₂]
      (g : L₁ →ₐ[K] L₂) (v : Fin m → L₁),
      e L₂ (g ∘ v) = ExtZeroOne.mapFieldHom Φ g (e L₁ v))

theorem representsDual_iff (Φ : TModule F K θ d) {m : ℕ} (Φdual : TModule F K θ m) :
    RepresentsDual Φ Φdual ↔
      ∃ e : ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L],
          (Fin m → L) ≃+ ExtZeroOne (Φ.baseChange (Algebra.algHom F K L))
            (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule,
        (∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
          (a : Polynomial F) (v : Fin m → L),
          e L (Φdual.pointAction L a v) = a • e L v) ∧
        (∀ (L₁ L₂ : Type v) [Field L₁] [Algebra F L₁] [Algebra K L₁] [IsScalarTower F K L₁]
          [Field L₂] [Algebra F L₂] [Algebra K L₂] [IsScalarTower F K L₂]
          (g : L₁ →ₐ[K] L₂) (v : Fin m → L₁),
          e L₂ (g ∘ v) = ExtZeroOne.mapFieldHom Φ g (e L₁ v)) :=
  Iff.rfl

/-- Representation of the full extension functor $\mathrm{Ext}^1_{\tau}(\Phi, C)$ by an
Anderson $t$-module $E$ of dimension $m$ over $K$: a coherent natural family of
$F[X]$-equivariant additive isomorphisms $E(L) \simeq \mathrm{Ext}^1_\tau(\Phi_L, C_L)$
over all field extensions $L$ of $K$. -/
def RepresentsExtOne (Φ : TModule F K θ d) {m : ℕ} (E : TModule F K θ m) : Prop :=
  ∃ e : ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L],
      (Fin m → L) ≃+ ExtOne (Φ.baseChange (Algebra.algHom F K L))
        (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule,
    (∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
      (a : Polynomial F) (v : Fin m → L),
      e L (E.pointAction L a v) = a • e L v) ∧
    (∀ (L₁ L₂ : Type v) [Field L₁] [Algebra F L₁] [Algebra K L₁] [IsScalarTower F K L₁]
      [Field L₂] [Algebra F L₂] [Algebra K L₂] [IsScalarTower F K L₂]
      (g : L₁ →ₐ[K] L₂) (v : Fin m → L₁),
      e L₂ (g ∘ v) = ExtOne.mapFieldHom Φ g (e L₁ v))

theorem representsExtOne_iff (Φ : TModule F K θ d) {m : ℕ} (E : TModule F K θ m) :
    RepresentsExtOne Φ E ↔
      ∃ e : ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L],
          (Fin m → L) ≃+ ExtOne (Φ.baseChange (Algebra.algHom F K L))
            (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule,
        (∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
          (a : Polynomial F) (v : Fin m → L),
          e L (E.pointAction L a v) = a • e L v) ∧
        (∀ (L₁ L₂ : Type v) [Field L₁] [Algebra F L₁] [Algebra K L₁] [IsScalarTower F K L₁]
          [Field L₂] [Algebra F L₂] [Algebra K L₂] [IsScalarTower F K L₂]
          (g : L₁ →ₐ[K] L₂) (v : Fin m → L₁),
          e L₂ (g ∘ v) = ExtOne.mapFieldHom Φ g (e L₁ v)) :=
  Iff.rfl

private lemma evalLinearHom_map_fieldHom {L₁ L₂ : Type v} [Field L₁] [Algebra F L₁]
    [Algebra K L₁] [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂] [Algebra K L₂]
    [IsScalarTower F K L₂] (g : L₁ →ₐ[K] L₂) (p : FrobeniusSkewPoly F K) (x : L₁) :
    evalLinearHom F K L₂ p (g x) = g (evalLinearHom F K L₁ p x) := by
  have hXpow : ∀ m : ℕ, evalLinearHom F K L₂ (X ^ m) (g x) =
      g (evalLinearHom F K L₁ (X ^ m) x) := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        evalLinearHom_X, evalLinearHom_X, ihk, ← map_pow]
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ih]
    congr 1
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      evalLinearHom_C, evalLinearHom_C, map_mul, g.commutes, hXpow n]

private def equivPoints {d₁ d₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    (P : TModule.Equiv Φ₁ Φ₂) (L : Type v) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] : (Fin d₁ → L) ≃+ (Fin d₂ → L) where
  toFun := P.toHom.apply L
  invFun := P.invHom.apply L
  left_inv v := by
    rw [TModule.Hom.apply_apply, TModule.Hom.apply_apply, ← TModule.matrixApply_mul,
      P.left_inv, TModule.matrixApply_one]
  right_inv v := by
    rw [TModule.Hom.apply_apply, TModule.Hom.apply_apply, ← TModule.matrixApply_mul,
      P.right_inv, TModule.matrixApply_one]
  map_add' := map_add _

private def extOnePullbackEquiv {d₁ d₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    (Q : TModule.Equiv Φ₁ Φ₂) (L : Type v) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] :
    ExtOne (Φ₂.baseChange (Algebra.algHom F K L))
      (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule ≃+
    ExtOne (Φ₁.baseChange (Algebra.algHom F K L))
      (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule :=
  let QL := (Q.baseChange (Algebra.algHom F K L))
  let CL := (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule
  let fwd : ExtOne (Φ₂.baseChange (Algebra.algHom F K L)) CL →ₗ[F]
      ExtOne (Φ₁.baseChange (Algebra.algHom F K L)) CL :=
    Submodule.mapQ _ _
      ({ toFun := fun δ ↦ Biderivation.ofMatrix (δ Polynomial.X * QL.toHom.mat)
         map_add' := fun _ _ ↦ Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.add_mul])
         map_smul' := fun _ _ ↦ Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.smul_mul]) } :
        Biderivation _ _ →ₗ[F] Biderivation _ _)
      (fun δ hδ ↦ by
        rw [Submodule.mem_comap]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [mem_derInSubmodule_iff_atX] at hδ ⊢
        rcases hδ with ⟨U, hU⟩
        refine ⟨U * QL.toHom.mat, ?_⟩
        rw [Biderivation.ofMatrix_X, hU, Matrix.sub_mul, Matrix.mul_assoc, ← QL.toHom.comm,
          ← Matrix.mul_assoc, Matrix.mul_assoc CL.atT])
  let bwd : ExtOne (Φ₁.baseChange (Algebra.algHom F K L)) CL →ₗ[F]
      ExtOne (Φ₂.baseChange (Algebra.algHom F K L)) CL :=
    Submodule.mapQ _ _
      ({ toFun := fun δ ↦ Biderivation.ofMatrix (δ Polynomial.X * QL.invHom.mat)
         map_add' := fun _ _ ↦ Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.add_mul])
         map_smul' := fun _ _ ↦ Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.smul_mul]) } :
        Biderivation _ _ →ₗ[F] Biderivation _ _)
      (fun δ hδ ↦ by
        rw [Submodule.mem_comap]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [mem_derInSubmodule_iff_atX] at hδ ⊢
        rcases hδ with ⟨U, hU⟩
        refine ⟨U * QL.invHom.mat, ?_⟩
        rw [Biderivation.ofMatrix_X, hU, Matrix.sub_mul, Matrix.mul_assoc, ← QL.invHom.comm,
          ← Matrix.mul_assoc, Matrix.mul_assoc CL.atT])
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ ExtOne.induction_on x fun δ ↦
      congrArg ExtOne.mk (Biderivation.ext_atX (by
        simp [Biderivation.ofMatrix_X, Matrix.mul_assoc, QL.right_inv]))
    right_inv := fun x ↦ ExtOne.induction_on x fun δ ↦
      congrArg ExtOne.mk (Biderivation.ext_atX (by
        simp [Biderivation.ofMatrix_X, Matrix.mul_assoc, QL.left_inv]))
    map_add' := map_add fwd }

private def extZeroOnePullbackEquiv {d₁ d₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    (Q : TModule.Equiv Φ₁ Φ₂) (L : Type v) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] :
    ExtZeroOne (Φ₂.baseChange (Algebra.algHom F K L))
      (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule ≃+
    ExtZeroOne (Φ₁.baseChange (Algebra.algHom F K L))
      (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule :=
  let QL := (Q.baseChange (Algebra.algHom F K L))
  let CL := (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule
  have hzero : ∀ {m₁ m₂ : ℕ} {A : TModule F L ((Algebra.algHom F K L) θ) m₁}
      {B : TModule F L ((Algebra.algHom F K L) θ) m₂}
      (M : Matrix (Fin m₂) (Fin m₁) (FrobeniusSkewPoly F L))
      (δ : derZeroSubmodule B CL),
      Biderivation.ofMatrix (δ.val Polynomial.X * M) ∈ derZeroSubmodule A CL := by
    intro m₁ m₂ A B M δ
    rw [mem_derZeroSubmodule_iff, Biderivation.ofMatrix_X]
    have hm : (δ.val Polynomial.X * M).map (diffConstAlgHom F L) =
        (δ.val Polynomial.X).map (diffConstAlgHom F L) * M.map (diffConstAlgHom F L) := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hm, δ.property, Matrix.zero_mul]
  let fwd : ExtZeroOne (Φ₂.baseChange (Algebra.algHom F K L)) CL →ₗ[F]
      ExtZeroOne (Φ₁.baseChange (Algebra.algHom F K L)) CL :=
    Submodule.mapQ _ _
      ({ toFun := fun δ ↦ ⟨Biderivation.ofMatrix (δ.val Polynomial.X * QL.toHom.mat),
           hzero QL.toHom.mat δ⟩
         map_add' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.add_mul]))
         map_smul' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.smul_mul])) } :
        derZeroSubmodule _ _ →ₗ[F] derZeroSubmodule _ _)
      (fun δ hδ ↦ by
        rw [Submodule.mem_comap]
        change Biderivation.ofMatrix _ ∈ derInSubmodule _ _
        have hδ' : δ.val ∈ derInSubmodule _ _ := hδ
        rw [mem_derInSubmodule_iff_atX] at hδ' ⊢
        rcases hδ' with ⟨U, hU⟩
        refine ⟨U * QL.toHom.mat, ?_⟩
        rw [Biderivation.ofMatrix_X, hU, Matrix.sub_mul, Matrix.mul_assoc, ← QL.toHom.comm,
          ← Matrix.mul_assoc, Matrix.mul_assoc CL.atT])
  let bwd : ExtZeroOne (Φ₁.baseChange (Algebra.algHom F K L)) CL →ₗ[F]
      ExtZeroOne (Φ₂.baseChange (Algebra.algHom F K L)) CL :=
    Submodule.mapQ _ _
      ({ toFun := fun δ ↦ ⟨Biderivation.ofMatrix (δ.val Polynomial.X * QL.invHom.mat),
           hzero QL.invHom.mat δ⟩
         map_add' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.add_mul]))
         map_smul' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by
           simp [Biderivation.ofMatrix_X, Matrix.smul_mul])) } :
        derZeroSubmodule _ _ →ₗ[F] derZeroSubmodule _ _)
      (fun δ hδ ↦ by
        rw [Submodule.mem_comap]
        change Biderivation.ofMatrix _ ∈ derInSubmodule _ _
        have hδ' : δ.val ∈ derInSubmodule _ _ := hδ
        rw [mem_derInSubmodule_iff_atX] at hδ' ⊢
        rcases hδ' with ⟨U, hU⟩
        refine ⟨U * QL.invHom.mat, ?_⟩
        rw [Biderivation.ofMatrix_X, hU, Matrix.sub_mul, Matrix.mul_assoc, ← QL.invHom.comm,
          ← Matrix.mul_assoc, Matrix.mul_assoc CL.atT])
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ ExtZeroOne.induction_on x fun δ ↦
      congrArg ExtZeroOne.mk (Subtype.ext (Biderivation.ext_atX (by
        simp [Biderivation.ofMatrix_X, Matrix.mul_assoc, QL.right_inv])))
    right_inv := fun x ↦ ExtZeroOne.induction_on x fun δ ↦
      congrArg ExtZeroOne.mk (Subtype.ext (Biderivation.ext_atX (by
        simp [Biderivation.ofMatrix_X, Matrix.mul_assoc, QL.left_inv])))
    map_add' := map_add fwd }

/-- Invariance of `RepresentsDual` under $t$-module isomorphisms on both arguments. -/
theorem RepresentsDual.ofEquiv {d₁ d₂ m₁ m₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    {M₁ : TModule F K θ m₁} {M₂ : TModule F K θ m₂}
    (Q : TModule.Equiv Φ₁ Φ₂) (P : TModule.Equiv M₁ M₂)
    (h : RepresentsDual Φ₂ M₂) : RepresentsDual Φ₁ M₁ := by
  rcases h with ⟨e, he_act, he_nat⟩
  refine ⟨fun L _ _ _ _ ↦ (equivPoints P L).trans ((e L).trans (extZeroOnePullbackEquiv Q L)),
    fun L _ _ _ _ a v ↦ ?_, fun L₁ L₂ _ _ _ _ _ _ _ _ g v ↦ ?_⟩
  · dsimp only [AddEquiv.trans_apply]
    have hP : equivPoints P L (M₁.pointAction L a v) = M₂.pointAction L a (equivPoints P L v) :=
      P.toHom.apply_pointAction L a v
    rw [hP, he_act L a]
    generalize e L (equivPoints P L v) = y
    refine ExtZeroOne.induction_on y fun δ ↦ ?_
    change ExtZeroOne.mk _ = ExtZeroOne.mk _
    exact congrArg ExtZeroOne.mk (Subtype.ext (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, Biderivation.ofMatrix_X, Matrix.mul_assoc])))
  · dsimp only [AddEquiv.trans_apply]
    have hP_nat : equivPoints P L₂ (g ∘ v) = g ∘ (equivPoints P L₁ v) := by
      ext i
      simp [equivPoints, TModule.Hom.apply_apply, TModule.matrixApply_apply, map_sum,
        evalLinearHom_map_fieldHom]
    rw [hP_nat, he_nat L₁ L₂ g]
    generalize e L₁ (equivPoints P L₁ v) = y
    refine ExtZeroOne.induction_on y fun δ ↦ ?_
    change ExtZeroOne.mk _ = ExtZeroOne.mk _
    refine congrArg ExtZeroOne.mk (Subtype.ext (Biderivation.ext_atX ?_))
    have hcomp : ∀ p : FrobeniusSkewPoly F K,
        baseChangeAlgHom F L₁ (g.restrictScalars F)
          (baseChangeAlgHom F K (Algebra.algHom F K L₁) p) =
          baseChangeAlgHom F K (Algebra.algHom F K L₂) p := fun p ↦ by
      refine TauCeti.OreExtension.ext fun n ↦ ?_
      simp only [coeff_baseChangeAlgHom, AlgHom.restrictScalars_apply]
      exact g.commutes (coeff p n)
    refine Matrix.ext fun i j ↦ ?_
    simp [Biderivation.ofMatrix_X, Matrix.mul_apply, hcomp]

/-- Invariance of `RepresentsExtOne` under $t$-module isomorphisms on both arguments. -/
theorem RepresentsExtOne.ofEquiv {d₁ d₂ m₁ m₂ : ℕ} {Φ₁ : TModule F K θ d₁}
    {Φ₂ : TModule F K θ d₂} {E₁ : TModule F K θ m₁} {E₂ : TModule F K θ m₂}
    (Q : TModule.Equiv Φ₁ Φ₂) (P : TModule.Equiv E₁ E₂)
    (h : RepresentsExtOne Φ₂ E₂) : RepresentsExtOne Φ₁ E₁ := by
  rcases h with ⟨e, he_act, he_nat⟩
  refine ⟨fun L _ _ _ _ ↦ (equivPoints P L).trans ((e L).trans (extOnePullbackEquiv Q L)),
    fun L _ _ _ _ a v ↦ ?_, fun L₁ L₂ _ _ _ _ _ _ _ _ g v ↦ ?_⟩
  · dsimp only [AddEquiv.trans_apply]
    have hP : equivPoints P L (E₁.pointAction L a v) = E₂.pointAction L a (equivPoints P L v) :=
      P.toHom.apply_pointAction L a v
    rw [hP, he_act L a]
    generalize e L (equivPoints P L v) = y
    refine ExtOne.induction_on y fun δ ↦ ?_
    change ExtOne.mk _ = ExtOne.mk _
    exact congrArg ExtOne.mk (Biderivation.ext_atX (by
      simp [Biderivation.smulPoly_apply, Biderivation.ofMatrix_X, Matrix.mul_assoc]))
  · dsimp only [AddEquiv.trans_apply]
    have hP_nat : equivPoints P L₂ (g ∘ v) = g ∘ (equivPoints P L₁ v) := by
      ext i
      simp [equivPoints, TModule.Hom.apply_apply, TModule.matrixApply_apply, map_sum,
        evalLinearHom_map_fieldHom]
    rw [hP_nat, he_nat L₁ L₂ g]
    generalize e L₁ (equivPoints P L₁ v) = y
    refine ExtOne.induction_on y fun δ ↦ ?_
    change ExtOne.mk _ = ExtOne.mk _
    refine congrArg ExtOne.mk (Biderivation.ext_atX ?_)
    have hcomp : ∀ p : FrobeniusSkewPoly F K,
        baseChangeAlgHom F L₁ (g.restrictScalars F)
          (baseChangeAlgHom F K (Algebra.algHom F K L₁) p) =
          baseChangeAlgHom F K (Algebra.algHom F K L₂) p := fun p ↦ by
      refine TauCeti.OreExtension.ext fun n ↦ ?_
      simp only [coeff_baseChangeAlgHom, AlgHom.restrictScalars_apply]
      exact g.commutes (coeff p n)
    refine Matrix.ext fun i j ↦ ?_
    simp [Biderivation.ofMatrix_X, Matrix.mul_apply, hcomp]

end Biderivations

end DrinfeldModular

end

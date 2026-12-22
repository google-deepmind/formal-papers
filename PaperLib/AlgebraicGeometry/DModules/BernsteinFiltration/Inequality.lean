module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Basic
public import Mathlib.Algebra.Field.ZMod

import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded

/-!
# Bernstein Module Filtrations, Joseph's Lemma, and Bernstein's Inequality

This module defines Bernstein module filtrations `WeylAlgebra.IsBernsteinFiltration` on left
`WeylAlgebra k σ`-modules (and their equivalence with `IsModuleFiltration`), proves Joseph's
injectivity lemma (`WeylAlgebra.josephMap_injective`) and Bernstein's polynomial growth exponent
inequality (`WeylAlgebra.bernstein_inequality_growth`) in characteristic zero, and constructs the
positive-characteristic counterexample `WeylAlgebra.CharPTruncatedPoly` over `ZMod p`.

## Main declarations

- `WeylAlgebra.prevMod`, `WeylAlgebra.IsBernsteinFiltration`,
  `WeylAlgebra.isBernsteinFiltration_iff_isModuleFiltration`,
  `WeylAlgebra.IsBernsteinFiltration.of_generators`,
  `WeylAlgebra.not_isBernsteinFiltration_const_one`: module filtrations compatible with the
  multivariate Bernstein filtration and a `[Nontrivial k]` negative witness.
- `WeylAlgebra.josephMap`, `WeylAlgebra.josephMap_injective`,
  `WeylAlgebra.choose_le_finrank_mul_finrank`, `WeylAlgebra.choose_le_finrank_sq`,
  `WeylAlgebra.pow_le_factorial_mul_choose`, `WeylAlgebra.bernstein_inequality_growth`:
  Joseph's injectivity lemma and Bernstein's growth exponent inequality.
- `WeylAlgebra.CharPTruncatedPoly`, `WeylAlgebra.charPTruncatedMulX`,
  `WeylAlgebra.charPTruncatedDeriv`, `WeylAlgebra.isWeylPair_charPTruncated`,
  `WeylAlgebra.charPTruncatedEndAlgHom`, `WeylAlgebra.finrank_charPTruncatedPoly`,
  `WeylAlgebra.charP_counterexample_bernstein_inequality`: positive-characteristic failure of
  Bernstein's inequality over `ZMod p`.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

section ModuleFiltrationDefs

variable (k σ : Type*) [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]
  [Module (WeylAlgebra k σ) M]

/-- Preceding filtration step `prevMod k Γ n` for a `k`-submodule filtration
`Γ : ℕ → Submodule k M`, with `prevMod k Γ 0 = ⊥` and `prevMod k Γ (n + 1) = Γ n`. -/
def prevMod (Γ : ℕ → Submodule k M) : ℕ → Submodule k M
  | 0 => ⊥
  | n + 1 => Γ n

/-- Definitional expansion of `WeylAlgebra.prevMod`. -/
theorem prevMod_def (Γ : ℕ → Submodule k M) (n : ℕ) :
    prevMod k Γ n = match n with | 0 => ⊥ | n + 1 => Γ n := by rfl

/-- The preceding filtration step `prevMod k Γ` at degree `0` is `⊥`. -/
@[simp, grind =]
theorem prevMod_zero (Γ : ℕ → Submodule k M) : prevMod k Γ 0 = ⊥ := by rfl

/-- The preceding filtration step `prevMod k Γ` at degree `n + 1` is `Γ n`. -/
@[simp, grind =]
theorem prevMod_succ (Γ : ℕ → Submodule k M) (n : ℕ) :
    prevMod k Γ (n + 1) = Γ n := by rfl

/-- `Γ : ℕ → Submodule k M` is an increasing `bernsteinFiltration k σ`-module filtration on `M` if
`Γ` is monotone and `a • m ∈ Γ (p + q)` whenever `a ∈ bernsteinFiltration k σ p` and `m ∈ Γ q`. -/
def IsBernsteinFiltration (Γ : ℕ → Submodule k M) : Prop :=
  Monotone Γ ∧ ∀ ⦃p q : ℕ⦄ ⦃a : WeylAlgebra k σ⦄, a ∈ bernsteinFiltration k σ p →
    ∀ ⦃m : M⦄, m ∈ Γ q → a • m ∈ Γ (p + q)

/-- Definitional expansion of `WeylAlgebra.IsBernsteinFiltration`. -/
theorem isBernsteinFiltration_def (Γ : ℕ → Submodule k M) :
    IsBernsteinFiltration k σ Γ =
      (Monotone Γ ∧ ∀ ⦃p q : ℕ⦄ ⦃a : WeylAlgebra k σ⦄, a ∈ bernsteinFiltration k σ p →
        ∀ ⦃m : M⦄, m ∈ Γ q → a • m ∈ Γ (p + q)) := by rfl

/-- Characterization of `WeylAlgebra.IsBernsteinFiltration` as monotonicity plus graded
scalar-action compatibility. -/
@[grind =]
theorem isBernsteinFiltration_iff (Γ : ℕ → Submodule k M) :
    IsBernsteinFiltration k σ Γ ↔
      Monotone Γ ∧ ∀ ⦃p q : ℕ⦄ ⦃a : WeylAlgebra k σ⦄, a ∈ bernsteinFiltration k σ p →
        ∀ ⦃m : M⦄, m ∈ Γ q → a • m ∈ Γ (p + q) := Iff.rfl

variable {k σ}

/-- Monotonicity of `Γ` from `IsBernsteinFiltration k σ Γ`. -/
theorem IsBernsteinFiltration.mono {Γ : ℕ → Submodule k M} (hΓ : IsBernsteinFiltration k σ Γ) :
    Monotone Γ := hΓ.1

/-- Graded scalar-action compatibility from `IsBernsteinFiltration k σ Γ`. -/
theorem IsBernsteinFiltration.smul_mem {Γ : ℕ → Submodule k M} (hΓ : IsBernsteinFiltration k σ Γ)
    {p q : ℕ} {a : WeylAlgebra k σ} (ha : a ∈ bernsteinFiltration k σ p) {m : M} (hm : m ∈ Γ q) :
    a • m ∈ Γ (p + q) := hΓ.2 ha hm

/-- `IsBernsteinFiltration k σ Γ` is equivalent to Mathlib's
`IsModuleFiltration (bernsteinFiltration k σ) (prev _) Γ (prevMod k Γ)`. -/
theorem isBernsteinFiltration_iff_isModuleFiltration (Γ : ℕ → Submodule k M) :
    IsBernsteinFiltration k σ Γ ↔
      IsModuleFiltration (bernsteinFiltration k σ)
        (Algebra.Filtration.prev (bernsteinFiltration k σ)) Γ (prevMod k Γ) :=
  ⟨fun hΓ ↦
    { mono := hΓ.mono
      is_le := fun {_ j} hij ↦ by
        cases j with | zero => omega | succ j => exact hΓ.mono (Nat.le_of_lt_succ hij)
      is_sup := fun _ j hB ↦ by
        cases j with | zero => exact bot_le | succ j => exact hB j (Nat.lt_succ_self j)
      smul_mem := fun {_ _ _ _} ha hm ↦ hΓ.smul_mem ha hm },
    fun hmod ↦ ⟨hmod.mono, fun _ _ _ ha _ hm ↦ SetLike.GradedSMul.smul_mem ha hm⟩⟩

/-- Constructor for `IsBernsteinFiltration` from generator action on step `1`: when
`[IsScalarTower k (WeylAlgebra k σ) M]`, monotonicity together with stability of `Γ q → Γ (q + 1)`
under all `X k i` and `D k i` yields `IsBernsteinFiltration k σ Γ`. -/
theorem IsBernsteinFiltration.of_generators [IsScalarTower k (WeylAlgebra k σ) M]
    {Γ : ℕ → Submodule k M} (hmono : Monotone Γ)
    (hX : ∀ (i : σ) (q : ℕ) ⦃m : M⦄, m ∈ Γ q → X k i • m ∈ Γ (q + 1))
    (hD : ∀ (i : σ) (q : ℕ) ⦃m : M⦄, m ∈ Γ q → D k i • m ∈ Γ (q + 1)) :
    IsBernsteinFiltration k σ Γ := by
  refine ⟨hmono, fun p q a ha m hm ↦ ?_⟩
  rw [bernsteinFiltration_eq_pow_generators] at ha; revert a q m
  induction p with
  | zero =>
    intro q a ha m hm; rw [pow_zero, Submodule.mem_one] at ha; rcases ha with ⟨r, rfl⟩
    rw [zero_add, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    exact (Γ q).smul_mem r hm
  | succ p ih =>
    intro q a ha m hm; rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha (C := fun u ↦ u • m ∈ Γ (p + 1 + q))
      (fun g hg b hb ↦ ?_) (fun _ _ hx hy ↦ by rw [add_smul]; exact add_mem hx hy)
    rw [mul_smul, show p + 1 + q = p + q + 1 by omega]
    have hbm : b • m ∈ Γ (p + q) := ih q b hb m hm
    rcases Submodule.mem_sup.mp hg with ⟨_, hg₁, g₂, hg₂, rfl⟩
    rcases Submodule.mem_one.mp hg₁ with ⟨r, rfl⟩
    rw [add_smul, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    refine add_mem (hmono (Nat.le_succ _) ((Γ (p + q)).smul_mem r hbm))
      (Submodule.span_induction (p := fun u _ ↦ u • (b • m) ∈ Γ (p + q + 1)) ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
        (fun c _ _ hu ↦ by rw [smul_assoc]; exact (Γ (p + q + 1)).smul_mem c hu) hg₂)
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hX i (p + q) hbm
    · exact hD i (p + q) hbm

end ModuleFiltrationDefs

/-- Over any nontrivial commutative ring `k`, the constant scalar-submodule filtration
`fun _ ↦ (1 : Submodule k (WeylAlgebra k (Fin 1)))` is not a Bernstein filtration, witnessing
non-vacuity of `IsBernsteinFiltration`. -/
theorem not_isBernsteinFiltration_const_one (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsBernsteinFiltration k (Fin 1)
      (fun _ : ℕ ↦ (1 : Submodule k (WeylAlgebra k (Fin 1)))) := by
  intro h
  have hmem : X k (0 : Fin 1) ∈ (1 : Submodule k (WeylAlgebra k (Fin 1))) := by
    have h1 := h.smul_mem (q := 0) (X_mem_bernsteinFiltration_one (k := k) (0 : Fin 1))
      (Submodule.one_le.mp le_rfl)
    simpa only [smul_eq_mul, mul_one] using h1
  rcases Submodule.mem_one.mp hmem with ⟨c, hc⟩
  have hev := congrArg (fun w ↦ toPolynomialEndAlgHom k (Fin 1) w (1 : MvPolynomial (Fin 1) k)) hc
  have hcoeff :=
    congrArg (fun q : MvPolynomial (Fin 1) k ↦ q.coeff (Finsupp.single (0 : Fin 1) 1)) hev
  simp [toPolynomialEndAlgHom_X, MvPolynomial.weylMulX_apply, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.coeff_one, MvPolynomial.coeff_X, eq_comm] at hcoeff

section BernsteinInequality

variable {K σ M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]

/-- Left scalar action map `μ_k : ℬ_k(K, σ) →ₗ[K] (Γ k →ₗ[K] Γ (2 * k))` in Joseph's lemma. -/
def josephMap {Γ : ℕ → Submodule K M} (hΓ : IsBernsteinFiltration K σ Γ) (k : ℕ) :
    bernsteinFiltration K σ k →ₗ[K] (Γ k →ₗ[K] Γ (2 * k)) where
  toFun P :=
    { toFun := fun m ↦
        ⟨P.val • m.val, by simpa only [two_mul] using hΓ.smul_mem P.property m.property⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (smul_add P.val m₁.val m₂.val)
      map_smul' := fun r m ↦ Subtype.ext (smul_comm P.val r m.val) }
  map_add' P₁ P₂ := LinearMap.ext fun m ↦ Subtype.ext (add_smul P₁.val P₂.val m.val)
  map_smul' r P := LinearMap.ext fun m ↦ Subtype.ext (smul_assoc r P.val m.val)

omit [CharZero K] in
/-- Underlying action of `josephMap hΓ k P` on `m : Γ k` in `M`. -/
@[simp, grind =]
theorem coe_josephMap_apply {Γ : ℕ → Submodule K M} (hΓ : IsBernsteinFiltration K σ Γ) (k : ℕ)
    (P : bernsteinFiltration K σ k) (m : Γ k) :
    (josephMap hΓ k P m : M) = P.val • m.val := by rfl

/-- **Joseph's injectivity lemma**: over any characteristic-zero field `K` and index type `σ`, if
`Γ` is a `bernsteinFiltration K σ`-module filtration on `M` with `Γ 0 ≠ ⊥`, then `josephMap hΓ k`
is injective for every `k : ℕ`. -/
theorem josephMap_injective {Γ : ℕ → Submodule K M} (hΓ : IsBernsteinFiltration K σ Γ)
    (hΓ0 : Γ 0 ≠ ⊥) (k : ℕ) : Function.Injective (josephMap hΓ k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  obtain ⟨m₀, hm₀, hm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΓ0
  induction k with
  | zero =>
    rintro ⟨P, hP⟩ hker
    rcases Submodule.mem_one.mp (bernsteinFiltration_zero (k := K) (σ := σ) ▸ hP) with ⟨c, rfl⟩
    have heval := congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨m₀, hm₀⟩)
    simp only [coe_josephMap_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul] at heval
    exact Subtype.ext (by simp [(smul_eq_zero.mp heval).resolve_right hm₀_ne])
  | succ k ih =>
    rintro ⟨P, hP⟩ hker
    have hann : ∀ m ∈ Γ (k + 1), P • m = 0 := fun m hm ↦
      congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨m, hm⟩)
    have hcomm_gen : ∀ g ∈ generators K σ, ⁅P, g⁆ = 0 := fun g hg ↦ by
      have hg1 : g ∈ bernsteinFiltration K σ 1 := by
        rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact X_mem_bernsteinFiltration_one i
        · exact D_mem_bernsteinFiltration_one i
      have hlie_mem : ⁅P, g⁆ ∈ bernsteinFiltration K σ k := by
        simpa using lie_mem_bernsteinFiltration_sub_two hP hg1
      refine congrArg Subtype.val (ih ⟨⁅P, g⁆, hlie_mem⟩ (LinearMap.mem_ker.mpr ?_))
      ext ⟨m, hm⟩; change (P * g - g * P) • m = 0
      have hgm : g • m ∈ Γ (k + 1) := by simpa only [Nat.add_comm 1 k] using hΓ.smul_mem hg1 hm
      rw [sub_smul, mul_smul, mul_smul, hann (g • m) hgm, hann m (hΓ.mono (Nat.le_succ k) hm),
        smul_zero, sub_self]
    have hcenter : P ∈ Subalgebra.center K (WeylAlgebra K σ) := by
      rw [Subalgebra.mem_center_iff]; intro w
      have hw : w ∈ Algebra.adjoin K (generators K σ) :=
        adjoin_generators_eq_top K σ ▸ Algebra.mem_top
      induction hw using Algebra.adjoin_induction with
      | mem g hg => exact (sub_eq_zero.mp (hcomm_gen g hg)).symm
      | algebraMap r => exact Algebra.commutes r P
      | add _ _ _ _ ihx ihy => rw [add_mul, mul_add, ihx, ihy]
      | mul _ _ _ _ ihx ihy => rw [mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
    rcases Algebra.mem_bot.mp (center_eq_bot K σ ▸ hcenter) with ⟨c, rfl⟩
    have heval := hann m₀ (hΓ.mono (Nat.zero_le _) hm₀)
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul] at heval
    exact Subtype.ext (by simp [(smul_eq_zero.mp heval).resolve_right hm₀_ne])

/-- Dimensional form of Joseph's lemma: when `Γ (2 * k)` is finite-dimensional over `K` and
`Γ 0 ≠ ⊥`, `(k + 2 * card σ).choose (2 * card σ) ≤ finrank K (Γ k) * finrank K (Γ (2 * k))`. -/
theorem choose_le_finrank_mul_finrank [Fintype σ] {Γ : ℕ → Submodule K M}
    (hΓ : IsBernsteinFiltration K σ Γ) (hΓ0 : Γ 0 ≠ ⊥) (k : ℕ) [Module.Finite K (Γ (2 * k))] :
    (k + 2 * Fintype.card σ).choose (2 * Fintype.card σ) ≤
      Module.finrank K (Γ k) * Module.finrank K (Γ (2 * k)) := by
  have hle : Γ k ≤ Γ (2 * k) := hΓ.mono (by omega)
  have : Module.Finite K (Γ k) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  calc
    (k + 2 * Fintype.card σ).choose (2 * Fintype.card σ)
      = Module.finrank K (bernsteinFiltration K σ k) :=
        (finrank_bernsteinFiltration_symm K σ k).symm
    _ ≤ Module.finrank K (Γ k →ₗ[K] Γ (2 * k)) :=
        LinearMap.finrank_le_finrank_of_injective (josephMap_injective hΓ hΓ0 k)
    _ = Module.finrank K (Γ k) * Module.finrank K (Γ (2 * k)) :=
        Module.finrank_linearMap K K (Γ k) (Γ (2 * k))

/-- Squared dimensional form of Joseph's lemma:
`(k + 2 * card σ).choose (2 * card σ) ≤ (finrank K (Γ (2 * k))) ^ 2`. -/
theorem choose_le_finrank_sq [Fintype σ] {Γ : ℕ → Submodule K M}
    (hΓ : IsBernsteinFiltration K σ Γ) (hΓ0 : Γ 0 ≠ ⊥) (k : ℕ) [Module.Finite K (Γ (2 * k))] :
    (k + 2 * Fintype.card σ).choose (2 * Fintype.card σ) ≤
      Module.finrank K (Γ (2 * k)) ^ 2 :=
  (choose_le_finrank_mul_finrank hΓ hΓ0 k).trans
    ((Nat.mul_le_mul_right _ (Submodule.finrank_mono (hΓ.mono (by omega)))).trans_eq (sq _).symm)

/-- Lower bound `k ^ m ≤ m.factorial * (k + m).choose m` relating powers and binomial
coefficients. -/
theorem pow_le_factorial_mul_choose (k m : ℕ) :
    k ^ m ≤ m.factorial * (k + m).choose m := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose k m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.ascFactorial_succ, mul_comm (k + 1 + m)]
    exact Nat.mul_le_mul ih (by omega)

/-- **Bernstein's polynomial growth inequality**: if every step `Γ k` is finite-dimensional over
`K`, `Γ 0 ≠ ⊥`, and `finrank K (Γ k) ≤ C * (k + 1) ^ d` for all `k ≥ k₀`, then `1 ≤ C` and
`Fintype.card σ ≤ d`. -/
theorem bernstein_inequality_growth [Fintype σ] {Γ : ℕ → Submodule K M}
    (hΓ : IsBernsteinFiltration K σ Γ) (hΓ0 : Γ 0 ≠ ⊥) [∀ k, Module.Finite K (Γ k)]
    {C d k₀ : ℕ} (hbound : ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k + 1) ^ d) :
    1 ≤ C ∧ Fintype.card σ ≤ d := by
  have hpos_0 : 1 ≤ Module.finrank K (Γ k₀) := by
    have hne : Γ k₀ ≠ ⊥ := fun hbot ↦ hΓ0 (le_bot_iff.mp (hbot ▸ hΓ.mono (Nat.zero_le k₀)))
    have : Nontrivial (Γ k₀) := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Nat.succ_le_of_lt Module.finrank_pos
  have hC1 : 1 ≤ C := by
    by_contra hC0; have hb := hbound k₀ le_rfl; rw [show C = 0 by omega, zero_mul] at hb; omega
  refine ⟨hC1, ?_⟩
  by_contra hdn; push Not at hdn
  set n := Fintype.card σ
  let B := (2 * n).factorial * C ^ 2 * 9 ^ d
  let k := max (max k₀ 1) (B + 1)
  have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans (le_max_left _ _)
  have hkB : B + 1 ≤ k := le_max_right _ _
  have h3 : Module.finrank K (Γ (2 * k)) ≤ C * (3 * k) ^ d :=
    (hbound (2 * k) (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))
  have h3_sq : Module.finrank K (Γ (2 * k)) ^ 2 ≤ C ^ 2 * 9 ^ d * k ^ (2 * d) :=
    (Nat.pow_le_pow_left h3 2).trans_eq <| by
      rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, show (3 * k) ^ 2 = 9 * k ^ 2 by ring,
        mul_pow, ← pow_mul, mul_assoc]
  have hcomb : k ^ (2 * n) ≤ B * k ^ (2 * d) :=
    (pow_le_factorial_mul_choose k (2 * n)).trans <|
      (Nat.mul_le_mul_left _ (choose_le_finrank_sq hΓ hΓ0 k)).trans <|
        (Nat.mul_le_mul_left _ h3_sq).trans_eq (by ring)
  have hpow_split : k * k ^ (2 * d) ≤ k ^ (2 * n) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right hk1 (by omega)
  have := Nat.le_of_mul_le_mul_right (hpow_split.trans hcomb) (Nat.pow_pos (by omega))
  omega

end BernsteinInequality

section PositiveCharCounterexample

variable (p : ℕ) [Fact p.Prime]

/-- Truncated univariate polynomial algebra `(ZMod p)[X] ⧸ Ideal.span {X ^ p}` in positive
characteristic `p`, serving as the counterexample to Bernstein's inequality over `ZMod p`. -/
abbrev CharPTruncatedPoly : Type :=
  (ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}

/-- Coordinate multiplication operator `X` on `CharPTruncatedPoly p`. -/
noncomputable def charPTruncatedMulX : Module.End (ZMod p) (CharPTruncatedPoly p) :=
  Algebra.lmul (ZMod p) (CharPTruncatedPoly p)
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}) Polynomial.X)

/-- Formal derivative operator `D` descending to `CharPTruncatedPoly p` because
`d/dX (X^p g) = X^p g'` in characteristic `p`. -/
noncomputable def charPTruncatedDeriv : Module.End (ZMod p) (CharPTruncatedPoly p) :=
  Submodule.mapQ
    ((Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}).restrictScalars (ZMod p))
    ((Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}).restrictScalars (ZMod p))
    Polynomial.derivative
    (fun f hf ↦ by
      have hf' : f ∈ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p} := hf
      change Polynomial.derivative f ∈ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}
      rw [Ideal.mem_span_singleton] at hf' ⊢; rcases hf' with ⟨g, rfl⟩
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, CharP.cast_eq_zero,
        Polynomial.C_0, zero_mul, zero_mul, zero_add]
      exact dvd_mul_right _ _)

/-- `(charPTruncatedMulX p, charPTruncatedDeriv p)` forms a `Fin 1`-indexed Weyl pair. -/
theorem isWeylPair_charPTruncated :
    IsWeylPair (fun _ : Fin 1 ↦ charPTruncatedMulX p)
      (fun _ : Fin 1 ↦ charPTruncatedDeriv p) := by
  refine ⟨fun i j ↦ by rw [Subsingleton.elim i j], fun i j ↦ by rw [Subsingleton.elim i j],
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ ?_⟩
  apply LinearMap.ext; intro x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self]
  have hmul : ∀ g : (ZMod p)[X], charPTruncatedMulX p (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (Polynomial.X * g) := fun g ↦ (map_mul _ Polynomial.X g).symm
  have hder : ∀ g : (ZMod p)[X], charPTruncatedDeriv p (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (Polynomial.derivative g) := fun _ ↦ rfl
  rw [hmul, hder, hder, hmul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    map_add, add_comm]

/-- Canonical `ZMod p`-algebra representation of `WeylAlgebra (ZMod p) (Fin 1)` on
`CharPTruncatedPoly p`. -/
@[expose]
noncomputable def charPTruncatedEndAlgHom :
    WeylAlgebra (ZMod p) (Fin 1) →ₐ[ZMod p] Module.End (ZMod p) (CharPTruncatedPoly p) :=
  lift (ZMod p) ⟨(fun _ : Fin 1 ↦ charPTruncatedMulX p, fun _ : Fin 1 ↦ charPTruncatedDeriv p),
    isWeylPair_charPTruncated p⟩

/-- Left `WeylAlgebra (ZMod p) (Fin 1)`-action on `CharPTruncatedPoly p`. -/
noncomputable scoped instance instSMulWeylAlgebraCharPTruncatedPoly :
    SMul (WeylAlgebra (ZMod p) (Fin 1)) (CharPTruncatedPoly p) where
  smul w x := charPTruncatedEndAlgHom p w x

/-- Left `WeylAlgebra (ZMod p) (Fin 1)`-module structure on `CharPTruncatedPoly p`. -/
noncomputable scoped instance instModuleWeylAlgebraCharPTruncatedPoly :
    Module (WeylAlgebra (ZMod p) (Fin 1)) (CharPTruncatedPoly p) where
  one_smul x := by change charPTruncatedEndAlgHom p 1 x = x; simp
  mul_smul u v x := by
    change charPTruncatedEndAlgHom p (u * v) x =
      charPTruncatedEndAlgHom p u (charPTruncatedEndAlgHom p v x); simp
  smul_zero u := by change charPTruncatedEndAlgHom p u 0 = 0; simp
  smul_add u x y := by
    change charPTruncatedEndAlgHom p u (x + y) =
      charPTruncatedEndAlgHom p u x + charPTruncatedEndAlgHom p u y; simp
  add_smul u v x := by
    change charPTruncatedEndAlgHom p (u + v) x =
      charPTruncatedEndAlgHom p u x + charPTruncatedEndAlgHom p v x; simp
  zero_smul x := by change charPTruncatedEndAlgHom p 0 x = 0; simp

/-- Scalar tower compatibility `IsScalarTower (ZMod p) (WeylAlgebra (ZMod p) (Fin 1))
(CharPTruncatedPoly p)`. -/
scoped instance instIsScalarTowerCharPTruncatedPoly :
    IsScalarTower (ZMod p) (WeylAlgebra (ZMod p) (Fin 1)) (CharPTruncatedPoly p) where
  smul_assoc r w x := by
    change charPTruncatedEndAlgHom p (r • w) x = r • charPTruncatedEndAlgHom p w x
    rw [map_smul, LinearMap.smul_apply]

/-- `CharPTruncatedPoly p` has `ZMod p`-dimension `p`. -/
theorem finrank_charPTruncatedPoly :
    Module.finrank (ZMod p) (CharPTruncatedPoly p) = p := by
  rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]

/-- `CharPTruncatedPoly p` is finite-dimensional over `ZMod p`. -/
scoped instance instModuleFiniteCharPTruncatedPoly :
    Module.Finite (ZMod p) (CharPTruncatedPoly p) := by
  have hne : (Polynomial.X ^ p : (ZMod p)[X]) ≠ 0 := (Polynomial.monic_X_pow p).ne_zero
  change Module.Finite (ZMod p) (AdjoinRoot ((Polynomial.X : (ZMod p)[X]) ^ p))
  exact (AdjoinRoot.powerBasis hne).finite

/-- `CharPTruncatedPoly p` is nontrivial. -/
scoped instance instNontrivialCharPTruncatedPoly :
    Nontrivial (CharPTruncatedPoly p) := by
  have hp : 0 < Module.finrank (ZMod p) (CharPTruncatedPoly p) := by
    rw [finrank_charPTruncatedPoly]; exact (Fact.out : p.Prime).pos
  exact Module.nontrivial_of_finrank_pos hp

/-- **Positive-characteristic failure of Bernstein's inequality**: over `ZMod p` (`p` prime), the
constant filtration `Γ_k = ⊤` on `CharPTruncatedPoly p` is a
`bernsteinFiltration (ZMod p) (Fin 1)`-module filtration with `Γ 0 ≠ ⊥` and
`finrank (ZMod p) (Γ k) = p * (k + 1) ^ 0` (growth exponent `d = 0 < 1 = card (Fin 1)`). -/
theorem charP_counterexample_bernstein_inequality :
    let Γ : ℕ → Submodule (ZMod p) (CharPTruncatedPoly p) := fun _ ↦ ⊤
    IsBernsteinFiltration (ZMod p) (Fin 1) Γ ∧
      Γ 0 ≠ ⊥ ∧
      (∀ k : ℕ, Module.Finite (ZMod p) (Γ k)) ∧
      (∀ k : ℕ, Module.finrank (ZMod p) (Γ k) = p * (k + 1) ^ 0) ∧
      0 < Fintype.card (Fin 1) := by
  refine ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ Submodule.mem_top⟩, top_ne_bot,
    fun _ ↦ inferInstance, fun k ↦ ?_, by simp⟩
  rw [pow_zero, mul_one, finrank_top, finrank_charPTruncatedPoly]

end PositiveCharCounterexample

end WeylAlgebra

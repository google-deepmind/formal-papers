module

public import PaperLib.FieldTheory.DifferentialGalois.System
public import PaperLib.NumberTheory.Transcendental.NilssonFormalBridge
public import PaperLib.RingTheory.LaurentSeries.NilssonExponential
public import PaperLib.RingTheory.LaurentSeries.TurrittinLevelt

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Local Formal Differential Operators on the Nilsson-Exponential Ring

This module constructs the local action of rational differential operators `ComplexRatDiffOp` on
the formal Nilsson-exponential ring `HahnSeries.NilssonExpRing` at every point `σ : OnePoint ℂ`,
converts monic operators to monic Euler operators with explicit subleading residues, and establishes
the homogeneous basis extension theorem and Wronskian valuation-residue identity.

1. **Local formal derivation and Ore-extension action**:
   - `dzFormalExp`: formal `d/dz` derivation on `HahnSeries.NilssonExpRing` at `σ : OnePoint ℂ`.
   - `localDiffOpAction`: ring homomorphism `ComplexRatDiffOp →+* Module.End ℂ NilssonExpRing`,
     compatible with `nilssonToExp`, `dzFormalNilsson`, `formalAnnihilates_of_annihilatesOn`, and
     `IrregPoly`-homogeneity.
2. **Euler conversion and residue formula**:
   - `exists_euler_scalarDiffOp_of_monic_localDiffOpAction`: for monic `M` of degree `n + 1`,
     converts `ker (localDiffOpAction σ M)` to `ker (eulerDerivExp.scalarDiffOp (laurentToExp ∘ a))`
     with exact constant term `(a (Fin.last n)).coeff 0` in terms of `RatFunc.resFinite` /
     `RatFunc.resInfty`.
3. **Kernel dimension, homogeneous basis extension, and Wronskian valuation identity**:
   - `finiteDimensional_and_finrank_ker_localDiffOpAction`.
   - `exists_homog_basis_extension_ker_localDiffOpAction`: extends any `ℂ`-linearly independent
     family of Nilsson solutions to a homogeneous basis of `ker (localDiffOpAction σ M)` whose
     shifted-Wronskian valuation equals `±((n + 1).choose 2) - Re(res_σ(M_{n}))`.
-/

public section

open scoped Polynomial LaurentSeries

namespace PaperLib.SiegelShidlovsky

open Sector

/-! ### 1. Local Formal Derivation and Ore-Extension Action -/

/-- Local `CommRing` instance on `HahnSeries.NilssonExpRing` for formal operator actions. -/
noncomputable local instance instCommRingNilssonExpRingNLO :
    CommRing HahnSeries.NilssonExpRing :=
  @AddMonoidAlgebra.commRing HahnSeries.NilssonRing HahnSeries.IrregPoly inferInstance inferInstance

/-- Local `Algebra ℂ` instance on `HahnSeries.NilssonExpRing` for formal operator actions. -/
noncomputable local instance instAlgebraComplexNilssonExpRingNLO :
    Algebra ℂ HahnSeries.NilssonExpRing :=
  @AddMonoidAlgebra.algebra ℂ HahnSeries.NilssonRing HahnSeries.IrregPoly _ _ _ _

/-- Formal `d/dz` derivation on `HahnSeries.NilssonExpRing` at `σ : OnePoint ℂ`:
`t⁻¹ • eulerDerivExp` at finite points `some σ₀` and `(-t) • eulerDerivExp` at `none`. -/
noncomputable def dzFormalExp (σ : OnePoint ℂ) :
    Derivation ℂ HahnSeries.NilssonExpRing HahnSeries.NilssonExpRing :=
  match σ with
  | some _ => HahnSeries.laurentToExp (HahnSeries.single (-1 : ℤ) (1 : ℂ)) •
      HahnSeries.eulerDerivExp
  | none => HahnSeries.laurentToExp (HahnSeries.single (1 : ℤ) (-1 : ℂ)) •
      HahnSeries.eulerDerivExp

/-- Definitional equality for `dzFormalExp`. -/
theorem dzFormalExp_def (σ : OnePoint ℂ) :
    dzFormalExp σ = match σ with
      | some _ => HahnSeries.laurentToExp (HahnSeries.single (-1 : ℤ) (1 : ℂ)) •
          HahnSeries.eulerDerivExp
      | none => HahnSeries.laurentToExp (HahnSeries.single (1 : ℤ) (-1 : ℂ)) •
          HahnSeries.eulerDerivExp := by rfl

/-- Evaluation of `dzFormalExp` at a finite point `some σ₀`. -/
@[simp, grind =]
theorem dzFormalExp_some_apply (σ₀ : ℂ) (x : HahnSeries.NilssonExpRing) :
    dzFormalExp (some σ₀) x =
      HahnSeries.laurentToExp (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
        HahnSeries.eulerDerivExp x := by rfl

/-- Evaluation of `dzFormalExp` at infinity `none`. -/
@[simp, grind =]
theorem dzFormalExp_none_apply (x : HahnSeries.NilssonExpRing) :
    dzFormalExp (none : OnePoint ℂ) x =
      HahnSeries.laurentToExp (HahnSeries.single (1 : ℤ) (-1 : ℂ)) *
        HahnSeries.eulerDerivExp x := by rfl

private lemma laurentToNilsson_single (n : ℤ) (c : ℂ) :
    HahnSeries.laurentToNilsson (HahnSeries.single n c) =
      Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex (n : ℂ)) c) := by
  have hlex : HahnSeries.intToLexComplex n = HahnSeries.toLexComplex (n : ℂ) := by
    ext <;> simp
  simp [HahnSeries.laurentToNilsson_apply, HahnSeries.laurentToComplexHahn_single, hlex]

private lemma laurentToExp_eq_nilssonToExp (f : LaurentSeries ℂ) :
    HahnSeries.laurentToExp f = HahnSeries.nilssonToExp (HahnSeries.laurentToNilsson f) := by
  rw [HahnSeries.laurentToExp_apply, HahnSeries.nilssonToExp_apply]

/-- `dzFormalExp σ` intertwines `dzFormalNilsson σ` along `HahnSeries.nilssonToExp`. -/
theorem dzFormalExp_nilssonToExp (σ : OnePoint ℂ) (P : HahnSeries.NilssonRing) :
    dzFormalExp σ (HahnSeries.nilssonToExp P) =
      HahnSeries.nilssonToExp (dzFormalNilsson σ P) := by
  cases σ with
  | coe σ₀ =>
    change dzFormalExp (some σ₀) (HahnSeries.nilssonToExp P) =
      HahnSeries.nilssonToExp (dzFormalNilsson (some σ₀) P)
    rw [dzFormalExp_some_apply, HahnSeries.eulerDerivExp_nilssonToExp,
      laurentToExp_eq_nilssonToExp, ← map_mul, laurentToNilsson_single,
      dzFormalNilsson_some_apply]
    push_cast; rfl
  | infty =>
    change dzFormalExp (none : OnePoint ℂ) (HahnSeries.nilssonToExp P) =
      HahnSeries.nilssonToExp (dzFormalNilsson (none : OnePoint ℂ) P)
    rw [dzFormalExp_none_apply, HahnSeries.eulerDerivExp_nilssonToExp,
      laurentToExp_eq_nilssonToExp, ← map_mul, laurentToNilsson_single,
      dzFormalNilsson_none_apply]
    push_cast; rfl

/-- Iterated `dzFormalExp σ` intertwines iterated `dzFormalNilsson σ` along `nilssonToExp`. -/
theorem dzFormalExp_iterate_nilssonToExp (σ : OnePoint ℂ) (k : ℕ)
    (P : HahnSeries.NilssonRing) :
    (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k]
        (HahnSeries.nilssonToExp P) =
      HahnSeries.nilssonToExp ((dzFormalNilsson σ)^[k] P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dzFormalExp_nilssonToExp]

/-- `dzFormalExp σ` intertwines `RatFunc.deriv` along `laurentToExp ∘ laurentAt σ`. -/
theorem dzFormalExp_laurentToExp_laurentAt (σ : OnePoint ℂ) (r : RatFunc ℂ) :
    dzFormalExp σ (HahnSeries.laurentToExp (laurentAt σ r)) =
      HahnSeries.laurentToExp (laurentAt σ (RatFunc.deriv r)) := by
  rw [laurentToExp_eq_nilssonToExp, laurentToExp_eq_nilssonToExp, dzFormalExp_nilssonToExp,
    dzFormalNilsson_laurentToNilsson]

/-- At any finite point `some σ₀`, `dzFormalExp` restricts to `LaurentSeries.derivative ℂ`. -/
theorem dzFormalExp_some_laurentToExp (σ₀ : ℂ) (f : LaurentSeries ℂ) :
    dzFormalExp (some σ₀) (HahnSeries.laurentToExp f) =
      HahnSeries.laurentToExp (LaurentSeries.derivative ℂ f) := by
  rw [dzFormalExp_some_apply, HahnSeries.eulerDerivExp_laurentToExp, ← map_mul, ← mul_assoc,
    HahnSeries.single_mul_single]
  have h1 : HahnSeries.single ((-1 : ℤ) + 1) ((1 : ℂ) * 1) = (1 : LaurentSeries ℂ) := by
    ext n; simp [HahnSeries.coeff_one]
  rw [h1, one_mul]

/-- `dzFormalExp σ` preserves `IrregPoly`-homogeneous elements of `NilssonExpRing`. -/
theorem dzFormalExp_single (σ : OnePoint ℂ) (Q : HahnSeries.IrregPoly)
    (P : HahnSeries.NilssonRing) :
    ∃ P' : HahnSeries.NilssonRing,
      dzFormalExp σ (AddMonoidAlgebra.single Q P) = AddMonoidAlgebra.single Q P' := by
  cases σ with
  | coe σ₀ =>
    refine ⟨HahnSeries.laurentToNilsson (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
      HahnSeries.shiftedEulerOp Q P, ?_⟩
    change dzFormalExp (some σ₀) (AddMonoidAlgebra.single Q P) = _
    rw [dzFormalExp_some_apply, HahnSeries.eulerDerivExp_single, HahnSeries.laurentToExp_apply,
      AddMonoidAlgebra.single_mul_single, zero_add]
  | infty =>
    refine ⟨HahnSeries.laurentToNilsson (HahnSeries.single (1 : ℤ) (-1 : ℂ)) *
      HahnSeries.shiftedEulerOp Q P, ?_⟩
    change dzFormalExp (none : OnePoint ℂ) (AddMonoidAlgebra.single Q P) = _
    rw [dzFormalExp_none_apply, HahnSeries.eulerDerivExp_single, HahnSeries.laurentToExp_apply,
      AddMonoidAlgebra.single_mul_single, zero_add]

private noncomputable def mulLeftRingHom :
    HahnSeries.NilssonExpRing →+* Module.End ℂ HahnSeries.NilssonExpRing where
  toFun a := LinearMap.mulLeft ℂ a
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [add_mul]

/-- Local action of `ComplexRatDiffOp` on `HahnSeries.NilssonExpRing` at `σ : OnePoint ℂ`,
obtained by lifting multiplication by `laurentToExp (laurentAt σ r)` and `dzFormalExp σ`. -/
noncomputable def localDiffOpAction (σ : OnePoint ℂ) :
    ComplexRatDiffOp →+* Module.End ℂ HahnSeries.NilssonExpRing :=
  TauCeti.OreExtension.lift
    (mulLeftRingHom.comp (HahnSeries.laurentToExp.toRingHom.comp (laurentAt σ)))
    (dzFormalExp σ).toLinearMap
    (fun r ↦ by
      refine LinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, LinearMap.add_apply, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mulLeftRingHom, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeft_apply, AlgHom.id_apply,
        ratFuncSigmaDeriv_apply]
      change dzFormalExp σ (HahnSeries.laurentToExp (laurentAt σ r) * x) =
        HahnSeries.laurentToExp (laurentAt σ r) * dzFormalExp σ x +
          HahnSeries.laurentToExp (laurentAt σ (RatFunc.deriv r)) * x
      rw [(dzFormalExp σ).leibniz, smul_eq_mul, smul_eq_mul,
        dzFormalExp_laurentToExp_laurentAt]
      ring)

/-- Evaluation of `localDiffOpAction` on a scalar operator `C r`. -/
@[simp, grind =]
theorem localDiffOpAction_C (σ : OnePoint ℂ) (r : RatFunc ℂ) (x : HahnSeries.NilssonExpRing) :
    localDiffOpAction σ (TauCeti.OreExtension.C r) x =
      HahnSeries.laurentToExp (laurentAt σ r) * x := by
  unfold localDiffOpAction
  rw [TauCeti.OreExtension.lift_C]
  rfl

/-- Evaluation of `localDiffOpAction` on the derivation indeterminate `X`. -/
@[simp, grind =]
theorem localDiffOpAction_X (σ : OnePoint ℂ) (x : HahnSeries.NilssonExpRing) :
    localDiffOpAction σ TauCeti.OreExtension.X x = dzFormalExp σ x := by
  unfold localDiffOpAction
  rw [TauCeti.OreExtension.lift_X]
  rfl

/-- Evaluation of `localDiffOpAction` on `X ^ k`. -/
@[grind =]
theorem localDiffOpAction_X_pow (σ : OnePoint ℂ) (k : ℕ) (x : HahnSeries.NilssonExpRing) :
    localDiffOpAction σ (TauCeti.OreExtension.X ^ k) x =
      (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, localDiffOpAction_X, ih,
      Function.iterate_succ_apply']

/-- Explicit expansion of `localDiffOpAction σ L x` as a finite sum over `k ≤ L.natDegree`. -/
theorem localDiffOpAction_apply (σ : OnePoint ℂ) (L : ComplexRatDiffOp)
    (x : HahnSeries.NilssonExpRing) :
    localDiffOpAction σ L x =
      ∑ k ∈ Finset.range (L.natDegree + 1),
        HahnSeries.laurentToExp (laurentAt σ (L.coeff k)) *
          (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k] x := by
  have hL : L = ∑ k ∈ Finset.range (L.natDegree + 1),
      TauCeti.OreExtension.C (L.coeff k) * TauCeti.OreExtension.X ^ k := by
    ext n
    rw [TauCeti.OreExtension.finsetSum_coeff]
    simp_rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    by_cases hn : n ∈ Finset.range (L.natDegree + 1)
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact (hnot hn).elim
    · rw [Finset.sum_eq_zero]
      · exact (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
          (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn))
      · intro k hk; simp [show k ≠ n from fun h ↦ hn (h ▸ hk)]
  conv_lhs => rw [hL]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, localDiffOpAction_C, localDiffOpAction_X_pow]

/-- Analytic annihilation on a sector implies formal membership in `ker (localDiffOpAction σ L)`. -/
theorem nilssonToExp_formalNilsson_mem_ker_localDiffOpAction {σ : OnePoint ℂ} {R θ₁ θ₂ : ℝ}
    (hθ : θ₁ < θ₂) {L : ComplexRatDiffOp} {f : ℂ → ℂ} (hf : IsNilssonSector σ R θ₁ θ₂ f)
    (hann : AnnihilatesOn L (sectorSet σ R θ₁ θ₂) f) :
    HahnSeries.nilssonToExp (formalNilsson σ R θ₁ θ₂ f hf) ∈
      LinearMap.ker (localDiffOpAction σ L) := by
  rw [LinearMap.mem_ker, localDiffOpAction_apply]
  have hform := formalAnnihilates_of_annihilatesOn hθ hf hann
  have hsum : (∑ k ∈ Finset.range (L.natDegree + 1),
      HahnSeries.laurentToExp (laurentAt σ (L.coeff k)) *
        (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k]
          (HahnSeries.nilssonToExp (formalNilsson σ R θ₁ θ₂ f hf))) =
      HahnSeries.nilssonToExp (∑ k ∈ Finset.range (L.natDegree + 1),
        HahnSeries.laurentToNilsson (laurentAt σ (L.coeff k)) *
          (dzFormalNilsson σ)^[k] (formalNilsson σ R θ₁ θ₂ f hf)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dzFormalExp_iterate_nilssonToExp, laurentToExp_eq_nilssonToExp, map_mul]
  rw [hsum, hform, map_zero]

/-- `localDiffOpAction σ L` preserves `IrregPoly`-homogeneity. -/
theorem localDiffOpAction_single_homog (σ : OnePoint ℂ) (L : ComplexRatDiffOp)
    (Q : HahnSeries.IrregPoly) (P : HahnSeries.NilssonRing) :
    ∃ P' : HahnSeries.NilssonRing,
      localDiffOpAction σ L (AddMonoidAlgebra.single Q P) = AddMonoidAlgebra.single Q P' := by
  have hiter : ∀ k : ℕ, ∃ P_k : HahnSeries.NilssonRing,
      (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k]
        (AddMonoidAlgebra.single Q P) = AddMonoidAlgebra.single Q P_k := by
    intro k
    induction k with
    | zero => exact ⟨P, rfl⟩
    | succ k ih =>
      obtain ⟨P_k, hP_k⟩ := ih
      rw [Function.iterate_succ_apply', hP_k]
      exact dzFormalExp_single σ Q P_k
  choose P_k hP_k using hiter
  refine ⟨∑ k ∈ Finset.range (L.natDegree + 1),
      HahnSeries.laurentToNilsson (laurentAt σ (L.coeff k)) * P_k k, ?_⟩
  rw [localDiffOpAction_apply]
  change _ = AddMonoidAlgebra.lsingle (R := ℂ) Q _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hP_k k, HahnSeries.laurentToExp_apply, AddMonoidAlgebra.single_mul_single, zero_add]
  rfl

/-- Kernel monotonicity under left multiplication in `ComplexRatDiffOp`. -/
theorem ker_localDiffOpAction_le_of_mul (σ : OnePoint ℂ) (Q M : ComplexRatDiffOp) :
    LinearMap.ker (localDiffOpAction σ M) ≤ LinearMap.ker (localDiffOpAction σ (Q * M)) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [map_mul, mul_apply_eq_comp, hx, map_zero]

/-- Common solutions of `L₁` and `L₂` are annihilated by any `M = U * L₁ + V * L₂`. -/
theorem mem_ker_localDiffOpAction_of_eq_mul_add_mul (σ : OnePoint ℂ)
    {M U L₁ V L₂ : ComplexRatDiffOp} (hM : M = U * L₁ + V * L₂)
    {x : HahnSeries.NilssonExpRing}
    (hx₁ : x ∈ LinearMap.ker (localDiffOpAction σ L₁))
    (hx₂ : x ∈ LinearMap.ker (localDiffOpAction σ L₂)) :
    x ∈ LinearMap.ker (localDiffOpAction σ M) := by
  rw [LinearMap.mem_ker] at hx₁ hx₂ ⊢
  rw [hM, map_add, LinearMap.add_apply, map_mul, map_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, hx₁, hx₂, map_zero, map_zero, add_zero]

/-- A monic operator of degree `0` has trivial kernel. -/
theorem ker_localDiffOpAction_eq_bot_of_natDegree_zero (σ : OnePoint ℂ)
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) (hdeg : M.natDegree = 0) :
    LinearMap.ker (localDiffOpAction σ M) = ⊥ := by
  have hM1 : M = 1 := by
    ext n
    rw [show (1 : ComplexRatDiffOp) = TauCeti.OreExtension.C 1 from TauCeti.OreExtension.C_one.symm,
      TauCeti.OreExtension.coeff_C]
    by_cases hn : n = 0
    · subst hn
      have hlc : M.coeff 0 = M.leadingCoeff := by
        rw [TauCeti.OreExtension.leadingCoeff_def, hdeg]
      rw [hlc, hM]; simp
    · rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [hn]
  rw [hM1, map_one, Submodule.eq_bot_iff]
  intro x hx
  exact LinearMap.mem_ker.mp hx

/-! ### 2. Conversion of Monic `ComplexRatDiffOp` to Monic Euler Operator -/

private def dzEulerCoeff (s : ℤ) : ℕ → ℕ → ℂ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
      (if 0 < j then dzEulerCoeff s k (j - 1) else 0) +
        ((k : ℂ) * (s : ℂ)) * dzEulerCoeff s k j

private lemma dzEulerCoeff_eq_zero_of_gt (s : ℤ) :
    ∀ k j, k < j → dzEulerCoeff s k j = 0 := by
  intro k
  induction k with
  | zero => intro j hj; simp [dzEulerCoeff, Nat.ne_of_gt hj]
  | succ k ih =>
    intro j hj
    simp only [dzEulerCoeff]
    have hjpos : 0 < j := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hjpos).elim), ih (j - 1) (by omega), ih j (by omega)]
    ring

private lemma dzEulerCoeff_diag (s : ℤ) : ∀ k, dzEulerCoeff s k k = 1 := by
  intro k
  induction k with
  | zero => simp [dzEulerCoeff]
  | succ k ih =>
    simp only [dzEulerCoeff, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih, dzEulerCoeff_eq_zero_of_gt s k (k + 1) (Nat.lt_succ_self k)]
    ring

private lemma dzEulerCoeff_subdiag (s : ℤ) :
    ∀ k, dzEulerCoeff s (k + 1) k = (s : ℂ) * (((k + 1).choose 2 : ℕ) : ℂ) := by
  intro k
  induction k with
  | zero => simp [dzEulerCoeff]
  | succ k ih =>
    rw [dzEulerCoeff]
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih, dzEulerCoeff_diag]
    have hch : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]; push_cast; ring

private lemma laurentToExp_C (z : ℂ) :
    HahnSeries.laurentToExp (HahnSeries.C z) = algebraMap ℂ HahnSeries.NilssonExpRing z := by
  rw [← LaurentSeries.algebraMap_apply ℂ z, HahnSeries.laurentToExp.commutes]

private lemma eulerDerivExp_laurentToExp_single (n : ℤ) (c : ℂ) :
    HahnSeries.eulerDerivExp (HahnSeries.laurentToExp (HahnSeries.single n c)) =
      (n : ℂ) • HahnSeries.laurentToExp (HahnSeries.single n c) := by
  rw [HahnSeries.eulerDerivExp_laurentToExp, Algebra.smul_def, ← laurentToExp_C, ← map_mul]
  congr 1
  ext m
  rw [HahnSeries.coeff_single_mul, LaurentSeries.coeff_derivative, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases hm : m = n
  · subst hm; simp [zsmul_eq_mul]
  · simp [hm]

private lemma single_zero_one_laurent :
    HahnSeries.single (0 : ℤ) (1 : ℂ) = (1 : LaurentSeries ℂ) := by
  ext n; simp [HahnSeries.coeff_one]

private lemma dzFormalExp_iterate_eq_sum_euler (s : ℤ) (c : ℂ) :
    ∀ (k : ℕ) (x : HahnSeries.NilssonExpRing),
      ((HahnSeries.laurentToExp (HahnSeries.single s c) • HahnSeries.eulerDerivExp :
          Derivation ℂ HahnSeries.NilssonExpRing HahnSeries.NilssonExpRing) :
          HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k] x =
        HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k)) *
          ∑ j ∈ Finset.range (k + 1),
            dzEulerCoeff s k j •
              (HahnSeries.eulerDerivExp :
                HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, pow_zero,
      single_zero_one_laurent, map_one, one_mul]
    rw [Finset.sum_range_one]
    simp [dzEulerCoeff]
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply', ih x]
    change HahnSeries.laurentToExp (HahnSeries.single s c) *
      HahnSeries.eulerDerivExp
        (HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k)) *
          ∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x) = _
    rw [HahnSeries.eulerDerivExp.leibniz, smul_eq_mul, smul_eq_mul,
      eulerDerivExp_laurentToExp_single, map_sum]
    simp_rw [Derivation.map_smul, ← Function.iterate_succ_apply'
      (HahnSeries.eulerDerivExp : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)]
    have hmul : HahnSeries.laurentToExp (HahnSeries.single s c) *
        HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k)) =
        HahnSeries.laurentToExp (HahnSeries.single (((k + 1 : ℕ) : ℤ) * s) (c ^ (k + 1))) := by
      rw [← map_mul, HahnSeries.single_mul_single]
      congr 1
      refine congrArg₂ (fun a b ↦ HahnSeries.single a b) ?_ ?_
      · push_cast; ring
      · rw [pow_succ']
    have h1 : HahnSeries.laurentToExp (HahnSeries.single s c) *
        (HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k)) *
          ∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j + 1] x +
          (∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
              (HahnSeries.eulerDerivExp :
                HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x) *
            (((k : ℤ) * s : ℤ) : ℂ) •
              HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k))) =
        HahnSeries.laurentToExp (HahnSeries.single (((k + 1 : ℕ) : ℤ) * s) (c ^ (k + 1))) *
          ((∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
              (HahnSeries.eulerDerivExp :
                HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j + 1] x) +
            ((k : ℂ) * (s : ℂ)) •
              ∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
                (HahnSeries.eulerDerivExp :
                  HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x) := by
      rw [mul_comm (∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
        (HahnSeries.eulerDerivExp :
          HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x)]
      rw [mul_add, ← mul_assoc, hmul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hmul,
        ← mul_smul_comm, ← mul_add]
      push_cast; rfl
    rw [h1]
    congr 1
    rw [Finset.sum_range_succ' (f := fun j ↦ dzEulerCoeff s (k + 1) j •
        (HahnSeries.eulerDerivExp :
          HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x)]
    simp only [dzEulerCoeff, Nat.lt_irrefl, ↓reduceIte, zero_add, Nat.succ_pos,
      Nat.add_sub_cancel, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have hshift : (∑ j ∈ Finset.range (k + 1),
        ((k : ℂ) * (s : ℂ) * dzEulerCoeff s k (j + 1)) •
          (HahnSeries.eulerDerivExp :
            HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j + 1] x) +
        ((k : ℂ) * (s : ℂ) * dzEulerCoeff s k 0) •
          (HahnSeries.eulerDerivExp :
            HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[0] x =
        ∑ j ∈ Finset.range (k + 1),
          ((k : ℂ) * (s : ℂ) * dzEulerCoeff s k j) •
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x := by
      rw [← Finset.sum_range_succ' (f := fun j ↦ ((k : ℂ) * (s : ℂ) * dzEulerCoeff s k j) •
          (HahnSeries.eulerDerivExp :
            HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x),
        Finset.sum_range_succ, dzEulerCoeff_eq_zero_of_gt s k (k + 1) (Nat.lt_succ_self k)]
      simp
    rw [add_assoc, hshift]

private lemma laurentToExp_single_inv_mul_eq_one (n : ℤ) {c : ℂ} (hc : c ≠ 0) :
    HahnSeries.laurentToExp (HahnSeries.single (-n) c⁻¹) *
      HahnSeries.laurentToExp (HahnSeries.single n c) = 1 := by
  rw [← map_mul, HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hc,
    single_zero_one_laurent, map_one]

/-- **Euler conversion of a monic rational differential operator**: for any monic
`M : ComplexRatDiffOp` of degree `n + 1` and any `σ : OnePoint ℂ`, there exists
`a : Fin (n + 1) → LaurentSeries ℂ` such that `ker (localDiffOpAction σ M)` coincides with
`ker (eulerDerivExp.scalarDiffOp (laurentToExp ∘ a))` and the subleading constant term
`(a (Fin.last n)).coeff 0` equals `((n + 1).choose 2) - resFinite σ₀ (M.coeff n)` at `some σ₀`
and `-((n + 1).choose 2) - resInfty (M.coeff n)` at `none`. -/
theorem exists_euler_scalarDiffOp_of_monic_localDiffOpAction (σ : OnePoint ℂ)
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) {n : ℕ} (hdeg : M.natDegree = n + 1) :
    ∃ a : Fin (n + 1) → LaurentSeries ℂ,
      LinearMap.ker (localDiffOpAction σ M) =
        LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)) ∧
      (a (Fin.last n)).coeff 0 =
        match σ with
        | some σ₀ => (((n + 1).choose 2 : ℕ) : ℂ) - RatFunc.resFinite σ₀ (M.coeff n)
        | none => -(((n + 1).choose 2 : ℕ) : ℂ) - RatFunc.resInfty (M.coeff n) := by
  let s : ℤ := match σ with | some _ => -1 | none => 1
  let c : ℂ := match σ with | some _ => 1 | none => -1
  have hc : c ≠ 0 := by cases σ <;> simp [c]
  have hdz_eq : dzFormalExp σ =
      HahnSeries.laurentToExp (HahnSeries.single s c) • HahnSeries.eulerDerivExp := by
    cases σ <;> rfl
  let uInv : LaurentSeries ℂ :=
    HahnSeries.single (-(((n + 1 : ℕ) : ℤ) * s)) ((c ^ (n + 1))⁻¹)
  let a : Fin (n + 1) → LaurentSeries ℂ := fun j ↦
    -(HahnSeries.C (dzEulerCoeff s (n + 1) j.val) +
      ∑ k ∈ Finset.range (n + 1),
        HahnSeries.single ((((k : ℤ) - (n + 1 : ℤ)) * s)) (c ^ k * (c ^ (n + 1))⁻¹) *
          laurentAt σ (M.coeff k) * HahnSeries.C (dzEulerCoeff s k j.val))
  have hmul_eq : ∀ x : HahnSeries.NilssonExpRing,
      HahnSeries.laurentToExp uInv * localDiffOpAction σ M x =
        HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a) x := by
    intro x
    rw [localDiffOpAction_apply, hdeg, Finset.sum_range_succ,
      show M.coeff (n + 1) = 1 from by
        have := hM
        rwa [TauCeti.OreExtension.leadingCoeff_def, hdeg] at this,
      map_one, map_one, one_mul, mul_add, Finset.mul_sum]
    simp_rw [hdz_eq, dzFormalExp_iterate_eq_sum_euler s c]
    have hlead : HahnSeries.laurentToExp uInv *
        (HahnSeries.laurentToExp (HahnSeries.single (((n + 1 : ℕ) : ℤ) * s) (c ^ (n + 1))) *
          ∑ j ∈ Finset.range (n + 2), dzEulerCoeff s (n + 1) j •
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x) =
        (HahnSeries.eulerDerivExp :
          HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[n + 1] x +
          ∑ j : Fin (n + 1),
            HahnSeries.laurentToExp (HahnSeries.C (dzEulerCoeff s (n + 1) j.val)) *
              (HahnSeries.eulerDerivExp :
                HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j.val] x := by
      rw [← mul_assoc, laurentToExp_single_inv_mul_eq_one _ (pow_ne_zero _ hc), one_mul,
        Finset.sum_range_succ, dzEulerCoeff_diag, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [laurentToExp_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hlow : (∑ k ∈ Finset.range (n + 1),
        HahnSeries.laurentToExp uInv *
          (HahnSeries.laurentToExp (laurentAt σ (M.coeff k)) *
            (HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k)) *
              ∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
                (HahnSeries.eulerDerivExp :
                  HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x))) =
        ∑ j : Fin (n + 1),
          (∑ k ∈ Finset.range (n + 1),
            HahnSeries.laurentToExp
              (HahnSeries.single (((k : ℤ) - (n + 1 : ℤ)) * s) (c ^ k * (c ^ (n + 1))⁻¹) *
                laurentAt σ (M.coeff k) * HahnSeries.C (dzEulerCoeff s k j.val))) *
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j.val] x := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          HahnSeries.laurentToExp uInv *
            (HahnSeries.laurentToExp (laurentAt σ (M.coeff k)) *
              (HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k)) *
                ∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
                  (HahnSeries.eulerDerivExp :
                    HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x)) =
          ∑ j : Fin (n + 1),
            HahnSeries.laurentToExp
              (HahnSeries.single (((k : ℤ) - (n + 1 : ℤ)) * s) (c ^ k * (c ^ (n + 1))⁻¹) *
                laurentAt σ (M.coeff k) * HahnSeries.C (dzEulerCoeff s k j.val)) *
              (HahnSeries.eulerDerivExp :
                HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j.val] x := by
        intro k hk
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        have hsum_ext : (∑ j ∈ Finset.range (k + 1), dzEulerCoeff s k j •
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x) =
            ∑ j : Fin (n + 1), dzEulerCoeff s k j.val •
              (HahnSeries.eulerDerivExp :
                HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j.val] x := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ dzEulerCoeff s k j •
            (HahnSeries.eulerDerivExp :
              HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j] x)]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ ?_
          rw [dzEulerCoeff_eq_zero_of_gt s k j (by simpa [Finset.mem_range] using hjnot), zero_smul]
        rw [hsum_ext, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsc : HahnSeries.laurentToExp uInv *
            (HahnSeries.laurentToExp (laurentAt σ (M.coeff k)) *
              HahnSeries.laurentToExp (HahnSeries.single ((k : ℤ) * s) (c ^ k))) =
            HahnSeries.laurentToExp
              (HahnSeries.single (((k : ℤ) - (n + 1 : ℤ)) * s) (c ^ k * (c ^ (n + 1))⁻¹) *
                laurentAt σ (M.coeff k)) := by
          rw [← map_mul, ← map_mul]
          congr 1
          rw [mul_comm (laurentAt σ (M.coeff k)), ← mul_assoc, HahnSeries.single_mul_single]
          congr 1
          refine congrArg₂ (fun a b ↦ HahnSeries.single a b) ?_ ?_
          · push_cast; ring
          · ring
        rw [← mul_assoc (HahnSeries.laurentToExp (laurentAt σ (M.coeff k))),
          ← mul_assoc (HahnSeries.laurentToExp uInv), hsc, mul_smul_comm,
          map_mul HahnSeries.laurentToExp _ (HahnSeries.C _), laurentToExp_C,
          mul_comm _ (algebraMap ℂ _ _), ← Algebra.smul_def, smul_mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hlow, hlead, Derivation.scalarDiffOp_apply]
    have ha_sum : (∑ j : Fin (n + 1), (HahnSeries.laurentToExp ∘ a) j *
        (HahnSeries.eulerDerivExp :
          HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j.val] x) =
        -(∑ j : Fin (n + 1),
          (HahnSeries.laurentToExp (HahnSeries.C (dzEulerCoeff s (n + 1) j.val)) +
            ∑ k ∈ Finset.range (n + 1),
              HahnSeries.laurentToExp
                (HahnSeries.single (((k : ℤ) - (n + 1 : ℤ)) * s) (c ^ k * (c ^ (n + 1))⁻¹) *
                  laurentAt σ (M.coeff k) * HahnSeries.C (dzEulerCoeff s k j.val))) *
          (HahnSeries.eulerDerivExp :
            HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[j.val] x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, a, map_neg, map_add, map_sum, neg_mul]
    rw [ha_sum, sub_neg_eq_add]
    simp_rw [add_mul, Finset.sum_add_distrib]
    abel
  refine ⟨a, ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx; rw [← hmul_eq x, hx, mul_zero]
    · intro hx
      have h1 : HahnSeries.laurentToExp uInv * localDiffOpAction σ M x = 0 := by
        rw [hmul_eq x, hx]
      have h2 := congrArg
        (HahnSeries.laurentToExp (HahnSeries.single (((n + 1 : ℕ) : ℤ) * s) (c ^ (n + 1))) * ·) h1
      rw [mul_zero, ← mul_assoc, mul_comm (HahnSeries.laurentToExp (HahnSeries.single _ _)),
        laurentToExp_single_inv_mul_eq_one _ (pow_ne_zero _ hc), one_mul] at h2
      exact h2
  · dsimp only [a, Fin.val_last]
    rw [HahnSeries.coeff_neg, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single]
    simp only [↓reduceIte]
    rw [dzEulerCoeff_subdiag s n, ← HahnSeries.coeff.addMonoidHom_apply, map_sum]
    simp only [HahnSeries.coeff.addMonoidHom_apply]
    rw [Finset.sum_eq_single n]
    · rw [dzEulerCoeff_diag, map_one, mul_one, HahnSeries.coeff_single_mul]
      cases σ with
      | coe σ₀ =>
        change -(((-1 : ℤ) : ℂ) * ↑((n + 1).choose 2) +
          (1 ^ n * (1 ^ (n + 1))⁻¹) *
            (laurentAt (some σ₀) (M.coeff n)).coeff (0 - ((n : ℤ) - ((n : ℤ) + 1)) * (-1))) =
          ↑((n + 1).choose 2) - RatFunc.resFinite σ₀ (M.coeff n)
        simp only [one_pow, inv_one, mul_one, laurentAt_some, RatFunc.resFinite_def]
        have hidx : (0 : ℤ) - ((n : ℤ) - ((n : ℤ) + 1)) * (-1) = -1 := by ring
        rw [hidx]; push_cast; ring
      | infty =>
        change -(((1 : ℤ) : ℂ) * ↑((n + 1).choose 2) +
          ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1))⁻¹) *
            (laurentAt (none : OnePoint ℂ) (M.coeff n)).coeff
              (0 - ((n : ℤ) - ((n : ℤ) + 1)) * 1)) =
          -↑((n + 1).choose 2) - RatFunc.resInfty (M.coeff n)
        simp only [laurentAt_none, RatFunc.resInfty_def]
        have hidx : (0 : ℤ) - ((n : ℤ) - ((n : ℤ) + 1)) * 1 = 1 := by ring
        have hpow : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1))⁻¹ = -1 := by
          have hne : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, inv_neg, inv_one]
        rw [hidx, hpow]; push_cast; ring
    · intro k hk hne
      have hklt : k < n := by
        have := Finset.mem_range.mp hk; omega
      rw [dzEulerCoeff_eq_zero_of_gt s k n hklt, map_zero, mul_zero, HahnSeries.coeff_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-! ### 3. Kernel Dimension, Homogeneous Basis Extension, and Wronskian Identity -/

private lemma eulerScalarDiffOp_single_homog {n : ℕ} (a : Fin (n + 1) → LaurentSeries ℂ)
    (Q : HahnSeries.IrregPoly) (P : HahnSeries.NilssonRing) :
    ∃ P' : HahnSeries.NilssonRing,
      HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)
        (AddMonoidAlgebra.single Q P) = AddMonoidAlgebra.single Q P' := by
  refine ⟨(HahnSeries.shiftedEulerOp Q)^[n + 1] P -
      ∑ j : Fin (n + 1), HahnSeries.laurentToNilsson (a j) *
        (HahnSeries.shiftedEulerOp Q)^[j.val] P, ?_⟩
  rw [Derivation.scalarDiffOp_apply, HahnSeries.eulerDerivExp_iterate_single,
    AddMonoidAlgebra.single_sub]
  congr 1
  change _ = AddMonoidAlgebra.lsingle (R := ℂ) Q _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.comp_apply, HahnSeries.eulerDerivExp_iterate_single, HahnSeries.laurentToExp_apply,
    AddMonoidAlgebra.single_mul_single, zero_add]
  rfl

private lemma sum_single_coeff_nilssonExp (x : HahnSeries.NilssonExpRing) :
    ∑ q ∈ x.coeff.support, AddMonoidAlgebra.single q (x.coeff q) = x :=
  AddMonoidAlgebra.sum_coeff_single x

private lemma coeff_mem_ker_eulerScalarDiffOp {n : ℕ} (a : Fin (n + 1) → LaurentSeries ℂ)
    {x : HahnSeries.NilssonExpRing}
    (hx : x ∈ LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)))
    (Q : HahnSeries.IrregPoly) :
    AddMonoidAlgebra.single Q (x.coeff Q) ∈
      LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)) := by
  rw [LinearMap.mem_ker] at hx ⊢
  have hsum : x = ∑ q ∈ x.coeff.support, AddMonoidAlgebra.single q (x.coeff q) :=
    (sum_single_coeff_nilssonExp x).symm
  have hcomp : ∀ q : HahnSeries.IrregPoly, ∃ P_q : HahnSeries.NilssonRing,
      HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)
        (AddMonoidAlgebra.single q (x.coeff q)) = AddMonoidAlgebra.single q P_q :=
    fun q ↦ eulerScalarDiffOp_single_homog a q (x.coeff q)
  choose P_q hP_q using hcomp
  by_cases hmem : Q ∈ x.coeff.support
  · have hzero :
        (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a) x).coeff Q = 0 := by
      rw [hx]; simp
    conv_lhs at hzero => rw [hsum]
    rw [map_sum] at hzero
    simp_rw [hP_q] at hzero
    rw [AddMonoidAlgebra.coeff_sum] at hzero
    change FunLike.evalAddMonoidHom _ Q
      (∑ q ∈ x.coeff.support, (AddMonoidAlgebra.single q (P_q q)).coeff) = 0 at hzero
    rw [map_sum] at hzero
    simp only [FunLike.evalAddMonoidHom_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hzero
    rw [Finset.sum_eq_single Q] at hzero
    · simp only [↓reduceIte] at hzero
      rw [hP_q Q, hzero, AddMonoidAlgebra.single_zero]
    · intro q _ hne
      simp [hne.symm]
    · intro hnot; exact (hnot hmem).elim
  · have hxQ : x.coeff Q = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hxQ, AddMonoidAlgebra.single_zero, map_zero]

private lemma wronskian_succ_eq_zero_of_mem_ker_scalarDiffOp
    {C R : Type*} [CommRing C] [CommRing R] [Algebra C R]
    (D : Derivation C R R) {n : ℕ} (a : Fin (n + 1) → R)
    {u : Fin (n + 2) → R}
    (hu : ∀ j : Fin (n + 2), u j ∈ LinearMap.ker (D.scalarDiffOp a)) :
    D.wronskian u = 0 := by
  classical
  rw [D.wronskian_def]
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    Matrix.of fun i j ↦ (D : R → R)^[i.val] (u j)
  have hlast : ∀ j : Fin (n + 2),
      M (Fin.last (n + 1)) j = ∑ k : Fin (n + 1), a k * M k.castSucc j := by
    intro j
    have hj := LinearMap.mem_ker.mp (hu j)
    rw [Derivation.scalarDiffOp_apply, sub_eq_zero] at hj
    exact hj
  have hdet : Matrix.det M =
      Matrix.det (Matrix.updateRow M (Fin.last (n + 1))
        (∑ k ∈ (Finset.univ : Finset (Fin (n + 1))), a k • fun j ↦ M k.castSucc j)) := by
    congr 1; ext i j
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      rw [Matrix.updateRow_self, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hlast j
    · rw [Matrix.updateRow_ne hi]
  rw [hdet]
  have haux : ∀ s : Finset (Fin (n + 1)),
      Matrix.det (Matrix.updateRow M (Fin.last (n + 1))
        (∑ k ∈ s, a k • fun j ↦ M k.castSucc j)) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last (n + 1)) (by simp [Matrix.updateRow_self])
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, Matrix.det_updateRow_add, ih, add_zero,
        Matrix.det_updateRow_smul]
      rw [Matrix.det_zero_of_row_eq (i := Fin.last (n + 1)) (j := k.castSucc)
          (Fin.ne_of_gt (Fin.castSucc_lt_last k)) (by
            ext j; rw [Matrix.updateRow_self,
              Matrix.updateRow_ne (Fin.ne_of_lt (Fin.castSucc_lt_last k))]),
        mul_zero]
  exact haux Finset.univ

/-- Any homogeneous solution family from `exists_homog_basis_scalarDiffOp_euler` spans the full
kernel of `eulerDerivExp.scalarDiffOp (laurentToExp ∘ a)`. -/
theorem span_eq_ker_eulerScalarDiffOp {n : ℕ} (a : Fin (n + 1) → LaurentSeries ℂ)
    {Q : Fin (n + 1) → HahnSeries.IrregPoly} {g : Fin (n + 1) → HahnSeries.NilssonRing}
    (hli : LinearIndependent ℂ (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)))
    (hker : ∀ j : Fin (n + 1), AddMonoidAlgebra.single (Q j) (g j) ∈
      LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a))) :
    Submodule.span ℂ (Set.range (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j))) =
      LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact hker j
  · have hhom : ∀ (q : HahnSeries.IrregPoly) (P : HahnSeries.NilssonRing),
        AddMonoidAlgebra.single q P ∈
          LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)) →
        AddMonoidAlgebra.single q P ∈
          Submodule.span ℂ
            (Set.range (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j))) := by
      intro q P hqP
      by_contra hnot
      let Q' : Fin (n + 2) → HahnSeries.IrregPoly := Fin.snoc Q q
      let g' : Fin (n + 2) → HahnSeries.NilssonRing := Fin.snoc g P
      have hli' : LinearIndependent ℂ
          (fun j : Fin (n + 2) ↦ AddMonoidAlgebra.single (Q' j) (g' j)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsnoc : ∀ j : Fin (n + 2),
            AddMonoidAlgebra.single (Q' j) (g' j) =
              Fin.snoc (α := fun _ ↦ HahnSeries.NilssonExpRing)
                (fun i : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q i) (g i))
                (AddMonoidAlgebra.single q P) j := fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Q', g']
        simp_rw [hsnoc] at hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hlast_zero : c (Fin.last (n + 1)) = 0 := by
          by_contra hne
          have hcomb : AddMonoidAlgebra.single q P =
              ∑ i : Fin (n + 1),
                (-(c (Fin.last (n + 1)))⁻¹ * c i.castSucc) •
                  AddMonoidAlgebra.single (Q i) (g i) := by
            have h1 : c (Fin.last (n + 1)) • AddMonoidAlgebra.single q P =
                -(∑ i : Fin (n + 1), c i.castSucc • AddMonoidAlgebra.single (Q i) (g i)) :=
              eq_neg_of_add_eq_zero_right hc
            have h2 := congrArg ((c (Fin.last (n + 1)))⁻¹ • ·) h1
            rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, neg_mul, neg_smul]
          apply hnot
          rw [hcomb]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [hlast_zero, zero_smul, add_zero] at hc
        have hrest := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i.castSucc) hc
        intro j
        refine Fin.lastCases hlast_zero (fun i ↦ hrest i) j
      have hwr_ne := HahnSeries.wronskian_eulerDerivExp_homog_ne_zero Q' g' hli'
      have hwr_zero : HahnSeries.eulerDerivExp.wronskian
          (fun j : Fin (n + 2) ↦ AddMonoidAlgebra.single (Q' j) (g' j)) = 0 :=
        wronskian_succ_eq_zero_of_mem_ker_scalarDiffOp HahnSeries.eulerDerivExp
          (HahnSeries.laurentToExp ∘ a) fun j ↦ by
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simpa [Q', g'] using hqP
            · simpa [Q', g'] using hker i
      rw [HahnSeries.wronskian_eulerDerivExp_homog] at hwr_zero
      exact hwr_ne (AddMonoidAlgebra.single_eq_zero.mp hwr_zero)
    rw [← sum_single_coeff_nilssonExp x]
    exact Submodule.sum_mem _ fun q _ ↦ hhom q (x.coeff q) (coeff_mem_ker_eulerScalarDiffOp a hx q)

private lemma linearIndependent_snoc_of_notMem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d : ℕ} {u : Fin d → V} (hli : LinearIndependent ℂ u)
    {w : V} (hw : w ∉ Submodule.span ℂ (Set.range u)) :
    LinearIndependent ℂ (Fin.snoc (α := fun _ ↦ V) u w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last d) = 0 := by
    by_contra hne
    have h1 : c (Fin.last d) • w = -(∑ i : Fin d, c i.castSucc • u i) :=
      eq_neg_of_add_eq_zero_right hc
    have h2 := congrArg ((c (Fin.last d))⁻¹ • ·) h1
    rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
    apply hw
    rw [h2]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_smul, ← neg_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hlast, zero_smul, add_zero] at hc
  have hrest := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i.castSucc) hc
  intro j
  exact Fin.lastCases hlast hrest j

private lemma exists_basis_extension_step {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (v₀ : Fin m → V) (hli_v : LinearIndependent ℂ v₀)
    (hspan_v : Submodule.span ℂ (Set.range v₀) = ⊤) :
    ∀ (k d : ℕ) (hkd : d + k = m) (u₀ : Fin d → V), LinearIndependent ℂ u₀ →
      ∃ idx : Fin k → Fin m,
        LinearIndependent ℂ (fun j : Fin m ↦
          if h : j.val < d then u₀ ⟨j.val, h⟩ else v₀ (idx ⟨j.val - d, by omega⟩)) := by
  intro k
  induction k with
  | zero =>
    intro d hkd u₀ hli_u
    subst hkd
    refine ⟨Fin.elim0, ?_⟩
    convert hli_u using 1
    funext j
    simp
  | succ k ih =>
    intro d hkd u₀ hli_u
    let b₀ : Module.Basis (Fin m) ℂ V := Module.Basis.mk hli_v (le_of_eq hspan_v.symm)
    have hfin : FiniteDimensional ℂ V := Module.Finite.of_basis b₀
    have hrank : Module.finrank ℂ V = m := by rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
    have hne_top : Submodule.span ℂ (Set.range u₀) ≠ ⊤ := by
      intro htop
      let b_u : Module.Basis (Fin d) ℂ V := Module.Basis.mk hli_u (le_of_eq htop.symm)
      have hcard : d = m := by rw [← Fintype.card_fin d, ← Module.finrank_eq_card_basis b_u, hrank]
      omega
    have hex : ∃ t : Fin m, v₀ t ∉ Submodule.span ℂ (Set.range u₀) := by
      by_contra hall
      push Not at hall
      apply hne_top
      rw [eq_top_iff, ← hspan_v, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hall t
    obtain ⟨t, ht⟩ := hex
    let u₁ : Fin (d + 1) → V := Fin.snoc (α := fun _ ↦ V) u₀ (v₀ t)
    have hli_u₁ : LinearIndependent ℂ u₁ := linearIndependent_snoc_of_notMem_span hli_u ht
    obtain ⟨idx', hli'⟩ := ih (d + 1) (by omega) u₁ hli_u₁
    let idx : Fin (k + 1) → Fin m := fun r ↦
      if h : r.val = 0 then t else idx' ⟨r.val - 1, by omega⟩
    refine ⟨idx, ?_⟩
    have heq : (fun j : Fin m ↦
        if h : j.val < d then u₀ ⟨j.val, h⟩ else v₀ (idx ⟨j.val - d, by omega⟩)) =
        (fun j : Fin m ↦
          if h : j.val < d + 1 then u₁ ⟨j.val, h⟩ else v₀ (idx' ⟨j.val - (d + 1), by omega⟩)) := by
      funext j
      by_cases h1 : j.val < d
      · have h2 : j.val < d + 1 := by omega
        simp only [h1, h2, ↓reduceDIte, u₁]
        have hcast : (⟨j.val, h2⟩ : Fin (d + 1)) = (⟨j.val, h1⟩ : Fin d).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · by_cases h2 : j.val < d + 1
        · have hj : j.val = d := by omega
          simp only [h1, h2, ↓reduceDIte, u₁, idx]
          have h0 : j.val - d = 0 := by omega
          simp only [h0, ↓reduceDIte]
          have hlast : (⟨j.val, h2⟩ : Fin (d + 1)) = Fin.last d := Fin.ext hj
          rw [hlast, Fin.snoc_last]
        · simp only [h1, h2, ↓reduceDIte, idx]
          have hne0 : j.val - d ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          congr 1
    rwa [heq]

private lemma exists_basis_extension_from_spanning {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m d : ℕ} (v₀ : Fin m → V) (hli_v : LinearIndependent ℂ v₀)
    (hspan_v : Submodule.span ℂ (Set.range v₀) = ⊤)
    (u₀ : Fin d → V) (hli_u : LinearIndependent ℂ u₀) :
    ∃ (hd : d ≤ m) (idx : Fin (m - d) → Fin m),
      LinearIndependent ℂ (fun j : Fin m ↦
        if h : j.val < d then u₀ ⟨j.val, h⟩ else v₀ (idx ⟨j.val - d, by omega⟩)) := by
  let b₀ : Module.Basis (Fin m) ℂ V := Module.Basis.mk hli_v (le_of_eq hspan_v.symm)
  have hfin : FiniteDimensional ℂ V := Module.Finite.of_basis b₀
  have hrank : Module.finrank ℂ V = m := by rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  have hd : d ≤ m := by
    have hcard := hli_u.fintype_card_le_finrank
    rwa [Fintype.card_fin, hrank] at hcard
  obtain ⟨idx, hli_ext⟩ :=
    exists_basis_extension_step v₀ hli_v hspan_v (m - d) d (by omega) u₀ hli_u
  exact ⟨hd, idx, hli_ext⟩

private lemma span_subtype_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Submodule ℂ V} {m : ℕ} (w : Fin m → V) (hw : ∀ j, w j ∈ K)
    (hspan : Submodule.span ℂ (Set.range w) = K) :
    Submodule.span ℂ (Set.range (fun j : Fin m ↦ (⟨w j, hw j⟩ : K))) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  have hx' : x ∈ Submodule.span ℂ (Set.range w) := hspan.symm ▸ hx
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx' ⊢
  obtain ⟨c, hc⟩ := hx'
  refine ⟨c, Subtype.ext ?_⟩
  rw [Finsupp.sum, Submodule.coe_sum]
  simpa [Finsupp.sum] using hc

/-- For any monic `M : ComplexRatDiffOp` of degree `n + 1`, `ker (localDiffOpAction σ M)` is
finite-dimensional of `ℂ`-dimension `n + 1`. -/
theorem finiteDimensional_and_finrank_ker_localDiffOpAction (σ : OnePoint ℂ)
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) {n : ℕ} (hdeg : M.natDegree = n + 1) :
    FiniteDimensional ℂ (LinearMap.ker (localDiffOpAction σ M)) ∧
      Module.finrank ℂ (LinearMap.ker (localDiffOpAction σ M)) = n + 1 := by
  obtain ⟨a, hker_eq, _⟩ := exists_euler_scalarDiffOp_of_monic_localDiffOpAction σ hM hdeg
  obtain ⟨Q, g, hli, hker⟩ := LaurentSeries.exists_homog_basis_scalarDiffOp_euler a
  have hspan := span_eq_ker_eulerScalarDiffOp a hli hker
  rw [← hker_eq] at hspan hker
  let b_vec : Fin (n + 1) → LinearMap.ker (localDiffOpAction σ M) :=
    fun j ↦ ⟨AddMonoidAlgebra.single (Q j) (g j), hker j⟩
  have hli_sub : LinearIndependent ℂ b_vec :=
    LinearIndependent.of_comp (LinearMap.ker (localDiffOpAction σ M)).subtype hli
  have htop : Submodule.span ℂ (Set.range b_vec) = ⊤ :=
    span_subtype_eq_top (fun j ↦ AddMonoidAlgebra.single (Q j) (g j)) hker hspan
  let b : Module.Basis (Fin (n + 1)) ℂ (LinearMap.ker (localDiffOpAction σ M)) :=
    Module.Basis.mk hli_sub (le_of_eq htop.symm)
  exact ⟨Module.Finite.of_basis b, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

/-- **Homogeneous basis extension and Wronskian valuation-residue identity**: given a monic
`M : ComplexRatDiffOp` of degree `n + 1` and a `ℂ`-linearly independent family
`f : Fin d → HahnSeries.NilssonRing` whose `nilssonToExp` images lie in
`ker (localDiffOpAction σ M)`, we have `d ≤ n + 1` and there exists a homogeneous basis `(Q, g)`
of `ker (localDiffOpAction σ M)` extending `(0, f)` whose shifted-Wronskian `H` is nonzero and has
exact real valuation `((n + 1).choose 2) - Re(resFinite σ₀ (M.coeff n))` at `some σ₀` and
`-((n + 1).choose 2) - Re(resInfty (M.coeff n))` at `none`. -/
theorem exists_homog_basis_extension_ker_localDiffOpAction (σ : OnePoint ℂ)
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) {n : ℕ} (hdeg : M.natDegree = n + 1)
    {d : ℕ} (f : Fin d → HahnSeries.NilssonRing) (hli_f : LinearIndependent ℂ f)
    (hker_f : ∀ j : Fin d,
      HahnSeries.nilssonToExp (f j) ∈ LinearMap.ker (localDiffOpAction σ M)) :
    ∃ (hd : d ≤ n + 1) (Q : Fin (n + 1) → HahnSeries.IrregPoly)
      (g : Fin (n + 1) → HahnSeries.NilssonRing),
      (∀ j : Fin d, Q (Fin.castLE hd j) = 0 ∧ g (Fin.castLE hd j) = f j) ∧
      LinearIndependent ℂ (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)) ∧
      (∀ j : Fin (n + 1),
        AddMonoidAlgebra.single (Q j) (g j) ∈ LinearMap.ker (localDiffOpAction σ M)) ∧
      let H := Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
        (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j))
      H ≠ 0 ∧
      HahnSeries.nilssonValReal H =
        match σ with
        | some σ₀ => (((n + 1).choose 2 : ℕ) : ℝ) - (RatFunc.resFinite σ₀ (M.coeff n)).re
        | none => -(((n + 1).choose 2 : ℕ) : ℝ) - (RatFunc.resInfty (M.coeff n)).re := by
  obtain ⟨a, hker_eq, ha_coeff⟩ := exists_euler_scalarDiffOp_of_monic_localDiffOpAction σ hM hdeg
  obtain ⟨Q₀, g₀, hli₀, hker₀⟩ := LaurentSeries.exists_homog_basis_scalarDiffOp_euler a
  have hspan₀ := span_eq_ker_eulerScalarDiffOp a hli₀ hker₀
  rw [← hker_eq] at hspan₀ hker₀
  let K := LinearMap.ker (localDiffOpAction σ M)
  let u₀ : Fin d → K := fun j ↦ ⟨HahnSeries.nilssonToExp (f j), hker_f j⟩
  let v₀ : Fin (n + 1) → K := fun j ↦ ⟨AddMonoidAlgebra.single (Q₀ j) (g₀ j), hker₀ j⟩
  have hli_u₀ : LinearIndependent ℂ u₀ :=
    LinearIndependent.of_comp K.subtype <|
      LinearIndependent.map' hli_f HahnSeries.nilssonToExp.toLinearMap
        (LinearMap.ker_eq_bot.mpr HahnSeries.nilssonToExp_injective)
  have hli_v₀ : LinearIndependent ℂ v₀ := LinearIndependent.of_comp K.subtype hli₀
  have hspan_v₀ : Submodule.span ℂ (Set.range v₀) = ⊤ :=
    span_subtype_eq_top (fun j ↦ AddMonoidAlgebra.single (Q₀ j) (g₀ j)) hker₀ hspan₀
  obtain ⟨hd, idx, hli_ext⟩ := exists_basis_extension_from_spanning v₀ hli_v₀ hspan_v₀ u₀ hli_u₀
  let Q : Fin (n + 1) → HahnSeries.IrregPoly := fun j ↦
    if _ : j.val < d then 0 else Q₀ (idx ⟨j.val - d, by omega⟩)
  let g : Fin (n + 1) → HahnSeries.NilssonRing := fun j ↦
    if h : j.val < d then f ⟨j.val, h⟩ else g₀ (idx ⟨j.val - d, by omega⟩)
  have hval_ext : ∀ j : Fin (n + 1),
      (if h : j.val < d then u₀ ⟨j.val, h⟩ else v₀ (idx ⟨j.val - d, by omega⟩)).val =
        AddMonoidAlgebra.single (Q j) (g j) := fun j ↦ by
    dsimp [Q, g, u₀, v₀]
    split_ifs <;> simp [HahnSeries.nilssonToExp_apply]
  have hli_Qg : LinearIndependent ℂ
      (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)) := by
    have hsub := LinearIndependent.map' hli_ext K.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (K.subtype ∘ fun j : Fin (n + 1) ↦
        if h : j.val < d then u₀ ⟨j.val, h⟩ else v₀ (idx ⟨j.val - d, by omega⟩)) =
        (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)) :=
      funext hval_ext
    rwa [heq] at hsub
  have hker_Qg : ∀ j : Fin (n + 1),
      AddMonoidAlgebra.single (Q j) (g j) ∈ LinearMap.ker (localDiffOpAction σ M) := fun j ↦ by
    rw [← hval_ext j]
    exact (if h : j.val < d then u₀ ⟨j.val, h⟩ else v₀ (idx ⟨j.val - d, by omega⟩)).property
  have hH_ne : Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
      (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j)) ≠ 0 :=
    HahnSeries.wronskian_eulerDerivExp_homog_ne_zero Q g hli_Qg
  have hwr_eq : HahnSeries.eulerDerivExp
      (AddMonoidAlgebra.single (∑ j : Fin (n + 1), Q j)
        (Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
          (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j)))) =
      HahnSeries.laurentToExp (a (Fin.last n)) *
        AddMonoidAlgebra.single (∑ j : Fin (n + 1), Q j)
          (Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
            (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j))) := by
    rw [← HahnSeries.wronskian_eulerDerivExp_homog]
    exact Derivation.apply_wronskian_of_mem_ker_scalarDiffOp HahnSeries.eulerDerivExp
      (fun j ↦ by rw [← hker_eq]; exact hker_Qg j)
  have hval := HahnSeries.re_coeff_zero_eq_of_eulerDerivExp_single_eq_mul hH_ne _ hwr_eq
  refine ⟨hd, Q, g, fun j ↦ ?_, hli_Qg, hker_Qg, hH_ne, ?_⟩
  · simp [Q, g, j.isLt]
  · rw [← hval, ha_coeff]
    cases σ <;> simp

end PaperLib.SiegelShidlovsky

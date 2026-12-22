module

public import PaperLib.NumberTheory.Transcendental.NilssonLocalOperator

import PaperLib.RingTheory.LaurentSeries.FuchsianSystem
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Multi-Point Nilsson Multiplicity Estimate (Bertrand--Beukers--Fischler)

This module proves the multi-point Shidlovsky--Bertrand--Beukers--Fischler multiplicity estimate
under standard Lean axioms, combining the local formal operator theory of `NilssonLocalOperator`,
the Turrittin--Levelt homogeneous fundamental matrix theorem, ordinary-point power-series
fundamental matrices, and the global residue theorem on `OnePoint ℂ`.

1. **Local Euler system matrix and minimal annihilating operator**:
   - `localEulerSystemMatrix`: converts a rational system `Y' = A Y` into the local Euler system
     `θ Y = B_σ Y` over `LaurentSeries ℂ` at every point `σ : OnePoint ℂ`.
   - Minimal row-operator annihilator `L_S` of a polynomial tuple `S : Fin N → ℂ[X]` along `A`,
     together with the left-greatest common divisor `M` of `L_S` and any nonzero annihilator `L`.
2. **Spanning of local solution kernels from fundamental matrices**:
   - `ker_localDiffOpAction_le_span_of_isHomogFundamentalEuler`: every element of
     `ker (localDiffOpAction σ L_S)` lies in the `ℂ`-span of the `N` homogeneous Nilsson-exponential
     remainders formed from any homogeneous fundamental matrix `(Q_A, V_A)` of
     `localEulerSystemMatrix σ A`.
3. **Regular-point residue nonpositivity**:
   - `re_resFinite_nonpos_of_regular_point`: at every finite point `σ₀` outside the poles of `A`,
     any monic divisor `M` of `L_S` of degree `n + 1` satisfies `Re(resFinite σ₀ (M.coeff n)) ≤ 0`.
4. **Global multi-point multiplicity estimate**:
   - `bertrand_beukers_fischler_multiplicity_estimate`: proves the uniform multi-point bound
     `∑ σ ∈ S_pts, ∑ j, nilssonOrder ... ≤ (m + 1) * (L.natDegree - d none) + c₁` with `c₁ ≥ 0`
     depending only on `(N, A, S_pts)`.
   - `bertrand_beukers_fischler_multiplicity_estimate_fintype`: universe-polymorphic finite-index
     corollary.
-/

public section

open scoped Polynomial LaurentSeries

namespace PaperLib.SiegelShidlovsky

open Sector

/-- Local `CommRing` instance on `HahnSeries.NilssonExpRing` for multiplicity estimates. -/
noncomputable local instance instCommRingNilssonExpRingNME :
    CommRing HahnSeries.NilssonExpRing :=
  @AddMonoidAlgebra.commRing HahnSeries.NilssonRing HahnSeries.IrregPoly inferInstance inferInstance

/-- Local `Algebra ℂ` instance on `HahnSeries.NilssonExpRing` for multiplicity estimates. -/
noncomputable local instance instAlgebraComplexNilssonExpRingNME :
    Algebra ℂ HahnSeries.NilssonExpRing :=
  @AddMonoidAlgebra.algebra ℂ HahnSeries.NilssonRing HahnSeries.IrregPoly _ _ _ _

/-! ### 1. Minimal Annihilating Operator and Left-GCD Construction -/

private lemma coeff_rowOpDiffOp {r : ℕ} (a : Fin r → RatFunc ℂ) (n : ℕ) :
    ((TauCeti.OreExtension.X ^ r -
        ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val :
          ComplexRatDiffOp).coeff n) =
      if n = r then (1 : RatFunc ℂ) else if h : n < r then -(a ⟨n, h⟩) else 0 := by
  rw [TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.X_pow_eq_monomial,
    TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.finsetSum_coeff]
  have hsum : (∑ k : Fin r, ((TauCeti.OreExtension.C (a k) *
        TauCeti.OreExtension.X ^ k.val : ComplexRatDiffOp).coeff n)) =
      if h : n < r then a ⟨n, h⟩ else 0 := by
    simp_rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n, h⟩]
      · simp
      · exact fun k _ hne ↦ by simp [show k.val ≠ n from fun e ↦ hne (Fin.ext e)]
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.val ≠ n from fun e ↦ h (e ▸ k.isLt)]
  rw [hsum]
  by_cases h1 : n = r
  · subst h1; simp
  · have h1' : r ≠ n := Ne.symm h1; by_cases h2 : n < r <;> simp [h1, h1', h2]

private lemma natDegree_and_leadingCoeff_rowOpDiffOp {r : ℕ} (a : Fin r → RatFunc ℂ) :
    let L₀ : ComplexRatDiffOp := TauCeti.OreExtension.X ^ r -
      ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val
    L₀.natDegree = r ∧ L₀.leadingCoeff = 1 := by
  intro L₀
  have hdeg : L₀.natDegree = r := le_antisymm
    (TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ by
      rw [coeff_rowOpDiffOp]; simp [Nat.ne_of_gt hi, Nat.not_lt.mpr hi.le])
    (TauCeti.OreExtension.le_natDegree_of_ne_zero (by rw [coeff_rowOpDiffOp]; simp))
  exact ⟨hdeg, by rw [TauCeti.OreExtension.leadingCoeff_def, hdeg, coeff_rowOpDiffOp]; simp⟩

private lemma exists_div_mod_diffOp {q : ComplexRatDiffOp} (hq : q ≠ 0) :
    ∀ p : ComplexRatDiffOp, ∃ s r : ComplexRatDiffOp,
      p = s * q + r ∧ (r = 0 ∨ r.natDegree < q.natDegree) := by
  intro p
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases hp : p = 0
    · exact ⟨0, 0, by simp [hp], Or.inl rfl⟩
    · by_cases hlt : d < q.natDegree
      · exact ⟨0, p, by simp, Or.inr (hdeg ▸ hlt)⟩
      · have hle : q.natDegree ≤ d := not_lt.mp hlt
        set k := d - q.natDegree
        set c : RatFunc ℂ := p.leadingCoeff * q.leadingCoeff⁻¹
        have hqlc : q.leadingCoeff ≠ 0 := mt TauCeti.OreExtension.leadingCoeff_eq_zero.mp hq
        have hc : c ≠ 0 := mul_ne_zero (mt TauCeti.OreExtension.leadingCoeff_eq_zero.mp hp)
          (inv_ne_zero hqlc)
        let m : ComplexRatDiffOp := TauCeti.OreExtension.monomial k c
        have hm_deg : m.natDegree = k := TauCeti.OreExtension.natDegree_monomial k hc
        have hkd : k + q.natDegree = d := Nat.sub_add_cancel hle
        have hmq_le : (m * q).natDegree ≤ d :=
          (TauCeti.OreExtension.natDegree_mul_le m q).trans_eq (by rw [hm_deg, hkd])
        have hmq_coeff : (m * q).coeff d = p.coeff d := by
          have h1 := TauCeti.OreExtension.coeff_mul_degree_add_degree m q
          rw [hm_deg, hkd, TauCeti.OreExtension.leadingCoeff_monomial] at h1
          have hid : ((AlgHom.id ℂ (RatFunc ℂ) : RatFunc ℂ → RatFunc ℂ)^[k]) q.leadingCoeff =
              q.leadingCoeff := by
            clear h1; induction k with
            | zero => rfl
            | succ _ ihn => rw [Function.iterate_succ_apply']; exact ihn
          rw [hid, show c * q.leadingCoeff = p.leadingCoeff by
            dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hqlc, mul_one],
            TauCeti.OreExtension.leadingCoeff_def, hdeg] at h1
          exact h1
        let p' : ComplexRatDiffOp := p - m * q
        by_cases hp' : p' = 0
        · exact ⟨m, 0, by rw [add_zero]; exact sub_eq_zero.mp hp', Or.inl rfl⟩
        · have hp'_lt : p'.natDegree < d := by
            by_contra hge
            have hle_d : p'.natDegree ≤ d := TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ by
              rw [TauCeti.OreExtension.coeff_sub,
                TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hi),
                TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hmq_le hi),
                sub_zero]
            have hlc0 : p'.leadingCoeff = 0 := by
              rw [TauCeti.OreExtension.leadingCoeff_def, le_antisymm hle_d (not_lt.mp hge),
                TauCeti.OreExtension.coeff_sub, hmq_coeff, sub_self]
            exact hp' (TauCeti.OreExtension.leadingCoeff_eq_zero.mp hlc0)
          obtain ⟨s', r', hp'_eq, hr'⟩ := ih p'.natDegree hp'_lt p' rfl
          exact ⟨m + s', r', by
            calc p = m * q + p' := (add_sub_cancel _ _).symm
              _ = m * q + (s' * q + r') := by rw [hp'_eq]
              _ = (m + s') * q + r' := by rw [add_mul, add_assoc], hr'⟩

private lemma exists_left_gcd_diffOp {L₁ L₂ : ComplexRatDiffOp}
    (hL₁ : L₁.leadingCoeff = 1) (hL₂ : L₂ ≠ 0) :
    ∃ (M U V Q₁ Q₂ : ComplexRatDiffOp),
      M.leadingCoeff = 1 ∧ M = U * L₁ + V * L₂ ∧ L₁ = Q₁ * M ∧ L₂ = Q₂ * M ∧
      M.natDegree ≤ L₁.natDegree ∧ M.natDegree ≤ L₂.natDegree := by
  classical
  have hL₁_ne : L₁ ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, TauCeti.OreExtension.leadingCoeff_zero] at hL₁)
  let P : ℕ → Prop := fun d ↦
    ∃ M : ComplexRatDiffOp, M ≠ 0 ∧ M.natDegree = d ∧ ∃ U V, M = U * L₁ + V * L₂
  have hP_ex : ∃ d, P d := ⟨L₁.natDegree, L₁, hL₁_ne, rfl, 1, 0, by simp⟩
  let d₀ := Nat.find hP_ex
  obtain ⟨M₀, hM₀_ne, hM₀_deg, U₀, V₀, hM₀_eq⟩ := Nat.find_spec hP_ex
  have hM₀_lc : M₀.leadingCoeff ≠ 0 := mt TauCeti.OreExtension.leadingCoeff_eq_zero.mp hM₀_ne
  let c : RatFunc ℂ := M₀.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero hM₀_lc
  let M : ComplexRatDiffOp := TauCeti.OreExtension.C c * M₀
  have hC_ne : (TauCeti.OreExtension.C c : ComplexRatDiffOp) ≠ 0 := fun h0 ↦
    hc (by simpa [TauCeti.OreExtension.coeff_C] using
      congrArg (fun p : ComplexRatDiffOp ↦ p.coeff 0) h0)
  have _ : NoZeroDivisors ComplexRatDiffOp :=
    TauCeti.OreExtension.noZeroDivisors Function.injective_id
  have hM_ne : M ≠ 0 := mul_ne_zero hC_ne hM₀_ne
  have hM_deg : M.natDegree = d₀ := by
    rw [TauCeti.OreExtension.natDegree_mul Function.injective_id hC_ne hM₀_ne,
      TauCeti.OreExtension.natDegree_C, zero_add, hM₀_deg]
  have hM_lc : M.leadingCoeff = 1 := by
    rw [TauCeti.OreExtension.leadingCoeff_mul Function.injective_id,
      TauCeti.OreExtension.natDegree_C, TauCeti.OreExtension.leadingCoeff_C]
    simpa [c] using inv_mul_cancel₀ hM₀_lc
  let U : ComplexRatDiffOp := TauCeti.OreExtension.C c * U₀
  let V : ComplexRatDiffOp := TauCeti.OreExtension.C c * V₀
  have hM_eq : M = U * L₁ + V * L₂ := by
    dsimp [M, U, V]; rw [hM₀_eq, mul_add, mul_assoc, mul_assoc]
  have hdvd : ∀ L : ComplexRatDiffOp, (∃ A B, L = A * L₁ + B * L₂) → ∃ Q, L = Q * M := by
    intro L ⟨A, B, hL_eq⟩
    obtain ⟨Q, R, hQR, hR⟩ := exists_div_mod_diffOp hM_ne L
    rcases hR with rfl | hR_lt
    · exact ⟨Q, by simpa using hQR⟩
    · by_contra hno
      have hR_ne : R ≠ 0 := fun h0 ↦ hno ⟨Q, by simpa [h0] using hQR⟩
      have hR_comb : ∃ A' B', R = A' * L₁ + B' * L₂ :=
        ⟨A - Q * U, B - Q * V, by
          have h1 : R = L - Q * M := eq_sub_of_add_eq' hQR.symm
          rw [h1, hL_eq, hM_eq]; noncomm_ring⟩
      have hlt_d₀ : R.natDegree < Nat.find hP_ex := by
        dsimp only [d₀] at hM_deg; rw [← hM_deg]; exact hR_lt
      exact Nat.find_min hP_ex hlt_d₀ ⟨R, hR_ne, rfl, hR_comb⟩
  obtain ⟨Q₁, hQ₁⟩ := hdvd L₁ ⟨1, 0, by simp⟩
  obtain ⟨Q₂, hQ₂⟩ := hdvd L₂ ⟨0, 1, by simp⟩
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hL₁_ne (by rw [hQ₁, h0, zero_mul])
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hL₂ (by rw [hQ₂, h0, zero_mul])
  exact ⟨M, U, V, Q₁, Q₂, hM_lc, hM_eq, hQ₁, hQ₂,
    by rw [hQ₁, TauCeti.OreExtension.natDegree_mul Function.injective_id hQ₁_ne hM_ne]
       exact Nat.le_add_left _ _,
    by rw [hQ₂, TauCeti.OreExtension.natDegree_mul Function.injective_id hQ₂_ne hM_ne]
       exact Nat.le_add_left _ _⟩

/-! ### 2. Local Euler System Matrix and Spanning of `ker (localDiffOpAction σ L_S)` -/

/-- Local Euler system matrix `B_σ` over `LaurentSeries ℂ` associated to `Y' = A Y` at
`σ : OnePoint ℂ`: `t * laurentAtFinite σ₀ A` at finite points `some σ₀` and
`(-t⁻¹) * laurentAtInfty A` at `none`. -/
noncomputable def localEulerSystemMatrix (σ : OnePoint ℂ) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
  match σ with
  | some σ₀ => Matrix.of fun i j ↦
      HahnSeries.single (1 : ℤ) (1 : ℂ) * RatFunc.laurentAtFinite σ₀ (A i j)
  | none => Matrix.of fun i j ↦
      HahnSeries.single (-1 : ℤ) (-1 : ℂ) * RatFunc.laurentAtInfty (A i j)

/-- Definitional equality for `localEulerSystemMatrix`. -/
theorem localEulerSystemMatrix_def (σ : OnePoint ℂ) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) :
    localEulerSystemMatrix σ A =
      match σ with
      | some σ₀ => Matrix.of fun i j ↦
          HahnSeries.single (1 : ℤ) (1 : ℂ) * RatFunc.laurentAtFinite σ₀ (A i j)
      | none => Matrix.of fun i j ↦
          HahnSeries.single (-1 : ℤ) (-1 : ℂ) * RatFunc.laurentAtInfty (A i j) := by rfl

/-- Entry formula for `localEulerSystemMatrix` at a finite point `some σ₀`. -/
@[simp, grind =]
theorem localEulerSystemMatrix_some (σ₀ : ℂ) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) (i j : Fin N) :
    localEulerSystemMatrix (some σ₀) A i j =
      HahnSeries.single (1 : ℤ) (1 : ℂ) * RatFunc.laurentAtFinite σ₀ (A i j) := by rfl

/-- Entry formula for `localEulerSystemMatrix` at infinity `none`. -/
@[simp, grind =]
theorem localEulerSystemMatrix_none {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) (i j : Fin N) :
    localEulerSystemMatrix (none : OnePoint ℂ) A i j =
      HahnSeries.single (-1 : ℤ) (-1 : ℂ) * RatFunc.laurentAtInfty (A i j) := by rfl

private noncomputable def laurentAtExpAlgHom (σ : OnePoint ℂ) :
    RatFunc ℂ →ₐ[ℂ] HahnSeries.NilssonExpRing :=
  { HahnSeries.laurentToExp.toRingHom.comp (laurentAt σ) with
    commutes' := fun c ↦ by
      change HahnSeries.laurentToExp (laurentAt σ (RatFunc.C c)) =
        algebraMap ℂ HahnSeries.NilssonExpRing c
      have hC : laurentAt σ (RatFunc.C c) = HahnSeries.C c := by
        cases σ with
        | coe σ₀ =>
          rw [show (σ₀ : OnePoint ℂ) = some σ₀ from rfl, laurentAt_some]
          exact RatFunc.laurentAtFinite_C σ₀ c
        | infty =>
          rw [show (OnePoint.infty : OnePoint ℂ) = none from rfl, laurentAt_none]
          exact RatFunc.laurentAtInfty_C c
      rw [hC, ← LaurentSeries.algebraMap_apply ℂ c]
      exact HahnSeries.laurentToExp.commutes c }

private lemma laurentAtExpAlgHom_apply (σ : OnePoint ℂ) (r : RatFunc ℂ) :
    laurentAtExpAlgHom σ r = HahnSeries.laurentToExp (laurentAt σ r) := rfl

private lemma laurentAtExpAlgHom_injective (σ : OnePoint ℂ) :
    Function.Injective (laurentAtExpAlgHom σ) := by
  refine HahnSeries.laurentToExp_injective.comp ?_
  cases σ with
  | coe σ₀ =>
    rw [show (σ₀ : OnePoint ℂ) = some σ₀ from rfl, laurentAt_some]
    exact RatFunc.laurentAtFinite_injective σ₀
  | infty =>
    rw [show (OnePoint.infty : OnePoint ℂ) = none from rfl, laurentAt_none]
    exact RatFunc.laurentAtInfty_injective

private lemma laurentAtExpAlgHom_deriv (σ : OnePoint ℂ) (r : RatFunc ℂ) :
    laurentAtExpAlgHom σ (ratFuncDeriv ℂ r) = dzFormalExp σ (laurentAtExpAlgHom σ r) := by
  rw [laurentAtExpAlgHom_apply, laurentAtExpAlgHom_apply, ratFuncDeriv_apply,
    dzFormalExp_laurentToExp_laurentAt]

private lemma isVecSolution_dzFormalExp_of_isHomogFundamentalEuler (σ : OnePoint ℂ) {N : ℕ}
    {A : Matrix (Fin N) (Fin N) (RatFunc ℂ)} {Q_A : Fin N → HahnSeries.IrregPoly}
    {V_A : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    (hfund : LaurentSeries.IsHomogFundamentalEuler (localEulerSystemMatrix σ A) Q_A V_A)
    (j : Fin N) :
    (dzFormalExp σ).IsVecSolution (A.map (laurentAtExpAlgHom σ))
      (fun i ↦ AddMonoidAlgebra.single (Q_A j) (V_A i j)) := by
  have hsol := ((LaurentSeries.isHomogFundamentalEuler_iff _ _ _).mp hfund).2 j
  rw [Derivation.isVecSolution_iff_forall] at hsol ⊢
  intro i
  have hi := hsol i
  cases σ with
  | coe σ₀ =>
    rw [show (σ₀ : OnePoint ℂ) = some σ₀ from rfl] at hi ⊢
    rw [dzFormalExp_some_apply, hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.map_apply, localEulerSystemMatrix_some]
    rw [← mul_assoc]
    congr 1
    rw [← map_mul]
    change HahnSeries.laurentToExp _ = HahnSeries.laurentToExp (laurentAt (some σ₀) (A i k))
    rw [laurentAt_some]
    congr 1
    rw [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul]
  | infty =>
    rw [show (OnePoint.infty : OnePoint ℂ) = none from rfl] at hi ⊢
    rw [dzFormalExp_none_apply, hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.map_apply, localEulerSystemMatrix_none]
    rw [← mul_assoc]
    congr 1
    rw [← map_mul]
    change HahnSeries.laurentToExp _ =
      HahnSeries.laurentToExp (laurentAt (none : OnePoint ℂ) (A i k))
    rw [laurentAt_none]
    congr 1
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, HahnSeries.single_zero_one, one_mul]

private lemma addMonoidAlgebra_single_sum_nme {ι : Type*} (s : Finset ι)
    (Q : HahnSeries.IrregPoly) (f : ι → HahnSeries.NilssonRing) :
    (∑ i ∈ s, AddMonoidAlgebra.single Q (f i)) = AddMonoidAlgebra.single Q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, AddMonoidAlgebra.single_add]

private lemma addMonoidAlgebra_single_prod_nme {ι : Type*} (s : Finset ι)
    (Q : ι → HahnSeries.IrregPoly) (f : ι → HahnSeries.NilssonRing) :
    (∏ i ∈ s, AddMonoidAlgebra.single (Q i) (f i)) =
      AddMonoidAlgebra.single (∑ i ∈ s, Q i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      AddMonoidAlgebra.single_mul_single]

private lemma det_single_cols {N : ℕ} (Q : Fin N → HahnSeries.IrregPoly)
    (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing) :
    (Matrix.of fun i j : Fin N ↦ AddMonoidAlgebra.single (Q j) (V i j)).det =
      AddMonoidAlgebra.single (∑ j : Fin N, Q j) V.det := by
  rw [Matrix.det_apply, Matrix.det_apply, ← addMonoidAlgebra_single_sum_nme]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Matrix.of_apply]
  rw [addMonoidAlgebra_single_prod_nme]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private lemma exists_col_submatrix_det_ne_zero {K : Type*} [Field K] {r N : ℕ}
    (M : Matrix (Fin r) (Fin N) K) (hli : LinearIndependent K (fun k : Fin r ↦ M k)) :
    ∃ p : Fin r → Fin N, (M.submatrix id p).det ≠ 0 := by
  let col : Fin N → (Fin r → K) := fun j k ↦ M k j
  let U : Submodule K (Fin r → K) := Submodule.span K (Set.range col)
  have hU_top : U = ⊤ := by
    by_contra hne
    have _ : Nontrivial ((Fin r → K) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨x, hx⟩ := exists_ne (0 : (Fin r → K) ⧸ U)
    let b := Module.Basis.ofVectorSpace K ((Fin r → K) ⧸ U)
    have hrepr_ne : b.repr x ≠ 0 := fun h0 ↦ hx (b.repr.injective (by simpa using h0))
    have hex_idx : ∃ idx, b.repr x idx ≠ 0 := by
      by_contra h; push Not at h; exact hrepr_ne (Finsupp.ext h)
    obtain ⟨idx, hidx⟩ := hex_idx
    let φ : (Fin r → K) →ₗ[K] K := (b.coord idx).comp U.mkQ
    let v : Fin r → K := fun k ↦ φ (Pi.single k 1)
    have hv_zero : ∑ k : Fin r, v k • M k = 0 := by
      ext j
      rw [Finset.sum_apply]
      have hcol_mem : col j ∈ U := Submodule.subset_span ⟨j, rfl⟩
      have hφ_zero : φ (col j) = 0 := by
        have hq : U.mkQ (col j) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hcol_mem
        simp [φ, hq]
      have hcol_eq : col j = ∑ k : Fin r, M k j • Pi.single k (1 : K) := by
        ext k; simp [col, Pi.single_apply]
      rw [hcol_eq, map_sum] at hφ_zero
      simpa [v, mul_comm] using hφ_zero
    have hv_eq : ∀ k : Fin r, v k = 0 := Fintype.linearIndependent_iff.mp hli v hv_zero
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U x
    have hy_eq : y = ∑ k : Fin r, y k • Pi.single k (1 : K) := by
      ext k; simp [Pi.single_apply]
    have hφy : φ y = 0 := by
      rw [hy_eq, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [v, hv_eq k]
    exact hidx hφy
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent K (Set.range col)
  rw [show Submodule.span K (Set.range col) = ⊤ from hU_top] at hspan_s
  let b : Module.Basis s K (Fin r → K) := Module.Basis.mk hli_s
    (le_of_eq (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hspan_s.symm))
  have _ : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose p hp using fun j : Fin r ↦ hs_sub (e j).property
  refine ⟨p, ?_⟩
  let B : Matrix (Fin r) (Fin r) K := M.submatrix id p
  have hli_cols : LinearIndependent K (fun j : Fin r ↦ fun k : Fin r ↦ B k j) := by
    have heq : (fun j : Fin r ↦ fun k : Fin r ↦ B k j) = (fun x : s ↦ x.val) ∘ e := funext hp
    rw [heq]; exact hli_s.comp e e.injective
  have hinj : Function.Injective (Matrix.mulVecLin B) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hsum : ∑ j : Fin r, x j • (fun k : Fin r ↦ B k j) = 0 := by
      ext k; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hx k
    exact funext (Fintype.linearIndependent_iff.mp hli_cols x hsum)
  let eqv : (Fin r → K) ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin B) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B_inv : Matrix (Fin r) (Fin r) K := Matrix.of fun i j ↦ eqv.symm (Pi.single j 1) i
  have hmul_one : B * B_inv = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have h := congrFun (eqv.apply_symm_apply (Pi.single j (1 : K))) i
    change Matrix.mulVec B (eqv.symm (Pi.single j (1 : K))) i =
      (Pi.single j (1 : K) : Fin r → K) i at h
    rw [Matrix.mulVec, dotProduct] at h
    simpa [B_inv, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hdet_mul : B.det * B_inv.det = 1 := by
    rw [← Matrix.det_mul, hmul_one, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet_mul

private lemma det_mul_eq_zero_of_lt {R : Type*} [CommRing R] {d r : ℕ} (hd : d < r)
    (W : Matrix (Fin r) (Fin d) R) (D : Matrix (Fin d) (Fin r) R) : (W * D).det = 0 := by
  let Wp : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j ↦ if h : j.val < d then W i ⟨j.val, h⟩ else 0
  let Dp : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun j k ↦ if h : j.val < d then D ⟨j.val, h⟩ k else 0
  have hmul : W * D = Wp * Dp := by
    ext i k
    simp only [Matrix.mul_apply, Wp, Dp, Matrix.of_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin r ↦ j.val < d))]
    · refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin d))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, lt_trans j.isLt hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
        (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
    · intro j _ hj
      have hnot : ¬ j.val < d := by simpa using hj
      simp [hnot]
  rw [hmul, Matrix.det_mul,
    Matrix.det_eq_zero_of_column_eq_zero ⟨d, hd⟩ (fun i ↦ by simp [Wp]), zero_mul]

/-- **Spanning of the local kernel from a homogeneous fundamental matrix**: if `L_S` is the minimal
monic row-operator annihilator of `S : Fin N → ℂ[X]` along `A` of order `r ≥ 1`, and `(Q_A, V_A)`
is any homogeneous fundamental matrix of `localEulerSystemMatrix σ A`, then
`ker (localDiffOpAction σ L_S)` is contained in the `ℂ`-span of the `N` homogeneous elements
`single (Q_A j) (∑ i, laurentToNilsson (laurentAt σ (S i)) * V_A i j)`. -/
theorem ker_localDiffOpAction_le_span_of_isHomogFundamentalEuler (σ : OnePoint ℂ) {N r : ℕ}
    (hr : 1 ≤ r) (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) (S : Fin N → Polynomial ℂ)
    (a : Fin r → RatFunc ℂ)
    (hli : LinearIndependent (RatFunc ℂ)
      (fun k : Fin r ↦ (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k.val]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))))
    (hrel : (Derivation.rowOp (ratFuncDeriv ℂ) A)^[r]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) =
      ∑ k : Fin r, a k • (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k.val]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)))
    {Q_A : Fin N → HahnSeries.IrregPoly} {V_A : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    (hfund : LaurentSeries.IsHomogFundamentalEuler (localEulerSystemMatrix σ A) Q_A V_A) :
    LinearMap.ker (localDiffOpAction σ
      (TauCeti.OreExtension.X ^ r -
        ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val)) ≤
      Submodule.span ℂ (Set.range fun j : Fin N ↦
        AddMonoidAlgebra.single (Q_A j)
          (∑ i : Fin N, HahnSeries.laurentToNilsson
            (laurentAt σ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A i j)) := by
  let L_S : ComplexRatDiffOp := TauCeti.OreExtension.X ^ r -
    ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val
  let v : ℕ → Fin N → RatFunc ℂ := fun k ↦
    (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k] (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))
  let Φ : Matrix (Fin N) (Fin N) HahnSeries.NilssonExpRing :=
    Matrix.of fun i j ↦ AddMonoidAlgebra.single (Q_A j) (V_A i j)
  let R_vec : Fin N → HahnSeries.NilssonExpRing := fun j ↦
    AddMonoidAlgebra.single (Q_A j)
      (∑ i : Fin N, HahnSeries.laurentToNilsson
        (laurentAt σ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A i j)
  have hR_dot (j : Fin N) : R_vec j = (laurentAtExpAlgHom σ ∘ v 0) ⬝ᵥ (fun i ↦ Φ i j) := by
    dsimp [R_vec, v, Φ, dotProduct]
    rw [← addMonoidAlgebra_single_sum_nme]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laurentAtExpAlgHom_apply, HahnSeries.laurentToExp_apply,
      AddMonoidAlgebra.single_mul_single, zero_add]
  have hR_iter (k : ℕ) (j : Fin N) :
      (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k] (R_vec j) =
        ∑ i : Fin N, laurentAtExpAlgHom σ (v k i) * Φ i j := by
    rw [hR_dot j]
    exact Derivation.iterate_map_dotProduct_of_isVecSolution (ratFuncDeriv ℂ) (dzFormalExp σ)
      (laurentAtExpAlgHom σ) (laurentAtExpAlgHom_deriv σ)
      (isVecSolution_dzFormalExp_of_isHomogFundamentalEuler σ hfund j) k (v 0)
  have hR_mem (j : Fin N) : R_vec j ∈ LinearMap.ker (localDiffOpAction σ L_S) := by
    rw [LinearMap.mem_ker]
    dsimp [L_S]
    rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
    simp_rw [map_mul, mul_apply_eq_comp, localDiffOpAction_C, localDiffOpAction_X_pow]
    rw [hR_iter r j]
    have hsum : (∑ k : Fin r, HahnSeries.laurentToExp (laurentAt σ (a k)) *
          (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k.val]
            (R_vec j)) =
        ∑ i : Fin N, laurentAtExpAlgHom σ (v r i) * Φ i j := by
      simp_rw [hR_iter, ← laurentAtExpAlgHom_apply, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      simp_rw [← map_mul]
      rw [← map_sum]
      congr 2
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hrel i).symm
    rw [hsum, sub_self]
  let K := LinearMap.ker (localDiffOpAction σ L_S)
  let W := Submodule.span ℂ (Set.range R_vec)
  have hW_le : W ≤ K := Submodule.span_le.mpr (Set.range_subset_iff.mpr hR_mem)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_rowOpDiffOp a
  have ⟨hfinK, hrankK⟩ := finiteDimensional_and_finrank_ker_localDiffOpAction σ hlc hdeg
  have _ : FiniteDimensional ℂ K := hfinK
  have _ : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  suffices hrankW : r' + 1 ≤ Module.finrank ℂ W by
    exact le_of_eq (Submodule.eq_of_le_of_finrank_eq hW_le
      ((le_antisymm ((Submodule.finrank_mono hW_le).trans_eq hrankK) hrankW).trans
        hrankK.symm)).symm
  by_contra hlt; push Not at hlt
  set d_span := Module.finrank ℂ W
  let bW := Module.finBasis ℂ W
  let w : Fin d_span → HahnSeries.NilssonExpRing := fun l ↦ (bW l).val
  let c : Fin d_span → Fin N → ℂ := fun l j ↦ bW.repr ⟨R_vec j, Submodule.subset_span ⟨j, rfl⟩⟩ l
  have hR_comb (j : Fin N) : R_vec j = ∑ l : Fin d_span, c l j • w l := by
    have h1 := congrArg Subtype.val (bW.sum_repr ⟨R_vec j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h1
    exact h1.symm
  let V_row : Matrix (Fin (r' + 1)) (Fin N) (RatFunc ℂ) := Matrix.of fun k i ↦ v k.val i
  let W_mat : Matrix (Fin (r' + 1)) (Fin d_span) HahnSeries.NilssonExpRing :=
    Matrix.of fun k l ↦
      (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k.val] (w l)
  let C_mat : Matrix (Fin d_span) (Fin N) HahnSeries.NilssonExpRing :=
    Matrix.of fun l j ↦ algebraMap ℂ HahnSeries.NilssonExpRing (c l j)
  have hdz_iter_linear (k : ℕ) (f : Fin d_span → ℂ) :
      (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k]
        (∑ l : Fin d_span, f l • w l) =
      ∑ l : Fin d_span, f l •
        (dzFormalExp σ : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k] (w l) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [(dzFormalExp σ).map_smul, Function.iterate_succ_apply']
  have hmat_eq : V_row.map (laurentAtExpAlgHom σ) * Φ = W_mat * C_mat := by
    refine Matrix.ext fun k j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, V_row, W_mat, C_mat, Matrix.of_apply]
    rw [← hR_iter k.val j, hR_comb j, hdz_iter_linear]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Algebra.smul_def, mul_comm]
  have hmul_adj : Φ.det • V_row.map (laurentAtExpAlgHom σ) = W_mat * (C_mat * Φ.adjugate) := by
    calc Φ.det • V_row.map (laurentAtExpAlgHom σ)
        = V_row.map (laurentAtExpAlgHom σ) * (Φ.det • (1 : Matrix (Fin N) (Fin N) _)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = V_row.map (laurentAtExpAlgHom σ) * (Φ * Φ.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (V_row.map (laurentAtExpAlgHom σ) * Φ) * Φ.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = W_mat * (C_mat * Φ.adjugate) := by rw [hmat_eq, Matrix.mul_assoc]
  obtain ⟨p, hp_det⟩ := exists_col_submatrix_det_ne_zero V_row hli
  have hsub_eq : Φ.det • (V_row.submatrix id p).map (laurentAtExpAlgHom σ) =
      W_mat * ((C_mat * Φ.adjugate).submatrix id p) := by
    refine Matrix.ext fun k j ↦ ?_
    simpa [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply] using
      congrFun (congrFun hmul_adj k) (p j)
  have hdet_lhs : (Φ.det • (V_row.submatrix id p).map (laurentAtExpAlgHom σ)).det =
      Φ.det ^ (r' + 1) * laurentAtExpAlgHom σ (V_row.submatrix id p).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    congr 1
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      simp [h, map_prod, Matrix.map_apply]
  have hΦ_det_nzd : Φ.det ∈ nonZeroDivisors HahnSeries.NilssonExpRing := by
    rw [det_single_cols Q_A V_A]
    exact TauCeti.AddMonoidAlgebra.single_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_of_ne_zero
        ((LaurentSeries.isHomogFundamentalEuler_iff _ _ _).mp hfund).1)
  have hΦ_pow_nzd : Φ.det ^ (r' + 1) ∈ nonZeroDivisors HahnSeries.NilssonExpRing :=
    Submonoid.pow_mem (nonZeroDivisors HahnSeries.NilssonExpRing) hΦ_det_nzd (r' + 1)
  have hsub_ne : laurentAtExpAlgHom σ (V_row.submatrix id p).det ≠ 0 := fun h0 ↦
    hp_det (laurentAtExpAlgHom_injective σ (by rw [h0, map_zero]))
  have hprod_zero : Φ.det ^ (r' + 1) * laurentAtExpAlgHom σ (V_row.submatrix id p).det = 0 := by
    rw [← hdet_lhs, hsub_eq, det_mul_eq_zero_of_lt hlt]
  exact hsub_ne ((mem_nonZeroDivisors_iff_right.mp hΦ_pow_nzd) _ (by rwa [mul_comm]))

private lemma nilssonValReal_smul_complex {c : ℂ} (hc : c ≠ 0) {P : HahnSeries.NilssonRing}
    (hP : P ≠ 0) : HahnSeries.nilssonValReal (c • P) = HahnSeries.nilssonValReal P := by
  have hsmul : c • P = Polynomial.C (HahnSeries.C c) * P := by
    ext k; simp [Polynomial.coeff_C_mul]
  have hCc : (HahnSeries.C c : HahnSeries.ComplexHahn) ≠ 0 := fun h0 ↦
    hc (by simpa using congrArg (fun f : HahnSeries.ComplexHahn ↦ f.coeff 0) h0)
  rw [hsmul, HahnSeries.nilssonValReal_mul (Polynomial.C_ne_zero.mpr hCc) hP,
    HahnSeries.nilssonValReal_C hCc, HahnSeries.order_C]
  simp

private lemma le_order_of_le_orderTop_laurent {f : LaurentSeries ℂ} (hf : f ≠ 0) {k : ℤ}
    (hk : (k : WithTop ℤ) ≤ f.orderTop) : k ≤ f.order := by
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf] at hk
  exact WithTop.coe_le_coe.mp hk

private lemma homog_mem_span_single_decomp {N : ℕ}
    {Q_A : Fin N → HahnSeries.IrregPoly} {h_vec : Fin N → HahnSeries.NilssonRing}
    {Q : HahnSeries.IrregPoly} {g : HahnSeries.NilssonRing} (hg : g ≠ 0)
    (hmem : AddMonoidAlgebra.single Q g ∈
      Submodule.span ℂ (Set.range fun j : Fin N ↦ AddMonoidAlgebra.single (Q_A j) (h_vec j)))
    {b : ℝ} (hb : ∀ j : Fin N, h_vec j ≠ 0 → b ≤ HahnSeries.nilssonValReal (h_vec j)) :
    (∃ j₀ : Fin N, Q = Q_A j₀) ∧ b ≤ HahnSeries.nilssonValReal g := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hcoeffQ : g = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Q_A j = Q), c j • h_vec j := by
    have h := congrArg (fun x : HahnSeries.NilssonExpRing ↦ x.coeff Q) hc.symm
    have hlhs : (AddMonoidAlgebra.single Q g).coeff Q = g := by
      simp [AddMonoidAlgebra.coeff_single]
    have hrhs : (∑ j : Fin N, c j • AddMonoidAlgebra.single (Q_A j) (h_vec j)).coeff Q =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Q_A j = Q), c j • h_vec j := by
      rw [AddMonoidAlgebra.coeff_sum]
      change FunLike.evalAddMonoidHom _ Q
        (∑ j : Fin N, (c j • AddMonoidAlgebra.single (Q_A j) (h_vec j)).coeff) = _
      rw [map_sum]
      simp only [FunLike.evalAddMonoidHom_apply, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul,
        Pi.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_ite, smul_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ eq_comm) fun _ _ ↦ rfl
    rw [hlhs, hrhs] at h; exact h
  have hex : ∃ j₀ : Fin N, Q = Q_A j₀ := by
    by_contra hno; push Not at hno
    have hemp : Finset.univ.filter (fun j : Fin N ↦ Q_A j = Q) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ (hno j).symm
    rw [hemp, Finset.sum_empty] at hcoeffQ
    exact hg hcoeffQ
  refine ⟨hex, ?_⟩
  rw [hcoeffQ] at hg ⊢
  refine HahnSeries.nilssonValReal_sum_ge _ _ _ hg fun j _ hcj ↦ ?_
  have hc_ne : c j ≠ 0 := fun h0 ↦ hcj (by rw [h0, zero_smul])
  have hj_ne : h_vec j ≠ 0 := fun h0 ↦ hcj (by rw [h0, smul_zero])
  rw [nilssonValReal_smul_complex hc_ne hj_ne]
  exact hb j hj_ne

private lemma homog_mem_span_single_bounds_some (σ₀ : ℂ) {N : ℕ}
    {S : Fin N → Polynomial ℂ} {Q_A : Fin N → HahnSeries.IrregPoly}
    {V_A : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    {Q : HahnSeries.IrregPoly} {g : HahnSeries.NilssonRing} (hg : g ≠ 0)
    (hmem : AddMonoidAlgebra.single Q g ∈ Submodule.span ℂ (Set.range fun j : Fin N ↦
      AddMonoidAlgebra.single (Q_A j)
        (∑ i : Fin N, HahnSeries.laurentToNilsson
          (laurentAt (some σ₀) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A i j)))
    {v_min : ℝ} (hv_min : ∀ i j : Fin N, v_min ≤ HahnSeries.nilssonValReal (V_A i j)) :
    (∃ j₀ : Fin N, Q = Q_A j₀) ∧ v_min ≤ HahnSeries.nilssonValReal g := by
  refine homog_mem_span_single_decomp hg hmem fun j hj ↦
    HahnSeries.nilssonValReal_sum_ge Finset.univ _ _ hj fun i _ hi ↦ ?_
  have hL_ne := left_ne_zero_of_mul hi
  have hV_ne := right_ne_zero_of_mul hi
  have hSi_ne : laurentAt (some σ₀) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) ≠ 0 := fun h0 ↦
    hL_ne (by rw [h0, map_zero])
  rw [HahnSeries.nilssonValReal_mul hL_ne hV_ne, HahnSeries.nilssonValReal_laurentToNilsson hSi_ne]
  have hord : (0 : ℤ) ≤
      (laurentAt (some σ₀) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))).order :=
    le_order_of_le_orderTop_laurent hSi_ne (by
      rw [laurentAt_some]
      exact RatFunc.zero_le_orderTop_laurentAtFinite_of_eval_ne_zero (by simp))
  have hordR : (0 : ℝ) ≤
      ((laurentAt (some σ₀) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))).order : ℝ) := by
    exact_mod_cast hord
  linarith [hv_min i j]

private lemma homog_mem_span_single_bounds_none {N : ℕ}
    {S : Fin N → Polynomial ℂ} {Q_A : Fin N → HahnSeries.IrregPoly}
    {V_A : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    {Q : HahnSeries.IrregPoly} {g : HahnSeries.NilssonRing} (hg : g ≠ 0)
    (hmem : AddMonoidAlgebra.single Q g ∈ Submodule.span ℂ (Set.range fun j : Fin N ↦
      AddMonoidAlgebra.single (Q_A j)
        (∑ i : Fin N, HahnSeries.laurentToNilsson
          (laurentAt (none : OnePoint ℂ)
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A i j)))
    {v_min : ℝ} (hv_min : ∀ i j : Fin N, v_min ≤ HahnSeries.nilssonValReal (V_A i j))
    {m : ℕ} (hS : ∀ i : Fin N, (S i).natDegree ≤ m) :
    (∃ j₀ : Fin N, Q = Q_A j₀) ∧ -(m : ℝ) + v_min ≤ HahnSeries.nilssonValReal g := by
  refine homog_mem_span_single_decomp hg hmem fun j hj ↦
    HahnSeries.nilssonValReal_sum_ge Finset.univ _ _ hj fun i _ hi ↦ ?_
  have hL_ne := left_ne_zero_of_mul hi
  have hV_ne := right_ne_zero_of_mul hi
  have hSi_laur_ne : laurentAt (none : OnePoint ℂ)
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) ≠ 0 := fun h0 ↦ hL_ne (by rw [h0, map_zero])
  have hSi_ne : S i ≠ 0 := fun h0 ↦ hSi_laur_ne (by simp [h0])
  rw [HahnSeries.nilssonValReal_mul hL_ne hV_ne,
    HahnSeries.nilssonValReal_laurentToNilsson hSi_laur_ne, laurentAt_none,
    RatFunc.order_laurentAtInfty_algebraMap hSi_ne]
  have hdegR : ((S i).natDegree : ℝ) ≤ (m : ℝ) := by exact_mod_cast hS i
  push_cast; linarith [hv_min i j]

/-! ### 3. Regular Finite Points: Residue Nonpositivity -/

private lemma orderTop_derivative_iterate_ge_zero {f : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) (k : ℕ) :
    (0 : WithTop ℤ) ≤ ((LaurentSeries.derivative ℂ)^[k] f).orderTop := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact LaurentSeries.zero_le_orderTop_derivative ih

private lemma orderTop_sum_ge_zero {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ)
    (h : ∀ i ∈ s, (0 : WithTop ℤ) ≤ (f i).orderTop) :
    (0 : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).trans
      HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_prod_ge_zero {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ)
    (h : ∀ i ∈ s, (0 : WithTop ℤ) ≤ (f i).orderTop) :
    (0 : WithTop ℤ) ≤ (∏ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, HahnSeries.orderTop_mul]
    simpa using add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma orderTop_det_ge_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) (LaurentSeries ℂ))
    (hM : ∀ i j, (0 : WithTop ℤ) ≤ (M i j).orderTop) :
    (0 : WithTop ℤ) ≤ M.det.orderTop := by
  rw [Matrix.det_apply]
  refine orderTop_sum_ge_zero Finset.univ _ fun π _ ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]; exact orderTop_prod_ge_zero Finset.univ _ fun i _ ↦ hM (π i) i
  · rw [h, Units.neg_smul, one_smul, HahnSeries.orderTop_neg]
    exact orderTop_prod_ge_zero Finset.univ _ fun i _ ↦ hM (π i) i

private lemma dzFormalExp_some_iterate_laurentToExp (σ₀ : ℂ) (k : ℕ) (f : LaurentSeries ℂ) :
    (dzFormalExp (some σ₀) : HahnSeries.NilssonExpRing → HahnSeries.NilssonExpRing)^[k]
      (HahnSeries.laurentToExp f) =
      HahnSeries.laurentToExp ((LaurentSeries.derivative ℂ)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dzFormalExp_some_laurentToExp,
      Function.iterate_succ_apply']

/-- **Regular-point residue nonpositivity**: if `σ₀ : ℂ` is not a pole of `A`, and `M` is a monic
differential operator of degree `n + 1` whose local solution kernel at `some σ₀` is contained in
that of a minimal row-operator annihilator `L_S` of `S` along `A`, then
`Re(resFinite σ₀ (M.coeff n)) ≤ 0`. -/
theorem re_resFinite_nonpos_of_regular_point (σ₀ : ℂ) {N r n : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (hA : ∀ i j, (A i j).denom.eval σ₀ ≠ 0)
    (S : Fin N → Polynomial ℂ) (a : Fin r → RatFunc ℂ)
    (hli : LinearIndependent (RatFunc ℂ)
      (fun k : Fin r ↦ (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k.val]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))))
    (hrel : (Derivation.rowOp (ratFuncDeriv ℂ) A)^[r]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) =
      ∑ k : Fin r, a k • (Derivation.rowOp (ratFuncDeriv ℂ) A)^[k.val]
        (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)))
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) (hdeg : M.natDegree = n + 1)
    (hker : LinearMap.ker (localDiffOpAction (some σ₀) M) ≤
      LinearMap.ker (localDiffOpAction (some σ₀)
        (TauCeti.OreExtension.X ^ r -
          ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val))) :
    (RatFunc.resFinite σ₀ (M.coeff n)).re ≤ 0 := by
  let A_loc : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) := A.map (RatFunc.laurentAtFinite σ₀)
  obtain ⟨Z, hZ_ord, hZ0, hZ_deriv⟩ := LaurentSeries.exists_powerSeries_fundamental_of_regular
    A_loc fun i j ↦ RatFunc.zero_le_orderTop_laurentAtFinite_of_eval_ne_zero (hA i j)
  have hZ_det_ne : Z.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Z).mp
    (LaurentSeries.isUnit_of_coeff_zero_isUnit hZ_ord (by rw [hZ0]; exact isUnit_one))).ne_zero
  have hfund : LaurentSeries.IsHomogFundamentalEuler (localEulerSystemMatrix (some σ₀) A)
      0 (Z.map HahnSeries.laurentToNilsson) := by
    rw [LaurentSeries.isHomogFundamentalEuler_iff_shiftedEulerOp]
    refine ⟨?_, fun i j ↦ ?_⟩
    · have hdet : (Z.map HahnSeries.laurentToNilsson).det = HahnSeries.laurentToNilsson Z.det := by
        rw [Matrix.det_apply, Matrix.det_apply, map_sum]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
        · simp only [h, one_smul, map_prod, Matrix.map_apply]
        · simp only [h, Units.neg_smul, one_smul, map_neg, map_prod, Matrix.map_apply]
      rw [hdet]
      exact fun h0 ↦ hZ_det_ne (HahnSeries.laurentToNilsson_injective (by simpa using h0))
    · simp only [Pi.zero_apply, HahnSeries.shiftedEulerOp_zero_weight, Matrix.map_apply,
        LaurentSeries.laurentToNilsson_eulerDerivLaurent, localEulerSystemMatrix_some]
      simp_rw [← map_mul]; rw [← map_sum]
      congr 1
      rw [LaurentSeries.eulerDerivLaurent_apply]
      have hij := congrFun (congrFun hZ_deriv i) j
      simp only [Matrix.map_apply, Matrix.mul_apply, A_loc] at hij
      rw [hij, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hspan := hker.trans
    (ker_localDiffOpAction_le_span_of_isHomogFundamentalEuler (some σ₀) hr A S a hli hrel hfund)
  let q_vec : Fin N → LaurentSeries ℂ := fun j ↦
    ∑ i : Fin N, RatFunc.laurentAtFinite σ₀ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) * Z i j
  have hq_ord (j : Fin N) : (0 : WithTop ℤ) ≤ (q_vec j).orderTop :=
    orderTop_sum_ge_zero Finset.univ _ fun i _ ↦ by
      rw [HahnSeries.orderTop_mul]
      simpa using add_le_add
        (RatFunc.zero_le_orderTop_laurentAtFinite_of_eval_ne_zero
          (r := algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i)) (by simp)) (hZ_ord i j)
  have hker_hol : ∀ x ∈ LinearMap.ker (localDiffOpAction (some σ₀) M),
      ∃ p : LaurentSeries ℂ, (0 : WithTop ℤ) ≤ p.orderTop ∧ x = HahnSeries.laurentToExp p := by
    intro x hx
    have hmem := hspan hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, rfl⟩ := hmem
    refine ⟨∑ j : Fin N, HahnSeries.C (c j) * q_vec j, ?_, ?_⟩
    · refine orderTop_sum_ge_zero Finset.univ _ fun j _ ↦ ?_
      rw [HahnSeries.orderTop_mul]
      by_cases hcj : c j = 0
      · simp [hcj]
      · rw [HahnSeries.C_apply, HahnSeries.orderTop_single hcj]; simpa using hq_ord j
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← LaurentSeries.algebraMap_apply ℂ (c j), HahnSeries.laurentToExp.commutes,
        ← Algebra.smul_def]
      congr 1
      simp only [Pi.zero_apply, Matrix.map_apply, laurentAt_some, HahnSeries.laurentToExp_apply,
        q_vec, map_sum, map_mul]
      rw [← addMonoidAlgebra_single_sum_nme]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [AddMonoidAlgebra.single_mul_single, zero_add]
  obtain ⟨_, Q, g, _, hli_Qg, hker_Qg, hH_ne, hval_H⟩ :=
    exists_homog_basis_extension_ker_localDiffOpAction (some σ₀) hM hdeg
      Fin.elim0 linearIndependent_empty_type (fun j ↦ j.elim0)
  choose p hp_ord hp_eq using fun j : Fin (n + 1) ↦ hker_hol _ (hker_Qg j)
  have hQ_zero (j : Fin (n + 1)) : Q j = 0 := by
    have hg_ne : g j ≠ 0 := fun h0 ↦ hli_Qg.ne_zero j (by simp [h0])
    have heq := congrArg (fun x : HahnSeries.NilssonExpRing ↦ x.coeff (Q j)) (hp_eq j)
    rw [HahnSeries.laurentToExp_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at heq
    by_contra hQj
    rw [Finsupp.single_eq_of_ne hQj] at heq
    exact hg_ne heq
  have heuler_smul : HahnSeries.eulerDerivExp =
      HahnSeries.laurentToExp (HahnSeries.single (1 : ℤ) (1 : ℂ)) • dzFormalExp (some σ₀) := by
    ext x
    simp only [smul_apply, smul_eq_mul, dzFormalExp_some_apply, ← mul_assoc, ← map_mul]
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one,
      map_one, one_mul]
  let w : LaurentSeries ℂ :=
    (Matrix.of fun i j : Fin (n + 1) ↦ (LaurentSeries.derivative ℂ)^[i.val] (p j)).det
  have hwr_eq : HahnSeries.nilssonToExp (Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
        (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j))) =
      HahnSeries.laurentToExp
        (HahnSeries.single (((n + 1).choose 2 : ℕ) : ℤ) (1 : ℂ) * w) := by
    have h1 : HahnSeries.eulerDerivExp.wronskian (fun j : Fin (n + 1) ↦
        AddMonoidAlgebra.single (Q j) (g j)) =
      HahnSeries.nilssonToExp (Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
        (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j))) := by
      rw [HahnSeries.wronskian_eulerDerivExp_homog,
        show ∑ j : Fin (n + 1), Q j = 0 from Finset.sum_eq_zero fun j _ ↦ hQ_zero j,
        HahnSeries.nilssonToExp_apply]
    have h2 : HahnSeries.eulerDerivExp.wronskian (fun j : Fin (n + 1) ↦
        AddMonoidAlgebra.single (Q j) (g j)) =
      HahnSeries.laurentToExp
        (HahnSeries.single (((n + 1).choose 2 : ℕ) : ℤ) (1 : ℂ) * w) := by
      rw [show (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)) =
            fun j ↦ HahnSeries.laurentToExp (p j) from funext hp_eq,
        heuler_smul, HahnSeries.wronskian_smul_derivation]
      have hdz_wr : (dzFormalExp (some σ₀)).wronskian (fun j : Fin (n + 1) ↦
          HahnSeries.laurentToExp (p j)) = HahnSeries.laurentToExp w := by
        dsimp only [w]
        rw [Derivation.wronskian_def, Matrix.det_apply, Matrix.det_apply, map_sum]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        simp only [Matrix.of_apply, dzFormalExp_some_iterate_laurentToExp]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
        · simp only [h, one_smul, map_prod]
        · simp only [h, Units.neg_smul, one_smul, map_neg, map_prod]
      rw [hdz_wr, ← map_pow, ← map_mul, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    exact h1.symm.trans h2
  have hH_eq : Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
        (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j)) =
      HahnSeries.laurentToNilsson
        (HahnSeries.single (((n + 1).choose 2 : ℕ) : ℤ) (1 : ℂ) * w) :=
    HahnSeries.nilssonToExp_injective (by
      rw [hwr_eq, HahnSeries.nilssonToExp_apply, HahnSeries.laurentToExp_apply])
  have hw_ne : w ≠ 0 := fun h0 ↦ hH_ne (by rw [hH_eq, h0, mul_zero, map_zero])
  have hw_ord : (0 : ℤ) ≤ w.order := le_order_of_le_orderTop_laurent hw_ne
    (orderTop_det_ge_zero _ fun i j ↦ orderTop_derivative_iterate_ge_zero (hp_ord j) i.val)
  have hval_ge : (((n + 1).choose 2 : ℕ) : ℝ) ≤
      HahnSeries.nilssonValReal (Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦
        (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j))) := by
    rw [hH_eq, HahnSeries.nilssonValReal_laurentToNilsson
        (mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) hw_ne),
      HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hw_ne,
      HahnSeries.order_single one_ne_zero]
    have hwR : (0 : ℝ) ≤ (w.order : ℝ) := by exact_mod_cast hw_ord
    push_cast; linarith
  simp only at hval_H
  linarith

/-! ### 4. Global Multi-Point Multiplicity Estimate -/

private lemma sum_fin_split_castLE {n d : ℕ} (hd : d ≤ n + 1) (g : Fin (n + 1) → ℝ)
    (f : Fin d → ℝ) (hext : ∀ j : Fin d, g (Fin.castLE hd j) = f j) :
    ∑ j : Fin (n + 1), g j =
      (∑ j : Fin d, f j) + ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val), g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n + 1) ↦ j.val < d)]
  congr 1
  · refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin d))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨Fin.castLE hd j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun j hj ↦ by simpa using hext ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [not_lt]

private lemma card_filter_ge_fin {n d : ℕ} (hd : d ≤ n + 1) :
    (Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val)).card = n + 1 - d := by
  rw [← Fintype.card_fin (n + 1 - d)]
  exact Finset.card_bij
    (fun j hj ↦ (⟨j.val - d, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n + 1 - d)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval : a.val - d = b.val - d := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨j.val + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Fin.ext (by simp)⟩)

private lemma local_bound_some (σ₀ : ℂ) {N n d : ℕ} (hμN : n + 1 ≤ N)
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) (hdeg : M.natDegree = n + 1)
    {f : Fin d → HahnSeries.NilssonRing} (hli_f : LinearIndependent ℂ f)
    (hker_f : ∀ j : Fin d,
      HahnSeries.nilssonToExp (f j) ∈ LinearMap.ker (localDiffOpAction (some σ₀) M))
    {Q_A : Fin N → HahnSeries.IrregPoly} {V_A : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    {S : Fin N → Polynomial ℂ}
    (hspan : LinearMap.ker (localDiffOpAction (some σ₀) M) ≤
      Submodule.span ℂ (Set.range fun j : Fin N ↦
        AddMonoidAlgebra.single (Q_A j)
          (∑ i : Fin N, HahnSeries.laurentToNilsson
            (laurentAt (some σ₀) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A i j)))
    {s v : ℝ} (hs0 : s ≤ 0) (hv0 : v ≤ 0)
    (hs : ∀ j : Fin N, Q_A j ≠ 0 → s ≤ ((HahnSeries.irregPolyEulerDeriv (Q_A j)).order : ℝ))
    (hv : ∀ i j : Fin N, v ≤ HahnSeries.nilssonValReal (V_A i j)) :
    ∑ j : Fin d, HahnSeries.nilssonValReal (f j) ≤
      ((N.choose 2 : ℕ) : ℝ) * (1 - s) - (N : ℝ) * v -
        (RatFunc.resFinite σ₀ (M.coeff n)).re := by
  obtain ⟨hd, Q, g, hQg_ext, hli_Qg, hker_Qg, hH_ne, hval_H⟩ :=
    exists_homog_basis_extension_ker_localDiffOpAction (some σ₀) hM hdeg f hli_f hker_f
  have hQ_bound (j : Fin (n + 1)) :
      (∃ j₀ : Fin N, Q j = Q_A j₀) ∧ v ≤ HahnSeries.nilssonValReal (g j) :=
    homog_mem_span_single_bounds_some σ₀ (fun h0 ↦ hli_Qg.ne_zero j (by simp [h0]))
      (hspan (hker_Qg j)) hv
  have hwr_ge := HahnSeries.nilssonValReal_shiftedWronskian_ge Q g hs0
    (fun j hQj ↦ by obtain ⟨j₀, hj₀⟩ := (hQ_bound j).1; rw [hj₀] at hQj ⊢; exact hs j₀ hQj) hH_ne
  simp only at hval_H
  have hsum_split := sum_fin_split_castLE hd (fun j ↦ HahnSeries.nilssonValReal (g j))
    (fun j ↦ HahnSeries.nilssonValReal (f j)) (fun j ↦ congrArg _ (hQg_ext j).2)
  have htail_ge : (N : ℝ) * v ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val),
        HahnSeries.nilssonValReal (g j) := by
    have hcard : (Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val)).card ≤ N :=
      (Finset.card_filter_le _ _).trans (by simpa using hμN)
    calc (N : ℝ) * v
        ≤ ((Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val)).card : ℝ) * v :=
          mul_le_mul_of_nonpos_right (by exact_mod_cast hcard) hv0
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val), v := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ (hQ_bound j).2
  have hchoose_le : (((n + 1).choose 2 : ℕ) : ℝ) * (1 - s) ≤ ((N.choose 2 : ℕ) : ℝ) * (1 - s) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hμN) (by linarith)
  linarith

private lemma local_bound_none {N n d : ℕ} (hμN : n + 1 ≤ N)
    {M : ComplexRatDiffOp} (hM : M.leadingCoeff = 1) (hdeg : M.natDegree = n + 1)
    {f : Fin d → HahnSeries.NilssonRing} (hli_f : LinearIndependent ℂ f)
    (hker_f : ∀ j : Fin d,
      HahnSeries.nilssonToExp (f j) ∈ LinearMap.ker (localDiffOpAction (none : OnePoint ℂ) M))
    {Q_A : Fin N → HahnSeries.IrregPoly} {V_A : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    {S : Fin N → Polynomial ℂ} {m : ℕ} (hS : ∀ i : Fin N, (S i).natDegree ≤ m)
    (hspan : LinearMap.ker (localDiffOpAction (none : OnePoint ℂ) M) ≤
      Submodule.span ℂ (Set.range fun j : Fin N ↦
        AddMonoidAlgebra.single (Q_A j)
          (∑ i : Fin N, HahnSeries.laurentToNilsson
            (laurentAt (none : OnePoint ℂ)
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A i j)))
    {s v : ℝ} (hs0 : s ≤ 0) (hv0 : v ≤ 0)
    (hs : ∀ j : Fin N, Q_A j ≠ 0 → s ≤ ((HahnSeries.irregPolyEulerDeriv (Q_A j)).order : ℝ))
    (hv : ∀ i j : Fin N, v ≤ HahnSeries.nilssonValReal (V_A i j)) :
    d ≤ n + 1 ∧
      ∑ j : Fin d, HahnSeries.nilssonValReal (f j) ≤
        (m : ℝ) * (((n + 1 : ℕ) : ℝ) - (d : ℝ)) - ((N.choose 2 : ℕ) : ℝ) * s - (N : ℝ) * v -
          (RatFunc.resInfty (M.coeff n)).re := by
  obtain ⟨hd, Q, g, hQg_ext, hli_Qg, hker_Qg, hH_ne, hval_H⟩ :=
    exists_homog_basis_extension_ker_localDiffOpAction (none : OnePoint ℂ) hM hdeg f hli_f hker_f
  refine ⟨hd, ?_⟩
  have hQ_bound (j : Fin (n + 1)) :
      (∃ j₀ : Fin N, Q j = Q_A j₀) ∧ -(m : ℝ) + v ≤ HahnSeries.nilssonValReal (g j) :=
    homog_mem_span_single_bounds_none (fun h0 ↦ hli_Qg.ne_zero j (by simp [h0]))
      (hspan (hker_Qg j)) hv hS
  have hwr_ge := HahnSeries.nilssonValReal_shiftedWronskian_ge Q g hs0
    (fun j hQj ↦ by obtain ⟨j₀, hj₀⟩ := (hQ_bound j).1; rw [hj₀] at hQj ⊢; exact hs j₀ hQj) hH_ne
  simp only at hval_H
  have hsum_split := sum_fin_split_castLE hd (fun j ↦ HahnSeries.nilssonValReal (g j))
    (fun j ↦ HahnSeries.nilssonValReal (f j)) (fun j ↦ congrArg _ (hQg_ext j).2)
  have htail_ge : -(m : ℝ) * (((n + 1 : ℕ) : ℝ) - (d : ℝ)) + (N : ℝ) * v ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val),
        HahnSeries.nilssonValReal (g j) := by
    have hcast : ((n + 1 - d : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (d : ℝ) := Nat.cast_sub hd
    have hleN : ((n + 1 - d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans hμN
    have hv_le : (N : ℝ) * v ≤ ((n + 1 - d : ℕ) : ℝ) * v := mul_le_mul_of_nonpos_right hleN hv0
    calc -(m : ℝ) * (((n + 1 : ℕ) : ℝ) - (d : ℝ)) + (N : ℝ) * v
        ≤ ((n + 1 - d : ℕ) : ℝ) * (-(m : ℝ) + v) := by rw [← hcast]; linarith
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ d ≤ j.val), (-(m : ℝ) + v) := by
          rw [Finset.sum_const, card_filter_ge_fin hd, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ (hQ_bound j).2
  have hchoose_nonneg : (0 : ℝ) ≤ (((n + 1).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hchoose_s : (((n + 1).choose 2 : ℕ) : ℝ) * (-s) ≤ ((N.choose 2 : ℕ) : ℝ) * (-s) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hμN) (by linarith)
  linarith

/-- **Multi-point Shidlovsky--Bertrand--Beukers--Fischler multiplicity estimate** under standard
Lean axioms: for any `N ≥ 1`, any `N × N` rational system `Y' = A Y`, and any finite set
`S_pts ⊆ OnePoint ℂ` containing `∞`, there exists a constant `c₁ ≥ 0` depending only on
`(N, A, S_pts)` such that for every degree bound `m`, every polynomial tuple `S` of degree `≤ m`,
every choice of open angular sectors at `σ ∈ S_pts`, every sectorially `ℂ`-linearly independent
family of Nilsson-class remainders `remFn S (Y σ j)`, and every nonzero rational differential
operator `L` annihilating them,
`∑ σ ∈ S_pts, ∑ j, nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) ≤`
`(m + 1) * (L.natDegree - d none) + c₁`. -/
theorem bertrand_beukers_fischler_multiplicity_estimate
    {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (S_pts : Finset (OnePoint ℂ)) (h_inf : (none : OnePoint ℂ) ∈ S_pts) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (m : ℕ) (S : Fin N → Polynomial ℂ), (∀ i, (S i).natDegree ≤ m) →
      ∀ (R θ₁ θ₂ : OnePoint ℂ → ℝ),
        (∀ σ ∈ S_pts, θ₁ σ < θ₂ σ ∧ θ₂ σ - θ₁ σ ≤ 2 * Real.pi) →
      ∀ (d : OnePoint ℂ → ℕ) (Y : ∀ σ, Fin (d σ) → ℂ → Fin N → ℂ),
        (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
          IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (Y σ j)) →
        (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
          IsNilssonSector σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))) →
        (∀ σ ∈ S_pts, LinearIndependent ℂ
          (fun j : Fin (d σ) ↦
            Set.domRestrict (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j)))) →
      ∀ (L : ComplexRatDiffOp), L ≠ 0 →
        (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
          AnnihilatesOn L (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j))) →
      ∑ σ ∈ S_pts, ∑ j : Fin (d σ),
          nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) ≤
        ((m + 1 : ℝ) * ((L.natDegree : ℝ) - (d none : ℝ))) + c₁ := by
  classical
  let polesA : Finset ℂ :=
    Finset.univ.biUnion fun i : Fin N ↦ Finset.univ.biUnion fun j : Fin N ↦
      (A i j).denom.roots.toFinset
  let S_fin : Finset ℂ :=
    S_pts.biUnion fun σ ↦ match σ with | some z => {z} | none => ∅
  let F₀ : Finset ℂ := S_fin ∪ polesA
  have hfund_ex : ∀ σ : OnePoint ℂ,
      ∃ p : (Fin N → HahnSeries.IrregPoly) × Matrix (Fin N) (Fin N) HahnSeries.NilssonRing,
        LaurentSeries.IsHomogFundamentalEuler (localEulerSystemMatrix σ A) p.1 p.2 := fun σ ↦ by
    obtain ⟨Q, V, h⟩ := LaurentSeries.exists_homog_fundamental_euler (localEulerSystemMatrix σ A)
    exact ⟨⟨Q, V⟩, h⟩
  choose fund hfund using hfund_ex
  let Q_A : OnePoint ℂ → Fin N → HahnSeries.IrregPoly := fun σ ↦ (fund σ).1
  let V_A : OnePoint ℂ → Matrix (Fin N) (Fin N) HahnSeries.NilssonRing := fun σ ↦ (fund σ).2
  have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hpair_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  let s_pt : OnePoint ℂ → ℝ := fun σ ↦
    min 0 (Finset.univ.inf' hfin_ne fun j : Fin N ↦
      ((HahnSeries.irregPolyEulerDeriv (Q_A σ j)).order : ℝ))
  let v_pt : OnePoint ℂ → ℝ := fun σ ↦
    min 0 (Finset.univ.inf' hpair_ne fun p : Fin N × Fin N ↦
      HahnSeries.nilssonValReal (V_A σ p.1 p.2))
  have hs0 (σ : OnePoint ℂ) : s_pt σ ≤ 0 := min_le_left _ _
  have hs_le (σ : OnePoint ℂ) (j : Fin N) :
      s_pt σ ≤ ((HahnSeries.irregPolyEulerDeriv (Q_A σ j)).order : ℝ) :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  have hv0 (σ : OnePoint ℂ) : v_pt σ ≤ 0 := min_le_left _ _
  have hv_le (σ : OnePoint ℂ) (i j : Fin N) : v_pt σ ≤ HahnSeries.nilssonValReal (V_A σ i j) :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, j)))
  let C_fin : ℂ → ℝ := fun σ₀ ↦
    ((N.choose 2 : ℕ) : ℝ) * (1 - s_pt (some σ₀)) - (N : ℝ) * v_pt (some σ₀)
  let C_inf : ℝ := -((N.choose 2 : ℕ) : ℝ) * s_pt none - (N : ℝ) * v_pt none
  have hC_fin_nonneg (σ₀ : ℂ) : 0 ≤ C_fin σ₀ := by
    have h1 := mul_nonneg (Nat.cast_nonneg (N.choose 2)) (show 0 ≤ 1 - s_pt (some σ₀) by
      linarith [hs0 (some σ₀)])
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (hv0 (some σ₀))
    dsimp [C_fin]; linarith
  have hC_inf_nonneg : 0 ≤ C_inf := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (N.choose 2)) (hs0 none)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (hv0 none)
    dsimp [C_inf]; linarith
  let c₁ : ℝ := (∑ σ₀ ∈ F₀, C_fin σ₀) + C_inf
  have hc₁ : 0 ≤ c₁ := add_nonneg (Finset.sum_nonneg fun σ₀ _ ↦ hC_fin_nonneg σ₀) hC_inf_nonneg
  refine ⟨c₁, hc₁, fun m S hS R θ₁ θ₂ hθ d Y hSol hNil hLI L hL hAnn ↦ ?_⟩
  obtain ⟨r, a, hrN, hli_v, hrel_v⟩ := Derivation.exists_minimal_rowOp_relation (ratFuncDeriv ℂ) A
    (fun i ↦ algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))
  let L_S : ComplexRatDiffOp := TauCeti.OreExtension.X ^ r -
    ∑ k : Fin r, TauCeti.OreExtension.C (a k) * TauCeti.OreExtension.X ^ k.val
  obtain ⟨hL_S_deg, hL_S_lc⟩ := natDegree_and_leadingCoeff_rowOpDiffOp a
  obtain ⟨M, U, V, Q₁, Q₂, hM_lc, hM_eq, hL_S_mul, _, hM_le_LS, hM_le_L⟩ :=
    exists_left_gcd_diffOp hL_S_lc hL
  have hM_le_N : M.natDegree ≤ N := hM_le_LS.trans (hL_S_deg.le.trans hrN)
  have hker_f (σ : OnePoint ℂ) (hσ : σ ∈ S_pts) (j : Fin (d σ)) :
      HahnSeries.nilssonToExp (formalNilsson σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))
        (hNil σ hσ j)) ∈ LinearMap.ker (localDiffOpAction σ M) :=
    mem_ker_localDiffOpAction_of_eq_mul_add_mul σ hM_eq
      (nilssonToExp_formalNilsson_mem_ker_localDiffOpAction (hθ σ hσ).1 (hNil σ hσ j)
        (annihilatesOn_of_rowOp_relation A (isOpen_sectorSet σ (R σ) (θ₁ σ) (θ₂ σ))
          (hSol σ hσ j) S a hrel_v))
      (nilssonToExp_formalNilsson_mem_ker_localDiffOpAction (hθ σ hσ).1 (hNil σ hσ j)
        (hAnn σ hσ j))
  have hli_f (σ : OnePoint ℂ) (hσ : σ ∈ S_pts) :
      LinearIndependent ℂ (fun j : Fin (d σ) ↦
        formalNilsson σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) (hNil σ hσ j)) :=
    linearIndependent_formalNilsson (hθ σ hσ).1 (hNil σ hσ) (hLI σ hσ)
  cases hdeg_M : M.natDegree with
  | zero =>
    have hd_zero (σ : OnePoint ℂ) (hσ : σ ∈ S_pts) : d σ = 0 := by
      by_contra hne
      let j₀ : Fin (d σ) := ⟨0, Nat.pos_of_ne_zero hne⟩
      have hmem := hker_f σ hσ j₀
      rw [ker_localDiffOpAction_eq_bot_of_natDegree_zero σ hM_lc hdeg_M, Submodule.mem_bot] at hmem
      exact (hli_f σ hσ).ne_zero j₀ (HahnSeries.nilssonToExp_injective (by simpa using hmem))
    have hlhs : ∑ σ ∈ S_pts, ∑ j : Fin (d σ),
        nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        have h0 := hd_zero σ hσ
        exact Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero j.val (h0 ▸ j.isLt)).elim
    rw [hlhs, hd_zero none h_inf]
    have hprod : 0 ≤ (m + 1 : ℝ) * ((L.natDegree : ℝ) - (0 : ℕ)) :=
      mul_nonneg (by positivity) (by simp)
    linarith
  | succ n =>
    have hμN : n + 1 ≤ N := hdeg_M ▸ hM_le_N
    have hr_pos : 1 ≤ r := by omega
    have hker_le_LS (σ : OnePoint ℂ) :
        LinearMap.ker (localDiffOpAction σ M) ≤ LinearMap.ker (localDiffOpAction σ L_S) := by
      dsimp only [L_S]; rw [hL_S_mul]; exact ker_localDiffOpAction_le_of_mul σ Q₁ M
    have hspan_M (σ : OnePoint ℂ) : LinearMap.ker (localDiffOpAction σ M) ≤
        Submodule.span ℂ (Set.range fun j : Fin N ↦
          AddMonoidAlgebra.single (Q_A σ j)
            (∑ i : Fin N, HahnSeries.laurentToNilsson
              (laurentAt σ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (S i))) * V_A σ i j)) :=
      (hker_le_LS σ).trans
        (ker_localDiffOpAction_le_span_of_isHomogFundamentalEuler σ hr_pos A S a hli_v hrel_v
          (hfund σ))
    have hord_eq (σ : OnePoint ℂ) (hσ : σ ∈ S_pts) :
        ∑ j : Fin (d σ), nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) =
          ∑ j : Fin (d σ), HahnSeries.nilssonValReal
            (formalNilsson σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) (hNil σ hσ j)) :=
      Finset.sum_congr rfl fun j _ ↦
        nilssonOrder_eq_nilssonValReal_formalNilsson (hθ σ hσ).1 (hNil σ hσ j)
          ((hli_f σ hσ).ne_zero j)
    let F : Finset ℂ := F₀ ∪ (M.coeff n).denom.roots.toFinset
    have hres_sum : (∑ σ₀ ∈ F, (RatFunc.resFinite σ₀ (M.coeff n)).re) +
        (RatFunc.resInfty (M.coeff n)).re = 0 := by
      have hC := RatFunc.sum_resFinite_add_resInfty_eq_zero (M.coeff n) F fun σ₀ hσ₀ ↦
        Finset.mem_union_right F₀ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (M.coeff n).denom_ne_zero).mpr hσ₀))
      simpa [Complex.add_re, Complex.re_sum] using congrArg Complex.re hC
    have hbound_inf := local_bound_none hμN hM_lc hdeg_M (hli_f none h_inf) (hker_f none h_inf)
      hS (hspan_M none) (hs0 none) (hv0 none) (fun j _ ↦ hs_le none j) (hv_le none)
    have hbound_Sfin (σ₀ : ℂ) (hσ₀ : σ₀ ∈ S_fin) :
        ∑ j : Fin (d (some σ₀)), nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀))
          (remFn S (Y (some σ₀) j)) ≤
        C_fin σ₀ - (RatFunc.resFinite σ₀ (M.coeff n)).re := by
      have hmem : (some σ₀ : OnePoint ℂ) ∈ S_pts := by
        rcases Finset.mem_biUnion.mp hσ₀ with ⟨σ, hσ, hz⟩
        cases σ with
        | coe z => simp only [Finset.mem_singleton] at hz; subst hz; exact hσ
        | infty => simp at hz
      rw [hord_eq (some σ₀) hmem]
      exact local_bound_some σ₀ hμN hM_lc hdeg_M (hli_f (some σ₀) hmem) (hker_f (some σ₀) hmem)
        (hspan_M (some σ₀)) (hs0 (some σ₀)) (hv0 (some σ₀))
        (fun j _ ↦ hs_le (some σ₀) j) (hv_le (some σ₀))
    have hbound_F₀_diff (σ₀ : ℂ) :
        (0 : ℝ) ≤ C_fin σ₀ - (RatFunc.resFinite σ₀ (M.coeff n)).re := by
      simpa using local_bound_some σ₀ hμN hM_lc hdeg_M
        (f := Fin.elim0) linearIndependent_empty_type (fun j ↦ j.elim0)
        (hspan_M (some σ₀)) (hs0 (some σ₀)) (hv0 (some σ₀))
        (fun j _ ↦ hs_le (some σ₀) j) (hv_le (some σ₀))
    have hbound_F_diff (σ₀ : ℂ) (hnot : σ₀ ∉ F₀) :
        (0 : ℝ) ≤ -(RatFunc.resFinite σ₀ (M.coeff n)).re := by
      have hA_reg : ∀ i j : Fin N, (A i j).denom.eval σ₀ ≠ 0 := fun i j h0 ↦ hnot <|
        Finset.mem_union_right S_fin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots (A i j).denom_ne_zero).mpr h0)⟩⟩)
      linarith [re_resFinite_nonpos_of_regular_point σ₀ hr_pos A hA_reg S a hli_v hrel_v
        hM_lc hdeg_M (hker_le_LS (some σ₀))]
    have hsum_Spts : ∑ σ ∈ S_pts, ∑ j : Fin (d σ),
        nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) =
      (∑ j : Fin (d none), nilssonOrder none (R none) (θ₁ none) (θ₂ none) (remFn S (Y none j))) +
      ∑ σ₀ ∈ S_fin, ∑ j : Fin (d (some σ₀)),
        nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀))
          (remFn S (Y (some σ₀) j)) := by
      rw [← Finset.add_sum_erase S_pts _ h_inf]
      congr 1
      symm
      refine Finset.sum_bij (fun (σ₀ : ℂ) _ ↦ (some σ₀ : OnePoint ℂ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro σ₀ hσ₀
        rcases Finset.mem_biUnion.mp hσ₀ with ⟨σ, hσ, hz⟩
        cases σ with
        | coe z =>
          simp only [Finset.mem_singleton] at hz; subst hz
          exact Finset.mem_erase.mpr ⟨OnePoint.coe_ne_infty σ₀, hσ⟩
        | infty => simp at hz
      · intro a _ b _ h; exact Option.some.inj h
      · intro σ hσ
        rcases Finset.mem_erase.mp hσ with ⟨hne, hmem⟩
        cases σ with
        | infty => exact (hne rfl).elim
        | coe z => exact ⟨z, Finset.mem_biUnion.mpr ⟨(z : OnePoint ℂ), hmem, by simp⟩, rfl⟩
    have hsum_Sfin_le : ∑ σ₀ ∈ S_fin, ∑ j : Fin (d (some σ₀)),
        nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀))
          (remFn S (Y (some σ₀) j)) ≤
      ∑ σ₀ ∈ F₀, C_fin σ₀ - ∑ σ₀ ∈ F, (RatFunc.resFinite σ₀ (M.coeff n)).re := by
      have h1 := Finset.sum_le_sum hbound_Sfin
      have h2 : ∑ σ₀ ∈ S_fin, (C_fin σ₀ - (RatFunc.resFinite σ₀ (M.coeff n)).re) ≤
        ∑ σ₀ ∈ F₀, (C_fin σ₀ - (RatFunc.resFinite σ₀ (M.coeff n)).re) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun σ₀ _ _ ↦ hbound_F₀_diff σ₀
      have h3 : (0 : ℝ) ≤ ∑ σ₀ ∈ F \ F₀, -(RatFunc.resFinite σ₀ (M.coeff n)).re :=
        Finset.sum_nonneg fun σ₀ hσ₀ ↦ hbound_F_diff σ₀ (Finset.mem_sdiff.mp hσ₀).2
      have hF_split : ∑ σ₀ ∈ F, (RatFunc.resFinite σ₀ (M.coeff n)).re =
          (∑ σ₀ ∈ F₀, (RatFunc.resFinite σ₀ (M.coeff n)).re) +
          ∑ σ₀ ∈ F \ F₀, (RatFunc.resFinite σ₀ (M.coeff n)).re := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.subset_union_left]
      have h2' : ∑ σ₀ ∈ F₀, (C_fin σ₀ - (RatFunc.resFinite σ₀ (M.coeff n)).re) =
          (∑ σ₀ ∈ F₀, C_fin σ₀) - ∑ σ₀ ∈ F₀, (RatFunc.resFinite σ₀ (M.coeff n)).re :=
        Finset.sum_sub_distrib _ _
      rw [Finset.sum_neg_distrib] at h3
      linarith
    have hinf_le : ∑ j : Fin (d none),
        nilssonOrder none (R none) (θ₁ none) (θ₂ none) (remFn S (Y none j)) ≤
      (m : ℝ) * (((n + 1 : ℕ) : ℝ) - (d none : ℝ)) + C_inf -
        (RatFunc.resInfty (M.coeff n)).re := by
      rw [hord_eq none h_inf]; dsimp [C_inf]; linarith [hbound_inf.2]
    have hdeg_le : ((n + 1 : ℕ) : ℝ) ≤ (L.natDegree : ℝ) := by exact_mod_cast (hdeg_M ▸ hM_le_L)
    have hd_le : (d none : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hbound_inf.1
    have hmul_le : (m : ℝ) * (((n + 1 : ℕ) : ℝ) - (d none : ℝ)) ≤
        (m + 1 : ℝ) * ((L.natDegree : ℝ) - (d none : ℝ)) :=
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    dsimp [c₁]; linarith

/-- Universe-polymorphic finite-index corollary of
`bertrand_beukers_fischler_multiplicity_estimate`, lifting the solution index families `Fin (d σ)`
at each `σ ∈ S_pts` to arbitrary finite types `J σ` (`[∀ σ, Fintype (J σ)]`) via
`Fintype.equivFin` with the same uniform constant `c₁`. -/
theorem bertrand_beukers_fischler_multiplicity_estimate_fintype.{u}
    {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (S_pts : Finset (OnePoint ℂ)) (h_inf : (none : OnePoint ℂ) ∈ S_pts) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (m : ℕ) (S : Fin N → Polynomial ℂ), (∀ i, (S i).natDegree ≤ m) →
      ∀ (R θ₁ θ₂ : OnePoint ℂ → ℝ),
        (∀ σ ∈ S_pts, θ₁ σ < θ₂ σ ∧ θ₂ σ - θ₁ σ ≤ 2 * Real.pi) →
      ∀ (J : OnePoint ℂ → Type u) [∀ σ, Fintype (J σ)]
        (Y : ∀ σ, J σ → ℂ → Fin N → ℂ),
        (∀ σ ∈ S_pts, ∀ j : J σ,
          IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (Y σ j)) →
        (∀ σ ∈ S_pts, ∀ j : J σ,
          IsNilssonSector σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))) →
        (∀ σ ∈ S_pts, LinearIndependent ℂ
          (fun j : J σ ↦
            Set.domRestrict (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j)))) →
      ∀ (L : ComplexRatDiffOp), L ≠ 0 →
        (∀ σ ∈ S_pts, ∀ j : J σ,
          AnnihilatesOn L (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j))) →
      ∑ σ ∈ S_pts, ∑ j : J σ,
          nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) ≤
        ((m + 1 : ℝ) * ((L.natDegree : ℝ) - (Fintype.card (J OnePoint.infty) : ℝ))) + c₁ := by
  obtain ⟨c₁, hc₁, hmain⟩ := bertrand_beukers_fischler_multiplicity_estimate hN A S_pts h_inf
  refine ⟨c₁, hc₁, fun m S hS R θ₁ θ₂ hθ J _ Y hSol hNil hLI L hL hAnn ↦ ?_⟩
  let d : OnePoint ℂ → ℕ := fun σ ↦ Fintype.card (J σ)
  let e : ∀ σ, Fin (d σ) ≃ J σ := fun σ ↦ (Fintype.equivFin (J σ)).symm
  let Y' : ∀ σ, Fin (d σ) → ℂ → Fin N → ℂ := fun σ i ↦ Y σ (e σ i)
  have hbound := hmain m S hS R θ₁ θ₂ hθ d Y'
    (fun σ hσ i ↦ hSol σ hσ (e σ i))
    (fun σ hσ i ↦ hNil σ hσ (e σ i))
    (fun σ hσ ↦ (hLI σ hσ).comp (e σ) (e σ).injective)
    L hL (fun σ hσ i ↦ hAnn σ hσ (e σ i))
  have hsum_eq : ∑ σ ∈ S_pts, ∑ j : J σ,
      nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) =
    ∑ σ ∈ S_pts, ∑ i : Fin (d σ),
      nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y' σ i)) :=
    Finset.sum_congr rfl fun σ _ ↦
      ((e σ).sum_comp (fun j ↦ nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)))).symm
  rw [hsum_eq]
  exact hbound

end PaperLib.SiegelShidlovsky

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.BinaryQuadraticForm.ConjugacyClass
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Matrix

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.Divisibility
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.Modular.Stabilizer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Coset Decomposition and Hurwitz Sums for Trace-Zero Atkin--Lehner Matrices

For a squarefree level $N \ge 1$ and an exact divisor $d \parallel N$, enumerates
$\Gamma_0(N)$-conjugacy classes of trace-zero Atkin--Lehner matrices of determinant $d$ and
positive lower-left entry (`PaperLib.ModularForm.ALZeroMatrix`) under standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.ALZeroMatrix`: trace-zero Atkin--Lehner matrices of determinant $d$ and
  level $N$ with positive lower-left entry.
* `PaperLib.ModularForm.alZeroMatrixEquivPosDef`: $\Gamma_0(N)$-equivariant bijection between
  `PaperLib.ModularForm.ALZeroMatrix` and positive-definite binary quadratic forms of discriminant
  $-4d$ satisfying $N \mid a$ and $2d \mid b$.
* `PaperLib.ModularForm.gamma0ProjLine`, `PaperLib.ModularForm.gamma0QuotientEquivPiOption`:
  projective-line coordinates and bijection identifying $\mathrm{SL}_2(\mathbb{Z}) / \Gamma_0(N)$
  with $\prod_{p \mid N} \mathbb{P}^1(\mathbb{F}_p)$ for squarefree $N$.

## Main results

* `PaperLib.ModularForm.gamma0ProjLine_eq_iff`: coset congruence criterion at a prime $p$.
* `PaperLib.ModularForm.finite_alZeroMatrix_orbit`: finiteness of $\Gamma_0(N)$-conjugacy classes
  of trace-zero Atkin--Lehner matrices.
* `PaperLib.ModularForm.finsum_alZeroMatrix_eq`: weighted conjugacy sum in terms of Hurwitz class
  numbers $H(4d)$ and $H(d)$ and quadratic character Euler factors.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
* M. Yamauchi, "On the traces of Hecke operators for a normalizer of $\Gamma_0(N)$", *J. Math.
  Kyoto Univ.*, 1973.
* N.-P. Skoruppa and D. Zagier, "Jacobi forms and a certain space of modular forms", *Invent.
  Math.*, 1988.
-/

public noncomputable section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction Subgroup TauCeti
open TauCeti.BinaryQuadraticForm
open scoped MatrixGroups TauCeti.ExactDivisor

namespace PaperLib.ModularForm

/-! ### 1. Trace-zero Atkin--Lehner matrices and quadratic forms -/

/-- Trace-zero Atkin--Lehner matrices of determinant `d` and level `N` with positive lower-left
entry, indexed by `hd : d ∣ N`. -/
@[ext]
structure ALZeroMatrix {N d : ℕ} (hd : d ∣ N) where
  /-- The underlying `2 × 2` integer matrix. -/
  val : Matrix (Fin 2) (Fin 2) ℤ
  /-- The Atkin--Lehner divisibility and determinant conditions. -/
  isAtkinLehner : IsAtkinLehnerMatrix N d val
  /-- Trace-zero condition. -/
  trace_eq_zero : val.trace = 0
  /-- Positivity of the lower-left entry (fixing sign in `PSL(2, ℝ)`). -/
  zero_lt_apply_one_zero : 0 < val 1 0

private lemma posDef_of_alZeroMatrix {N d : ℕ} [NeZero (4 * d)]
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) (htr : M.trace = 0)
    (h10 : 0 < M 1 0) : ofMatrix M ∈ posDef (4 * d) := by
  rw [mem_posDef, discrim_ofMatrix, htr, hM.det_eq]
  refine ⟨by push_cast; ring, ?_⟩
  simpa [ofMatrix_a] using h10

private lemma conj_alZeroMatrix_mem {N d : ℕ} [NeZero d] {hd : d ∣ N}
    (γ : ↥(Gamma0 N)) (M : ALZeroMatrix hd) :
    IsAtkinLehnerMatrix N d ((γ : SL(2, ℤ)) * M.val * ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ))) ∧
      ((γ : SL(2, ℤ)) * M.val * ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ))).trace = 0 ∧
      0 < ((γ : SL(2, ℤ)) * M.val * ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ))) 1 0 := by
  have h4d : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
  have hAL : IsAtkinLehnerMatrix N d
      ((γ : SL(2, ℤ)) * M.val * ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ))) :=
    (M.isAtkinLehner.mul_left hd γ.property).mul_right hd ((Gamma0 N).inv_mem γ.property)
  have htr : ((γ : SL(2, ℤ)) * M.val * ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ))).trace = 0 := by
    have hconj : ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val *
        ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ)) = (ConjAct.toConjAct (γ : SL(2, ℤ))) • M.val := by
      simp [ConjAct.specialLinearGroup_smul_def]
    rw [hconj, ConjAct.trace_specialLinearGroup_smul, M.trace_eq_zero]
  have hpos : 0 < ((γ : SL(2, ℤ)) * M.val * ((γ : SL(2, ℤ))⁻¹ : SL(2, ℤ))) 1 0 := by
    have hmem : ofMatrix M.val ∈ posDef (4 * d) :=
      posDef_of_alZeroMatrix M.isAtkinLehner M.trace_eq_zero M.zero_lt_apply_one_zero
    have hsmul : (γ : SL(2, ℤ)) • ofMatrix M.val ∈ posDef (4 * d) :=
      (posDef (4 * d)).smul_mem _ hmem
    rw [mem_posDef, ← ofMatrix_conj, ofMatrix_a] at hsmul
    exact hsmul.2
  exact ⟨hAL, htr, hpos⟩

instance instMulActionConjActGamma0ALZeroMatrix {N d : ℕ} [NeZero d] {hd : d ∣ N} :
    MulAction (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd) where
  smul g M :=
    { val := ((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ)) * M.val *
        (((ConjAct.ofConjAct g : ↥(Gamma0 N))⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ))
      isAtkinLehner := by exact (conj_alZeroMatrix_mem (ConjAct.ofConjAct g) M).1
      trace_eq_zero := by exact (conj_alZeroMatrix_mem (ConjAct.ofConjAct g) M).2.1
      zero_lt_apply_one_zero := by exact (conj_alZeroMatrix_mem (ConjAct.ofConjAct g) M).2.2 }
  one_smul M := by
    apply ALZeroMatrix.ext
    dsimp only [HSMul.hSMul, SMul.smul]
    simp
  mul_smul g h M := by
    apply ALZeroMatrix.ext
    dsimp only [HSMul.hSMul, SMul.smul]
    simp [_root_.mul_inv_rev, Matrix.mul_assoc]

@[simp]
theorem val_smul_alZeroMatrix {N d : ℕ} [NeZero d] {hd : d ∣ N}
    (g : ConjAct ↥(Gamma0 N)) (M : ALZeroMatrix hd) :
    (g • M).val = ((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ)) * M.val *
      (((ConjAct.ofConjAct g : ↥(Gamma0 N))⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ)) :=
  rfl

private lemma even_b_of_mem_posDef_four_mul {d : ℕ} {f : BinaryQuadraticForm ℤ}
    [NeZero (4 * d)] (hf : f ∈ posDef (4 * d)) : 2 ∣ f.b := by
  have hdisc := (mem_posDef.mp hf).1
  simp only [discrim_def, discrim] at hdisc
  have h4 : (4 : ℤ) ∣ f.b ^ 2 := ⟨f.a * f.c - d, by push_cast at hdisc; linear_combination hdisc⟩
  have h2sq : (2 : ℤ) ^ 2 ∣ f.b ^ 2 := by simpa using h4
  exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2sq

private lemma two_mul_dvd_b_iff {d : ℕ} [NeZero (4 * d)] {f : posDef (4 * d)} :
    (2 * d : ℤ) ∣ f.val.b ↔ (d : ℤ) ∣ f.val.b / 2 := by
  obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f.property
  rw [hb₀, Int.mul_ediv_cancel_left _ (by decide)]
  exact mul_dvd_mul_iff_left (by decide)

private lemma gamma0_smul_alZeroPosDef {N d : ℕ} [NeZero (4 * d)] (hd : d ∣ N)
    (γ : ↥(Gamma0 N)) {f : posDef (4 * d)}
    (hfN : (N : ℤ) ∣ f.val.a) (hfd : (2 * d : ℤ) ∣ f.val.b) :
    (N : ℤ) ∣ (γ • f).val.a ∧ (2 * d : ℤ) ∣ (γ • f).val.b := by
  have hγN : (N : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 := (mem_Gamma0_iff_dvd).mp γ.property
  have hd_dvd_a : (d : ℤ) ∣ f.val.a := (Int.natCast_dvd_natCast.mpr hd).trans hfN
  constructor
  · change (N : ℤ) ∣ ((γ : SL(2, ℤ)) • f.val).a
    rw [BinaryQuadraticForm.smul_a]
    refine dvd_add (dvd_sub (dvd_mul_of_dvd_left hfN _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hγN _) _)) ?_
    exact dvd_mul_of_dvd_right (dvd_pow hγN (by decide)) _
  · change (2 * d : ℤ) ∣ ((γ : SL(2, ℤ)) • f.val).b
    rw [BinaryQuadraticForm.smul_b]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_left hfd _) ?_) ?_
    · rw [mul_assoc]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 hd_dvd_a) _
    · rw [show 2 * f.val.c * (γ : SL(2, ℤ)) 0 0 * (γ : SL(2, ℤ)) 1 0 =
        (2 * (γ : SL(2, ℤ)) 1 0) * (f.val.c * (γ : SL(2, ℤ)) 0 0) by ring]
      exact dvd_mul_of_dvd_left
        (mul_dvd_mul_left 2 ((Int.natCast_dvd_natCast.mpr hd).trans hγN)) _

/-- Bijection between `ALZeroMatrix hd` and positive-definite binary quadratic forms of
discriminant `-4d` satisfying `N ∣ f.a` and `2d ∣ f.b`. -/
def alZeroMatrixEquivPosDef {N d : ℕ} [NeZero (4 * d)] (hd : d ∣ N) :
    ALZeroMatrix hd ≃ { f : posDef (4 * d) // (N : ℤ) ∣ f.val.a ∧ (2 * d : ℤ) ∣ f.val.b } where
  toFun M :=
    { val := ⟨ofMatrix M.val, by
        exact posDef_of_alZeroMatrix M.isAtkinLehner M.trace_eq_zero M.zero_lt_apply_one_zero⟩
      property := by
        refine ⟨?_, ?_⟩
        · simpa [ofMatrix_a] using M.isAtkinLehner.dvd_apply_one_zero
        · rw [ofMatrix_b]
          have h00 : M.val 1 1 = -M.val 0 0 := by
            have htr := M.trace_eq_zero
            rw [Matrix.trace_fin_two] at htr
            linear_combination htr
          rw [h00, show -M.val 0 0 - M.val 0 0 = -(2 * M.val 0 0) by ring]
          exact dvd_neg.mpr (mul_dvd_mul_left 2 M.isAtkinLehner.dvd_apply_zero_zero) }
  invFun f :=
    let hdisc : f.val.val.discrim = 0 ^ 2 - 4 * (d : ℤ) := by
      have h := (mem_posDef.mp f.val.property).1
      push_cast at h
      linear_combination h
    let M0 := (ofMatrixEquiv 0 (d : ℤ)).symm ⟨f.val.val, hdisc⟩
    { val := M0.val
      isAtkinLehner :=
        { dvd_apply_zero_zero := by
            rw [coe_ofMatrixEquiv_symm_apply]
            change (d : ℤ) ∣ (0 - f.val.val.b) / 2
            obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f.val.property
            have hbd : (d : ℤ) ∣ b₀ := by
              have h := two_mul_dvd_b_iff.mp f.property.2
              rwa [hb₀, Int.mul_ediv_cancel_left _ (by decide)] at h
            rw [zero_sub, hb₀, show -(2 * b₀) = 2 * (-b₀) by ring,
              Int.mul_ediv_cancel_left _ (by decide)]
            exact dvd_neg.mpr hbd
          dvd_apply_one_zero := by
            rw [coe_ofMatrixEquiv_symm_apply]
            change (N : ℤ) ∣ f.val.val.a
            exact f.property.1
          dvd_apply_one_one := by
            rw [coe_ofMatrixEquiv_symm_apply]
            change (d : ℤ) ∣ 0 - (0 - f.val.val.b) / 2
            obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f.val.property
            have hbd : (d : ℤ) ∣ b₀ := by
              have h := two_mul_dvd_b_iff.mp f.property.2
              rwa [hb₀, Int.mul_ediv_cancel_left _ (by decide)] at h
            rw [hb₀, show (0 : ℤ) - (0 - 2 * b₀) / 2 = b₀ by
              rw [zero_sub, zero_sub, show -(2 * b₀) = 2 * (-b₀) by ring,
                Int.mul_ediv_cancel_left _ (by decide), neg_neg]]
            exact hbd
          det_eq := M0.property.2 }
      trace_eq_zero := M0.property.1
      zero_lt_apply_one_zero := by
        rw [coe_ofMatrixEquiv_symm_apply]
        change 0 < f.val.val.a
        exact (mem_posDef.mp f.val.property).2 }
  left_inv M := by
    apply ALZeroMatrix.ext
    have hmem : M.val ∈ { A : Matrix (Fin 2) (Fin 2) ℤ | A.trace = 0 ∧ A.det = d } :=
      ⟨M.trace_eq_zero, M.isAtkinLehner.det_eq⟩
    refine (congrArg Subtype.val (congrArg (ofMatrixEquiv 0 (d : ℤ)).symm
      (Subtype.ext (coe_ofMatrixEquiv_apply ⟨M.val, hmem⟩).symm))).trans ?_
    exact congrArg Subtype.val ((ofMatrixEquiv 0 (d : ℤ)).symm_apply_apply ⟨M.val, hmem⟩)
  right_inv f := by
    ext1
    ext1
    change ofMatrix ((ofMatrixEquiv 0 (d : ℤ)).symm _).val = f.val.val
    rw [← coe_ofMatrixEquiv_apply (t := 0) (n := (d : ℤ)), Equiv.apply_symm_apply]

@[simp]
theorem coe_alZeroMatrixEquivPosDef {N d : ℕ} [NeZero (4 * d)] (hd : d ∣ N)
    (M : ALZeroMatrix hd) :
    ((alZeroMatrixEquivPosDef hd M).val : BinaryQuadraticForm ℤ) = ofMatrix M.val := by
  unfold alZeroMatrixEquivPosDef
  rfl

theorem alZeroMatrixEquivPosDef_smul {N d : ℕ} [NeZero d] [NeZero (4 * d)] (hd : d ∣ N)
    (g : ConjAct ↥(Gamma0 N)) (M : ALZeroMatrix hd) :
    (alZeroMatrixEquivPosDef hd (g • M)).val =
      (ConjAct.ofConjAct g : ↥(Gamma0 N)) • (alZeroMatrixEquivPosDef hd M).val := by
  ext1
  change ofMatrix ((g • M).val) = ((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ)) •
    ofMatrix M.val
  rw [val_smul_alZeroMatrix]
  exact ofMatrix_conj ((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ)) M.val

/-! ### 2. Projective-line coset bijection for squarefree `Γ₀(N)` -/

/-- Projective-line coordinate `[γ 0 0 : γ 1 0] ∈ ℙ¹(𝔽_p)` of `γ ∈ SL(2, ℤ)` at a prime `p`. -/
def gamma0ProjLine (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) : Option (ZMod p) :=
  if (γ 1 0 : ZMod p) = 0 then none else some ((γ 0 0 : ZMod p) / (γ 1 0 : ZMod p))

private lemma sl2z_not_both_zero_mod_prime (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod p) ≠ 0 ∨ (γ 1 0 : ZMod p) ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  have hdet : ((γ 0 0 : ZMod p) * (γ 1 1 : ZMod p) - (γ 0 1 : ZMod p) * (γ 1 0 : ZMod p)) = 1 :=
    intCast_fin_two_mul_sub_mul_eq_one γ
  rw [h.1, h.2, zero_mul, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

theorem gamma0ProjLine_eq_iff (p : ℕ) [Fact p.Prime] (γ₁ γ₂ : SL(2, ℤ)) :
    gamma0ProjLine p γ₁ = gamma0ProjLine p γ₂ ↔
      (((γ₁⁻¹ * γ₂ : SL(2, ℤ)) 1 0 : ℤ) : ZMod p) = 0 := by
  have hmul : (((γ₁⁻¹ * γ₂ : SL(2, ℤ)) 1 0 : ℤ) : ZMod p) =
      -(γ₁ 1 0 : ZMod p) * (γ₂ 0 0 : ZMod p) + (γ₁ 0 0 : ZMod p) * (γ₂ 1 0 : ZMod p) := by
    have h10 : ((γ₁⁻¹ * γ₂ : SL(2, ℤ)) 1 0 : ℤ) = -(γ₁ 1 0) * γ₂ 0 0 + γ₁ 0 0 * γ₂ 1 0 := by
      change ((((γ₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (γ₂ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0) = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [Matrix.SpecialLinearGroup.inv_apply_one_zero,
        Matrix.SpecialLinearGroup.inv_apply_one_one]
    push_cast [h10]
    ring
  rw [gamma0ProjLine, gamma0ProjLine, hmul]
  by_cases h1 : (γ₁ 1 0 : ZMod p) = 0 <;> by_cases h2 : (γ₂ 1 0 : ZMod p) = 0
  · simp [h1, h2]
  · have h10 : (γ₁ 0 0 : ZMod p) ≠ 0 :=
      (sl2z_not_both_zero_mod_prime p γ₁).resolve_right (not_not.mpr h1)
    simp [h1, h2, mul_ne_zero h10 h2]
  · have h20 : (γ₂ 0 0 : ZMod p) ≠ 0 :=
      (sl2z_not_both_zero_mod_prime p γ₂).resolve_right (not_not.mpr h2)
    simp [h1, h2, mul_ne_zero h1 h20]
  · simp only [h1, ↓reduceIte, h2, Option.some.injEq]
    constructor <;> intro heq
    · have hcross := congrArg (· * (γ₁ 1 0 : ZMod p) * (γ₂ 1 0 : ZMod p)) heq
      field_simp [h1, h2] at hcross
      linear_combination hcross
    · field_simp [h1, h2]
      linear_combination heq

private lemma dvd_iff_forall_primeFactors {N : ℕ} [NeZero N] (hsq : Squarefree N) (z : ℤ) :
    (N : ℤ) ∣ z ↔ ∀ p : N.primeFactors, (z : ZMod p.val) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hz p
    have hpd : p.val ∣ N := Nat.dvd_of_mem_primeFactors p.property
    have h0 := congrArg (ZMod.castHom hpd (ZMod p.val)) hz
    simpa using h0
  · intro hz
    refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ ?_
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hp2 : p ^ 2 ∣ N := (Nat.pow_dvd_pow p hk2).trans hpk
      exact hp.not_isUnit (hsq p (by simpa [sq] using hp2))
    subst hk1
    rw [pow_one] at hpk ⊢
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, NeZero.ne N⟩
    simpa [ZMod.cast_intCast hpk] using hz ⟨p, hmem⟩

private lemma gamma0_same_coset_iff {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (γ₁ γ₂ : SL(2, ℤ)) :
    (γ₁ : SL(2, ℤ) ⧸ Gamma0 N) = (γ₂ : SL(2, ℤ) ⧸ Gamma0 N) ↔
      ∀ p : N.primeFactors, @gamma0ProjLine p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ γ₁ =
        @gamma0ProjLine p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ γ₂ := by
  rw [QuotientGroup.eq]
  change γ₁⁻¹ * γ₂ ∈ Gamma0 N ↔ _
  rw [mem_Gamma0_iff_dvd, dvd_iff_forall_primeFactors hsq]
  refine forall_congr' fun p ↦ ?_
  have hp : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact (gamma0ProjLine_eq_iff p.val γ₁ γ₂).symm

private lemma primeFactor_factorization_eq_one {N : ℕ} [NeZero N] (hsq : Squarefree N)
    {p : ℕ} (hp : p ∈ N.primeFactors) : N.factorization p = 1 := by
  have hle : N.factorization p ≤ 1 := hsq.natFactorization_le_one p
  have hpos : 0 < N.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (NeZero.ne N)
      (Nat.dvd_of_mem_primeFactors hp))
  omega

/-- Bijection between left cosets `SL(2, ℤ) / Γ₀(N)` (squarefree `N`) and projective-line
tuples over the prime factors of `N`. -/
def gamma0QuotientEquivPiOption {N : ℕ} [NeZero N] (hsq : Squarefree N) :
    (SL(2, ℤ) ⧸ Gamma0 N) ≃ ∀ p : N.primeFactors, Option (ZMod p.val) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun γ p ↦ @gamma0ProjLine p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ γ)
      fun γ₁ γ₂ h ↦ by
        funext p
        have hp : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        have hmem : γ₁⁻¹ * γ₂ ∈ Gamma0 N := QuotientGroup.leftRel_apply.mp h
        have hdvd := (mem_Gamma0_iff_dvd).mp hmem
        have hz : (((γ₁⁻¹ * γ₂ : SL(2, ℤ)) 1 0 : ℤ) : ZMod p.val) = 0 :=
          (dvd_iff_forall_primeFactors hsq _).mp hdvd p
        exact (gamma0ProjLine_eq_iff p.val γ₁ γ₂).mpr hz)
    (by
      constructor
      · intro q₁ q₂ heq
        refine QuotientGroup.induction_on q₁ (fun γ₁ ↦ QuotientGroup.induction_on q₂ (fun γ₂ ↦ ?_))
          heq
        intro h
        exact (gamma0_same_coset_iff hsq γ₁ γ₂).mpr (fun p ↦ congrFun h p)
      · intro s
        have hN0 : N ≠ 0 := NeZero.ne N
        let matP : ∀ p : N.primeFactors, SL(2, ZMod p.val) := fun p ↦
          match s p with
          | none => 1
          | some t => ⟨!![t, -1; 1, 0], by simp⟩
        let matQ : ∀ p : N.primeFactors, SL(2, ZMod (p.val ^ N.factorization p.val)) := fun p ↦
          let hfac := primeFactor_factorization_eq_one hsq p.property
          SpecialLinearGroup.map
            (ZMod.castHom (by rw [hfac, pow_one]) (ZMod (p.val ^ N.factorization p.val))) (matP p)
        let ePi := ZMod.equivPi N hN0
        let A_mat : Matrix (Fin 2) (Fin 2) (ZMod N) := fun i j ↦ ePi.symm (fun p ↦ matQ p i j)
        have hAdet : A_mat.det = 1 := by
          apply ePi.injective
          funext p
          have hdet_eq : ePi A_mat.det p = (matQ p : Matrix (Fin 2) (Fin 2) _).det := by
            rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]
            simp only [Pi.sub_apply, Pi.mul_apply, A_mat, RingEquiv.apply_symm_apply]
          rw [hdet_eq, (matQ p).prop, map_one]
          rfl
        obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective ⟨A_mat, hAdet⟩
        refine ⟨(γ : SL(2, ℤ) ⧸ Gamma0 N), ?_⟩
        funext p
        have hp : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        have hfac := primeFactor_factorization_eq_one hsq p.property
        have hentry (i j : Fin 2) : ((γ i j : ℤ) : ZMod p.val) = (matP p) i j := by
          have h1 : (((γ.map (Int.castRingHom (ZMod N))) i j : ZMod N)) = A_mat i j :=
            congrArg (fun M : SL(2, ZMod N) ↦ M i j) hγ
          have h2 := congrFun (congrArg ePi h1) p
          simp only [A_mat, RingEquiv.apply_symm_apply] at h2
          have h3 := congrArg (ZMod.castHom (by rw [hfac, pow_one]) (ZMod p.val)) h2
          simpa [matQ, ZMod.castHom_comp] using h3
        have h00 := hentry 0 0
        have h10 := hentry 1 0
        change @gamma0ProjLine p.val hp γ = s p
        simp only [gamma0ProjLine]
        cases hsp : s p with
        | none =>
          have h10z : ((γ 1 0 : ℤ) : ZMod p.val) = 0 := by simp [h10, matP, hsp]
          simp [h10z]
        | some t =>
          have h10o : ((γ 1 0 : ℤ) : ZMod p.val) = 1 := by simp [h10, matP, hsp]
          have h00t : ((γ 0 0 : ℤ) : ZMod p.val) = t := by simp [h00, matP, hsp]
          simp [h10o, h00t])

private lemma gamma0QuotientEquivPiOption_apply_mk {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (γ : SL(2, ℤ)) (p : N.primeFactors) :
    gamma0QuotientEquivPiOption hsq (γ : SL(2, ℤ) ⧸ Gamma0 N) p =
      @gamma0ProjLine p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ γ :=
  rfl

/-! ### 3. Local coset counts and Hurwitz sum for `ALZeroMatrix` -/

private def alZeroLocalCond {N d : ℕ} [NeZero (4 * d)] (f₀ : posDef (4 * d))
    (p : N.primeFactors) (s : Option (ZMod p.val)) : Prop :=
  let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let b₀ : ℤ := f₀.val.b / 2
  if p.val ∣ d then
    s = if (f₀.val.a : ZMod p.val) =
      0 then none else some (-(b₀ : ZMod p.val) / (f₀.val.a : ZMod p.val))
  else
    match s with
    | none => (f₀.val.a : ZMod p.val) = 0
    | some t => (f₀.val.a : ZMod p.val) * t ^ 2 + (f₀.val.b : ZMod p.val) * t +
      (f₀.val.c : ZMod p.val) = 0

private instance {N d : ℕ} [NeZero (4 * d)] (f₀ : posDef (4 * d)) (p : N.primeFactors) :
    DecidablePred (alZeroLocalCond f₀ p) := fun s ↦ by
  unfold alZeroLocalCond
  split_ifs <;> cases s <;> infer_instance

private lemma inv_smul_a_eq (γ : SL(2, ℤ)) (f₀ : BinaryQuadraticForm ℤ) :
    (γ⁻¹ • f₀).a = f₀.a * γ 0 0 ^ 2 + f₀.b * γ 0 0 * γ 1 0 + f₀.c * γ 1 0 ^ 2 := by
  rw [BinaryQuadraticForm.smul_a, Matrix.SpecialLinearGroup.inv_apply_one_one,
    Matrix.SpecialLinearGroup.inv_apply_one_zero]
  ring

private lemma inv_smul_b_div_two_eq {d : ℕ} [NeZero (4 * d)]
    (γ : SL(2, ℤ)) (f₀ : posDef (4 * d)) :
    (γ⁻¹ • f₀).val.b / 2 =
      (f₀.val.b / 2) * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) +
        f₀.val.a * γ 0 0 * γ 0 1 + f₀.val.c * γ 1 0 * γ 1 1 := by
  obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f₀.property
  change ((γ⁻¹ • f₀.val).b) / 2 = _
  rw [BinaryQuadraticForm.smul_b, Matrix.SpecialLinearGroup.inv_apply_zero_zero,
    Matrix.SpecialLinearGroup.inv_apply_zero_one, Matrix.SpecialLinearGroup.inv_apply_one_zero,
    Matrix.SpecialLinearGroup.inv_apply_one_one, hb₀,
    Int.mul_ediv_cancel_left _ (by decide)]
  have heq : 2 * b₀ * (γ 1 1 * γ 0 0 + -γ 0 1 * -γ 1 0) - 2 * f₀.val.a * -γ 0 1 * γ 0 0 -
      2 * f₀.val.c * γ 1 1 * -γ 1 0 =
      2 * (b₀ * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) + f₀.val.a * γ 0 0 * γ 0 1 +
        f₀.val.c * γ 1 0 * γ 1 1) := by ring
  rw [heq, Int.mul_ediv_cancel_left _ (by decide)]

private lemma b₀_sq_add_d_eq {d : ℕ} [NeZero (4 * d)] (f₀ : posDef (4 * d)) :
    (f₀.val.b / 2) ^ 2 + (d : ℤ) = f₀.val.a * f₀.val.c := by
  obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f₀.property
  have hdisc := (mem_posDef.mp f₀.property).1
  simp only [discrim_def, discrim, hb₀] at hdisc
  rw [hb₀, Int.mul_ediv_cancel_left _ (by decide)]
  have h4 : 4 * (b₀ ^ 2 + (d : ℤ)) = 4 * (f₀.val.a * f₀.val.c) := by
    push_cast at hdisc
    linear_combination hdisc
  exact Int.eq_of_mul_eq_mul_left (by decide) h4

private lemma not_all_dvd_of_squarefree {d : ℕ} [NeZero (4 * d)] (hsq : Squarefree d)
    (f₀ : posDef (4 * d)) {p : ℕ} (hp : p.Prime) :
    ((f₀.val.a : ZMod p) = 0 ∧ ((f₀.val.b / 2 : ℤ) : ZMod p) = 0 ∧
      (f₀.val.c : ZMod p) = 0) → False := by
  rintro ⟨ha, hb, hc⟩
  have ha' : (p : ℤ) ∣ f₀.val.a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  have hb' : (p : ℤ) ∣ f₀.val.b / 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  have hc' : (p : ℤ) ∣ f₀.val.c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have hd_sq : (p : ℤ) ^ 2 ∣ (d : ℤ) := by
    have hrel := b₀_sq_add_d_eq f₀
    have hdvd : (p : ℤ) ^ 2 ∣ f₀.val.a * f₀.val.c - (f₀.val.b / 2) ^ 2 :=
      dvd_sub (by rw [sq]; exact mul_dvd_mul ha' hc') (by rw [sq, sq]; exact mul_dvd_mul hb' hb')
    rwa [show f₀.val.a * f₀.val.c - (f₀.val.b / 2) ^ 2 =
      (d : ℤ) by linear_combination -hrel] at hdvd
  have hp2 : p ^ 2 ∣ d := Int.natCast_dvd_natCast.mp (by simpa [sq] using hd_sq)
  exact hp.not_isUnit (hsq p (by simpa [sq] using hp2))

private lemma inv_smul_mem_alZero_iff_forall {N d : ℕ} [NeZero N] [NeZero (4 * d)]
    (hsq : Squarefree N) (hd : d ∥ N) (f₀ : posDef (4 * d)) (γ : SL(2, ℤ)) :
    ((N : ℤ) ∣ (γ⁻¹ • f₀).val.a ∧ (2 * d : ℤ) ∣ (γ⁻¹ • f₀).val.b) ↔
      ∀ p : N.primeFactors, alZeroLocalCond f₀ p
        (@gamma0ProjLine p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ γ) := by
  have hd_ne : d ≠ 0 := hd.pos.ne'
  have hd_inst : NeZero d := ⟨hd_ne⟩
  have hsqd : Squarefree d := fun x hx ↦ hsq x (hx.trans hd.dvd)
  rw [two_mul_dvd_b_iff, dvd_iff_forall_primeFactors hsq, dvd_iff_forall_primeFactors hsqd]
  have hf_dvd : (∀ p : d.primeFactors, (((γ⁻¹ • f₀).val.b / 2 : ℤ) : ZMod p.val) = 0) ↔
      ∀ p : N.primeFactors, p.val ∣ d → (((γ⁻¹ • f₀).val.b / 2 : ℤ) : ZMod p.val) = 0 := by
    constructor
    · intro h p hpd
      exact h ⟨p.val, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors p.property, hpd, hd_ne⟩⟩
    · intro h p
      exact h ⟨p.val, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors p.property,
          (Nat.dvd_of_mem_primeFactors p.property).trans hd.dvd, NeZero.ne N⟩⟩
        (Nat.dvd_of_mem_primeFactors p.property)
  rw [hf_dvd, ← forall_and]
  refine forall_congr' fun p ↦ ?_
  have hp_prime : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  have hp : Fact p.val.Prime := ⟨hp_prime⟩
  let b₀ : ℤ := f₀.val.b / 2
  have hfb : (f₀.val.b : ZMod p.val) = 2 * (b₀ : ZMod p.val) := by
    obtain ⟨u, hu⟩ := even_b_of_mem_posDef_four_mul f₀.property
    dsimp only [b₀]
    rw [hu, Int.mul_ediv_cancel_left _ (by decide)]
    push_cast
    ring
  have ha_mod : ((γ⁻¹ • f₀).val.a : ZMod p.val) =
      (f₀.val.a : ZMod p.val) * (γ 0 0 : ZMod p.val) ^ 2 +
        2 * (b₀ : ZMod p.val) * (γ 0 0 : ZMod p.val) * (γ 1 0 : ZMod p.val) +
        (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) ^ 2 := by
    change (((γ⁻¹ • f₀.val).a : ℤ) : ZMod p.val) = _
    rw [inv_smul_a_eq]
    push_cast
    rw [hfb]
  have hb_mod : (((γ⁻¹ • f₀).val.b / 2 : ℤ) : ZMod p.val) =
      (b₀ : ZMod p.val) * ((γ 0 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) +
        (γ 0 1 : ZMod p.val) * (γ 1 0 : ZMod p.val)) +
        (f₀.val.a : ZMod p.val) * (γ 0 0 : ZMod p.val) * (γ 0 1 : ZMod p.val) +
        (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) := by
    rw [inv_smul_b_div_two_eq]
    push_cast
    rfl
  have hdet :
      (γ 0 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) - (γ 0 1 : ZMod p.val) * (γ 1 0 : ZMod p.val) =
        1 :=
    intCast_fin_two_mul_sub_mul_eq_one γ
  have hrel : (b₀ : ZMod p.val) ^ 2 + (d : ZMod p.val) =
    (f₀.val.a : ZMod p.val) * (f₀.val.c : ZMod p.val) := by
    have h := b₀_sq_add_d_eq f₀
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p.val) h
  by_cases hpd : p.val ∣ d
  · have hdz : (d : ZMod p.val) = 0 := (ZMod.natCast_eq_zero_iff d p.val).mpr hpd
    rw [hdz, add_zero] at hrel
    simp only [alZeroLocalCond, hpd, ↓reduceIte, forall_true_left]
    by_cases hy : (γ 1 0 : ZMod p.val) = 0
    · have hx : (γ 0 0 : ZMod p.val) ≠ 0 :=
        (sl2z_not_both_zero_mod_prime p.val γ).resolve_right (not_not.mpr hy)
      have hproj : gamma0ProjLine p.val γ = none := by simp [gamma0ProjLine, hy]
      rw [hproj, ha_mod, hb_mod, hy]
      have hxy' : (γ 0 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) = 1 := by
        simpa [hy] using hdet
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_mul, hxy', mul_one]
      constructor
      · rintro ⟨ha0, _⟩
        have haz : (f₀.val.a : ZMod p.val) = 0 := by
          rcases mul_eq_zero.mp ha0 with h | h
          · exact h
          · exact False.elim (hx (sq_eq_zero_iff.mp h))
        simp [haz]
      · intro hif
        split_ifs at hif with haz
        · have hbz : (b₀ : ZMod p.val) = 0 := by
            have hsq0 : (b₀ : ZMod p.val) ^ 2 = 0 := by simpa [haz] using hrel
            exact sq_eq_zero_iff.mp hsq0
          simp [haz, hbz]
    · set t : ZMod p.val := (γ 0 0 : ZMod p.val) / (γ 1 0 : ZMod p.val)
      have hx : (γ 0 0 : ZMod p.val) = t * (γ 1 0 : ZMod p.val) := (div_mul_cancel₀ _ hy).symm
      have hx' : (γ 0 1 : ZMod p.val) = t * (γ 1 1 : ZMod p.val) - (γ 1 0 : ZMod p.val)⁻¹ := by
        have h1 : (γ 1 0 : ZMod p.val) * (t * (γ 1 1 : ZMod p.val) - (γ 0 1 : ZMod p.val)) = 1 := by
          calc (γ 1 0 : ZMod p.val) * (t * (γ 1 1 : ZMod p.val) - (γ 0 1 : ZMod p.val))
              = (t * (γ 1 0 : ZMod p.val)) * (γ 1 1 : ZMod p.val) -
                  (γ 0 1 : ZMod p.val) * (γ 1 0 : ZMod p.val) := by ring
            _ = (γ 0 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) -
                  (γ 0 1 : ZMod p.val) * (γ 1 0 : ZMod p.val) := by rw [← hx]
            _ = 1 := hdet
        have h2 : t * (γ 1 1 : ZMod p.val) - (γ 0 1 : ZMod p.val) = (γ 1 0 : ZMod p.val)⁻¹ :=
          eq_inv_of_mul_eq_one_right h1
        linear_combination -h2
      have hproj : gamma0ProjLine p.val γ = some t := by simp [gamma0ProjLine, hy, t]
      rw [hproj, ha_mod, hb_mod, hx, hx']
      have ha_rw : (f₀.val.a : ZMod p.val) * (t * (γ 1 0 : ZMod p.val)) ^ 2 +
          2 * (b₀ : ZMod p.val) * (t * (γ 1 0 : ZMod p.val)) * (γ 1 0 : ZMod p.val) +
          (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) ^ 2 =
          (γ 1 0 : ZMod p.val) ^ 2 * ((f₀.val.a : ZMod p.val) * t ^ 2 +
            2 * (b₀ : ZMod p.val) * t + (f₀.val.c : ZMod p.val)) := by ring
      have hb_rw : (b₀ : ZMod p.val) * (t * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) +
          (t * (γ 1 1 : ZMod p.val) - (γ 1 0 : ZMod p.val)⁻¹) * (γ 1 0 : ZMod p.val)) +
          (f₀.val.a : ZMod p.val) * (t * (γ 1 0 : ZMod p.val)) *
            (t * (γ 1 1 : ZMod p.val) - (γ 1 0 : ZMod p.val)⁻¹) +
          (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) =
          (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) *
            ((f₀.val.a : ZMod p.val) * t ^ 2 + 2 * (b₀ : ZMod p.val) * t +
              (f₀.val.c : ZMod p.val)) -
            ((f₀.val.a : ZMod p.val) * t + (b₀ : ZMod p.val)) := by
        have hyinv : (γ 1 0 : ZMod p.val)⁻¹ * (γ 1 0 : ZMod p.val) = 1 := inv_mul_cancel₀ hy
        have hyinv' : (γ 1 0 : ZMod p.val) * (γ 1 0 : ZMod p.val)⁻¹ = 1 := mul_inv_cancel₀ hy
        calc (b₀ : ZMod p.val) * (t * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) +
              (t * (γ 1 1 : ZMod p.val) - (γ 1 0 : ZMod p.val)⁻¹) * (γ 1 0 : ZMod p.val)) +
              (f₀.val.a : ZMod p.val) * (t * (γ 1 0 : ZMod p.val)) *
                (t * (γ 1 1 : ZMod p.val) - (γ 1 0 : ZMod p.val)⁻¹) +
              (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val)
            = (b₀ : ZMod p.val) * (2 * t * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) -
                (γ 1 0 : ZMod p.val)⁻¹ * (γ 1 0 : ZMod p.val)) +
                ((f₀.val.a : ZMod p.val) * t ^ 2 * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) -
                  (f₀.val.a : ZMod p.val) * t * ((γ 1 0 : ZMod p.val) * (γ 1 0 : ZMod p.val)⁻¹)) +
                (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) * (γ 1 1 : ZMod p.val) := by ring
          _ = _ := by rw [hyinv, hyinv']; ring
      rw [ha_rw, hb_rw]
      constructor
      · rintro ⟨ha0, hb0⟩
        have hq : (f₀.val.a : ZMod p.val) * t ^ 2 + 2 * (b₀ : ZMod p.val) * t +
            (f₀.val.c : ZMod p.val) = 0 :=
          (mul_eq_zero.mp ha0).resolve_left (pow_ne_zero 2 hy)
        rw [hq, mul_zero, zero_sub, neg_eq_zero] at hb0
        by_cases haz : (f₀.val.a : ZMod p.val) = 0
        · rw [haz, zero_mul, zero_add] at hb0
          simp only [haz, hb0, zero_mul, mul_zero, add_zero, zero_add] at hq
          exact False.elim (not_all_dvd_of_squarefree hsqd f₀ hp_prime ⟨haz, hb0, hq⟩)
        · simp only [haz, ↓reduceIte, Option.some.injEq]
          exact eq_div_of_mul_eq haz (by rw [mul_comm]; linear_combination hb0)
      · intro hif
        by_cases haz : (f₀.val.a : ZMod p.val) = 0
        · simp [haz] at hif
        · simp only [haz, ↓reduceIte, Option.some.injEq] at hif
          let t₀ : ZMod p.val := -(b₀ : ZMod p.val) / (f₀.val.a : ZMod p.val)
          have ht₀ : t = t₀ := hif
          have hat : (f₀.val.a : ZMod p.val) * t₀ + (b₀ : ZMod p.val) = 0 := by
            dsimp [t₀]
            field_simp [haz]
            ring
          have hq : (f₀.val.a : ZMod p.val) * t₀ ^ 2 + 2 * (b₀ : ZMod p.val) * t₀ +
              (f₀.val.c : ZMod p.val) = 0 := by
            have hmul : (f₀.val.a : ZMod p.val) *
                ((f₀.val.a : ZMod p.val) * t₀ ^ 2 + 2 * (b₀ : ZMod p.val) * t₀ +
                  (f₀.val.c : ZMod p.val)) = 0 := by
              calc (f₀.val.a : ZMod p.val) * _
                  = ((f₀.val.a : ZMod p.val) * t₀ + (b₀ : ZMod p.val)) ^ 2 +
                      ((f₀.val.a : ZMod p.val) * (f₀.val.c : ZMod p.val) -
                        (b₀ : ZMod p.val) ^ 2) := by ring
                _ = 0 := by rw [hat, ← hrel]; ring
            exact (mul_eq_zero.mp hmul).resolve_left haz
          rw [ht₀, hq, hat]
          simp
  · simp only [alZeroLocalCond, hpd, ↓reduceIte, false_implies, and_true]
    by_cases hy : (γ 1 0 : ZMod p.val) = 0
    · have hx : (γ 0 0 : ZMod p.val) ≠ 0 :=
        (sl2z_not_both_zero_mod_prime p.val γ).resolve_right (not_not.mpr hy)
      have hproj : gamma0ProjLine p.val γ = none := by simp [gamma0ProjLine, hy]
      rw [hproj, ha_mod, hy]
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hx), fun h ↦ by simp [h]⟩
    · set t : ZMod p.val := (γ 0 0 : ZMod p.val) / (γ 1 0 : ZMod p.val)
      have hx : (γ 0 0 : ZMod p.val) = t * (γ 1 0 : ZMod p.val) := (div_mul_cancel₀ _ hy).symm
      have hproj : gamma0ProjLine p.val γ = some t := by simp [gamma0ProjLine, hy, t]
      rw [hproj, ha_mod, hx]
      have ha_rw : (f₀.val.a : ZMod p.val) * (t * (γ 1 0 : ZMod p.val)) ^ 2 +
          2 * (b₀ : ZMod p.val) * (t * (γ 1 0 : ZMod p.val)) * (γ 1 0 : ZMod p.val) +
          (f₀.val.c : ZMod p.val) * (γ 1 0 : ZMod p.val) ^ 2 =
          (γ 1 0 : ZMod p.val) ^ 2 * ((f₀.val.a : ZMod p.val) * t ^ 2 +
            (f₀.val.b : ZMod p.val) * t + (f₀.val.c : ZMod p.val)) := by
        rw [hfb]
        ring
      rw [ha_rw]
      exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hy), fun h ↦ by simp [h]⟩

private lemma card_alZeroLocalCond_of_dvd {N d : ℕ} [NeZero (4 * d)] (f₀ : posDef (4 * d))
    (p : N.primeFactors) (hpd : p.val ∣ d) :
    Nat.card { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } = 1 := by
  have hp : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let s₀ : Option (ZMod p.val) :=
    if (f₀.val.a : ZMod p.val) = 0 then none
    else some (-((f₀.val.b / 2 : ℤ) : ZMod p.val) / (f₀.val.a : ZMod p.val))
  let he : { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨s₀, by simp [alZeroLocalCond, hpd, s₀]⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext
        simp only [alZeroLocalCond, hpd, ↓reduceIte] at hs
        exact hs.symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr he, Nat.card_unique]

private lemma card_alZeroLocalCond_of_odd_not_dvd {N d : ℕ} [NeZero (4 * d)]
    (f₀ : posDef (4 * d)) (p : N.primeFactors) (hp2 : p.val ≠ 2) (hpd : ¬ p.val ∣ d) :
    (Nat.card { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } : ℤ) =
      1 + jacobiSym (-(d : ℤ)) p.val := by
  have hp_prime : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  have hp : Fact p.val.Prime := ⟨hp_prime⟩
  have hne0 : (((-(d : ℤ) : ℤ) : ZMod p.val)) ≠ 0 := by
    push_cast
    rw [neg_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hpd
  have hb2 := even_b_of_mem_posDef_four_mul f₀.property
  obtain ⟨b₀, hb₀⟩ := hb2
  have hrel : (b₀ : ZMod p.val) ^ 2 + (d : ZMod p.val) =
    (f₀.val.a : ZMod p.val) * (f₀.val.c : ZMod p.val) := by
    have h := b₀_sq_add_d_eq f₀
    rw [hb₀, Int.mul_ediv_cancel_left _ (by decide)] at h
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p.val) h
  by_cases haz : (f₀.val.a : ZMod p.val) = 0
  · have hbz_sq : (b₀ : ZMod p.val) ^ 2 = (-(d : ℤ) : ZMod p.val) := by
      rw [haz, zero_mul] at hrel
      push_cast
      linear_combination hrel
    have hbz : (b₀ : ZMod p.val) ≠ 0 := fun hb0 ↦ by
      apply hne0
      push_cast
      simpa [hb0] using hbz_sq.symm
    have h2z : (2 : ZMod p.val) ≠ 0 := by
      rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
      intro hp2_dvd
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2_dvd |>.resolve_left hp_prime.ne_one)
    have hfb : (f₀.val.b : ZMod p.val) = 2 * (b₀ : ZMod p.val) := by push_cast [hb₀]; ring
    have hfb_ne : (f₀.val.b : ZMod p.val) ≠ 0 := by rw [hfb]; exact mul_ne_zero h2z hbz
    let t₀ : ZMod p.val := -(f₀.val.c : ZMod p.val) / (f₀.val.b : ZMod p.val)
    have heq_set : ∀ s : Option (ZMod p.val),
        alZeroLocalCond f₀ p s ↔ (s = none ∨ s = some t₀) := by
      intro s
      simp only [alZeroLocalCond, hpd, ↓reduceIte]
      cases s with
      | none => simp [haz]
      | some t =>
        simp only [Option.some.injEq, reduceCtorEq, false_or, haz, zero_mul, zero_add]
        constructor
        · intro ht
          exact eq_div_of_mul_eq hfb_ne (by rw [mul_comm]; linear_combination ht)
        · rintro rfl
          dsimp [t₀]
          field_simp [hfb_ne]
          ring
    have hequiv : { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } ≃ Bool :=
      { toFun := fun s ↦ match s.val with | none => false | some _ => true
        invFun := fun b ↦ match b with
          | false => ⟨none, (heq_set none).mpr (Or.inl rfl)⟩
          | true => ⟨some t₀, (heq_set (some t₀)).mpr (Or.inr rfl)⟩
        left_inv := fun ⟨s, hs⟩ ↦ by
          rcases (heq_set s).mp hs with rfl | rfl <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
    have hcard : Nat.card { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } = 2 := by
      rw [Nat.card_congr hequiv]
      simp
    have hjac : jacobiSym (-(d : ℤ)) p.val = 1 := by
      have hsq_negd : IsSquare ((-(d : ℤ) : ℤ) : ZMod p.val) := ⟨(b₀ : ZMod p.val), by
        simpa [sq] using hbz_sq.symm⟩
      have hne_neg1 : jacobiSym (-(d : ℤ)) p.val ≠ -1 := by
        rw [ne_eq, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
        exact not_not.mpr hsq_negd
      have hne_zero : jacobiSym (-(d : ℤ)) p.val ≠ 0 := by
        rw [ne_eq, jacobiSym.eq_zero_iff_not_coprime]
        intro hcop
        have hdvd_gcd : (-(d : ℤ)).gcd p.val ∣ p.val :=
          Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_right (-(d : ℤ)) (p.val : ℤ))
        have heq_p : (-(d : ℤ)).gcd p.val = p.val :=
          ((Nat.dvd_prime hp_prime).mp hdvd_gcd).resolve_left hcop
        have hpd' : p.val ∣ (-(d : ℤ)).natAbs := by
          rw [← heq_p]
          exact Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_left (-(d : ℤ)) (p.val : ℤ))
        exact hpd (by simpa [Int.natAbs_neg] using hpd')
      rcases jacobiSym.trichotomy (-(d : ℤ)) p.val with h0 | h1 | hn1
      · exact False.elim (hne_zero h0)
      · exact h1
      · exact False.elim (hne_neg1 hn1)
    rw [hcard, hjac]
    norm_num
  · have hequiv : { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } ≃
        { u : ZMod p.val // u ^ 2 = (((-(d : ℤ) : ℤ) : ZMod p.val)) } :=
      { toFun := fun ⟨s, hs⟩ ↦ match s, hs with
          | none, hs => False.elim (haz (by simpa [alZeroLocalCond, hpd] using hs))
          | some t, hs => ⟨(f₀.val.a : ZMod p.val) * t + (b₀ : ZMod p.val), by
              have hq : (f₀.val.a : ZMod p.val) * t ^ 2 + (f₀.val.b : ZMod p.val) * t +
                  (f₀.val.c : ZMod p.val) = 0 := by
                simpa [alZeroLocalCond, hpd] using hs
              have hfb : (f₀.val.b : ZMod p.val) = 2 * (b₀ : ZMod p.val) := by push_cast [hb₀]; ring
              rw [hfb] at hq
              push_cast
              calc ((f₀.val.a : ZMod p.val) * t + (b₀ : ZMod p.val)) ^ 2
                  = (f₀.val.a : ZMod p.val) * ((f₀.val.a : ZMod p.val) * t ^ 2 +
                      2 * (b₀ : ZMod p.val) * t + (f₀.val.c : ZMod p.val)) +
                      ((b₀ : ZMod p.val) ^ 2 -
                        (f₀.val.a : ZMod p.val) * (f₀.val.c : ZMod p.val)) := by ring
                _ = -(d : ZMod p.val) := by
                  rw [hq, mul_zero, zero_add]
                  linear_combination hrel⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨some ((u - (b₀ : ZMod p.val)) / (f₀.val.a : ZMod p.val)), by
          simp only [alZeroLocalCond, hpd, ↓reduceIte]
          have hfb : (f₀.val.b : ZMod p.val) = 2 * (b₀ : ZMod p.val) := by push_cast [hb₀]; ring
          rw [hfb]
          have hmul : (f₀.val.a : ZMod p.val) * ((f₀.val.a : ZMod p.val) *
              ((u - (b₀ : ZMod p.val)) / (f₀.val.a : ZMod p.val)) ^ 2 +
              2 * (b₀ : ZMod p.val) * ((u - (b₀ : ZMod p.val)) / (f₀.val.a : ZMod p.val)) +
              (f₀.val.c : ZMod p.val)) = 0 := by
            have h1 : (f₀.val.a : ZMod p.val) *
                ((u - (b₀ : ZMod p.val)) / (f₀.val.a : ZMod p.val)) = u - (b₀ : ZMod p.val) :=
              mul_div_cancel₀ _ haz
            calc (f₀.val.a : ZMod p.val) * _
                = ((f₀.val.a : ZMod p.val) * ((u - (b₀ : ZMod p.val)) / (f₀.val.a : ZMod p.val)) +
                    (b₀ : ZMod p.val)) ^ 2 +
                    ((f₀.val.a : ZMod p.val) * (f₀.val.c : ZMod p.val) - (b₀ : ZMod p.val) ^ 2) :=
                      by
                      ring
              _ = u ^ 2 + (d : ZMod p.val) := by
                rw [h1, sub_add_cancel]
                linear_combination -hrel
              _ = 0 := by
                push_cast at hu
                linear_combination hu
          exact (mul_eq_zero.mp hmul).resolve_left haz⟩
        left_inv := fun ⟨s, hs⟩ ↦ by
          cases s with
          | none => exact False.elim (haz (by simpa [alZeroLocalCond, hpd] using hs))
          | some t =>
            apply Subtype.ext
            simp only [Option.some.injEq]
            field_simp [haz]
            ring
        right_inv := fun ⟨u, hu⟩ ↦ by
          apply Subtype.ext
          simp only
          field_simp [haz]
          ring }
    have hcard := TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one
      (p := p.val) hp2 (k := 1) one_ne_zero (a := -(d : ℤ)) hne0
    rw [pow_one] at hcard
    rw [Nat.card_congr hequiv, hcard, jacobiSym.legendreSym.to_jacobiSym]
    ring

private def twoLocalCond (a2 c2 : ZMod 2) : Option (ZMod 2) → Prop
  | none => a2 = 0
  | some t => a2 * t ^ 2 + c2 = 0

private instance (a2 c2 : ZMod 2) : DecidablePred (twoLocalCond a2 c2) := fun s ↦ by
  cases s <;> dsimp [twoLocalCond] <;> infer_instance

private lemma natCard_twoLocalCond (a2 c2 : ZMod 2) :
    Nat.card { s : Option (ZMod 2) // twoLocalCond a2 c2 s } =
      if a2 = 0 ∧ c2 = 0 then 3 else 1 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases a2 <;> fin_cases c2 <;> decide

private lemma card_alZeroLocalCond_of_two {N d : ℕ} [NeZero (4 * d)]
    (f₀ : posDef (4 * d)) (p : N.primeFactors) (hp2 : p.val = 2) (hpd : ¬ p.val ∣ d) :
    Nat.card { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } =
      if (2 : ℤ) ∣ f₀.val.a ∧ (2 : ℤ) ∣ f₀.val.c then 3 else 1 := by
  obtain ⟨k, hk⟩ := p
  dsimp only at hp2 hpd
  subst hp2
  have hcond : ∀ s : Option (ZMod 2), alZeroLocalCond f₀ ⟨2, hk⟩ s ↔
      twoLocalCond (f₀.val.a : ZMod 2) (f₀.val.c : ZMod 2) s := by
    intro s
    have hfb : (f₀.val.b : ZMod 2) = 0 := by
      obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f₀.property
      rw [hb₀]
      push_cast
      exact mul_eq_zero_of_left (by decide : (2 : ZMod 2) = 0) _
    simp only [alZeroLocalCond, hpd, ↓reduceIte, hfb, zero_mul, add_zero]
    cases s <;> rfl
  have ha2 : (2 : ℤ) ∣ f₀.val.a ↔ (f₀.val.a : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm
  have hc2 : (2 : ℤ) ∣ f₀.val.c ↔ (f₀.val.c : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm
  rw [Nat.card_congr (Equiv.subtypeEquivRight hcond)]
  simp only [ha2, hc2]
  exact natCard_twoLocalCond (f₀.val.a : ZMod 2) (f₀.val.c : ZMod 2)

private def topQuotEquivGamma0 (N : ℕ) :
    (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) ≃ (SL(2, ℤ) ⧸ Gamma0 N) :=
  Equiv.ofBijective
    (Quotient.lift (fun x : ↥(⊤ : Subgroup SL(2, ℤ)) ↦ (x.val : SL(2, ℤ) ⧸ Gamma0 N))
      fun x y h ↦ QuotientGroup.eq.mpr (by
        have hs := Quotient.sound h
        rw [QuotientGroup.eq] at hs
        exact hs))
    (by
      constructor
      · intro q₁ q₂ h
        refine QuotientGroup.induction_on q₁
          (fun x₁ ↦ QuotientGroup.induction_on q₂ (fun x₂ heq ↦ ?_)) h
        change (x₁.val : SL(2, ℤ) ⧸ Gamma0 N) = (x₂.val : SL(2, ℤ) ⧸ Gamma0 N) at heq
        refine QuotientGroup.eq.mpr ?_
        rw [QuotientGroup.eq] at heq
        exact heq
      · intro q
        refine QuotientGroup.induction_on q fun γ ↦
          ⟨(⟨γ, trivial⟩ : ↥(⊤ : Subgroup SL(2, ℤ))), rfl⟩)

private lemma natCard_valid_cosets_eq {N d : ℕ} [NeZero N] [NeZero (4 * d)]
    (hsq : Squarefree N) (hd : d ∥ N) (f₀ : posDef (4 * d)) :
    (Nat.card { q : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤ //
        (N : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.a ∧
        (2 * d : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2,
          ℤ))⁻¹ • f₀).val.b } : ℚ) =
      (if 2 ∣ N / d then (if (2 : ℤ) ∣ f₀.val.a ∧ (2 : ℤ) ∣ f₀.val.c then 3 else 1) else 1) *
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  have hm0 : N / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd.pos.ne', Nat.le_of_dvd (NeZero.pos N) hd.dvd⟩
  let eCoset := (topQuotEquivGamma0 N).trans (gamma0QuotientEquivPiOption hsq)
  have heCoset_iff (q : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :
      ((N : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.a ∧
        (2 * d : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.b) ↔
        ∀ p : N.primeFactors, alZeroLocalCond f₀ p (eCoset q p) := by
    have hcoset : topQuotEquivGamma0 N q =
        (((q.out : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N) := by
      have h1 : q = (q.out : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :=
        (Quotient.out_eq' q).symm
      conv_lhs => rw [h1]
      rfl
    rw [inv_smul_mem_alZero_iff_forall hsq hd f₀]
    refine forall_congr' fun p ↦ ?_
    have he_p : eCoset q p = @gamma0ProjLine p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩
        (q.out : ↥(⊤ : Subgroup SL(2, ℤ))) := by
      change gamma0QuotientEquivPiOption hsq (topQuotEquivGamma0 N q) p = _
      rw [hcoset, gamma0QuotientEquivPiOption_apply_mk]
    rw [he_p]
  let ePred : { q : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤ //
      (N : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.a ∧
      (2 * d : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.b } ≃
      (∀ p : N.primeFactors, { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s }) :=
    (Equiv.subtypeEquivRight heCoset_iff).trans
      ((Equiv.subtypeEquiv eCoset (fun _ ↦ Iff.rfl)).trans
        (Equiv.subtypePiEquivPi (p := fun p s ↦ alZeroLocalCond f₀ p s)))
  rw [Nat.card_congr ePred, Nat.card_pi]
  push_cast
  have hdisj : Disjoint d.primeFactors (N / d).primeFactors :=
    hd.coprime.disjoint_primeFactors
  have hunion : N.primeFactors = d.primeFactors ∪ (N / d).primeFactors := by
    have hmul : N = d * (N / d) := (Nat.mul_div_cancel' hd.dvd).symm
    conv_lhs => rw [hmul]
    exact Nat.primeFactors_mul hd.pos.ne' hm0
  let F : ℕ → ℚ := fun p ↦
    if hp : p ∈ N.primeFactors then
      (Nat.card { s : Option (ZMod p) // alZeroLocalCond f₀ ⟨p, hp⟩ s } : ℚ)
    else 1
  have hprod : (∏ p : N.primeFactors,
      (Nat.card { s : Option (ZMod p.val) // alZeroLocalCond f₀ p s } : ℚ)) =
      ∏ p ∈ N.primeFactors, F p := by
    rw [← Finset.prod_coe_sort N.primeFactors F]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [F]
    split_ifs with h
    · rfl
    · exact absurd p.property h
  rw [hprod, hunion, Finset.prod_union hdisj]
  have hd_prod : (∏ p ∈ d.primeFactors, F p) = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hpN : p ∈ N.primeFactors := hunion ▸ Finset.mem_union_left _ hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    simp only [F, hpN, ↓reduceDIte]
    rw [card_alZeroLocalCond_of_dvd f₀ ⟨p, hpN⟩ hpd]
    norm_num
  rw [hd_prod, one_mul]
  have hm_prod : (∏ p ∈ (N / d).primeFactors, F p) =
      (if 2 ∣ N / d then (if (2 : ℤ) ∣ f₀.val.a ∧ (2 : ℤ) ∣ f₀.val.c then 3 else 1) else 1) *
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) := by
    have hrest : (∏ p ∈ (N / d).primeFactors.erase 2, F p) =
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_mem : p ∈ (N / d).primeFactors := (Finset.mem_erase.mp hp).2
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hpN : p ∈ N.primeFactors := hunion ▸ Finset.mem_union_right _ hp_mem
      have hnpd : ¬ p ∣ d := Finset.disjoint_right.mp hdisj hp_mem |>
        fun hnot hdvd ↦ hnot (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp_mem, hdvd, hd.pos.ne'⟩)
      simp only [F, hpN, ↓reduceDIte]
      have hcard := card_alZeroLocalCond_of_odd_not_dvd f₀ ⟨p, hpN⟩ hp2 hnpd
      exact_mod_cast hcard
    by_cases h2 : 2 ∣ N / d
    · have h2mem : 2 ∈ (N / d).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hm0⟩
      have h2N : 2 ∈ N.primeFactors := hunion ▸ Finset.mem_union_right _ h2mem
      have hn2d : ¬ 2 ∣ d := Finset.disjoint_right.mp hdisj h2mem |>
        fun hnot hdvd ↦ hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hd.pos.ne'⟩)
      rw [← Finset.mul_prod_erase _ F h2mem, hrest]
      simp only [h2, ↓reduceIte]
      congr 1
      simp only [F, h2N, ↓reduceDIte]
      rw [card_alZeroLocalCond_of_two f₀ ⟨2, h2N⟩ rfl hn2d]
      split_ifs <;> norm_num
    · have h2nmem : 2 ∉ (N / d).primeFactors := fun h ↦ h2 (Nat.dvd_of_mem_primeFactors h)
      rw [Finset.erase_eq_of_notMem h2nmem] at hrest
      rw [hrest, Finset.erase_eq_of_notMem h2nmem]
      simp only [h2, ↓reduceIte, one_mul]
  exact hm_prod

private lemma finite_gamma0_quotient_posDef {N d : ℕ} [NeZero N] [NeZero (4 * d)]
    (hsq : Squarefree N) :
    Finite (orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) := by
  have hne_p : ∀ p : N.primeFactors, NeZero p.val := fun p ↦
    ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  have hfin_pi : Finite (∀ p : N.primeFactors, Option (ZMod p.val)) := inferInstance
  have hfin_sl : Finite (SL(2, ℤ) ⧸ Gamma0 N) :=
    Finite.of_equiv _ (gamma0QuotientEquivPiOption hsq).symm
  have hfin_coset : Finite (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :=
    Finite.of_equiv _ (topQuotEquivGamma0 N).symm
  let F : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)) ×
      (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) →
      orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) :=
    fun ⟨q₀, r⟩ ↦ orbitOfCosetTranslate (Quotient.out q₀) r
  refine Finite.of_surjective F fun X ↦ ?_
  refine Quotient.inductionOn X fun f ↦ ?_
  let q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)) := Quotient.mk'' f
  obtain ⟨σ, hσ⟩ := Quotient.exact' (Quotient.out_eq' q₀).symm
  refine ⟨⟨q₀, (⟨σ⁻¹, trivial⟩ : ↥(⊤ : Subgroup SL(2, ℤ)))⟩, ?_⟩
  change orbitOfCosetTranslate (Quotient.out q₀) _ = Quotient.mk'' f
  rw [orbitOfCosetTranslate_mk]
  simp only [inv_inv]
  exact Quotient.sound' ⟨1, by simpa using hσ.symm⟩

private lemma two_smul_posDef_mem {d : ℕ} [NeZero d] [NeZero (4 * d)] {g : posDef d} :
    (2 : ℤ) • g.val ∈ posDef (4 * d) := by
  rw [mem_posDef, discrim_smul', (mem_posDef.mp g.property).1, smul_a']
  refine ⟨by push_cast; ring, ?_⟩
  simpa using (mem_posDef.mp g.property).2

private lemma exists_half_of_even_ac {d : ℕ} [NeZero d] [NeZero (4 * d)] {f : posDef (4 * d)}
    (ha : (2 : ℤ) ∣ f.val.a) (hc : (2 : ℤ) ∣ f.val.c) :
    ∃ g : posDef d, (2 : ℤ) • g.val = f.val := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := even_b_of_mem_posDef_four_mul f.property
  obtain ⟨c', hc'⟩ := hc
  let g0 : BinaryQuadraticForm ℤ := ⟨a', b', c'⟩
  have hg_mem : g0 ∈ posDef d := by
    rw [mem_posDef, discrim_def, discrim]
    have hdisc := (mem_posDef.mp f.property).1
    simp only [discrim_def, discrim, ha', hb', hc'] at hdisc
    have hpos : 0 < a' := by
      have hfpos := (mem_posDef.mp f.property).2
      rw [ha'] at hfpos
      omega
    have h4 : 4 * (g0.b ^ 2 - 4 * g0.a * g0.c) = 4 * (-(d : ℤ)) := by
      push_cast at hdisc
      dsimp [g0]
      linear_combination hdisc
    exact ⟨Int.eq_of_mul_eq_mul_left (by decide) h4, hpos⟩
  refine ⟨⟨g0, hg_mem⟩, ?_⟩
  ext <;> simp [g0, smul_a', smul_b', smul_c', ha', hb', hc']

private lemma finsum_prop_eq_ite {p : Prop} [Decidable p] (x : ℚ) :
    (∑ᶠ (_ : p), x) = if p then x else 0 := by
  split_ifs with h <;> simp [h]

private lemma hurwitzClassNumber_eq_even_ac_sum {d : ℕ} [NeZero d] [NeZero (4 * d)] :
    ∑ᶠ q : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
      (if (2 : ℤ) ∣ (Quotient.out q).val.a ∧ (2 : ℤ) ∣ (Quotient.out q).val.c
        then (2 : ℚ) / (cardStabilizerOnOrbit q : ℚ) else 0) =
      TauCeti.hurwitzClassNumber d := by
  rw [TauCeti.hurwitzClassNumber_eq_finsum d]
  let mulTwo : posDef d → posDef (4 * d) := fun g ↦ ⟨(2 : ℤ) • g.val, two_smul_posDef_mem⟩
  have hmulTwo_smul (γ : SL(2, ℤ)) (g : posDef d) : mulTwo (γ • g) = γ • mulTwo g := by
    ext1
    change (2 : ℤ) • (γ • g.val) = γ • ((2 : ℤ) • g.val)
    exact smul_comm (2 : ℤ) γ g.val
  have hmulTwo_inj : Function.Injective mulTwo := by
    intro g₁ g₂ h
    ext1
    have h1 := congrArg (fun x : posDef (4 * d) ↦ x.val) h
    change (2 : ℤ) • g₁.val = (2 : ℤ) • g₂.val at h1
    ext <;> [have := congrArg BinaryQuadraticForm.a h1;
      have := congrArg BinaryQuadraticForm.b h1;
      have := congrArg BinaryQuadraticForm.c h1] <;>
      simpa [smul_a', smul_b', smul_c'] using this
  let mapQ : orbitRel.Quotient SL(2, ℤ) (posDef d) →
      orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)) :=
    Quotient.map' mulTwo fun a b ⟨γ, hγ⟩ ↦
      ⟨γ, by dsimp only at hγ; change γ • mulTwo b = mulTwo a; rw [← hmulTwo_smul, hγ]⟩
  have hmapQ_inj : Function.Injective mapQ := by
    intro q₁ q₂ h
    refine Quotient.inductionOn q₁ (fun g₁ ↦ Quotient.inductionOn q₂ (fun g₂ heq ↦ ?_)) h
    obtain ⟨γ, hγ⟩ := Quotient.exact' heq
    apply Quotient.sound'
    exact ⟨γ, hmulTwo_inj (by dsimp only at hγ; rw [hmulTwo_smul]; exact hγ)⟩
  have heven_inv (γ : SL(2, ℤ)) (f : posDef (4 * d)) :
      ((2 : ℤ) ∣ f.val.a ∧ (2 : ℤ) ∣ f.val.c) →
        ((2 : ℤ) ∣ (γ • f).val.a ∧ (2 : ℤ) ∣ (γ • f).val.c) := by
    rintro ⟨ha, hc⟩
    obtain ⟨b₀, hb₀⟩ := even_b_of_mem_posDef_four_mul f.property
    constructor
    · change (2 : ℤ) ∣ (γ • f.val).a
      rw [BinaryQuadraticForm.smul_a, hb₀]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_left ha _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 b₀) _) _))
        (dvd_mul_of_dvd_left hc _)
    · change (2 : ℤ) ∣ (γ • f.val).c
      rw [BinaryQuadraticForm.smul_c, hb₀]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_left ha _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 b₀) _) _))
        (dvd_mul_of_dvd_left hc _)
  have heven_out (q : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d))) :
      ((2 : ℤ) ∣ (Quotient.out q).val.a ∧ (2 : ℤ) ∣ (Quotient.out q).val.c) ↔
        q ∈ Set.range mapQ := by
    constructor
    · rintro ⟨ha, hc⟩
      obtain ⟨g, hg⟩ := exists_half_of_even_ac ha hc
      refine ⟨Quotient.mk'' g, ?_⟩
      rw [← Quotient.out_eq' q]
      change Quotient.mk'' (mulTwo g) = Quotient.mk'' (Quotient.out q)
      congr 1
      ext1
      exact hg
    · rintro ⟨q', hq'⟩
      refine Quotient.inductionOn q' (fun g hg ↦ ?_) hq'
      have hmem : (2 : ℤ) ∣ (mulTwo g).val.a ∧ (2 : ℤ) ∣ (mulTwo g).val.c := by
        simp [mulTwo, smul_a', smul_c']
      rw [← Quotient.out_eq' q] at hg
      obtain ⟨γ, hγ⟩ := Quotient.exact' hg
      dsimp only at hγ
      have hinv : γ⁻¹ • mulTwo g = Quotient.out q := by rw [← hγ, inv_smul_smul]
      rw [← hinv]
      exact heven_inv γ⁻¹ (mulTwo g) hmem
  have hstab (q' : orbitRel.Quotient SL(2, ℤ) (posDef d)) :
      cardStabilizerOnOrbit (mapQ q') = cardStabilizerOnOrbit q' := by
    refine Quotient.inductionOn q' fun g ↦ ?_
    change cardStabilizerOnOrbit (Quotient.mk'' (mulTwo g)) =
      cardStabilizerOnOrbit (Quotient.mk'' g)
    rw [cardStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk]
    have hsub : stabilizer SL(2, ℤ) (mulTwo g) = stabilizer SL(2, ℤ) g := by
      ext γ
      simp only [MulAction.mem_stabilizer_iff]
      exact ⟨fun h ↦ hmulTwo_inj (by rw [hmulTwo_smul]; exact h),
        fun h ↦ by rw [← hmulTwo_smul, h]⟩
    rw [hsub]
  have hrange_dec : DecidablePred (· ∈ Set.range mapQ) := Classical.decPred _
  symm
  calc ∑ᶠ q' : orbitRel.Quotient SL(2, ℤ) (posDef d), (2 : ℚ) / (cardStabilizerOnOrbit q' : ℚ)
      = ∑ᶠ q' : orbitRel.Quotient SL(2, ℤ) (posDef d),
          (2 : ℚ) / (cardStabilizerOnOrbit (mapQ q') : ℚ) :=
        finsum_congr fun q' ↦ by rw [hstab q']
    _ = ∑ᶠ s : Set.range mapQ, (2 : ℚ) / (cardStabilizerOnOrbit s.val : ℚ) := by
        rw [← finsum_comp_equiv (Equiv.ofInjective mapQ hmapQ_inj)]
        rfl
    _ = ∑ᶠ q : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
          if q ∈ Set.range mapQ then (2 : ℚ) / (cardStabilizerOnOrbit q : ℚ) else 0 := by
        rw [finsum_subtype_eq_finsum_cond (f := fun x ↦ (2 : ℚ) / (cardStabilizerOnOrbit x : ℚ))
          (· ∈ Set.range mapQ)]
        refine finsum_congr fun q ↦ finsum_prop_eq_ite _
    _ = ∑ᶠ q : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
          if (2 : ℤ) ∣ (Quotient.out q).val.a ∧ (2 : ℤ) ∣ (Quotient.out q).val.c
            then (2 : ℚ) / (cardStabilizerOnOrbit q : ℚ) else 0 := by
        refine finsum_congr fun q ↦ by simp only [heven_out q]

private def alZeroToPosDefOrb {N d : ℕ} [NeZero d] [NeZero (4 * d)] (hd : d ∣ N) :
    orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd) →
      orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) :=
  Quotient.map' (fun M ↦ (alZeroMatrixEquivPosDef hd M).val) fun M₁ M₂ ⟨g, hg⟩ ↦
    ⟨ConjAct.ofConjAct g, by
      dsimp only at hg
      change ConjAct.ofConjAct g • (alZeroMatrixEquivPosDef hd M₂).val =
        (alZeroMatrixEquivPosDef hd M₁).val
      rw [← alZeroMatrixEquivPosDef_smul hd g M₂, hg]⟩

private lemma alZeroToPosDefOrb_injective {N d : ℕ} [NeZero d] [NeZero (4 * d)] (hd : d ∣ N) :
    Function.Injective (alZeroToPosDefOrb hd) := fun q₁ q₂ h ↦ by
  refine Quotient.inductionOn q₁ (fun M₁ ↦ Quotient.inductionOn q₂ (fun M₂ heq ↦ ?_)) h
  obtain ⟨γ, hγ⟩ := Quotient.exact' heq
  refine Quotient.sound' ⟨ConjAct.toConjAct γ, (alZeroMatrixEquivPosDef hd).injective ?_⟩
  apply Subtype.ext
  rw [alZeroMatrixEquivPosDef_smul, ConjAct.ofConjAct_toConjAct]
  exact hγ

/-- For squarefree `N` and `d ∣ N` (`d ≠ 0`), there are finitely many `Γ₀(N)`-conjugacy classes
of trace-zero Atkin--Lehner matrices of determinant `d`. -/
theorem finite_alZeroMatrix_orbit {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∣ N)
    [NeZero d] :
    Finite (MulAction.orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd)) := by
  have h4d : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
  have hfin : Finite (orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) :=
    finite_gamma0_quotient_posDef hsq
  exact Finite.of_injective (alZeroToPosDefOrb hd) (alZeroToPosDefOrb_injective hd)

/-- Weighted sum of `2 / |Stab_{Γ₀(N)}(M)|` over `Γ₀(N)`-conjugacy classes of trace-zero
Atkin--Lehner matrices of determinant `d` and level `N`. -/
theorem finsum_alZeroMatrix_eq {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N) :
    (let _ : NeZero d := ⟨hd.pos.ne'⟩
    ∑ᶠ X : MulAction.orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
      (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ)) =
      (if 2 ∣ N / d then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
        else TauCeti.hurwitzClassNumber (4 * d)) *
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  have h4d_inst : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) hd.pos.ne'⟩
  dsimp only
  let validOrbit : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) → Prop :=
    Quotient.lift (fun f : posDef (4 * d) ↦ (N : ℤ) ∣ f.val.a ∧ (2 * d : ℤ) ∣ f.val.b)
      fun a b ⟨γ, hγ⟩ ↦ propext
        ⟨fun ha ↦ by
          dsimp only at hγ
          have := gamma0_smul_alZeroPosDef hd.dvd γ⁻¹ ha.1 ha.2
          rwa [← hγ, inv_smul_smul] at this,
         fun hb ↦ by
          dsimp only at hγ
          rw [← hγ]
          exact gamma0_smul_alZeroPosDef hd.dvd γ hb.1 hb.2⟩
  have hvalid_dec : DecidablePred validOrbit := Classical.decPred _
  let toOrb : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd) →
      { X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) // validOrbit X } :=
    fun q ↦ ⟨alZeroToPosDefOrb hd.dvd q,
      Quotient.inductionOn q fun M ↦ (alZeroMatrixEquivPosDef hd.dvd M).property⟩
  let eOrb : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd) ≃
      { X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) // validOrbit X } :=
    Equiv.ofBijective toOrb
      (by
        constructor
        · intro q₁ q₂ h
          exact alZeroToPosDefOrb_injective hd.dvd (congrArg Subtype.val h)
        · rintro ⟨X, hX⟩
          refine Quotient.inductionOn X (fun f hf ↦ ?_) hX
          let M := (alZeroMatrixEquivPosDef hd.dvd).symm ⟨f, hf⟩
          refine ⟨Quotient.mk'' M, ?_⟩
          apply Subtype.ext
          change Quotient.mk'' (alZeroMatrixEquivPosDef hd.dvd M).val = Quotient.mk'' f
          rw [(alZeroMatrixEquivPosDef hd.dvd).apply_symm_apply ⟨f, hf⟩])
  have hstab_eq (q : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd)) :
      cardStabilizerOnOrbit q = cardStabilizerOnOrbit (eOrb q).val := by
    refine Quotient.inductionOn q fun M ↦ ?_
    change cardStabilizerOnOrbit (Quotient.mk'' M) =
      cardStabilizerOnOrbit (Quotient.mk'' (alZeroMatrixEquivPosDef hd.dvd M).val)
    rw [cardStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk]
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (fun g ↦ ⟨ConjAct.ofConjAct g.val, by
        rw [MulAction.mem_stabilizer_iff, ← alZeroMatrixEquivPosDef_smul,
          (MulAction.mem_stabilizer_iff.mp g.property)]⟩)
      (by
        constructor
        · intro g₁ g₂ h
          apply Subtype.ext
          exact ConjAct.ofConjAct.injective (Subtype.mk.inj h)
        · intro γ
          refine ⟨⟨ConjAct.toConjAct γ.val, ?_⟩, Subtype.ext (ConjAct.ofConjAct_toConjAct _)⟩
          rw [MulAction.mem_stabilizer_iff]
          apply (alZeroMatrixEquivPosDef hd.dvd).injective
          apply Subtype.ext
          rw [alZeroMatrixEquivPosDef_smul, ConjAct.ofConjAct_toConjAct]
          exact MulAction.mem_stabilizer_iff.mp γ.property)
  have hfin_X : Finite (orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) :=
    finite_gamma0_quotient_posDef hsq
  let instFinX : Fintype (orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) :=
    Fintype.ofFinite _
  let instFinQ0 : Fintype (orbitRel.Quotient SL(2, ℤ) (posDef (4 * d))) :=
    Fintype.ofFinite _
  have hsum_left :
      (∑ᶠ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
        (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ)) =
      ∑ X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)),
        if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0 := by
    have h1 : (∑ᶠ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
        (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ)) =
        ∑ᶠ s : { X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) // validOrbit X },
          (2 : ℚ) / (cardStabilizerOnOrbit s.val : ℚ) := by
      rw [← finsum_comp_equiv eOrb.symm]
      refine finsum_congr fun s ↦ ?_
      rw [hstab_eq (eOrb.symm s), Equiv.apply_symm_apply]
    rw [h1]
    have h2 : ∑ᶠ s : { X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) // validOrbit X },
        (2 : ℚ) / (cardStabilizerOnOrbit s.val : ℚ) =
        ∑ᶠ X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)),
          if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0 := by
      rw [finsum_subtype_eq_finsum_cond (f := fun x ↦ (2 : ℚ) / (cardStabilizerOnOrbit x : ℚ))
        validOrbit]
      refine finsum_congr fun X ↦ finsum_prop_eq_ite _
    rw [h2, finsum_eq_sum_of_fintype]
  let projQ : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) →
      orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)) :=
    Quotient.map' id fun a b ⟨γ, hγ⟩ ↦ ⟨(γ : SL(2, ℤ)), hγ⟩
  let hdecQ0 : DecidableEq (orbitRel.Quotient SL(2, ℤ) (posDef (4 * d))) := Classical.decEq _
  have hne_p : ∀ p : N.primeFactors, NeZero p.val := fun p ↦
    ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  have hfin_pi : Finite (∀ p : N.primeFactors, Option (ZMod p.val)) := inferInstance
  have hfin_sl : Finite (SL(2, ℤ) ⧸ Gamma0 N) :=
    Finite.of_equiv _ (gamma0QuotientEquivPiOption hsq).symm
  have hfinCoset : Finite (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :=
    Finite.of_equiv _ (topQuotEquivGamma0 N).symm
  let instFinCoset : Fintype (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :=
    Fintype.ofFinite _
  let instDecX : DecidableEq (orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) := Classical.decEq _
  let instDecCoset : DecidableEq (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :=
    Classical.decEq _
  have hfiber (q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d))) :
      (∑ X ∈ Finset.univ.filter (fun X ↦ projQ X = q₀),
        if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0) =
      (Nat.card { q : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤ //
          (N : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ •
            (Quotient.out q₀)).val.a ∧
          (2 * d : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ •
            (Quotient.out q₀)).val.b } : ℚ) *
        ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ)) := by
    let f₀ := Quotient.out q₀
    have hq₀_eq : q₀ = Quotient.mk'' f₀ := (Quotient.out_eq' q₀).symm
    have hstab_top : Nat.card (stabilizer ↥(⊤ : Subgroup SL(2, ℤ)) f₀) =
        cardStabilizerOnOrbit q₀ := by
      rw [hq₀_eq, cardStabilizerOnOrbit_mk]
      refine Nat.card_congr ?_
      exact Equiv.ofBijective (fun γ ↦ ⟨γ.val.val, γ.property⟩)
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun γ ↦ ⟨⟨⟨γ.val, trivial⟩, γ.property⟩, rfl⟩⟩
    have hstab_ne0 (X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) :
        (cardStabilizerOnOrbit X : ℚ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ?_)
      refine Quotient.inductionOn X fun f ↦ ?_
      rw [cardStabilizerOnOrbit_mk, Nat.card_pos_iff]
      refine ⟨⟨1, Subgroup.one_mem _⟩, ?_⟩
      let inj : stabilizer ↥(Gamma0 N) f → stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f) :=
        fun γ ↦ ⟨γ.val.val, by rw [BinaryQuadraticForm.stabilizer_root]; exact γ.property⟩
      have hinj : Function.Injective inj := fun a b h ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have hfin_SL : Finite (stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f)) := by
        have hpos : 0 < Nat.card (stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f)) := by
          by_cases hI : (Quotient.mk'' (BinaryQuadraticForm.root f) :
              orbitRel.Quotient SL(2, ℤ) UpperHalfPlane) = Quotient.mk'' UpperHalfPlane.I
          · rw [TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I hI]; omega
          · by_cases hρ : (Quotient.mk'' (BinaryQuadraticForm.root f) :
                orbitRel.Quotient SL(2, ℤ) UpperHalfPlane) = Quotient.mk'' UpperHalfPlane.ρ
            · rw [TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ hρ]; omega
            · rw [TauCeti.ModularGroup.card_stabilizer_eq_two_mul_card_stabilizer_psl,
                TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
                  _ hI hρ]
              omega
        exact Nat.finite_of_card_ne_zero hpos.ne'
      exact Finite.of_injective inj hinj
    have hq0_ne0 : (cardStabilizerOnOrbit q₀ : ℚ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ?_)
      rw [← hstab_top, Nat.card_pos_iff]
      refine ⟨⟨1, Subgroup.one_mem _⟩, ?_⟩
      let inj : stabilizer ↥(⊤ : Subgroup SL(2, ℤ)) f₀ →
          stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f₀) :=
        fun γ ↦ ⟨γ.val.val, by rw [BinaryQuadraticForm.stabilizer_root]; exact γ.property⟩
      have hinj : Function.Injective inj := fun a b h ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have hfin_SL : Finite (stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f₀)) := by
        have hpos : 0 < Nat.card (stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f₀)) := by
          by_cases hI : (Quotient.mk'' (BinaryQuadraticForm.root f₀) :
              orbitRel.Quotient SL(2, ℤ) UpperHalfPlane) = Quotient.mk'' UpperHalfPlane.I
          · rw [TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I hI]; omega
          · by_cases hρ : (Quotient.mk'' (BinaryQuadraticForm.root f₀) :
                orbitRel.Quotient SL(2, ℤ) UpperHalfPlane) = Quotient.mk'' UpperHalfPlane.ρ
            · rw [TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ hρ]; omega
            · rw [TauCeti.ModularGroup.card_stabilizer_eq_two_mul_card_stabilizer_psl,
                TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
                  _ hI hρ]
              omega
        exact Nat.finite_of_card_ne_zero hpos.ne'
      exact Finite.of_injective inj hinj
    let orb : (↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) →
        orbitRel.Quotient (Gamma0 N) (posDef (4 * d)) :=
      orbitOfCosetTranslate f₀
    have hvalid_coset (r : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :
        validOrbit (orb r) ↔
          ((N : ℤ) ∣ (((Quotient.out r : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.a ∧
            (2 * d : ℤ) ∣
              (((Quotient.out r : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.b) := by
      have hr : r = ⟦r.out⟧ := (Quotient.out_eq' r).symm
      conv_lhs =>
        rw [hr]
        change validOrbit (orbitOfCosetTranslate f₀ ⟦r.out⟧)
        rw [orbitOfCosetTranslate_mk]
      rfl
    have hmap_proj (r : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤) :
        projQ (orb r) = q₀ := by
      have hr : r = ⟦r.out⟧ := (Quotient.out_eq' r).symm
      change projQ (orbitOfCosetTranslate f₀ r) = q₀
      rw [hr, orbitOfCosetTranslate_mk, hq₀_eq]
      change Quotient.mk'' (((r.out : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀) =
        Quotient.mk'' f₀
      apply Quotient.sound'
      exact ⟨((r.out : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹, rfl⟩
    have hsurj_fib (X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d))) (hX : projQ X = q₀) :
        ∃ r : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤, orb r = X := by
      refine Quotient.inductionOn X (fun f hf ↦ ?_) hX
      obtain ⟨σ, hσ⟩ := Quotient.exact' (hf.trans hq₀_eq)
      dsimp only [id] at hσ
      refine ⟨(⟦⟨σ⁻¹, trivial⟩⟧ : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤), ?_⟩
      change orbitOfCosetTranslate f₀ _ = _
      rw [orbitOfCosetTranslate_mk]
      change Quotient.mk'' (((σ⁻¹ : SL(2, ℤ))⁻¹) • f₀) = Quotient.mk'' f
      rw [inv_inv, show σ • f₀ = f from hσ]
    calc (∑ X ∈ Finset.univ.filter (fun X ↦ projQ X = q₀),
            if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0)
        = ∑ X ∈ Finset.univ.filter (fun X ↦ projQ X = q₀),
            if validOrbit X then
              ((Finset.univ.filter (fun r ↦ orb r = X)).card : ℚ) *
                ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ))
            else 0 := by
          refine Finset.sum_congr rfl fun X hX ↦ ?_
          rw [Finset.mem_filter] at hX
          split_ifs with hv
          · obtain ⟨r, rfl⟩ := hsurj_fib X hX.2
            have hmul := TauCeti.card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit
              (le_top : Gamma0 N ≤ ⊤) f₀ r
            rw [hstab_top] at hmul
            have hcard_eq : Nat.card { r' // orb r' = orb r } =
                (Finset.univ.filter (fun r' ↦ orb r' = orb r)).card := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hmul_q : ((Finset.univ.filter (fun r' ↦ orb r' = orb r)).card : ℚ) *
                (cardStabilizerOnOrbit (orb r) : ℚ) = (cardStabilizerOnOrbit q₀ : ℚ) := by
              exact_mod_cast hcard_eq ▸ hmul
            have hXne := hstab_ne0 (orb r)
            field_simp [hXne, hq0_ne0]
            linear_combination -hmul_q
          · rfl
      _ = ∑ X ∈ Finset.univ.filter (fun X ↦ projQ X = q₀),
            ∑ r ∈ Finset.univ.filter (fun r ↦ orb r = X),
              if validOrbit (orb r) then (2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          by_cases hv : validOrbit X
          · simp only [hv, ↓reduceIte]
            have hsum_const : (∑ r ∈ Finset.univ.filter (fun r ↦ orb r = X),
                if validOrbit (orb r) then (2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ) else 0) =
                ∑ _r ∈ Finset.univ.filter (fun r ↦ orb r = X),
                  ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ)) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [Finset.mem_filter] at hr
              simp [hr.2, hv]
            rw [hsum_const, Finset.sum_const, nsmul_eq_mul]
          · simp only [hv, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            rw [Finset.mem_filter] at hr
            simp [hr.2, hv]
      _ = ∑ r ∈ Finset.univ,
            if validOrbit (orb r) then (2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ) else 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (fun X ↦ projQ X = q₀))
            (g := orb) (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_proj r⟩)]
      _ = (Nat.card { q : ↥(⊤ : Subgroup SL(2, ℤ)) ⧸ (Gamma0 N).subgroupOf ⊤ //
            (N : ℤ) ∣ (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.a ∧
            (2 * d : ℤ) ∣
              (((Quotient.out q : ↥(⊤ : Subgroup SL(2, ℤ))) : SL(2, ℤ))⁻¹ • f₀).val.b } : ℚ) *
          ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ)) := by
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          congr 2
          rw [← Fintype.card_subtype (fun r ↦ validOrbit (orb r)), ← Nat.card_eq_fintype_card]
          exact Nat.card_congr (Equiv.subtypeEquivRight hvalid_coset)
  rw [hsum_left]
  calc (∑ X : orbitRel.Quotient (Gamma0 N) (posDef (4 * d)),
          if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0)
      = ∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
          ∑ X ∈ Finset.univ.filter (fun X ↦ projQ X = q₀),
            if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0 := by
        symm
        exact Finset.sum_fiberwise Finset.univ projQ
          (fun X ↦ if validOrbit X then (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) else 0)
    _ = ∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
          ((if 2 ∣ N / d then
              (if (2 : ℤ) ∣ (Quotient.out q₀).val.a ∧
                (2 : ℤ) ∣ (Quotient.out q₀).val.c then 3 else 1)
            else 1) *
            ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) *
            ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ)) := by
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        rw [hfiber q₀, natCard_valid_cosets_eq hsq hd (Quotient.out q₀)]
    _ = (if 2 ∣ N / d then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
          else TauCeti.hurwitzClassNumber (4 * d)) *
          ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) := by
        let P_odd : ℚ := ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))
        by_cases h2 : 2 ∣ N / d
        · simp only [h2, ↓reduceIte]
          have hsplit : (∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
              ((if (2 : ℤ) ∣ (Quotient.out q₀).val.a ∧ (2 : ℤ) ∣ (Quotient.out q₀).val.c
                  then (3 : ℚ) else 1) * P_odd) * ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ))) =
              P_odd * ((∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
                  (2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ)) +
                2 * (∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
                  if (2 : ℤ) ∣ (Quotient.out q₀).val.a ∧ (2 : ℤ) ∣ (Quotient.out q₀).val.c
                    then (2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ) else 0)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
            split_ifs <;> ring
          rw [hsplit, ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype,
            ← TauCeti.hurwitzClassNumber_eq_finsum (4 * d), hurwitzClassNumber_eq_even_ac_sum]
          ring
        · simp only [h2, ↓reduceIte, one_mul]
          calc ∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
                  P_odd * ((2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ))
              = P_odd * ∑ q₀ : orbitRel.Quotient SL(2, ℤ) (posDef (4 * d)),
                  (2 : ℚ) / (cardStabilizerOnOrbit q₀ : ℚ) := (Finset.mul_sum _ _ _).symm
            _ = (TauCeti.hurwitzClassNumber (4 * d)) * P_odd := by
                rw [← finsum_eq_sum_of_fintype, ← TauCeti.hurwitzClassNumber_eq_finsum (4 * d)]
                ring

end PaperLib.ModularForm

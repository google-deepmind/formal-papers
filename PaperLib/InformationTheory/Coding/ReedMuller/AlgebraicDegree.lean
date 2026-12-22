/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BooleanFunction.Autocorrelation
public import PaperLib.Combinatorics.BooleanFunction.Vectorial
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction

import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight

/-!
# Algebraic Degree, Linear/Affine Invariance, and Binary Reed–Muller Bridges

This module connects the multivariate Boolean algebraic degree `BooleanFunction.algebraicDegree`
to binary Reed–Muller codes `TauCeti.reedMullerCode (ZMod 2)` and establishes general linear and
affine invariance laws, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Constant, polynomial-evaluation, linear, and translation invariance**:
   `BooleanFunction.algebraicDegree_const`, `BooleanFunction.algebraicDegree_eval_le_totalDegree`,
   `BooleanFunction.algebraicDegree_comp_linear_le`,
   `BooleanFunction.algebraicDegree_comp_linearEquiv`, and
   `BooleanFunction.algebraicDegree_comp_add_right` over arbitrary `[Fintype σ]` `[DecidableEq σ]`.
2. **Binary Reed–Muller bridges and minimum weight**:
   `BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le`,
   `BooleanFunction.two_pow_sub_le_hammingNorm_of_algebraicDegree_le`,
   `BooleanFunction.algebraicDegree_glFuncRep`, and `BooleanFunction.algebraicDegree_aglFuncRep`.
3. **Quadratic witness**: `BooleanFunction.algebraicDegree_andTwoZMod` (`algebraicDegree
   andTwoZMod = 2`), membership in `RM(2, 2)`, and non-membership in `RM(1, 2)`.

## Main results

* `BooleanFunction.algebraicDegree_const`, `BooleanFunction.algebraicDegree_eval_le_totalDegree`,
  `BooleanFunction.algebraicDegree_comp_linear_le`,
  `BooleanFunction.algebraicDegree_comp_linearEquiv`,
  `BooleanFunction.algebraicDegree_comp_add_right`: polynomial evaluation upper bound and linear,
  isomorphism, and translation invariance for algebraic degree.
* `BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le`,
  `BooleanFunction.two_pow_sub_le_hammingNorm_of_algebraicDegree_le`,
  `BooleanFunction.algebraicDegree_glFuncRep`, `BooleanFunction.algebraicDegree_aglFuncRep`:
  Reed–Muller membership equivalence, Plotkin/binary minimum weight bound, and $\mathrm{GL}$ /
  $\mathrm{AGL}$ invariance.
* `BooleanFunction.algebraicDegree_andTwoZMod`,
  `BooleanFunction.andTwoZMod_notMem_reedMullerCode_one_two`,
  `BooleanFunction.andTwoZMod_mem_reedMullerCode_two_two`: exact degree-$2$ quadratic bent witness
  in `RM(2, 2) \ RM(1, 2)`.

## References

* C. Carlet, *Boolean Functions for Cryptography and Coding Theory* (2021), Cambridge University
  Press, doi:10.1017/9781108606806, ISBN 978-1-108-47380-4.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland Mathematical Library **16**, North-Holland, Amsterdam, ISBN 0-444-85193-3.
* P. Delsarte, J.-M. Goethals, and F. J. MacWilliams, *On generalized Reed-Muller codes and
  their relatives* (1970), Information and Control **16** (5), 403–442,
  doi:10.1016/s0019-9958(70)90214-7.
* T. P. Berger and P. Charpin, *The automorphism group of Generalized Reed-Muller codes* (1993),
  Discrete Mathematics **117**, doi:10.1016/0012-365x(93)90321-j.
* Yueying Lou, Youle Xu, Qichun Wang, *The Maximum Nonlinearity of 8-variable Balanced Boolean
  Functions is 116*, arXiv:2610.17897 (2026) (source licensed under CC BY 4.0).

## Tags

coding theory, Boolean function, algebraic degree, Reed–Muller code, affine invariance
-/

public section

open Finset MvPolynomial

namespace BooleanFunction

/-! ### 1. Constant, polynomial-evaluation, linear, and translation invariance -/

section PolynomialAndLinear

private lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Every constant Boolean function `σ → ZMod 2 → ZMod 2` has algebraic degree `0`. -/
theorem algebraicDegree_const {σ : Type*} [Fintype σ] [DecidableEq σ] (c : ZMod 2) :
    algebraicDegree (fun _ : σ → ZMod 2 ↦ c) = 0 := by
  rcases zmod2_cases c with rfl | rfl
  · exact algebraicDegree_zero
  · exact algebraicDegree_one

private lemma prod_X_eq_monomial_finset {σ : Type*} (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  rw [sum_apply]
  simp [Finsupp.single_apply]

private lemma isMultilinearPoly_monomial_finset {σ : Type*} (S : Finset σ) (c : ZMod 2) :
    IsMultilinearPoly (MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) c) := by
  classical
  intro m hm i
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq
  rw [sum_single_apply]
  split_ifs <;> omega

private lemma algebraicDegree_eval_monomial_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : σ →₀ ℕ) (c : ZMod 2) :
    algebraicDegree (fun x : σ → ZMod 2 ↦ MvPolynomial.eval x (MvPolynomial.monomial d c)) ≤
      (d.sum fun _ e ↦ e) := by
  let p : MvPolynomial σ (ZMod 2) := MvPolynomial.monomial (∑ i ∈ d.support, Finsupp.single i 1) c
  have heval : ∀ x : σ → ZMod 2,
      MvPolynomial.eval x p = MvPolynomial.eval x (MvPolynomial.monomial d c) := by
    intro x
    have hmul : p = MvPolynomial.C c * ∏ i ∈ d.support, MvPolynomial.X i := by
      rw [prod_X_eq_monomial_finset, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmul, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_monomial, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [MvPolynomial.eval_X]
    exact (pow_eq_self_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).symm
  rw [algebraicDegree_eq_totalDegree_of_isMultilinearPoly
    (isMultilinearPoly_monomial_finset d.support c) heval]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum_card : ((∑ i ∈ d.support, Finsupp.single i (1 : ℕ)).sum fun _ ↦ id) =
      d.support.card := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [id_eq, sum_single_apply, ← Finset.card_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_card, Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

/-- The algebraic degree of evaluating a multivariate polynomial `P : MvPolynomial σ (ZMod 2)` on
`σ → ZMod 2` is at most `P.totalDegree`. -/
theorem algebraicDegree_eval_le_totalDegree {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ (ZMod 2)) :
    algebraicDegree (fun x : σ → ZMod 2 ↦ MvPolynomial.eval x P) ≤ P.totalDegree := by
  have hP : (fun x : σ → ZMod 2 ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, fun x : σ → ZMod 2 ↦
        MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d)) := by
    ext x
    conv_lhs => rw [P.as_sum, map_sum]
    rw [Finset.sum_apply]
  rw [hP]
  refine (algebraicDegree_sum_le P.support _).trans ?_
  exact Finset.sup_le fun d hd ↦
    (algebraicDegree_eval_monomial_le d (P.coeff d)).trans (MvPolynomial.le_totalDegree hd)

private lemma totalDegree_aeval_le_of_totalDegree_le_one {R σ τ : Type*} [CommSemiring R]
    {L : τ → MvPolynomial σ R} (hL : ∀ j, (L j).totalDegree ≤ 1) (P : MvPolynomial τ R) :
    (MvPolynomial.aeval L P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod fun j e ↦ L j ^ e).totalDegree ≤ d.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (MvPolynomial.totalDegree_finsetProd d.support _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ (hL j))
  exact hprod.trans (MvPolynomial.le_totalDegree hd)

private lemma eval_aeval_eq_eval {σ τ : Type*}
    {L : τ → MvPolynomial σ (ZMod 2)} {φ : (σ → ZMod 2) → (τ → ZMod 2)}
    (hL : ∀ x j, MvPolynomial.eval x (L j) = φ x j) (P : MvPolynomial τ (ZMod 2))
    (x : σ → ZMod 2) :
    MvPolynomial.eval x (MvPolynomial.aeval L P) = MvPolynomial.eval (φ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp, hL x j]

/-- Precomposing a Boolean function `g : (τ → ZMod 2) → ZMod 2` with a linear map
`A : (σ → ZMod 2) →ₗ[ZMod 2] (τ → ZMod 2)` does not increase its algebraic degree. -/
theorem algebraicDegree_comp_linear_le {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (g : (τ → ZMod 2) → ZMod 2)
    (A : (σ → ZMod 2) →ₗ[ZMod 2] (τ → ZMod 2)) :
    algebraicDegree (g ∘ A) ≤ algebraicDegree g := by
  let L : τ → MvPolynomial σ (ZMod 2) :=
    fun j ↦ ∑ k : σ, MvPolynomial.C (A (Pi.single k 1) j) * MvPolynomial.X k
  let Q : MvPolynomial σ (ZMod 2) := MvPolynomial.aeval L (anfPoly g)
  have hL_deg : ∀ j : τ, (L j).totalDegree ≤ 1 := fun j ↦
    MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_X (R := ZMod 2) k).le
  have hA_eq : ∀ (x : σ → ZMod 2) (j : τ), MvPolynomial.eval x (L j) = A x j := by
    intro x j
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_rhs => rw [← Finset.univ_sum_single x]
    have hsmul : ∀ k : σ, (Pi.single k (x k) : σ → ZMod 2) = x k • Pi.single k 1 := fun k ↦ by
      ext m; by_cases hmk : m = k <;> simp [hmk]
    simp_rw [map_sum, hsmul, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have heval_Q : (g ∘ A) = fun x : σ → ZMod 2 ↦ MvPolynomial.eval x Q := by
    ext x
    exact (eval_anfPoly g (A x)).symm.trans (eval_aeval_eq_eval hA_eq (anfPoly g) x).symm
  rw [heval_Q, algebraicDegree_def]
  exact (algebraicDegree_eval_le_totalDegree Q).trans
    (totalDegree_aeval_le_of_totalDegree_le_one hL_deg (anfPoly g))

/-- The algebraic degree of a Boolean function is invariant under linear isomorphisms
`(σ → ZMod 2) ≃ₗ[ZMod 2] (τ → ZMod 2)`. -/
theorem algebraicDegree_comp_linearEquiv {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (g : (τ → ZMod 2) → ZMod 2)
    (A : (σ → ZMod 2) ≃ₗ[ZMod 2] (τ → ZMod 2)) :
    algebraicDegree (g ∘ A) = algebraicDegree g := by
  refine le_antisymm (algebraicDegree_comp_linear_le g A.toLinearMap) ?_
  have hcomp : (g ∘ A) ∘ A.symm.toLinearMap = g := by ext x; simp
  conv_lhs => rw [← hcomp]
  exact algebraicDegree_comp_linear_le (g ∘ A) A.symm.toLinearMap

private lemma algebraicDegree_comp_add_right_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : (σ → ZMod 2) → ZMod 2) (d : σ → ZMod 2) :
    algebraicDegree (fun x ↦ g (x + d)) ≤ algebraicDegree g := by
  let L : σ → MvPolynomial σ (ZMod 2) := fun j ↦ MvPolynomial.X j + MvPolynomial.C (d j)
  let Q : MvPolynomial σ (ZMod 2) := MvPolynomial.aeval L (anfPoly g)
  have hL_deg : ∀ j : σ, (L j).totalDegree ≤ 1 := fun j ↦
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X (R := ZMod 2) j).le (by simp))
  have hshift_eq : ∀ (x : σ → ZMod 2) (j : σ), MvPolynomial.eval x (L j) = (x + d) j :=
    fun x j ↦ by simp [L]
  have heval_Q : (fun x ↦ g (x + d)) = fun x : σ → ZMod 2 ↦ MvPolynomial.eval x Q := by
    ext x
    exact (eval_anfPoly g (x + d)).symm.trans (eval_aeval_eq_eval hshift_eq (anfPoly g) x).symm
  rw [heval_Q, algebraicDegree_def]
  exact (algebraicDegree_eval_le_totalDegree Q).trans
    (totalDegree_aeval_le_of_totalDegree_le_one hL_deg (anfPoly g))

/-- The algebraic degree of a Boolean function `g : (σ → ZMod 2) → ZMod 2` is invariant under
translation `x ↦ x + d`. -/
theorem algebraicDegree_comp_add_right {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : (σ → ZMod 2) → ZMod 2) (d : σ → ZMod 2) :
    algebraicDegree (fun x ↦ g (x + d)) = algebraicDegree g := by
  refine le_antisymm (algebraicDegree_comp_add_right_le g d) ?_
  have hshift : (fun x ↦ g ((x + d) + d)) = g := by
    ext x
    congr 1
    funext i
    rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simpa [hshift] using algebraicDegree_comp_add_right_le (fun x ↦ g (x + d)) d

end PolynomialAndLinear

/-! ### 2. Binary Reed–Muller membership, minimum weight, and affine group invariance -/

section ReedMullerBridges

/-- **Reed–Muller membership equivalence**: an $n$-variable binary Boolean function `f` belongs to
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n` if and only if `algebraicDegree f ≤ r`. -/
theorem mem_reedMullerCode_iff_algebraicDegree_le {n r : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n ↔ algebraicDegree f ≤ r := by
  constructor
  · intro hf
    rw [TauCeti.reedMullerCode_def] at hf
    refine Submodule.span_induction ?_
      (by rw [algebraicDegree_zero]; exact Nat.zero_le r)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ (algebraicDegree_add_le g₁ g₂).trans (max_le h₁ h₂))
      (fun c g _ hg ↦ by
        rcases zmod2_cases c with rfl | rfl
        · rw [zero_smul, algebraicDegree_zero]; exact Nat.zero_le r
        · rw [one_smul]; exact hg)
      hf
    rintro _ ⟨i, hi, rfl⟩
    rcases TauCeti.mem_reducedExponentsLE_iff.mp hi with ⟨_, hisum⟩
    rw [← Nat.cast_sum] at hisum
    let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm i
    have hmon : TauCeti.monomialFun (ZMod 2) i =
        fun x ↦ MvPolynomial.eval x (MvPolynomial.monomial d 1) := by
      have h := TauCeti.evalFuncLinearMap_monomial_one (ZMod 2) d
      ext x
      simpa [d] using (congrFun h x).symm
    rw [hmon]
    refine (algebraicDegree_eval_monomial_le d 1).trans ?_
    rw [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
    exact Int.ofNat_le.mp hisum
  · intro hf
    have hfeq : f = TauCeti.evalFuncLinearMap (ZMod 2) n (anfPoly f) := by
      ext x; simp
    rw [hfeq]
    exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2)
      ((algebraicDegree_def f).symm ▸ hf)

/-- **Minimum Hamming weight via algebraic degree**: every nonzero $m$-variable Boolean function
`f` with `algebraicDegree f ≤ r` (and `r ≤ m`) has Hamming weight at least `2 ^ (m - r)`. -/
theorem two_pow_sub_le_hammingNorm_of_algebraicDegree_le {r m : ℕ} (hrm : r ≤ m)
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : algebraicDegree f ≤ r) (hf0 : f ≠ 0) :
    2 ^ (m - r) ≤ hammingNorm f :=
  TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm
    ((mem_reedMullerCode_iff_algebraicDegree_le f).mpr hf) hf0

/-- The algebraic degree of a Boolean function on `Fin n → ZMod 2` is invariant under the affine
general linear action `TauCeti.aglFuncRep (ZMod 2) n σ`. -/
theorem algebraicDegree_aglFuncRep {n : ℕ} (σ : TauCeti.affineGeneralLinearGroup n (ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    algebraicDegree (TauCeti.aglFuncRep (ZMod 2) n σ f) = algebraicDegree f := by
  have hle : ∀ (τ : TauCeti.affineGeneralLinearGroup n (ZMod 2))
      (g : (Fin n → ZMod 2) → ZMod 2),
      algebraicDegree (TauCeti.aglFuncRep (ZMod 2) n τ g) ≤ algebraicDegree g := fun τ g ↦ by
    rw [← mem_reedMullerCode_iff_algebraicDegree_le]
    exact TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2) τ
      ((mem_reedMullerCode_iff_algebraicDegree_le g).mpr le_rfl)
  refine le_antisymm (hle σ f) ?_
  have hinv : TauCeti.aglFuncRep (ZMod 2) n σ⁻¹ (TauCeti.aglFuncRep (ZMod 2) n σ f) = f := by
    ext x
    simp [TauCeti.aglFuncRep_apply, TauCeti.aglActVec_apply_inv]
  conv_lhs => rw [← hinv]
  exact hle σ⁻¹ (TauCeti.aglFuncRep (ZMod 2) n σ f)

/-- The algebraic degree of a Boolean function on `Fin n → ZMod 2` is invariant under the general
linear action `TauCeti.glFuncRep (ZMod 2) n A`. -/
theorem algebraicDegree_glFuncRep {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) :
    algebraicDegree (TauCeti.glFuncRep (ZMod 2) n A f) = algebraicDegree f := by
  rw [← TauCeti.aglFuncRep_glToAGLHom]
  exact algebraicDegree_aglFuncRep (TauCeti.glToAGLHom A) f

end ReedMullerBridges

/-! ### 3. Concrete quadratic witness (`andTwoZMod`) -/

section Examples

/-- The canonical $2$-variable quadratic bent function `andTwoZMod` ($x_0 x_1$) has exact
algebraic degree `2`. -/
theorem algebraicDegree_andTwoZMod : algebraicDegree andTwoZMod = 2 := by
  let p : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
  have hp_mon : p = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    dsimp [p]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hp_ml : IsMultilinearPoly p := by
    intro m hm i
    rw [hp_mon] at hm
    have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq
    fin_cases i <;> simp
  have hp_eval : ∀ x : Fin 2 → ZMod 2, MvPolynomial.eval x p = andTwoZMod x :=
    fun x ↦ by simp [p, andTwoZMod_def]
  rw [algebraicDegree_eq_totalDegree_of_isMultilinearPoly hp_ml hp_eval,
    hp_mon, MvPolynomial.totalDegree_monomial _ (by decide),
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp [Fin.sum_univ_two]

/-- `andTwoZMod` does not belong to the first-order Reed–Muller code `RM(1, 2)`. -/
theorem andTwoZMod_notMem_reedMullerCode_one_two :
    andTwoZMod ∉ TauCeti.reedMullerCode (ZMod 2) 1 2 := by
  intro hf
  have hle := (mem_reedMullerCode_iff_algebraicDegree_le (r := 1) andTwoZMod).mp hf
  rw [algebraicDegree_andTwoZMod] at hle
  omega

/-- `andTwoZMod` belongs to the second-order Reed–Muller code `RM(2, 2)`. -/
theorem andTwoZMod_mem_reedMullerCode_two_two :
    andTwoZMod ∈ TauCeti.reedMullerCode (ZMod 2) 2 2 :=
  (mem_reedMullerCode_iff_algebraicDegree_le (r := 2) andTwoZMod).mpr
    (by rw [algebraicDegree_andTwoZMod])

end Examples

end BooleanFunction

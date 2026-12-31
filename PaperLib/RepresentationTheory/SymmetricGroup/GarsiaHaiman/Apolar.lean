/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts

Adapted from caiusdfolkerts/research, 4b455f80df437627864bbf3b44ccd44e03a92de8,
higher_specht_bases/source/higher_specht/verified/basis_continuation02.lean.
-/
module

/- Source paper attribution (adapted work):
Caius Folkerts, Higher Specht bases for Springer and Δ-Springer rings,
https://doi.org/10.5281/zenodo.24168184 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We apply the factorial conversion to the alternating coefficient on the regular representation.
-/

public import PaperLib.RepresentationTheory.GarsiaHaiman.Defs
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.MomentMap
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import PaperLib.Algebra.MvPolynomial.Alternant
import PaperLib.Algebra.MvPolynomial.CommutingEval
import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.RegularLines

/-!
# The alternating functional on the regular representation

An alternating linear form on monomials whose exponent pairs belong to a diagram of
size $n$ has only one free coefficient. An exponent pair occurring twice forces the
value to vanish, and all remaining monomials form a single orbit. We compare the
alternating matrix coefficient with the apolar pairing against the Garsia–Haiman
determinant. The alternating functional detects every nonzero subspace stable
under all coordinate operators, so the comparison extends to the whole quotient.

The coefficient calculation adapts the factorial conversion of Folkerts.
As in `HigherSpecht.ordinaryAction_unique`, agreement on variables identifies the
differential action. Factoring a term of the determinant gives the two extremal
contractions. Only their nonvanishing is needed here, so one coefficient of the
column witness suffices.

## References

* M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. **14** (2001), §§2.2 and 3.7.
* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, §3.
* C. Folkerts, *Higher Specht bases for Springer and Δ-Springer rings*,
  doi:10.5281/zenodo.24168184, Lemma 3.1, (3.2) (Lemma 2.3 in the revised text).
-/

public section

open PaperLib.MvPolynomial

open Equiv MvPolynomial Matrix TensorProduct

namespace MvPolynomial

/-- A monomial differential operator reads off the corresponding coefficient,
multiplied by the product of the coordinate factorials. -/
private lemma constantCoeff_diffOpAlgHom_monomial {σ R : Type*} [CommSemiring R]
    (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    constantCoeff (diffOpAlgHom (monomial d 1) p) = (multiFactorial d : R) * p.coeff d := by
  classical
  nontriviality R
  have h : diffOpAlgHom (σ := σ) (R := R) = diffOp :=
    MvPolynomial.algHom_ext fun i ↦ by rw [diffOpAlgHom_X, diffOp_X]
  rw [h, constantCoeff_diffOp_eq_fischerBilin]
  simp [fischerBilin_def]

end MvPolynomial

namespace PaperLib.GarsiaHaiman

noncomputable section

/-- A model of the Garsia–Haiman quotient on the regular representation.
The two commuting families `Z (.inl i)`, `Z (.inr i)` act by multiplication
by the row and column variables, respectively. -/
structure RegularModel (μ : YoungDiagram) where
  /-- Multiplication by the variables in regular representation coordinates. -/
  Z : (Fin μ.card ⊕ Fin μ.card) →
    Matrix (Perm (Fin μ.card)) (Perm (Fin μ.card)) ℝ
  /-- Equivariant identification of the real scalar extension with the regular module. -/
  E : ℝ ⊗[ℚ] μ.GarsiaHaimanModule ≃ₗ[ℝ] (Perm (Fin μ.card) → ℝ)
  comm : ∀ i j, Commute (Z i) (Z j)
  eqv : ∀ (σ : Perm (Fin μ.card)) i,
    regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ
  moment_eq : moment Z = -swapSum (Fin μ.card)
  E_one : E (1 ⊗ₜ[ℚ] 1) = 1
  equiv_perm : ∀ σ x, E (1 ⊗ₜ[ℚ] μ.garsiaHaimanRep σ x) = regularMatrix σ *ᵥ E (1 ⊗ₜ[ℚ] x)
  equiv_mul : ∀ i x, E (1 ⊗ₜ[ℚ] ((Ideal.Quotient.mk μ.garsiaHaimanIdeal (X i)) * x)) =
    Z i *ᵥ E (1 ⊗ₜ[ℚ] x)
  row_witness : ∀ e : Fin μ.card ≃ ↥μ.cells, ∃ v : Perm (Fin μ.card) → ℝ, v ≠ 0 ∧
    (∀ i j, (e i).val.1 = (e j).val.1 → regularMatrix (swap i j) *ᵥ v = v) ∧
    ∀ i, Z (.inl i) *ᵥ v = 0
  col_witness : ∀ e : Fin μ.card ≃ ↥μ.cells, ∃ v : Perm (Fin μ.card) → ℝ, v ≠ 0 ∧
    (∀ i j, (e i).val.2 = (e j).val.2 → regularMatrix (swap i j) *ᵥ v = v) ∧
    ∀ i, Z (.inr i) *ᵥ v = 0
  prod_sum_eq_zero : ∑ i, Z (.inl i) * Z (.inr i) = 0

variable {μ : YoungDiagram}

section Evaluation

variable {n : ℕ} {Z : (Fin n ⊕ Fin n) → Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ}
  (π : MvPolynomial (Fin n ⊕ Fin n) ℚ →ₐ[ℚ] Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ)

private lemma regularMatrix_mul_eval
    (heqv : ∀ (σ : Perm (Fin n)) i,
      regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hX : ∀ i, π (X i) = Z i) (σ : Perm (Fin n)) (f : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    regularMatrix σ * π f = π (bivarDiagRename σ f) * regularMatrix σ := by
  rw [bivarDiagRename_def]
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C, algHom_C]; exact (Algebra.commutes _ _).symm
  | add f g hf hg => rw [map_add, map_add, map_add, mul_add, add_mul, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, rename_X, hX, hX, ← mul_assoc, hf, mul_assoc,
      heqv, mul_assoc]

private lemma regularMatrix_mulVec_eval
    (heval : ∀ (σ : Perm (Fin n)) f,
      regularMatrix σ * π f = π (bivarDiagRename σ f) * regularMatrix σ)
    (σ : Perm (Fin n)) (f : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    regularMatrix σ *ᵥ π f *ᵥ 1 = π (bivarDiagRename σ f) *ᵥ 1 := by
  rw [mulVec_mulVec, heval, ← mulVec_mulVec, regularMatrix_mulVec]
  rfl

private lemma sign_dotProduct_regularMatrix (σ : Perm (Fin n)) (v : Perm (Fin n) → ℝ) :
    (fun τ ↦ ((Perm.sign τ : ℤ) : ℝ)) ⬝ᵥ (regularMatrix σ *ᵥ v) =
      ((Perm.sign σ : ℤ) : ℝ) * ((fun τ ↦ ((Perm.sign τ : ℤ) : ℝ)) ⬝ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, regularMatrix_transpose, regularMatrix_mulVec,
    ← smul_eq_mul, ← smul_dotProduct]
  simp [Pi.smul_def]

end Evaluation

variable (π : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ →ₐ[ℚ]
    Matrix (Perm (Fin μ.card)) (Perm (Fin μ.card)) ℝ)

private lemma eval_monomial_eq_zero
    (hout : ∀ (i : Fin μ.card) a b, (a, b) ∉ μ →
      π (X (.inl i)) ^ a * π (X (.inr i)) ^ b = 0)
    (d : Fin μ.card ⊕ Fin μ.card →₀ ℕ) (i : Fin μ.card)
    (hi : (d (.inl i), d (.inr i)) ∉ μ) : π (monomial d 1) = 0 := by
  rw [monomial_biexponent_eq_prod, map_one, one_mul]
  obtain ⟨g, hg⟩ := Finset.dvd_prod_of_mem
    (fun j ↦ X (.inl j) ^ d (.inl j) * X (.inr j) ^ d (.inr j) :
      Fin μ.card → MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) (Finset.mem_univ i)
  rw [hg, map_mul, map_mul, map_pow, map_pow, hout i _ _ hi, zero_mul]

/-- The matrix coefficient from the trivial line to the sign line is proportional
to the constant term of the derivative against the determinant. -/
private lemma eval_pairing
    (heval : ∀ (σ : Perm (Fin μ.card)) f,
      regularMatrix σ * π f = π (bivarDiagRename σ f) * regularMatrix σ)
    (hout : ∀ (i : Fin μ.card) a b, (a, b) ∉ μ →
      π (X (.inl i)) ^ a * π (X (.inr i)) ^ b = 0) :
    ∃ c : ℝ, ∀ f, (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ (π f *ᵥ 1) =
      c * ((constantCoeff (diffOpAlgHom f μ.garsiaHaimanDelta) : ℚ) : ℝ) := by
  let e := μ.garsiaHaimanCellEquiv
  let F := fun d ↦ (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ (π (monomial d 1) *ᵥ 1) /
    (multiFactorial d : ℝ)
  let c := F ((Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val.1)).sumElim
    (Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val.2)))
  have hmono (m) : F m = μ.garsiaHaimanDelta.coeff m • c := by
    rw [μ.garsiaHaimanDelta_def, biexponentDelta_def]
    refine eq_coeff_det_biexponent_smul (Subtype.val_injective.comp e.injective) F ?_ ?_ m
    · intro σ d
      have hf : multiFactorial (d.mapDomain (sumCongr σ σ)) = multiFactorial d := by
        rw [multiFactorial_def, multiFactorial_def,
          Finsupp.prod_mapDomain_index_inj (sumCongr σ σ).injective]
      dsimp only [F]
      rw [hf, ← rename_monomial, ← bivarDiagRename_def, ← regularMatrix_mulVec_eval π heval,
        sign_dotProduct_regularMatrix, zsmul_eq_mul, mul_div_assoc]
    · intro d hd i
      have hi : (d (.inl i), d (.inr i)) ∈ μ := by
        by_contra hn
        apply hd
        simp [F, eval_monomial_eq_zero π hout d i hn]
      exact ⟨e.symm ⟨_, hi⟩, by simp⟩
  refine ⟨c, fun f ↦ ?_⟩
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_mulVec, dotProduct_add, hf, hg, map_add, LinearMap.add_apply,
      map_add, Rat.cast_add, mul_add]
  | monomial m a =>
    have h := hmono m
    dsimp only [F] at h
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero m)), Rat.smul_def] at h
    rw [show monomial m a = a • monomial m (1 : ℚ) by
      rw [smul_monomial, smul_eq_mul, mul_one]]
    rw [map_smul, smul_mulVec, dotProduct_smul, h, Rat.smul_def, map_smul,
      LinearMap.smul_apply, constantCoeff_smul, smul_eq_mul, constantCoeff_diffOpAlgHom_monomial,
      Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
    ac_rfl

/-- Testing against monomials recovers every coefficient of the harmonic
representative, also for real linear combinations of quotient classes. -/
private lemma lift_injective
    (T : μ.GarsiaHaimanModule →ₗ[ℚ] (Perm (Fin μ.card) → ℝ))
    (hT : ∀ f, T (Ideal.Quotient.mk μ.garsiaHaimanIdeal f) = π f *ᵥ 1)
    {c : ℝ} (hc : c ≠ 0)
    (hpair : ∀ f, (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ (π f *ᵥ 1) =
      c * ((constantCoeff (diffOpAlgHom f μ.garsiaHaimanDelta) : ℚ) : ℝ)) :
    Function.Injective (T.liftBaseChange ℝ) := by
  let J := μ.garsiaHaimanHarmonic.subtype ∘ₗ μ.garsiaHaimanModuleHarmonicEquiv.toLinearMap
  let U := (algebraTensorAlgEquiv ℚ ℝ).toLinearMap ∘ₗ J.baseChange ℝ
  have hU : Function.Injective U :=
    (algebraTensorAlgEquiv ℚ ℝ).injective.comp <|
      (LinearMap.baseChange_injective_iff ℚ _).mpr <|
        Subtype.val_injective.comp μ.garsiaHaimanModuleHarmonicEquiv.injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply hU
  rw [map_zero]
  ext d
  let k : ℚ := multiFactorial d
  have hk : (k : ℝ) ≠ 0 := by simp [k, multiFactorial_ne_zero]
  have h : (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ
      (π (monomial d 1) *ᵥ T.liftBaseChange ℝ x) = c * k * (U x).coeff d := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | add x y h₁ h₂ =>
      rw [map_add, mulVec_add, dotProduct_add, h₁, h₂, map_add, AddMonoidAlgebra.coeff_add,
        _root_.add_apply, mul_add]
    | tmul r y =>
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.liftBaseChange_tmul, hT, mulVec_smul, dotProduct_smul,
        mulVec_mulVec, ← map_mul, hpair, diffOpAlgHom_mul_apply,
        constantCoeff_diffOpAlgHom_monomial, Rat.cast_mul]
      simp only [U, J, LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
        algebraTensorAlgEquiv_tmul, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        YoungDiagram.coe_garsiaHaimanModuleHarmonicEquiv_mk, AddMonoidAlgebra.coeff_smul_apply,
        coeff_map, smul_eq_mul, k]
      change _ = _ * (r * (((diffOpAlgHom f μ.garsiaHaimanDelta).coeff d : ℚ) : ℝ))
      ac_rfl
  rw [hx, mulVec_zero, dotProduct_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hc hk)

private lemma eval_equiv
    (hspan : Submodule.span ℝ (Set.range fun f ↦ π f *ᵥ (1 : Perm (Fin μ.card) → ℝ)) = ⊤)
    (hsep : ∀ x : Perm (Fin μ.card) → ℝ,
      (∀ f, (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ (π f *ᵥ x) = 0) → x = 0)
    {c : ℝ} (hpair : ∀ f, (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ (π f *ᵥ 1) =
      c * ((constantCoeff (diffOpAlgHom f μ.garsiaHaimanDelta) : ℚ) : ℝ)) :
    ∃ E : ℝ ⊗[ℚ] μ.GarsiaHaimanModule ≃ₗ[ℝ] (Perm (Fin μ.card) → ℝ),
      ∀ f, E (1 ⊗ₜ[ℚ] Ideal.Quotient.mk μ.garsiaHaimanIdeal f) = π f *ᵥ 1 := by
  have hc : c ≠ 0 := by
    intro hz
    exact one_ne_zero (hsep 1 fun f ↦ by rw [hpair, hz, zero_mul])
  let L : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ →ₗ[ℚ] (Perm (Fin μ.card) → ℝ) :=
    { toFun := fun f ↦ π f *ᵥ 1
      map_add' := fun f g ↦ by rw [map_add, add_mulVec]
      map_smul' := fun r f ↦ by rw [map_smul, smul_mulVec]; rfl }
  have hL : μ.garsiaHaimanIdeal.restrictScalars ℚ ≤ L.ker := by
    intro f hf
    apply hsep
    intro g
    change _ ⬝ᵥ (π g *ᵥ π f *ᵥ 1) = 0
    rw [mulVec_mulVec, ← map_mul, hpair, diffOpAlgHom_mul_apply,
      YoungDiagram.mem_garsiaHaimanIdeal_iff.mp hf, map_zero, map_zero, Rat.cast_zero, mul_zero]
  let T : μ.GarsiaHaimanModule →ₗ[ℚ] (Perm (Fin μ.card) → ℝ) :=
    (μ.garsiaHaimanIdeal.restrictScalars ℚ).liftQ L hL
  have hT : Function.Surjective (T.liftBaseChange ℝ) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
    refine top_unique (hspan ▸ ?_)
    apply Submodule.span_mono
    rintro _ ⟨f, rfl⟩
    exact ⟨Ideal.Quotient.mk μ.garsiaHaimanIdeal f, rfl⟩
  refine ⟨LinearEquiv.ofBijective _ ⟨lift_injective π T (fun _ ↦ rfl) hc hpair, hT⟩, fun f ↦ ?_⟩
  exact LinearMap.liftBaseChange_one_tmul ℝ T (Ideal.Quotient.mk μ.garsiaHaimanIdeal f)

/-- Any symmetric polynomial in the coordinates acts by a scalar, since it
preserves the invariant line and that line is cyclic. For a nilpotent operator
this scalar is zero. -/
private lemma eval_symmetric_eq_zero
    (heval : ∀ (σ : Perm (Fin μ.card)) f,
      regularMatrix σ * π f = π (bivarDiagRename σ f) * regularMatrix σ)
    (hspan : Submodule.span ℝ (Set.range fun f ↦ π f *ᵥ (1 : Perm (Fin μ.card) → ℝ)) = ⊤)
    (p : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ)
    (hs : ∀ σ, bivarDiagRename σ p = p) (hn : IsNilpotent (π p)) :
    π p = 0 := by
  let c := (π p *ᵥ 1) 1
  have hc : π p *ᵥ 1 = c • (1 : Perm (Fin μ.card) → ℝ) := by
    funext σ
    have h := regularMatrix_mulVec_eval π heval σ⁻¹ p
    rw [regularMatrix_mulVec, hs] at h
    simpa [c] using congrFun h 1
  have he : π p = algebraMap ℝ _ c := by
    apply mulVecLin_injective
    refine LinearMap.ext_on_range hspan fun f ↦ ?_
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← map_mul, mul_comm p, map_mul,
      ← mulVec_mulVec, hc, mulVec_smul, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  obtain ⟨k, hk⟩ := hn
  rw [he, ← map_pow] at hk
  have hck : c ^ k = 0 := (RingHom.injective (algebraMap ℝ _)) (hk.trans (map_zero _).symm)
  rw [he, eq_zero_of_pow_eq_zero hck, map_zero]

private lemma coeff_ne_zero_of_enumeration {d : Fin μ.card ⊕ Fin μ.card →₀ ℕ}
    (e : Fin μ.card ≃ ↥μ.cells) (he : ∀ i, (d (.inl i), d (.inr i)) = (e i).val) :
    μ.garsiaHaimanDelta.coeff d ≠ 0 := by
  rw [YoungDiagram.garsiaHaimanDelta_def, biexponentDelta_def]
  have hi := Subtype.val_injective.comp μ.garsiaHaimanCellEquiv.injective
  let σ := e.trans μ.garsiaHaimanCellEquiv.symm
  rw [coeff_det_biexponent_of_injective hi σ (fun i ↦ by simp [he, σ])]
  exact_mod_cast Units.ne_zero (Perm.sign σ)

/-- The row monomial pairs nontrivially with the column monomial, since their
product represents a term of the determinant. Multiplying it by another row
variable differentiates beyond the row degree. The same proof works for columns. -/
private lemma eval_witness
    (heval : ∀ (σ : Perm (Fin μ.card)) f,
      regularMatrix σ * π f = π (bivarDiagRename σ f) * regularMatrix σ)
    (hz : ∀ f, π f *ᵥ 1 = 0 ↔ diffOpAlgHom f μ.garsiaHaimanDelta = 0)
    (d m : Fin μ.card ⊕ Fin μ.card →₀ ℕ) (x : Fin μ.card → ℕ)
    (u : Fin μ.card → Fin μ.card ⊕ Fin μ.card)
    (hm : μ.garsiaHaimanDelta.coeff (m + d) ≠ 0)
    (hs : ∀ i j, x i = x j → (d (.inl i), d (.inr i)) = (d (.inl j), d (.inr j)))
    (hw : ∀ i, μ.garsiaHaimanBidegX < (bivarWeight μ.card (u i)).1 + ∑ j, d (.inl j) ∨
      μ.garsiaHaimanBidegY < (bivarWeight μ.card (u i)).2 + ∑ j, d (.inr j)) :
    ∃ v : Perm (Fin μ.card) → ℝ, v ≠ 0 ∧
      (∀ i j, x i = x j → regularMatrix (swap i j) *ᵥ v = v) ∧
      ∀ i, π (X (u i)) *ᵥ v = 0 := by
  refine ⟨π (monomial d 1) *ᵥ 1, ?_, ?_, ?_⟩
  · intro hv
    have hh := constantCoeff_diffOpAlgHom_monomial (m + d) μ.garsiaHaimanDelta
    rw [← show monomial m 1 * monomial d (1 : ℚ) = monomial (m + d) 1 by
      rw [monomial_mul_monomial, one_mul], diffOpAlgHom_mul_apply, (hz _).mp hv,
      map_zero, map_zero] at hh
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _)) hm hh.symm
  · intro i j hij
    rw [regularMatrix_mulVec_eval π heval, bivarDiagRename_def, rename_monomial]
    have h (k) := hs _ _ (apply_swap_eq_self hij k)
    have hfix : d.mapDomain (sumCongr (swap i j) (swap i j)) = d := by
      ext (k | k) <;> rw [Finsupp.mapDomain_equiv_apply]
      · exact congrArg Prod.fst (h k)
      · exact congrArg Prod.snd (h k)
    rw [hfix]
  · intro i
    rw [mulVec_mulVec, ← map_mul, hz]
    have hX := isWeightedHomogeneous_X ℚ (bivarWeight μ.card) (u i)
    have hd' := isWeightedHomogeneous_monomial _ d (1 : ℚ) (weight_bivarWeight_eq_sum d)
    exact (hX.mul hd').diffOpAlgHom_eq_zero_of_bivarWeight_lt
      μ.isWeightedHomogeneous_garsiaHaimanDelta (hw i)

private lemma eval_witnesses
    (heval : ∀ (σ : Perm (Fin μ.card)) f,
      regularMatrix σ * π f = π (bivarDiagRename σ f) * regularMatrix σ)
    (E : ℝ ⊗[ℚ] μ.GarsiaHaimanModule ≃ₗ[ℝ] (Perm (Fin μ.card) → ℝ))
    (hE : ∀ f, E (1 ⊗ₜ[ℚ] Ideal.Quotient.mk μ.garsiaHaimanIdeal f) = π f *ᵥ 1)
    (e : Fin μ.card ≃ ↥μ.cells) :
    (∃ v : Perm (Fin μ.card) → ℝ, v ≠ 0 ∧
      (∀ i j, (e i).val.1 = (e j).val.1 → regularMatrix (swap i j) *ᵥ v = v) ∧
      ∀ i, π (X (.inl i)) *ᵥ v = 0) ∧
    (∃ v : Perm (Fin μ.card) → ℝ, v ≠ 0 ∧
      (∀ i j, (e i).val.2 = (e j).val.2 → regularMatrix (swap i j) *ᵥ v = v) ∧
      ∀ i, π (X (.inr i)) *ᵥ v = 0) := by
  let a : Fin μ.card ⊕ Fin μ.card →₀ ℕ :=
    Finsupp.sumElim (Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val.1)) 0
  let b : Fin μ.card ⊕ Fin μ.card →₀ ℕ :=
    Finsupp.sumElim 0 (Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val.2))
  have hd : μ.garsiaHaimanDelta.coeff (a + b) ≠ 0 :=
    coeff_ne_zero_of_enumeration e fun i ↦ by simp [a, b]
  have hz (f) : π f *ᵥ 1 = 0 ↔ diffOpAlgHom f μ.garsiaHaimanDelta = 0 := by
    rw [← hE, map_eq_zero_iff _ E.injective, Module.FaithfullyFlat.one_tmul_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem, YoungDiagram.mem_garsiaHaimanIdeal_iff]
  have he : (∑ i, (e i).val.1) = μ.garsiaHaimanBidegX ∧
      (∑ i, (e i).val.2) = μ.garsiaHaimanBidegY := by
    simpa [weight_bivarWeight_eq_sum, a, b] using μ.isWeightedHomogeneous_garsiaHaimanDelta hd
  have h := eval_witness π heval hz
  exact ⟨h a b _ Sum.inl (by rwa [add_comm]) (fun i j hij ↦ by simp [a, hij])
    (fun i ↦ Or.inl (by simp [a, he.1])),
    h b a _ Sum.inr hd (fun i j hij ↦ by simp [b, hij])
    (fun i ↦ Or.inr (by simp [b, he.2]))⟩

/-- The balanced regular tuple identifies the apolar quotient with the regular
representation, compatibly with the diagonal action and coordinate multiplication. -/
theorem exists_regularModel (μ : YoungDiagram) : Nonempty (RegularModel μ) := by
  obtain ⟨Z, hcomm, heqv, hnil, hout, hbal⟩ :=
    exists_balanced_orbit μ μ.garsiaHaimanCellEquiv
  let π := aevalOfCommute (R := ℚ) hcomm
  have hX : ∀ i, π (X i) = Z i := aevalOfCommute_X hcomm
  have heval := regularMatrix_mul_eval π heqv hX
  obtain ⟨hspan, hsep⟩ := regular_lines hcomm heqv hnil hbal π hX
    fun σ f ↦ ⟨_, heval σ f⟩
  obtain ⟨c, hpair⟩ := eval_pairing π heval fun i a b h ↦ by rw [hX, hX, hout i a b h]
  obtain ⟨E, hE⟩ := eval_equiv π hspan hsep hpair
  have hw (e : Fin μ.card ≃ ↥μ.cells) := eval_witnesses π heval E hE e
  refine ⟨⟨Z, E, hcomm, heqv, hbal, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using hE 1
  · intro σ x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [μ.garsiaHaimanRep_apply_mk, hE, hE, regularMatrix_mulVec_eval π heval]
  · intro i x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, hE, hE, map_mul, hX, mulVec_mulVec]
  · intro e
    simpa only [hX] using (hw e).1
  · intro e
    simpa only [hX] using (hw e).2
  · let p : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ := ∑ i, X (.inl i) * X (.inr i)
    have hp : π p = ∑ i, Z (.inl i) * Z (.inr i) := by simp only [p, map_sum, map_mul, hX]
    rw [← hp]
    refine eval_symmetric_eq_zero π heval hspan p ?_ ?_
    · intro σ
      simp only [p, map_sum, map_mul, bivarDiagRename_X_inl, bivarDiagRename_X_inr]
      exact Equiv.sum_comp σ (fun i ↦ X (Sum.inl i) * X (Sum.inr i) :
        Fin μ.card → MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ)
    · rw [hp]
      exact Commute.isNilpotent_sum (fun i _ ↦ (hcomm _ _).isNilpotent_mul_right (hnil _))
        fun i j _ _ ↦ ((hcomm _ _).mul_left (hcomm _ _)).mul_right
          ((hcomm _ _).mul_left (hcomm _ _))

end

end PaperLib.GarsiaHaiman

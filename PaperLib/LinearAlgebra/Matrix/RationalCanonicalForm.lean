module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Primary Rational Canonical Form and Companion Block Ranks

Primary rational canonical form (elementary divisor companion-block decomposition) of square
matrices over arbitrary fields, cyclic quotient companion isomorphisms, and companion block ranks
(T. W. Hungerford, *Algebra*, Graduate Texts in Mathematics, vol. 73, Springer, 1980, Chapter VII,
Corollary 4.7(ii)):

- **Cyclic quotient companion isomorphism**: `Module.cyclicQuotCompanionEquiv` constructs
  $(K[X]/(q)) \simeq_K K^{d+1}$ (`Module.cyclicQuotCompanionEquiv_mk`) intertwining multiplication
  by $X$ with `(Matrix.companion (d + 1) q).mulVecLin` (`Module.cyclicQuotCompanionEquiv_X_smul`).
- **Rank calculus and trichotomy**: `Matrix.IsSimilar.rank_eq`, `Matrix.rank_sigmaBlockDiag`,
  `Matrix.isUnit_companion_of_coeff_zero_ne_zero`, `Matrix.rank_companion_of_coeff_zero_ne_zero`,
  `Matrix.companion_one_X`, `Matrix.rank_companion_X_pow`, and
  `Polynomial.monic_irreducible_pow_trichotomy`.
- **Primary rational canonical form and witnesses**:
  `Matrix.exists_isSimilar_sigmaBlockDiag_companion`,
  `Matrix.isSimilar_companion_rat_rotation_witness`, and
  `Matrix.exists_rcf_fin_three_zmod_two_witness`.

## Main declarations

- `Module.cyclicQuotCompanionEquiv`, `Module.cyclicQuotCompanionEquiv_mk`,
  `Module.cyclicQuotCompanionEquiv_X_smul`
- `Matrix.IsSimilar.rank_eq`, `Matrix.rank_sigmaBlockDiag`,
  `Matrix.isUnit_companion_of_coeff_zero_ne_zero`, `Matrix.rank_companion_of_coeff_zero_ne_zero`,
  `Matrix.companion_one_X`, `Matrix.rank_companion_X_pow`
- `Polynomial.monic_irreducible_pow_trichotomy`
- `Matrix.exists_isSimilar_sigmaBlockDiag_companion`
- `Matrix.isSimilar_companion_rat_rotation_witness`, `Matrix.exists_rcf_fin_three_zmod_two_witness`

## References

* Peter Danchev, Esther García, Miguel Gómez Lozano, *Decomposition of matrices into a sum of
  invertible matrices and matrices of fixed index*, arXiv:2302.12751 (2023) (source licensed
  under CC BY 4.0).
-/

public section


open PaperLib PaperLib.Matrix
open scoped DirectSum Matrix Polynomial

universe u

namespace Module

private lemma mem_span_singleton_iff_aeval_companion_mulVec_eq_zero {K : Type*} [Field K] {d : ℕ}
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = d + 1) (f : K[X]) :
    f ∈ Ideal.span ({q} : Set K[X]) ↔
      (Polynomial.aeval (Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1 = 0 := by
  have hdeg' : q.degree = (d + 1 : ℕ) := by rw [Polynomial.degree_eq_natDegree hq.ne_zero, hdeg]
  rw [Ideal.mem_span_singleton, ← Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg']
  refine ⟨fun h ↦ by rw [h, Matrix.zero_mulVec], fun h ↦ ?_⟩
  have hq_eval : Polynomial.aeval (Matrix.companion (d + 1) q) q = 0 :=
    (Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg' q).mpr dvd_rfl
  have hrem_vec :
      (Polynomial.aeval (Matrix.companion (d + 1) q) (f %ₘ q)) *ᵥ Pi.single 0 1 = 0 := by
    have h1 : Polynomial.aeval (Matrix.companion (d + 1) q) f =
        Polynomial.aeval (Matrix.companion (d + 1) q) (f %ₘ q) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div f q]
      rw [map_add, map_mul, hq_eval, zero_mul, add_zero]
    rwa [← h1]
  have hrem_deg : (f %ₘ q).degree < (d + 1 : ℕ) := hdeg' ▸ Polynomial.degree_modByMonic_lt f hq
  have hrem_zero : f %ₘ q = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < d + 1
    · have hi := Matrix.aeval_companion_mulVec_single_zero_of_degree_lt q hrem_deg ⟨m, hm⟩
      rw [hrem_vec, Pi.zero_apply] at hi
      exact hi.symm
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
  exact (Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg' f).mpr
    ((Polynomial.modByMonic_eq_zero_iff_dvd hq).mp hrem_zero)

private noncomputable def companionEvalVecLin {K : Type*} [Field K] (d : ℕ) (q : K[X]) :
    K[X] →ₗ[K] (Fin (d + 1) → K) where
  toFun f := (Polynomial.aeval (Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1
  map_add' f₁ f₂ := by rw [map_add, Matrix.add_mulVec]
  map_smul' c f := by rw [AlgHom.map_smul_of_tower, Matrix.smul_mulVec, RingHom.id_apply]

/-- For a monic polynomial `q : K[X]` of degree `d + 1` over a field `K`, the `K`-linear
isomorphism `(K[X] ⧸ Ideal.span {q}) ≃ₗ[K] (Fin (d + 1) → K)` sending the coset of `f` to
`(Polynomial.aeval (Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1`. -/
noncomputable def cyclicQuotCompanionEquiv {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.natDegree = d + 1) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) ≃ₗ[K] (Fin (d + 1) → K) :=
  let ev := companionEvalVecLin d q
  let desc : (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := Quotient.lift ev fun f₁ f₂ hrel ↦ by
        have hsub : f₁ - f₂ ∈ Ideal.span ({q} : Set K[X]) := (Submodule.quotientRel_def _).mp hrel
        exact sub_eq_zero.mp <| by
          rw [← map_sub]
          exact (mem_span_singleton_iff_aeval_companion_mulVec_eq_zero hq hdeg (f₁ - f₂)).mp hsub
      map_add' := fun x y ↦ by
        obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add ev f₁ f₂
      map_smul' := fun c x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact map_smul ev c f }
  LinearEquiv.ofBijective desc
    ⟨fun x y hxy ↦ by
      obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h0 : ev (f₁ - f₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      exact Ideal.Quotient.eq.mpr
        ((mem_span_singleton_iff_aeval_companion_mulVec_eq_zero hq hdeg (f₁ - f₂)).mpr h0),
    fun v ↦ by
      obtain ⟨f, hf⟩ := Matrix.surjective_aeval_companion_mulVec_single_zero d q v
      exact ⟨Ideal.Quotient.mk _ f, hf⟩⟩

/-- Evaluating `Module.cyclicQuotCompanionEquiv` on the quotient class of `f : K[X]` yields
`(Polynomial.aeval (Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1`. -/
@[simp]
theorem cyclicQuotCompanionEquiv_mk {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.natDegree = d + 1) (f : K[X]) :
    cyclicQuotCompanionEquiv hq hdeg (Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) f) =
      (Polynomial.aeval (Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1 := by
  rfl

/-- `Module.cyclicQuotCompanionEquiv` intertwines scalar multiplication by `Polynomial.X` on
`K[X] ⧸ Ideal.span {q}` with left multiplication by `Matrix.companion (d + 1) q`. -/
theorem cyclicQuotCompanionEquiv_X_smul {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.natDegree = d + 1) (x : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    cyclicQuotCompanionEquiv hq hdeg ((Polynomial.X : K[X]) • x) =
      (Matrix.companion (d + 1) q).mulVecLin (cyclicQuotCompanionEquiv hq hdeg x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change cyclicQuotCompanionEquiv hq hdeg
      (Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) (Polynomial.X * f)) = _
  rw [cyclicQuotCompanionEquiv_mk, cyclicQuotCompanionEquiv_mk, map_mul, Polynomial.aeval_X,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

end Module

namespace Matrix

/-- Similar square matrices over a field have equal rank. -/
theorem IsSimilar.rank_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {A B : Matrix ι ι K} (h : A.IsSimilar B) : A.rank = B.rank := by
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hA hB
  rw [h.finrank_ker_eq] at hA
  exact Nat.add_right_cancel (hA.trans hB.symm)

/-- Over a field, the rank of a flattened block-diagonal matrix `Matrix.sigmaBlockDiag r hsum B`
is the sum of the ranks of its diagonal blocks `B i`. -/
theorem rank_sigmaBlockDiag {p n : ℕ} {K : Type*} [Field K] (r : Fin p → ℕ)
    (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K) :
    (sigmaBlockDiag r hsum B).rank = ∑ i, (B i).rank := by
  have htot := (sigmaBlockDiag r hsum B).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun, finrank_ker_sigmaBlockDiag] at htot
  have hblk : (∑ i, (B i).rank) + ∑ i, Module.finrank K (LinearMap.ker (B i).mulVecLin) = n := by
    rw [← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := (B i).mulVecLin.finrank_range_add_finrank_ker
    rwa [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hi
  exact Nat.add_right_cancel (htot.trans hblk.symm)

/-- Over a field `K`, if `q.coeff 0 ≠ 0`, then `Matrix.companion (d + 1) q` is invertible. -/
theorem isUnit_companion_of_coeff_zero_ne_zero {d : ℕ} {K : Type*} [Field K] {q : K[X]}
    (hq : q.coeff 0 ≠ 0) : IsUnit (companion (d + 1) q) := by
  simpa only [coe_companionGL] using (companionGL d q hq.isUnit).isUnit

/-- Over a field `K`, if `q.coeff 0 ≠ 0`, then `Matrix.companion (d + 1) q` has full rank
`d + 1`. -/
theorem rank_companion_of_coeff_zero_ne_zero {d : ℕ} {K : Type*} [Field K] {q : K[X]}
    (hq : q.coeff 0 ≠ 0) : (companion (d + 1) q).rank = d + 1 := by
  rw [Matrix.rank_of_isUnit _ (isUnit_companion_of_coeff_zero_ne_zero hq), Fintype.card_fin]

/-- Over any ring `R`, the `1 × 1` companion matrix of `Polynomial.X` is the zero matrix. -/
@[simp]
theorem companion_one_X {R : Type*} [Ring R] : companion 1 (Polynomial.X : R[X]) = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [companion_apply]

/-- Over a field `K`, the `(d + 1) × (d + 1)` companion matrix of `X ^ (d + 1)` has rank `d`
(for every `d : ℕ`, including `d = 0`). -/
theorem rank_companion_X_pow {K : Type*} [Field K] (d : ℕ) :
    (companion (d + 1) (Polynomial.X ^ (d + 1) : K[X])).rank = d := by
  have hcoeff (i : Fin (d + 1)) : (Polynomial.X ^ (d + 1) : K[X]).coeff i.val = 0 := by
    rw [Polynomial.coeff_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd h i.isLt.ne
  have hlast_ker : Pi.single (Fin.last d) (1 : K) ∈
      LinearMap.ker (companion (d + 1) (Polynomial.X ^ (d + 1) : K[X])).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, companion_mulVec_single_last]; ext i; simp [hcoeff i]
  have hsucc_apply (x : Fin (d + 1) → K) (j : Fin d) :
      (companion (d + 1) (Polynomial.X ^ (d + 1) : K[X]) *ᵥ x) j.succ = x j.castSucc := by
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc, companion_last_apply, hcoeff j.succ, neg_zero,
      zero_mul, add_zero, Finset.sum_eq_single j]
    · rw [companion_castSucc_apply, ite_eq_left rfl, one_mul]
    · intro k _ hkj
      rw [companion_castSucc_apply, ite_eq_right (Fin.succ_inj.ne.mpr hkj.symm), zero_mul]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hker_eq : LinearMap.ker (companion (d + 1) (Polynomial.X ^ (d + 1) : K[X])).mulVecLin =
      K ∙ (Pi.single (Fin.last d) (1 : K)) := by
    refine le_antisymm (fun x hx ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hlast_ker))
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    have hx_eq : x = x (Fin.last d) • Pi.single (Fin.last d) (1 : K) := by
      ext i
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      have hj0 : x j.castSucc = 0 := by rw [← hsucc_apply x j, hx, Pi.zero_apply]
      rw [hj0, Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne, smul_zero]
    exact hx_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hne : (Pi.single (Fin.last d) (1 : K) : Fin (d + 1) → K) ≠ 0 := fun h0 ↦ by
    simpa using congrFun h0 (Fin.last d)
  have htot :=
    (companion (d + 1) (Polynomial.X ^ (d + 1) : K[X])).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, hker_eq, finrank_span_singleton hne,
    Module.finrank_fin_fun] at htot
  exact Nat.add_right_cancel htot

end Matrix

namespace Polynomial

/-- For any monic irreducible polynomial `p : K[X]` over a field `K` and any exponent `1 ≤ e`,
either `(p ^ e).coeff 0 ≠ 0`, or `p = X ∧ e = 1`, or `p = X ∧ 2 ≤ e`. -/
theorem monic_irreducible_pow_trichotomy {K : Type*} [Field K] {p : K[X]}
    (hp_monic : p.Monic) (hp_irr : Irreducible p) {e : ℕ} (he : 1 ≤ e) :
    (p ^ e).coeff 0 ≠ 0 ∨ (p = Polynomial.X ∧ e = 1) ∨ (p = Polynomial.X ∧ 2 ≤ e) := by
  by_cases hc : (p ^ e).coeff 0 ≠ 0
  · exact Or.inl hc
  · push Not at hc
    have hp0 : p.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, eval_pow] at hc
      rw [coeff_zero_eq_eval_zero]
      exact eq_zero_of_pow_eq_zero hc
    obtain ⟨u, hu⟩ := X_dvd_iff.mpr hp0
    rcases hp_irr.isUnit_or_isUnit hu with hX | hu_unit
    · exfalso
      have hdeg0 := natDegree_eq_zero_of_isUnit hX
      rw [natDegree_X] at hdeg0
      exact one_ne_zero hdeg0
    · have hassoc : Associated (Polynomial.X : K[X]) p := ⟨hu_unit.unit, by simpa using hu.symm⟩
      have hpX : p = Polynomial.X := (eq_of_monic_of_associated monic_X hp_monic hassoc).symm
      rcases eq_or_lt_of_le he with rfl | he2
      · exact Or.inr (Or.inl ⟨hpX, rfl⟩)
      · exact Or.inr (Or.inr ⟨hpX, he2⟩)

end Polynomial

namespace Matrix

private noncomputable def cyclicQuotCompanionEquivOfPos {K : Type*} [Field K] {q : K[X]}
    (hq : q.Monic) (hpos : 1 ≤ q.natDegree) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) ≃ₗ[K] (Fin q.natDegree → K) :=
  let hdeg : q.natDegree = (q.natDegree - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  (Module.cyclicQuotCompanionEquiv hq hdeg).trans
    { toFun := fun v i ↦ v (finCongr hdeg i)
      invFun := fun w j ↦ w (finCongr hdeg.symm j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma cyclicQuotCompanionEquivOfPos_X_smul {K : Type*} [Field K] {q : K[X]}
    (hq : q.Monic) (hpos : 1 ≤ q.natDegree) (x : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    cyclicQuotCompanionEquivOfPos hq hpos ((Polynomial.X : K[X]) • x) =
      (companion q.natDegree q).mulVecLin (cyclicQuotCompanionEquivOfPos hq hpos x) := by
  let d := q.natDegree - 1
  have hdeg : q.natDegree = d + 1 := (Nat.sub_add_cancel hpos).symm
  ext i
  change Module.cyclicQuotCompanionEquiv hq hdeg ((Polynomial.X : K[X]) • x) (finCongr hdeg i) =
    (companion q.natDegree q *ᵥ fun j ↦
      Module.cyclicQuotCompanionEquiv hq hdeg x (finCongr hdeg j)) i
  rw [Module.cyclicQuotCompanionEquiv_X_smul, mulVecLin_apply, mulVec, dotProduct, mulVec,
    dotProduct, ← (finCongr hdeg.symm).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : finCongr hdeg (finCongr hdeg.symm j) = j := rfl
  have hj_lt : (j.val + 1 < q.natDegree) ↔ (j.val + 1 < d + 1) := by rw [hdeg]
  rw [hj, companion_apply, companion_apply]
  congr 1
  change (if j.val + 1 < d + 1 then if i.val = j.val + 1 then (1 : K) else 0 else -q.coeff i.val) =
    (if j.val + 1 < q.natDegree then if i.val = j.val + 1 then (1 : K) else 0 else -q.coeff i.val)
  simp only [hj_lt]

/-- **Primary Rational Canonical Form** (Hungerford, *Algebra*, Chapter VII, Corollary 4.7(ii)):
every `n × n` matrix `A` over an arbitrary field `K` is similar to a flattened block-diagonal
matrix of Frobenius companion blocks `Matrix.companion (p i ^ e i).natDegree (p i ^ e i)` indexed
by monic irreducible polynomials `p i : K[X]` and positive exponents `1 ≤ e i` whose prime-power
degrees sum to `n`. -/
theorem exists_isSimilar_sigmaBlockDiag_companion {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (s : ℕ) (p : Fin s → K[X]) (e : Fin s → ℕ)
      (hsum : ∑ i : Fin s, (p i ^ e i).natDegree = n),
      (∀ i : Fin s, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ e i) ∧
      A.IsSimilar (sigmaBlockDiag (fun i ↦ (p i ^ e i).natDegree) hsum
        (fun i ↦ companion (p i ^ e i).natDegree (p i ^ e i))) := by
  classical
  let φ : Module.End K (Fin n → K) := A.mulVecLin
  have htor : Module.IsTorsion K[X] (Module.AEval' φ) := fun m ↦ by
    refine ⟨⟨LinearMap.charpoly φ, (LinearMap.charpoly_monic φ).mem_nonZeroDivisors⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of φ).surjective m
    change (LinearMap.charpoly φ : K[X]) • Module.AEval'.of φ v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly φ, zero_smul, map_zero]
  obtain ⟨ι, fι, p₀, hp₀, e₀, ⟨iso⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) (M := Module.AEval' φ) htor
  let _ : Fintype ι := fι
  let W : ι → Type u := fun i ↦ K[X] ⧸ Ideal.span ({p₀ i ^ e₀ i} : Set K[X])
  have hW_zero (i : ι) (hi : ¬ 1 ≤ e₀ i) (w : W i) : w = 0 := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Ideal.Quotient.eq_zero_iff_mem, Nat.eq_zero_of_not_pos hi, pow_zero,
      Ideal.span_singleton_one]
    exact Submodule.mem_top
  let dsEqv : (⨁ i : ι, W i) ≃ₗ[K] ∀ i : ι, W i := DirectSum.linearEquivFunOnFintype K ι W
  let e₁ : (Fin n → K) ≃ₗ[K] ∀ i : ι, W i :=
    (Module.AEval'.of φ).trans ((iso.restrictScalars K).trans dsEqv)
  have he₁ (v : Fin n → K) (i : ι) : e₁ (φ v) i = (Polynomial.X : K[X]) • e₁ v i := by
    change dsEqv (iso ((Module.AEval'.of φ) (φ v))) i =
      (Polynomial.X : K[X]) • dsEqv (iso ((Module.AEval'.of φ) v)) i
    rw [← Module.AEval'.X_smul_of, iso.map_smul]
    exact DFinsupp.smul_apply (Polynomial.X : K[X]) (iso ((Module.AEval'.of φ) v)) i
  let J := {i : ι // 1 ≤ e₀ i}
  let s : ℕ := Fintype.card J
  let es : J ≃ Fin s := Fintype.equivFin J
  let e₂a : (∀ i : ι, W i) ≃ₗ[K] ∀ j : J, W j.val :=
    { toFun := fun u j ↦ u j.val
      invFun := fun w i ↦ if hi : 1 ≤ e₀ i then w ⟨i, hi⟩ else 0
      left_inv := fun u ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact (hW_zero i hi (u i)).symm
      right_inv := fun w ↦ funext fun j ↦ by dsimp only; exact dite_eq_left j.property
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₂b : (∀ j : J, W j.val) ≃ₗ[K] ∀ k : Fin s, W (es.symm k).val :=
    LinearEquiv.piCongrLeft' K (fun j : J ↦ W j.val) es
  let p : Fin s → K[X] := fun k ↦ normalize (p₀ (es.symm k).val)
  let e : Fin s → ℕ := fun k ↦ e₀ (es.symm k).val
  have hp_monic (k : Fin s) : (p k).Monic :=
    Polynomial.monic_normalize (hp₀ (es.symm k).val).ne_zero
  have hp_irr (k : Fin s) : Irreducible (p k) :=
    (associated_normalize (p₀ (es.symm k).val)).irreducible_iff.mp (hp₀ (es.symm k).val)
  have he_pos (k : Fin s) : 1 ≤ e k := (es.symm k).property
  have hp_deg_pos (k : Fin s) : 1 ≤ (p k).natDegree := by
    by_contra h0
    exact (hp_irr k).not_isUnit
      (Polynomial.eq_one_of_monic_natDegree_zero (hp_monic k) (Nat.eq_zero_of_not_pos h0) ▸
        isUnit_one)
  let r : Fin s → ℕ := fun k ↦ (p k ^ e k).natDegree
  have hr_pos (k : Fin s) : 1 ≤ r k := by
    dsimp only [r]; rw [(hp_monic k).natDegree_pow]; exact Nat.mul_pos (he_pos k) (hp_deg_pos k)
  have hspan (k : Fin s) :
      Ideal.span ({p₀ (es.symm k).val ^ e₀ (es.symm k).val} : Set K[X]) =
        Ideal.span ({p k ^ e k} : Set K[X]) := by
    obtain ⟨u, hu⟩ := associated_normalize (p₀ (es.symm k).val)
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u ^ e k, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
  let ek_iso (k : Fin s) : W (es.symm k).val ≃ₗ[K] (Fin (r k) → K) :=
    ((Submodule.quotEquivOfEq _ _ (hspan k)).restrictScalars K).trans
      (cyclicQuotCompanionEquivOfPos ((hp_monic k).pow (e k)) (hr_pos k))
  have hek_X (k : Fin s) (w : W (es.symm k).val) :
      ek_iso k ((Polynomial.X : K[X]) • w) =
        (companion (r k) (p k ^ e k)).mulVecLin (ek_iso k w) := by
    change cyclicQuotCompanionEquivOfPos ((hp_monic k).pow (e k)) (hr_pos k)
        ((Submodule.quotEquivOfEq _ _ (hspan k)) ((Polynomial.X : K[X]) • w)) = _
    rw [LinearEquiv.map_smul, cyclicQuotCompanionEquivOfPos_X_smul]; rfl
  let e₁₂₃ : (Fin n → K) ≃ₗ[K] ∀ k : Fin s, Fin (r k) → K :=
    e₁.trans (e₂a.trans (e₂b.trans (LinearEquiv.piCongrRight ek_iso)))
  have he₁₂₃ (v : Fin n → K) (k : Fin s) :
      e₁₂₃ (φ v) k = (companion (r k) (p k ^ e k)).mulVecLin (e₁₂₃ v k) := by
    change ek_iso k (e₁ (φ v) (es.symm k).val) =
      (companion (r k) (p k ^ e k)).mulVecLin (ek_iso k (e₁ v (es.symm k).val))
    rw [he₁, hek_X]
  have hsum : ∑ k : Fin s, r k = n := by
    have hdim := e₁₂₃.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at hdim
    simp_rw [Module.finrank_fin_fun] at hdim
    exact hdim.symm
  let B : ∀ k : Fin s, Matrix (Fin (r k)) (Fin (r k)) K := fun k ↦ companion (r k) (p k ^ e k)
  let e_idx : (Σ k : Fin s, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let Φ : (Fin n → K) ≃ₗ[K] ∀ k : Fin s, Fin (r k) → K :=
    { toFun := fun v k j ↦ v (e_idx ⟨k, j⟩)
      invFun := fun w a ↦ w (e_idx.symm a).1 (e_idx.symm a).2
      left_inv := fun v ↦ funext fun a ↦ by
        obtain ⟨⟨k, j⟩, rfl⟩ := e_idx.surjective a
        dsimp only; rw [e_idx.symm_apply_apply]
      right_inv := fun w ↦ funext fun k ↦ funext fun j ↦ by
        dsimp only; rw [e_idx.symm_apply_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_mul (u : Fin n → K) (k : Fin s) (j : Fin (r k)) :
      Φ ((sigmaBlockDiag r hsum B).mulVecLin u) k j = (B k).mulVecLin (Φ u k) j := by
    change ((sigmaBlockDiag r hsum B) *ᵥ u) (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) =
      (B k *ᵥ fun j' ↦ u (Fin.cast hsum (finSigmaFinEquiv ⟨k, j'⟩))) j
    rw [mulVec, dotProduct, mulVec, dotProduct, ← e_idx.sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k, j'⟩)) * _ = _
      rw [sigmaBlockDiag_apply_same]; rfl
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k', j'⟩)) * _ = 0
      rw [sigmaBlockDiag_apply_ne r hsum B hk'.symm, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ k) hmem
  let eV : (Fin n → K) ≃ₗ[K] (Fin n → K) := e₁₂₃.trans Φ.symm
  refine ⟨s, p, e, hsum, fun k ↦ ⟨hp_monic k, hp_irr k, he_pos k⟩,
    IsSimilar.linearEquiv_conj.mpr ⟨eV, ?_⟩⟩
  apply LinearMap.ext; intro u; apply Φ.injective; ext k j
  have hconj : Φ (eV.conj φ u) = e₁₂₃ (φ (e₁₂₃.symm (Φ u))) := by simp [eV, LinearEquiv.conj_apply]
  rw [hconj, he₁₂₃, LinearEquiv.apply_symm_apply, hΦ_mul]

/-- Over `ℚ`, the quarter-turn rotation matrix `![![0, -1], ![1, 0]]` (which has no rational
eigenvalues) equals `companion 2 (X ^ 2 + 1)` for the monic irreducible polynomial `X ^ 2 + 1`,
has full rank `2`, and is similar to its single-block rational canonical form. -/
theorem isSimilar_companion_rat_rotation_witness :
    let rot : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, (-1 : ℚ)], ![1, 0]]
    let q : ℚ[X] := Polynomial.X ^ 2 + 1
    rot = companion 2 q ∧ q.Monic ∧ Irreducible q ∧ rot.rank = 2 ∧
      rot.IsSimilar (sigmaBlockDiag (fun _ : Fin 1 ↦ 2)
        (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2)) (fun _ ↦ companion 2 q)) := by
  intro rot q
  have hrot : rot = companion 2 q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot, q, companion_apply, Polynomial.coeff_one]
  have hmon : q.Monic := Polynomial.monic_X_pow_add_C 1 (by decide)
  have hdeg : q.natDegree = 2 := by simp [q]
  have hirr : Irreducible q := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · by_contra! h
      have ha0 : a ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, mul_zero])
      have hdeg_pos : ∀ {f : ℚ[X]}, f ≠ 0 → ¬ IsUnit f → 1 ≤ f.natDegree := fun {f} hf0 hfu ↦
        Nat.pos_of_ne_zero fun hd ↦ hfu <| by
          have hc0 : f.coeff 0 ≠ 0 := fun hc ↦
            hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_zero])
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
          exact Polynomial.isUnit_C.mpr hc0.isUnit
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have ha1 : a.natDegree = 1 := by
        have := hdeg_pos ha0 h.1; have := hdeg_pos hb0 h.2; omega
      have hlc : a.coeff 1 ≠ 0 := by
        rw [← ha1, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
      let x : ℚ := -a.coeff 0 / a.coeff 1
      have hax : a.eval x = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          x]
        field_simp [hlc]; ring
      have hqx : q.eval x = 0 := by rw [hab, Polynomial.eval_mul, hax, zero_mul]
      have hpos : (0 : ℚ) < q.eval x := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        positivity
      exact hpos.ne' hqx
  have hrank : rot.rank = 2 := by
    rw [hrot]; exact rank_companion_of_coeff_zero_ne_zero (d := 1) (by simp [q])
  have hblk : sigmaBlockDiag (fun _ : Fin 1 ↦ 2) (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2))
      (fun _ ↦ companion 2 q) = companion 2 q := by
    simpa using sigmaBlockDiag_fin_one (fun _ : Fin 1 ↦ 2)
      (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2)) (fun _ ↦ companion 2 q)
  exact ⟨hrot, hmon, hirr, hrank, by rw [hrot, hblk]⟩

/-- Over `ZMod 2`, the rank-`2` companion matrix `companion 3 (X ^ 3 + X ^ 2)` admits a primary
rational canonical form whose companion blocks have ranks summing to `2`. -/
theorem exists_rcf_fin_three_zmod_two_witness :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
      companion 3 (Polynomial.X ^ 3 + Polynomial.X ^ 2 : (ZMod 2)[X])
    ∃ (s : ℕ) (p : Fin s → (ZMod 2)[X]) (e : Fin s → ℕ)
      (hsum : ∑ i : Fin s, (p i ^ e i).natDegree = 3),
      (∀ i : Fin s, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ e i) ∧
      A.IsSimilar (sigmaBlockDiag (fun i ↦ (p i ^ e i).natDegree) hsum
        (fun i ↦ companion (p i ^ e i).natDegree (p i ^ e i))) ∧
      ∑ i : Fin s, (companion (p i ^ e i).natDegree (p i ^ e i)).rank = 2 := by
  intro A
  obtain ⟨s, p, e, hsum, hpe, hsim⟩ := exists_isSimilar_sigmaBlockDiag_companion A
  have hchar : ∀ z : ZMod 2, z + z = 0 := by decide
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 1 := by
    let v₀ : Fin 3 → ZMod 2 := ![0, 1, 1]
    have hker : LinearMap.ker A.mulVecLin = (ZMod 2) ∙ v₀ := by
      refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · rw [LinearMap.mem_ker, mulVecLin_apply] at hx
        have h1 := congrFun hx 1
        have h2 := congrFun hx 2
        simp only [A, mulVec, dotProduct, Fin.sum_univ_three, companion_apply, Pi.zero_apply]
          at h1 h2
        have hx0 : x 0 = 0 := by simpa using h1
        have hx12 : x 1 + x 2 = 0 := by simpa using h2
        have hx2 : x 2 = x 1 := calc
          x 2 = 0 + x 2 := (zero_add _).symm
          _ = (x 1 + x 2) + x 2 := by rw [hx12]
          _ = x 1 + (x 2 + x 2) := add_assoc _ _ _
          _ = x 1 := by rw [hchar, add_zero]
        have hx_eq : x = x 1 • v₀ := by ext i; fin_cases i <;> simp [hx0, hx2, v₀]
        exact hx_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
        ext i
        fin_cases i
        · simp [A, v₀, mulVec, dotProduct, companion_apply]
        · simp [A, v₀, mulVec, dotProduct, Fin.sum_univ_three, companion_apply]
        · simpa [A, v₀, mulVec, dotProduct, Fin.sum_univ_three, companion_apply] using hchar 1
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congrFun h0 1
    rw [hker, finrank_span_singleton hv₀]
  have hArank : A.rank = 2 := by
    have htot := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, hker_dim, Module.finrank_fin_fun] at htot; omega
  refine ⟨s, p, e, hsum, hpe, hsim, ?_⟩
  rw [← rank_sigmaBlockDiag (fun i ↦ (p i ^ e i).natDegree) hsum, ← hsim.rank_eq, hArank]

end Matrix

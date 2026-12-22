module

public import PaperLib.RingTheory.GradedAlgebra.KoszulAlgebra

import PaperLib.RingTheory.GradedAlgebra.BackelinChain
import Mathlib.Algebra.Field.Rat

/-!
# Fröberg's Theorem for Ideals with Quadratic Gröbner Bases

This module proves Fröberg's theorem (Fröberg 1975; Backelin 1982): every ideal
`I : Ideal (MvPolynomial σ k)` over a field `k` admitting a Gröbner basis `G` of homogeneous
polynomials of total degree `2` with respect to some monomial order `m` defines a Koszul quotient
algebra `MvPolynomial σ k ⧸ I` (`MvPolynomial.IsKoszulQuotient.of_hasQuadraticGroebnerBasis`),
and provides a concrete witness for `ℚ[x, y] ⧸ (x * y)`
(`MvPolynomial.isKoszulQuotient_witness_quadric`).

## Main declarations

* `MvPolynomial.IsKoszulQuotient.of_hasQuadraticGroebnerBasis`: Fröberg's theorem.
* `MvPolynomial.isKoszulQuotient_witness_quadric`: Koszulity of `ℚ[x, y] ⧸ (x * y)`.

## References

* R. Fröberg, *Determination of a class of Poincaré series*, Math. Scand. 37 (1975), 29–39.
* J. Backelin, *Les anneaux locaux à relations monomiales ont des séries de Poincaré–Betti
  rationnelles*, C. R. Acad. Sci. Paris Sér. I Math. 295 (1982), no. 11, 607–610.
* Hidefumi Ohsugi, *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*,
  arXiv:2609.11512 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial MvPolynomial.Backelin
open scoped MonomialOrder DirectSum

namespace MvPolynomial

/-! ### 1. Contracting homotopy and iterative construction of Backelin's resolution -/

section Froberg

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

private def SBoundElem {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (r : StdDeg m I (d + 1) × BackelinChain m I eσ i)
    (q : StdDeg m I d × BackelinChain m I eσ (i + 1)) : Prop :=
  totExp q ≼[m] totExp r

private def SBound {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ}
    (s : ∀ d : ℕ, GradedChain m I eσ i (d + 1) →ₗ[k] GradedChain m I eσ (i + 1) d) : Prop :=
  ∀ d r q, q ∈ (s d (Finsupp.single r 1)).support → SBoundElem r q

private def IsRedVar {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) : Prop :=
  x ∈ p.1.val.support ∧
    match i, p.2 with
    | 0, _ => True
    | _ + 1, b => IsBackelinChain (m := m) (I := I) eσ (Fin.cons (eσ x) b.val)

private def prependChainOfRed {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) (hx : IsRedVar p x) :
    BackelinChain m I eσ (i + 1) :=
  match i, p, hx with
  | 0, _, _ => ⟨fun _ ↦ eσ x, trivial⟩
  | _ + 1, (_, b), hx' => ⟨Fin.cons (eσ x) b.val, hx'.2⟩

private theorem chainVec_prependChainOfRed {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) (hx : IsRedVar p x) :
    chainVec (prependChainOfRed p x hx) = Fin.cons (eσ x) (chainVec p.2) := by
  cases i with
  | zero => ext r; fin_cases r; rfl
  | succ _ => rfl

private theorem chainHead_prependChainOfRed {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) (hx : IsRedVar p x) :
    chainHead (prependChainOfRed p x hx) = x := by
  cases i with
  | zero => rw [chainHead_def]; exact eσ.symm_apply_apply x
  | succ _ => rw [chainHead_def]; exact eσ.symm_apply_apply x

private theorem chainTail_prependChainOfRed {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) (hx : IsRedVar p x) :
    chainTail (prependChainOfRed p x hx) = p.2 := by
  cases i with
  | zero => rfl
  | succ _ => rfl

private noncomputable def stdDegSubVar {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {d : ℕ} (u : StdDeg m I (d + 1)) (x : σ) (hx : x ∈ u.val.support) : StdDeg m I d :=
  ⟨u.val - Finsupp.single x 1,
    standardMonomials_anti u.property.1 (fun _ ↦ Nat.sub_le _ _), by
      have hx_pos : 1 ≤ u.val x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      have heq : (u.val - Finsupp.single x 1) + Finsupp.single x 1 = u.val := by
        ext z; rcases eq_or_ne z x with rfl | hzx
        · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hzx]
      have h1 := congrArg (Finsupp.weight (fun _ : σ ↦ (1 : ℕ))) heq
      have hu2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u.val = d + 1 := u.property.2
      have hw1 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) (Finsupp.single x 1) = 1 := by
        simp [Finsupp.weight_apply]
      rw [map_add, hu2, hw1] at h1; exact Nat.add_right_cancel h1⟩

omit [Fintype σ] in
private theorem stdDegSubVar_add_single {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {d : ℕ} (u : StdDeg m I (d + 1)) (x : σ) (hx : x ∈ u.val.support) :
    (stdDegSubVar u x hx).val + Finsupp.single x 1 = u.val := by
  have hx_pos : 1 ≤ u.val x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  ext z; rcases eq_or_ne z x with rfl | hzx
  · simp only [stdDegSubVar, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  · simp [stdDegSubVar, hzx]

private noncomputable def stepBodyTop {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) (hx : IsRedVar p x) :
    StdDeg m I d × BackelinChain m I eσ (i + 1) :=
  (stdDegSubVar p.1 x hx.1, prependChainOfRed p x hx)

private theorem totExp_stepBodyTop {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I (d + 1) × BackelinChain m I eσ i) (x : σ) (hx : IsRedVar p x) :
    totExp (stepBodyTop p x hx) = totExp p := by
  rw [totExp_def, totExp_def]
  simp only [stepBodyTop, chainMonomial_eq_single_add_tail,
    chainHead_prependChainOfRed, chainTail_prependChainOfRed]
  rw [← add_assoc, stdDegSubVar_add_single]

private noncomputable def stepS {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ)
    (γ_next : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1)
    (hlead1 : ∀ b', γ_next b' (chainLeadPair hG hG2 b') = 1)
    (hlead_lt : ∀ b' q, q ∈ (γ_next b').support → q ≠ chainLeadPair hG hG2 b' →
      pairLt q (chainLeadPair hG hG2 b')) :
    { s : ∀ d : ℕ, GradedChain m I eσ i (d + 1) →ₗ[k] GradedChain m I eσ (i + 1) d //
      SBound s ∧
      (∀ d (p : StdDeg m I (d + 1) × BackelinChain m I eσ i)
        (r : StdDeg m I (d + 1) × BackelinChain m I eσ i),
        r ∈ (Finsupp.single p 1 -
          diffGraded hG hG_unit hhom eσ i d γ_next (s d (Finsupp.single p 1))).support →
        ¬ ∃ x, IsRedVar r x) ∧
      (∀ (M : σ →₀ ℕ) (a : Fin (Fintype.card σ)) (v : Fin i → Fin (Fintype.card σ))
        (p : StdDeg m I 2 × BackelinChain m I eσ i),
        totExp p = M → vecRevLexLt (chainVec p.2) v →
        ∀ q ∈ (s 1 (Finsupp.single p 1)).support,
          totExp q ≺[m] M ∨ (totExp q = M ∧ vecRevLexLt (chainVec q.2) (Fin.cons a v))) ∧
      (∀ (p : StdDeg m I 2 × BackelinChain m I eσ i) (x₀ : σ) (hx₀ : IsRedVar p x₀),
        (∀ z ∈ p.1.val.support, eσ x₀ ≤ eσ z) →
        ∀ q ∈ (s 1 (Finsupp.single p 1)).support,
          q.2 ≠ prependChainOfRed p x₀ hx₀ →
          pairLt q (stepBodyTop p x₀ hx₀)) } := by
  classical
  have hex_min : ∀ {d : ℕ} (p : StdDeg m I (d + 1) × BackelinChain m I eσ i),
      (∃ x, IsRedVar p x) →
      { x : σ // IsRedVar p x ∧ ∀ z, IsRedVar p z → eσ x ≤ eσ z } := by
    intro d p hred
    let S := p.1.val.support.filter (IsRedVar p)
    have hS : S.Nonempty := let ⟨z, hz⟩ := hred; ⟨z, Finset.mem_filter.mpr ⟨hz.1, hz⟩⟩
    let x := eσ.symm ((S.image eσ).min' (hS.image eσ))
    have hx_mem : x ∈ S := by
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image eσ))
      simpa [x, ← heq] using hy
    exact ⟨x, (Finset.mem_filter.mp hx_mem).2, fun z hz ↦ by
      simp only [x, Equiv.apply_symm_apply]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz.1, hz⟩))⟩
  let stepBody : ∀ (d : ℕ) (p : StdDeg m I (d + 1) × BackelinChain m I eσ i)
      (rec : ∀ r, pairLt r p → { g : GradedChain m I eσ (i + 1) d //
        (∀ q ∈ g.support, SBoundElem r q) ∧
        ∀ s ∈ (Finsupp.single r 1 - diffGraded hG hG_unit hhom eσ i d γ_next g).support,
          ¬ ∃ x, IsRedVar s x }),
      { g : GradedChain m I eσ (i + 1) d //
        (∀ q ∈ g.support, SBoundElem p q) ∧
        ∀ r ∈ (Finsupp.single p 1 - diffGraded hG hG_unit hhom eσ i d γ_next g).support,
          ¬ ∃ x, IsRedVar r x } := fun d p rec ↦ by
    by_cases hred : ∃ x, IsRedVar p x
    · let x := (hex_min p hred).val
      let hx_red := (hex_min p hred).property.1
      let q_top : StdDeg m I d × BackelinChain m I eσ (i + 1) := stepBodyTop p x hx_red
      have hb'_head : chainHead q_top.2 = x := chainHead_prependChainOfRed p x hx_red
      have hb'_tail : chainTail q_top.2 = p.2 := chainTail_prependChainOfRed p x hx_red
      have hstd_top :
          q_top.1.val + Finsupp.single (chainHead q_top.2) 1 ∈ m.standardMonomials I := by
        rw [hb'_head]; dsimp only [q_top, stepBodyTop]
        rw [stdDegSubVar_add_single]; exact p.1.property.1
      have hlead := diffGraded_leading hG hG_unit hG2 hhom eσ i d γ_next hlead1 hlead_lt
        q_top.1 q_top.2 hstd_top
      have hp_val_eq : q_top.1.val + Finsupp.single (chainHead q_top.2) 1 = p.1.val := by
        rw [hb'_head]; dsimp only [q_top, stepBodyTop]; exact stdDegSubVar_add_single p.1 x hx_red.1
      have hp_eq : (⟨q_top.1.val + Finsupp.single (chainHead q_top.2) 1, ⟨hstd_top,
          by
            have hq2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) q_top.1.val = d := q_top.1.property.2
            change Finsupp.weight (fun _ : σ ↦ (1 : ℕ))
              (q_top.1.val + Finsupp.single (chainHead q_top.2) 1) = d + 1
            rw [map_add, hq2]; simp [Finsupp.weight_apply]⟩⟩, chainTail q_top.2) = p :=
        Prod.ext (Subtype.ext hp_val_eq) hb'_tail
      let rem := diffGraded hG hG_unit hhom eσ i d γ_next (Finsupp.single q_top 1) -
        Finsupp.single p 1
      have hrem_lt : ∀ r ∈ rem.support, pairLt r p := by
        intro r hr
        have hr0 : rem r ≠ 0 := Finsupp.mem_support_iff.mp hr
        have hr_ne : r ≠ p := by
          intro h; subst h; have h1 := hlead.1; rw [hp_eq] at h1
          dsimp only [rem] at hr0
          rw [sub_apply, h1, Finsupp.single_eq_same, sub_self] at hr0
          exact hr0 rfl
        have hr_supp : r ∈ (diffGraded hG hG_unit hhom eσ i d γ_next
            (Finsupp.single q_top 1)).support := by
          rw [Finsupp.mem_support_iff] at hr ⊢
          simpa [rem, Finsupp.single_eq_of_ne hr_ne] using hr
        have hlt := hlead.2 r hr_supp (by rw [hp_eq]; exact hr_ne)
        rwa [hp_eq] at hlt
      refine ⟨Finsupp.single q_top 1 -
          ∑ r ∈ rem.support.attach, rem r.val • (rec r.val (hrem_lt r.val r.property)).val, ?_, ?_⟩
      · intro q hq
        have hq0 := Finsupp.mem_support_iff.mp hq
        simp only [sub_apply] at hq0
        by_cases hqq : q = q_top
        · subst hqq
          exact le_of_eq (congrArg m.toSyn (totExp_stepBodyTop p x hx_red))
        · simp only [Finsupp.single_eq_of_ne hqq, zero_sub, neg_ne_zero,
            finsupp_finset_sum_apply, smul_apply] at hq0
          obtain ⟨r, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0
          have hq_mem : q ∈ (rec r.val (hrem_lt r.val r.property)).val.support := by
            rw [Finsupp.mem_support_iff]; intro h0; rw [h0, smul_zero] at hne; exact hne rfl
          have hr_le : totExp r.val ≼[m] totExp p := by
            rcases Prod.lex_iff.mp (hrem_lt r.val r.property) with h1 | ⟨heq1, _⟩
            · exact le_of_lt h1
            · exact le_of_eq heq1
          exact ((rec r.val (hrem_lt r.val r.property)).property.1 q hq_mem).trans hr_le
      · have hrem_sum : ∑ r ∈ rem.support.attach, rem r.val • Finsupp.single r.val 1 = rem := by
          ext q
          rw [finsupp_finset_sum_apply]
          simp only [smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero]
          rw [Finset.sum_attach rem.support (fun a ↦ if q = a then rem a else 0),
            Finset.sum_ite_eq rem.support q rem]
          split_ifs with h
          · rfl
          · exact (Finsupp.notMem_support_iff.mp h).symm
        have hdiff : Finsupp.single p 1 - diffGraded hG hG_unit hhom eσ i d γ_next
            (Finsupp.single q_top 1 -
              ∑ r ∈ rem.support.attach, rem r.val • (rec r.val (hrem_lt r.val r.property)).val) =
            ∑ r ∈ rem.support.attach, rem r.val •
              (diffGraded hG hG_unit hhom eσ i d γ_next (rec r.val (hrem_lt r.val r.property)).val -
                Finsupp.single r.val 1) := by
          have hlin : diffGraded hG hG_unit hhom eσ i d γ_next
              (Finsupp.single q_top 1 -
                ∑ r ∈ rem.support.attach, rem r.val • (rec r.val (hrem_lt r.val r.property)).val) =
              diffGraded hG hG_unit hhom eσ i d γ_next (Finsupp.single q_top 1) -
                ∑ r ∈ rem.support.attach, rem r.val •
                  diffGraded hG hG_unit hhom eσ i d γ_next
                    (rec r.val (hrem_lt r.val r.property)).val := by
            simp [map_sub, map_sum, map_smul]
          have h1 : Finsupp.single p 1 -
              (diffGraded hG hG_unit hhom eσ i d γ_next (Finsupp.single q_top 1) -
                ∑ r ∈ rem.support.attach, rem r.val •
                  diffGraded hG hG_unit hhom eσ i d γ_next
                    (rec r.val (hrem_lt r.val r.property)).val) =
              -rem + ∑ r ∈ rem.support.attach, rem r.val •
                diffGraded hG hG_unit hhom eσ i d γ_next
                  (rec r.val (hrem_lt r.val r.property)).val := by
            dsimp only [rem]; abel
          have h2 : -rem + ∑ r ∈ rem.support.attach, rem r.val •
              diffGraded hG hG_unit hhom eσ i d γ_next (rec r.val (hrem_lt r.val r.property)).val =
            -(∑ r ∈ rem.support.attach, rem r.val • Finsupp.single r.val 1) +
              ∑ r ∈ rem.support.attach, rem r.val •
                diffGraded hG hG_unit hhom eσ i d γ_next
                  (rec r.val (hrem_lt r.val r.property)).val := by
            rw [hrem_sum]
          rw [hlin, h1, h2, neg_add_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
        intro r hr
        have hr0 := Finsupp.mem_support_iff.mp hr
        rw [hdiff] at hr0
        simp only [finsupp_finset_sum_apply, smul_apply] at hr0
        obtain ⟨s, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr0
        have hr_mem : r ∈ (Finsupp.single s.val 1 -
            diffGraded hG hG_unit hhom eσ i d γ_next
              (rec s.val (hrem_lt s.val s.property)).val).support := by
          rw [Finsupp.mem_support_iff]; intro h0
          simp only [sub_apply] at hne h0
          rw [sub_eq_zero] at h0
          rw [h0, sub_self, smul_zero] at hne; exact hne rfl
        exact (rec s.val (hrem_lt s.val s.property)).property.2 r hr_mem
    · refine ⟨0, fun q hq ↦ by simp [Finsupp.support_zero] at hq, fun r hr ↦ ?_⟩
      rw [map_zero, sub_zero, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hr
      subst hr; exact hred
  let stepF (d : ℕ) := (pairLt_wf i (d + 1)).fix (stepBody d)
  have hstepF_eq : ∀ (d : ℕ) (p : StdDeg m I (d + 1) × BackelinChain m I eσ i),
      (stepF d p).val = (stepBody d p fun r _ ↦ stepF d r).val := fun d p ↦
    congrArg Subtype.val (WellFounded.fix_eq (pairLt_wf i (d + 1)) (stepBody d) p)
  have hrem_supp_lt : ∀ (p : StdDeg m I 2 × BackelinChain m I eσ i) (x : σ) (hx_red : IsRedVar p x)
      (r : StdDeg m I 2 × BackelinChain m I eσ i),
      r ∈ (diffGraded hG hG_unit hhom eσ i 1 γ_next
        (Finsupp.single (stepBodyTop p x hx_red) 1) - Finsupp.single p 1).support →
      pairLt r p := by
    intro p x hx_red r hr
    let q_top := stepBodyTop p x hx_red
    have hb'_head : chainHead q_top.2 = x := chainHead_prependChainOfRed p x hx_red
    have hb'_tail : chainTail q_top.2 = p.2 := chainTail_prependChainOfRed p x hx_red
    have hstd_top : q_top.1.val + Finsupp.single (chainHead q_top.2) 1 ∈ m.standardMonomials I := by
      rw [hb'_head]; dsimp only [q_top, stepBodyTop]
      rw [stdDegSubVar_add_single]; exact p.1.property.1
    have hlead := diffGraded_leading hG hG_unit hG2 hhom eσ i 1 γ_next hlead1 hlead_lt
      q_top.1 q_top.2 hstd_top
    have hp_val_eq : q_top.1.val + Finsupp.single (chainHead q_top.2) 1 = p.1.val := by
      rw [hb'_head]; dsimp only [q_top, stepBodyTop]; exact stdDegSubVar_add_single p.1 x hx_red.1
    have hp_eq : (⟨q_top.1.val + Finsupp.single (chainHead q_top.2) 1, ⟨hstd_top,
        by
          have hq2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) q_top.1.val = 1 := q_top.1.property.2
          change Finsupp.weight (fun _ : σ ↦ (1 : ℕ))
            (q_top.1.val + Finsupp.single (chainHead q_top.2) 1) = 2
          rw [map_add, hq2]; simp [Finsupp.weight_apply]⟩⟩, chainTail q_top.2) = p :=
      Prod.ext (Subtype.ext hp_val_eq) hb'_tail
    have hr0 := Finsupp.mem_support_iff.mp hr
    have hr_ne : r ≠ p := by
      intro h; rw [h, sub_apply] at hr0
      have h1 := hlead.1; rw [hp_eq] at h1
      rw [h1, Finsupp.single_eq_same, sub_self] at hr0; exact hr0 rfl
    have hr_supp : r ∈ (diffGraded hG hG_unit hhom eσ i 1 γ_next
        (Finsupp.single q_top 1)).support := by
      rw [Finsupp.mem_support_iff]
      simpa [sub_apply, Finsupp.single_eq_of_ne hr_ne] using hr0
    have hlt := hlead.2 r hr_supp (by rw [hp_eq]; exact hr_ne)
    rwa [hp_eq] at hlt
  have hrevLex : ∀ (M : σ →₀ ℕ) (a : Fin (Fintype.card σ)) (v : Fin i → Fin (Fintype.card σ))
      (p : StdDeg m I 2 × BackelinChain m I eσ i),
      totExp p = M → vecRevLexLt (chainVec p.2) v →
      ∀ q ∈ (stepF 1 p).val.support,
        totExp q ≺[m] M ∨ (totExp q = M ∧ vecRevLexLt (chainVec q.2) (Fin.cons a v)) := by
    intro M a v p
    induction p using (pairLt_wf i 2).induction with
    | h p ih =>
      intro hpM hpv q hq
      rw [hstepF_eq] at hq
      dsimp only [stepBody] at hq
      split_ifs at hq with hred
      · let x := (hex_min p hred).val
        let hx_red := (hex_min p hred).property.1
        rw [Finsupp.mem_support_iff, sub_apply] at hq
        by_cases hqq : q = stepBodyTop p x hx_red
        · subst hqq
          refine Or.inr ⟨(totExp_stepBodyTop p x hx_red).trans hpM, ?_⟩
          rw [stepBodyTop, chainVec_prependChainOfRed]
          exact vecRevLexLt_cons_of_vecRevLexLt (eσ x) a hpv
        · simp only [x, Finsupp.single_eq_of_ne hqq, zero_sub, neg_ne_zero,
            finsupp_finset_sum_apply, smul_apply] at hq
          obtain ⟨r, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          have hq_r : q ∈ (stepF 1 r.val).val.support := by
            rw [Finsupp.mem_support_iff]; intro h0; rw [h0, smul_zero] at hne; exact hne rfl
          have hr_lt := hrem_supp_lt p x hx_red r.val r.property
          rcases Prod.lex_iff.mp hr_lt with hlt_r | ⟨heq_r, hch_r⟩
          · exact Or.inl (lt_of_le_of_lt ((stepF 1 r.val).property.1 q hq_r) (hpM ▸ hlt_r))
          · have hrM : totExp r.val = M := (m.toSyn.injective heq_r).trans hpM
            exact ih r.val hr_lt hrM (vecRevLexLt_trans hch_r hpv) q hq_r
      · simp at hq
  refine ⟨fun d ↦ Finsupp.linearCombination k fun p ↦ (stepF d p).val,
    fun d r q hq ↦ ?_, fun d p r hr ↦ ?_, fun M a v p hpM hpv q hq ↦ ?_,
    fun p x₀ hx₀ hmin q hq hne ↦ ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul] at hq; exact (stepF d r).property.1 q hq
  · rw [Finsupp.linearCombination_single, one_smul] at hr; exact (stepF d p).property.2 r hr
  · rw [Finsupp.linearCombination_single, one_smul] at hq
    exact hrevLex M a v p hpM hpv q hq
  · rw [Finsupp.linearCombination_single, one_smul] at hq
    rw [hstepF_eq] at hq
    dsimp only [stepBody] at hq
    have hred : ∃ x, IsRedVar p x := ⟨x₀, hx₀⟩
    split_ifs at hq
    let x := (hex_min p hred).val
    let hx_red := (hex_min p hred).property.1
    have hx_min := (hex_min p hred).property.2
    have hxx₀ : x = x₀ := eσ.injective (le_antisymm (hx_min x₀ hx₀) (hmin x hx_red.1))
    subst hxx₀
    simp only [Finsupp.mem_support_iff, sub_apply] at hq
    have hqq : q ≠ stepBodyTop p x hx_red := fun h ↦ hne (congrArg Prod.snd h)
    simp only [x, Finsupp.single_eq_of_ne hqq, zero_sub, neg_ne_zero,
      finsupp_finset_sum_apply, smul_apply] at hq
    obtain ⟨r, _, hne_r⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    have hq_r : q ∈ (stepF 1 r.val).val.support := by
      rw [Finsupp.mem_support_iff]; intro h0; rw [h0, smul_zero] at hne_r; exact hne_r rfl
    have htop_tot : totExp (stepBodyTop p x hx_red) = totExp p := totExp_stepBodyTop p x hx_red
    rcases Prod.lex_iff.mp (hrem_supp_lt p x hx_red r.val r.property) with hlt_r | ⟨heq_r, hch_r⟩
    · refine Prod.Lex.left _ _ ?_
      change m.toSyn (totExp q) < m.toSyn (totExp (stepBodyTop p x hx_red))
      rw [htop_tot]
      exact lt_of_le_of_lt ((stepF 1 r.val).property.1 q hq_r) hlt_r
    · rcases hrevLex (totExp p) (eσ x) (chainVec p.2) r.val (m.toSyn.injective heq_r) hch_r q hq_r
        with hlt_q | ⟨heq_q, hch_q⟩
      · refine Prod.Lex.left _ _ ?_
        change m.toSyn (totExp q) < m.toSyn (totExp (stepBodyTop p x hx_red))
        rw [htop_tot]; exact hlt_q
      · have hpair_eq : (pairKey q).1 = (pairKey (stepBodyTop p x hx_red)).1 := by
          simp only [pairKey_fst, heq_q, htop_tot]
        change Prod.Lex _ _ ((pairKey q).1, (pairKey q).2)
          ((pairKey (stepBodyTop p x hx_red)).1, (pairKey (stepBodyTop p x hx_red)).2)
        rw [← hpair_eq]
        refine Prod.Lex.right _ ?_
        rw [chainLt_def]
        simp only [pairKey_snd, stepBodyTop, chainVec_prependChainOfRed]
        exact hch_q

private theorem stepS_no_redVar {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (γ_next : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1)
    (hlead1 : ∀ b', γ_next b' (chainLeadPair hG hG2 b') = 1)
    (hlead_lt : ∀ b' q, q ∈ (γ_next b').support → q ≠ chainLeadPair hG hG2 b' →
      pairLt q (chainLeadPair hG hG2 b'))
    (γ : GradedChain m I eσ i (d + 1)) (r : StdDeg m I (d + 1) × BackelinChain m I eσ i)
    (hr : r ∈ (γ - diffGraded hG hG_unit hhom eσ i d γ_next
      ((stepS hG hG_unit hG2 hhom eσ i γ_next hlead1 hlead_lt).val d γ)).support) :
    ¬ ∃ x, IsRedVar r x := by
  classical
  let st := stepS hG hG_unit hG2 hhom eσ i γ_next hlead1 hlead_lt
  change r ∈ (γ - diffGraded hG hG_unit hhom eσ i d γ_next (st.val d γ)).support at hr
  induction γ using Finsupp.induction_linear with
  | zero => simp [Finsupp.support_zero] at hr
  | add γ₁ γ₂ ih₁ ih₂ =>
    have hsub : (γ₁ + γ₂) - diffGraded hG hG_unit hhom eσ i d γ_next (st.val d (γ₁ + γ₂)) =
        (γ₁ - diffGraded hG hG_unit hhom eσ i d γ_next (st.val d γ₁)) +
        (γ₂ - diffGraded hG hG_unit hhom eσ i d γ_next (st.val d γ₂)) := by
      ext q; simp only [map_add, sub_apply, add_apply]; ring
    rw [hsub] at hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with hr1 | hr2
    · exact ih₁ hr1
    · exact ih₂ hr2
  | single p c =>
    have hsc : Finsupp.single p c -
        diffGraded hG hG_unit hhom eσ i d γ_next (st.val d (Finsupp.single p c)) =
        c • (Finsupp.single p 1 -
          diffGraded hG hG_unit hhom eσ i d γ_next (st.val d (Finsupp.single p 1))) := by
      have hp1 : Finsupp.single p c = c • Finsupp.single p 1 := by
        ext q; by_cases hq : q = p <;> simp [hq]
      rw [hp1, map_smul, map_smul, ← smul_sub]
    rw [hsc] at hr
    exact st.property.2.1 d p r (Finsupp.support_smul hr)

private structure LevelData {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ) where
  γ : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1
  s : ∀ d : ℕ, GradedChain m I eσ i (d + 1) →ₗ[k] GradedChain m I eσ (i + 1) d
  lead_one : ∀ b', γ b' (chainLeadPair hG hG2 b') = 1
  lead_lt : ∀ b' q, q ∈ (γ b').support → q ≠ chainLeadPair hG hG2 b' →
    pairLt q (chainLeadPair hG hG2 b')
  s_eq : s = (stepS hG hG_unit hG2 hhom eσ i γ lead_one lead_lt).val

private theorem LevelData.s_bound {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    {hG : m.IsGroebnerBasis G I} {hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)}
    {hG2 : ∀ g ∈ G, g.IsHomogeneous 2}
    {hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)))}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ}
    (L : LevelData hG hG_unit hG2 hhom eσ i) : SBound L.s := by
  rw [L.s_eq]; exact (stepS hG hG_unit hG2 hhom eσ i L.γ L.lead_one L.lead_lt).property.1

private inductive LevelChain {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) : ℕ → Type _
  | zero (L₀ : LevelData hG hG_unit hG2 hhom eσ 0)
      (exact₀ : ∀ d (γ : GradedChain m I eσ 0 (d + 1)),
        diffGraded hG hG_unit hhom eσ 0 d L₀.γ (L₀.s d γ) = γ) :
      LevelChain hG hG_unit hG2 hhom eσ 0
  | succ {i : ℕ}
      (γ_prev : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1)
      (L' : LevelData hG hG_unit hG2 hhom eσ (i + 1))
      (comp_zero : ∀ b'', diffGraded hG hG_unit hhom eσ i 1 γ_prev (L'.γ b'') = 0)
      (exact_succ : ∀ d (γ : GradedChain m I eσ (i + 1) (d + 1)),
        diffGraded hG hG_unit hhom eσ i (d + 1) γ_prev γ = 0 →
        diffGraded hG hG_unit hhom eσ (i + 1) d L'.γ (L'.s d γ) = γ) :
      LevelChain hG hG_unit hG2 hhom eσ (i + 1)

private def LevelChain.curr {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    {hG : m.IsGroebnerBasis G I} {hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)}
    {hG2 : ∀ g ∈ G, g.IsHomogeneous 2}
    {hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)))}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {i : ℕ} → LevelChain hG hG_unit hG2 hhom eσ i → LevelData hG hG_unit hG2 hhom eσ i
  | 0, .zero L₀ _ => L₀
  | _ + 1, .succ _ L' _ _ => L'

private def LevelChain.prevGamma {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    {hG : m.IsGroebnerBasis G I} {hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)}
    {hG2 : ∀ g ∈ G, g.IsHomogeneous 2}
    {hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)))}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {j : ℕ} → LevelChain hG hG_unit hG2 hhom eσ (j + 1) →
    (BackelinChain m I eσ (j + 1) → GradedChain m I eσ j 1)
  | _, .succ γ_prev _ _ _ => γ_prev

private theorem LevelChain.exact {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    {hG : m.IsGroebnerBasis G I} {hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)}
    {hG2 : ∀ g ∈ G, g.IsHomogeneous 2}
    {hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)))}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {i : ℕ} → (prev : LevelChain hG hG_unit hG2 hhom eσ i) →
    ∀ d (γ : GradedChain m I eσ i (d + 1)),
      (match i, prev with
       | 0, _ => True
       | j + 1, c => diffGraded hG hG_unit hhom eσ j (d + 1) c.prevGamma γ = 0) →
      diffGraded hG hG_unit hhom eσ i d prev.curr.γ (prev.curr.s d γ) = γ
  | 0, .zero _ hex₀, d, γ, _ => hex₀ d γ
  | _ + 1, .succ _ _ _ hex', d, γ, hcyc => hex' d γ hcyc

private theorem LevelChain.comp_eq_zero {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    {hG : m.IsGroebnerBasis G I} {hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)}
    {hG2 : ∀ g ∈ G, g.IsHomogeneous 2}
    {hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)))}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {j : ℕ} → (c : LevelChain hG hG_unit hG2 hhom eσ (j + 1)) →
    ∀ b'', diffGraded hG hG_unit hhom eσ j 1 c.prevGamma (c.curr.γ b'') = 0
  | _, .succ _ _ hc _ => hc

private noncomputable def levelDataZero {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) :
    LevelChain hG hG_unit hG2 hhom eσ 0 := by
  classical
  let γ₀ : BackelinChain m I eσ 1 → GradedChain m I eσ 0 1 :=
    fun b' ↦ Finsupp.single (chainLeadPair hG hG2 b') 1
  have h1 : ∀ b', γ₀ b' (chainLeadPair hG hG2 b') = 1 := fun _ ↦ Finsupp.single_eq_same
  have hlt : ∀ b' q, q ∈ (γ₀ b').support → q ≠ chainLeadPair hG hG2 b' →
      pairLt q (chainLeadPair hG hG2 b') := fun b' q hq hne ↦
    absurd (Finset.mem_singleton.mp (by simpa [γ₀] using hq)) hne
  let st := stepS hG hG_unit hG2 hhom eσ 0 γ₀ h1 hlt
  refine .zero ⟨γ₀, st.val, h1, hlt, rfl⟩ fun d γ ↦ ?_
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
  refine Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun r hr ↦ ?_)
  apply stepS_no_redVar hG hG_unit hG2 hhom eσ 0 d γ₀ h1 hlt γ r hr
  have hw : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) r.1.val = d + 1 := r.1.property.2
  have hsupp_ne : r.1.val.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finsupp.support_eq_empty]
    intro h0; rw [h0, map_zero] at hw; omega
  obtain ⟨x, hx⟩ := hsupp_ne
  exact ⟨x, hx, trivial⟩

private theorem levelDataZero_curr_γ {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (b' : BackelinChain m I eσ 1) :
    (levelDataZero hG hG_unit hG2 hhom eσ).curr.γ b' =
      Finsupp.single (chainLeadPair hG hG2 b') 1 := rfl

private theorem stepLevelData_s_bound {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ)
    (L : LevelData hG hG_unit hG2 hhom eσ i)
    (b'' : BackelinChain m I eσ (i + 2))
    (q : StdDeg m I 1 × BackelinChain m I eσ (i + 1))
    (hq : q ∈ (L.s 1 (diffGraded hG hG_unit hhom eσ i 1 L.γ
      (Finsupp.single (chainLeadPair hG hG2 b'') 1))).support) :
    pairLt q (chainLeadPair hG hG2 b'') := by
  classical
  let δOf : GradedChain m I eσ i 2 :=
    diffGraded hG hG_unit hhom eσ i 1 L.γ (Finsupp.single (chainLeadPair hG hG2 b'') 1)
  change q ∈ (L.s 1 δOf).support at hq
  let y₀ := chainHead b''
  let b' := chainTail b''
  have hδ_eq : δOf = mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
      (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) (L.γ b') := by
    dsimp only [δOf]
    rw [diffGraded_single, one_smul]
    simp only [chainLeadPair_fst_val, chainLeadPair_snd, y₀, b']
  rw [hδ_eq] at hq
  let η' := L.γ b' - Finsupp.single (chainLeadPair hG hG2 b') 1
  have hγb'_eq : L.γ b' = Finsupp.single (chainLeadPair hG hG2 b') 1 + η' := by
    ext w; by_cases hw : w = chainLeadPair hG hG2 b'
    · subst hw; simp [η', L.lead_one b']
    · simp [η']
  have hδ_split : mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
      (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) (L.γ b') =
      mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply])
        (Finsupp.single (chainLeadPair hG hG2 b') 1) +
      mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) η' := by
    conv_lhs => rw [hγb'_eq]
    rw [map_add]
  rw [hδ_split, map_add] at hq
  rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq0 | hqη
  · let y₁ := chainHead b'
    by_cases hstd12 : Finsupp.single y₀ 1 + Finsupp.single y₁ 1 ∈ m.standardMonomials I
    · have hmul0 := (mulMonomialGradedChain_single_bound hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) (chainLeadPair hG hG2 b')).2 hstd12
      rw [hmul0] at hq0
      let p_top : StdDeg m I 2 × BackelinChain m I eσ i :=
        (⟨Finsupp.single y₀ 1 + Finsupp.single y₁ 1, ⟨hstd12, by
          change Finsupp.weight (fun _ : σ ↦ (1 : ℕ))
            (Finsupp.single y₀ 1 + Finsupp.single y₁ 1) = 2
          rw [map_add]; simp [Finsupp.weight_apply]⟩⟩, chainTail b')
      have hy₀_lt_y₁ : eσ y₀ < eσ y₁ := by
        have hb''2 := b''.property.2.1
        rcases hb''2 with hlt | hns
        · simpa [y₀, y₁, b', chainHead_def] using hlt
        · exact absurd hstd12 hns
      have hy₀_supp : y₀ ∈ p_top.1.val.support := by
        rw [Finsupp.mem_support_iff]; simp [p_top]
      have hx₀_red : IsRedVar p_top y₀ := by
        refine ⟨hy₀_supp, ?_⟩
        cases i with
        | zero => trivial
        | succ i' =>
          have hchain := b''.property.2.2
          have hy₀_eq : eσ.symm (b''.val 0) = y₀ := rfl
          have hy₁_eq : eσ.symm (b''.val 1) = y₁ := rfl
          rw [hy₀_eq, hy₁_eq] at hchain
          have hvec_eq : Fin.cons (α := fun _ ↦ Fin (Fintype.card σ))
              (eσ y₀) (chainTail (chainTail b'')).val =
              Fin.cons (α := fun _ ↦ Fin (Fintype.card σ))
                (b''.val 0) (fun r : Fin (i' + 1) ↦ b''.val r.succ.succ) := by
            ext r; refine Fin.cases ?_ (fun r' ↦ rfl) r; simp [y₀, chainHead_def]
          change IsBackelinChain (m := m) (I := I) eσ
            (Fin.cons (α := fun _ ↦ Fin (Fintype.card σ))
              (eσ y₀) (chainTail (chainTail b'')).val)
          rw [hvec_eq]
          exact hchain hstd12
      have hmin_y₀ : ∀ z ∈ p_top.1.val.support, eσ y₀ ≤ eσ z := by
        intro z hz
        rw [Finsupp.mem_support_iff] at hz
        have hmem : z = y₀ ∨ z = y₁ := by
          by_contra! hne
          simp [p_top, Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2] at hz
        rcases hmem with rfl | rfl
        · exact le_rfl
        · exact le_of_lt hy₀_lt_y₁
      have hp_top_tot : totExp p_top = totExp (chainLeadPair hG hG2 b'') := by
        rw [totExp_def, totExp_def]
        simp only [p_top, chainLeadPair_fst_val, chainLeadPair_snd]
        rw [chainMonomial_eq_single_add_tail b']
        dsimp only [y₀, y₁, b']
        rw [add_assoc]
      let q_top := stepBodyTop p_top y₀ hx₀_red
      have hqtop_tot : totExp q_top = totExp (chainLeadPair hG hG2 b'') :=
        (totExp_stepBodyTop p_top y₀ hx₀_red).trans hp_top_tot
      have hqtop_lt : pairLt q_top (chainLeadPair hG hG2 b'') := by
        have hk1 : (pairKey q_top).1 = (pairKey (chainLeadPair hG hG2 b'')).1 := by
          simp only [pairKey_fst, hqtop_tot]
        change Prod.Lex _ _ ((pairKey q_top).1, (pairKey q_top).2)
          ((pairKey (chainLeadPair hG hG2 b'')).1, (pairKey (chainLeadPair hG hG2 b'')).2)
        rw [← hk1]
        refine Prod.Lex.right _ ?_
        rw [chainLt_def]
        simp only [pairKey_snd, q_top, stepBodyTop, chainLeadPair_snd]
        rw [chainVec_prependChainOfRed, chainVec_eq_cons (chainTail b'')]
        exact vecRevLexLt_cons_of_eq_tail hy₀_lt_y₁ (chainVec (chainTail b'))
      by_cases hqb : q.2 = prependChainOfRed p_top y₀ hx₀_red
      · by_cases hqq : q = q_top
        · subst hqq; exact hqtop_lt
        · obtain ⟨z, hz_eq⟩ := exists_single_of_weight_eq_one q.1.property.2
          have hzy₁ : z ≠ y₁ := by
            intro hzy1
            apply hqq
            refine Prod.ext (Subtype.ext ?_) hqb
            rw [hz_eq, hzy1]
            ext w; rcases eq_or_ne w y₀ with rfl | hwy
            · have hne01 : y₀ ≠ y₁ := fun h ↦ ne_of_lt hy₀_lt_y₁ (congrArg eσ h)
              simp [q_top, stepBodyTop, stdDegSubVar, p_top, Finsupp.single_eq_of_ne hne01]
            · simp [q_top, stepBodyTop, stdDegSubVar, p_top]
          have hle := L.s_bound 1 p_top q hq0
          dsimp only [SBoundElem] at hle
          rw [hp_top_tot] at hle
          have hne_tot : totExp q ≠ totExp (chainLeadPair hG hG2 b'') := by
            intro heq
            rw [← hqtop_tot] at heq
            have h1 : q.1.val + chainMonomial q.2 = q_top.1.val + chainMonomial q_top.2 := heq
            have hq2_eq : q.2 = q_top.2 := hqb
            rw [hq2_eq] at h1
            have hq1_eq : q.1.val = q_top.1.val := by
              ext w
              have hw := congrArg (fun f : σ →₀ ℕ ↦ f w) h1
              simp only [add_apply] at hw; omega
            have hsub1 : q_top.1.val = Finsupp.single y₁ 1 := by
              ext w; rcases eq_or_ne w y₀ with rfl | hwy
              · have hne01 : y₀ ≠ y₁ := fun h ↦ ne_of_lt hy₀_lt_y₁ (congrArg eσ h)
                simp [q_top, stepBodyTop, stdDegSubVar, p_top, Finsupp.single_eq_of_ne hne01]
              · simp [q_top, stepBodyTop, stdDegSubVar, p_top]
            rw [hz_eq, hsub1] at hq1_eq
            exact hzy₁ ((Finsupp.single_left_inj one_ne_zero).mp hq1_eq)
          refine Prod.Lex.left _ _ ?_
          exact lt_of_le_of_ne hle (fun h ↦ hne_tot (m.toSyn.injective h))
      · have hlt_qtop := (stepS hG hG_unit hG2 hhom eσ i L.γ L.lead_one L.lead_lt).property.2.2.2
          p_top y₀ hx₀_red hmin_y₀ q (by rwa [← L.s_eq]) hqb
        exact pairLt_trans hlt_qtop hqtop_lt
    · let mul0 := mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply])
        (Finsupp.single (chainLeadPair hG hG2 b') 1)
      change q ∈ (L.s 1 mul0).support at hq0
      rw [← Finsupp.sum_single mul0, Finsupp.sum, map_sum, Finsupp.mem_support_iff,
        finsupp_finset_sum_apply] at hq0
      obtain ⟨r, hr_supp, hne_r⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0
      have hqr : q ∈ (L.s 1 (Finsupp.single r 1)).support := by
        rw [Finsupp.mem_support_iff]; intro h0
        have hs1 : Finsupp.single r (mul0 r) = (mul0 r) • Finsupp.single r 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs1, LinearMap.map_smul, smul_apply, h0, smul_zero] at hne_r
        exact hne_r rfl
      have hle_qr := L.s_bound 1 r q hqr
      have hle_r := (mulMonomialGradedChain_single_bound hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) (chainLeadPair hG hG2 b')).1
        r hr_supp
      have hsnd_r := mulMonomialGradedChain_single_snd_eq hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) (chainLeadPair hG hG2 b') hr_supp
      have hne_r_tot : totExp r ≠ totExp (chainLeadPair hG hG2 b'') := by
        intro heq
        have hu_eq : r.1.val = Finsupp.single y₀ 1 + Finsupp.single y₁ 1 := by
          have h1 : r.1.val + chainMonomial (chainTail b') =
              Finsupp.single y₀ 1 + (Finsupp.single y₁ 1 + chainMonomial (chainTail b')) := by
            have h2 := heq
            rw [totExp_def, totExp_def] at h2
            simp only [chainLeadPair_fst_val, chainLeadPair_snd] at h2
            rw [hsnd_r, chainMonomial_eq_single_add_tail b'] at h2
            exact h2
          ext z
          have hz := congrArg (fun f : σ →₀ ℕ ↦ f z) h1
          simp only [add_apply] at hz ⊢; omega
        exact hstd12 (hu_eq ▸ r.1.property.1)
      have htot_eq : Finsupp.single y₀ 1 + totExp (chainLeadPair hG hG2 b') =
          totExp (chainLeadPair hG hG2 b'') := by
        rw [totExp_def, totExp_def]
        simp only [chainLeadPair_fst_val, chainLeadPair_snd]
        rw [chainMonomial_eq_single_add_tail b']
      rw [htot_eq] at hle_r
      have hlt_r : m.toSyn (totExp r) < m.toSyn (totExp (chainLeadPair hG hG2 b'')) :=
        lt_of_le_of_ne hle_r (fun h ↦ hne_r_tot (m.toSyn.injective h))
      refine Prod.Lex.left _ _ ?_
      exact lt_of_le_of_lt hle_qr hlt_r
  · let mulη := mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
      (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) η'
    change q ∈ (L.s 1 mulη).support at hqη
    rw [← Finsupp.sum_single mulη, Finsupp.sum, map_sum, Finsupp.mem_support_iff,
      finsupp_finset_sum_apply] at hqη
    obtain ⟨r, hr_supp, hne_r⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqη
    have hqr : q ∈ (L.s 1 (Finsupp.single r 1)).support := by
      rw [Finsupp.mem_support_iff]; intro h0
      have hs1 : Finsupp.single r (mulη r) = (mulη r) • Finsupp.single r 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs1, LinearMap.map_smul, smul_apply, h0, smul_zero] at hne_r
      exact hne_r rfl
    have hle_qr := L.s_bound 1 r q hqr
    dsimp only [mulη] at hr_supp
    rw [mulMonomialGradedChain_apply_eq_sum, Finsupp.mem_support_iff,
      finsupp_finset_sum_apply] at hr_supp
    obtain ⟨w, hw, hne_w⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_supp
    have hw_ne : w ≠ chainLeadPair hG hG2 b' := fun h ↦
      Finsupp.mem_support_iff.mp hw (by simp [η', h, L.lead_one b'])
    have hw_orig : w ∈ (L.γ b').support := by
      rw [Finsupp.mem_support_iff] at hw ⊢; simpa [η', hw_ne] using hw
    have hw_lt := L.lead_lt b' w hw_orig hw_ne
    have hr_w : r ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i 1 1
        (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) (Finsupp.single w 1)).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      have hs1 : Finsupp.single w (η' w) = (η' w) • Finsupp.single w 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs1, LinearMap.map_smul, smul_apply, h0, smul_zero] at hne_w
      exact hne_w rfl
    have hle_w := (mulMonomialGradedChain_single_bound hG hG_unit hhom eσ i 1 1
      (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) w).1 r hr_w
    have hsnd_w := mulMonomialGradedChain_single_snd_eq hG hG_unit hhom eσ i 1 1
      (Finsupp.single y₀ 1) (by simp [Finsupp.weight_apply]) w hr_w
    rcases Prod.lex_iff.mp hw_lt with hlt_w | ⟨heq_w, hch_w⟩
    · simp only [pairKey_fst] at hlt_w
      refine Prod.Lex.left _ _ ?_
      have hlt_tot : totExp r ≺[m] totExp (chainLeadPair hG hG2 b'') := by
        calc m.toSyn (totExp r)
            ≤ m.toSyn (Finsupp.single y₀ 1 + totExp w) := hle_w
          _ = m.toSyn (totExp w) + m.toSyn (Finsupp.single y₀ 1) := by rw [map_add, add_comm]
          _ < m.toSyn (totExp (chainLeadPair hG hG2 b')) +
                m.toSyn (Finsupp.single (chainHead b'') 1) :=
              add_lt_add_left hlt_w (m.toSyn (Finsupp.single y₀ 1))
          _ = m.toSyn (Finsupp.single y₀ 1 + totExp (chainLeadPair hG hG2 b')) := by
              rw [map_add, add_comm]
          _ = m.toSyn (totExp (chainLeadPair hG hG2 b'')) := by
              rw [totExp_def, totExp_def]
              simp only [chainLeadPair_fst_val, chainLeadPair_snd]
              rw [chainMonomial_eq_single_add_tail b']
      exact lt_of_le_of_lt hle_qr hlt_tot
    · simp only [pairKey_fst] at heq_w
      have hle_tot : totExp r ≼[m] totExp (chainLeadPair hG hG2 b'') := by
        calc m.toSyn (totExp r)
            ≤ m.toSyn (Finsupp.single y₀ 1 + totExp w) := hle_w
          _ = m.toSyn (totExp w) + m.toSyn (Finsupp.single y₀ 1) := by rw [map_add, add_comm]
          _ = m.toSyn (totExp (chainLeadPair hG hG2 b')) +
                m.toSyn (Finsupp.single (chainHead b'') 1) := by rw [heq_w]
          _ = m.toSyn (Finsupp.single y₀ 1 + totExp (chainLeadPair hG hG2 b')) := by
              rw [map_add, add_comm]
          _ = m.toSyn (totExp (chainLeadPair hG hG2 b'')) := by
              rw [totExp_def, totExp_def]
              simp only [chainLeadPair_fst_val, chainLeadPair_snd]
              rw [chainMonomial_eq_single_add_tail b']
      rcases lt_or_eq_of_le hle_tot with hlt_r | heq_r
      · exact Prod.Lex.left _ _ (lt_of_le_of_lt hle_qr hlt_r)
      · have heq_r' : totExp r = totExp (chainLeadPair hG hG2 b'') := m.toSyn.injective heq_r
        have hch_r : chainLt r.2 (chainTail b') := by rw [hsnd_w]; exact hch_w
        have hst := (stepS hG hG_unit hG2 hhom eσ i L.γ L.lead_one L.lead_lt).property.2.2.1
          (totExp (chainLeadPair hG hG2 b'')) (eσ (chainHead b')) (chainVec (chainTail b')) r
          heq_r' (by rwa [chainLt_def] at hch_r) q (by rwa [← L.s_eq])
        rcases hst with hlt' | ⟨heq', hch'⟩
        · exact Prod.Lex.left _ _ hlt'
        · have hk1 : (pairKey q).1 = (pairKey (chainLeadPair hG hG2 b'')).1 := by
            simp only [pairKey_fst, heq']
          change Prod.Lex _ _ ((pairKey q).1, (pairKey q).2)
            ((pairKey (chainLeadPair hG hG2 b'')).1, (pairKey (chainLeadPair hG hG2 b'')).2)
          rw [← hk1]
          refine Prod.Lex.right _ ?_
          rw [chainLt_def]
          simp only [pairKey_snd, chainLeadPair_snd]
          rw [chainVec_eq_cons (chainTail b'')]
          exact hch'

private theorem stepLevelData_exact {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ)
    (L : LevelData hG hG_unit hG2 hhom eσ i)
    (L' : LevelData hG hG_unit hG2 hhom eσ (i + 1))
    (hcomp : ∀ b'', diffGraded hG hG_unit hhom eσ i 1 L.γ (L'.γ b'') = 0)
    (d : ℕ) (γ : GradedChain m I eσ (i + 1) (d + 1))
    (hcycle : diffGraded hG hG_unit hhom eσ i (d + 1) L.γ γ = 0) :
    diffGraded hG hG_unit hhom eσ (i + 1) d L'.γ (L'.s d γ) = γ := by
  classical
  rw [← sub_eq_zero]
  by_contra hΔ_ne
  let Δ := γ - diffGraded hG hG_unit hhom eσ (i + 1) d L'.γ (L'.s d γ)
  have hΔ_ne' : Δ ≠ 0 := by
    intro h0; apply hΔ_ne
    dsimp only [Δ] at h0
    exact neg_eq_zero.mp (by rw [neg_sub]; exact h0)
  have hΔ_supp : Δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hΔ_ne'
  obtain ⟨p_max, hp_max_supp, hp_max⟩ := exists_pairLt_maximal Δ.support hΔ_supp
  have hp_nored : ¬ ∃ x, IsRedVar p_max x :=
    stepS_no_redVar hG hG_unit hG2 hhom eσ (i + 1) d L'.γ L'.lead_one L'.lead_lt γ p_max
      (by dsimp only [Δ] at hp_max_supp; rwa [L'.s_eq] at hp_max_supp)
  let y₀ := chainHead p_max.2
  let c₁ := chainTail p_max.2
  have hstd_uy₀ : p_max.1.val + Finsupp.single y₀ 1 ∈ m.standardMonomials I := by
    by_contra hnot
    obtain ⟨x, hx_supp, hx_nonstd⟩ :=
      exists_nonStd_pair_of_not_mem_standardMonomials hG hG2 p_max.1.property.1 hnot
    apply hp_nored
    let v : Fin (i + 2) → Fin (Fintype.card σ) :=
      Fin.cons (α := fun _ ↦ Fin (Fintype.card σ)) (eσ x) p_max.2.val
    have hv0 : eσ.symm (v 0) = x := by simp [v]
    have hv1 : eσ.symm (v 1) = y₀ := by simp [v, y₀, chainHead_def]
    have hx_nonstd' : Finsupp.single (eσ.symm (v 0)) 1 + Finsupp.single (eσ.symm (v 1)) 1 ∉
        m.standardMonomials I := by
      rw [hv0, hv1]; exact hx_nonstd
    refine ⟨x, hx_supp, p_max.2.property, Or.inr hx_nonstd', fun hstd ↦ absurd hstd hx_nonstd'⟩
  have hlead := diffGraded_leading hG hG_unit hG2 hhom eσ i (d + 1)
    L.γ L.lead_one L.lead_lt p_max.1 p_max.2 hstd_uy₀
  let r_lead : StdDeg m I (d + 2) × BackelinChain m I eσ i :=
    (⟨p_max.1.val + Finsupp.single y₀ 1, ⟨hstd_uy₀, by
      have hp2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p_max.1.val = d + 1 := p_max.1.property.2
      change Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) (p_max.1.val + Finsupp.single y₀ 1) = d + 2
      rw [map_add, hp2]; simp [Finsupp.weight_apply]⟩⟩, c₁)
  have hr_lead_tot : totExp r_lead = totExp p_max := by
    rw [totExp_def, totExp_def]
    simp only [r_lead, y₀, c₁, chainMonomial_eq_single_add_tail, add_assoc]
  have hΔ_cyc : diffGraded hG hG_unit hhom eσ i (d + 1) L.γ Δ = 0 := by
    dsimp only [Δ]
    rw [map_sub, hcycle,
      diffGraded_comp_eq_zero hG hG_unit hG2 hhom eσ i d L.γ L'.γ hcomp (L'.s d γ),
      sub_zero]
  have h0_eval : (diffGraded hG hG_unit hhom eσ i (d + 1) L.γ Δ) r_lead = 0 := by
    rw [hΔ_cyc, zero_apply]
  rw [← Finsupp.sum_single Δ, Finsupp.sum, map_sum] at h0_eval
  simp only [finsupp_finset_sum_apply] at h0_eval
  have h_other : ∃ q ∈ Δ.support, q ≠ p_max ∧
      r_lead ∈ (diffGraded hG hG_unit hhom eσ i (d + 1) L.γ (Finsupp.single q 1)).support := by
    by_contra! hall
    rw [Finset.sum_eq_single p_max] at h0_eval
    · have hs_max : Finsupp.single p_max (Δ p_max) = (Δ p_max) • Finsupp.single p_max 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs_max, LinearMap.map_smul, smul_apply, smul_eq_mul,
        hlead.1, mul_one] at h0_eval
      exact Finsupp.mem_support_iff.mp hp_max_supp h0_eval
    · intro q hq hqne
      have hnot_supp := hall q hq hqne
      have hs1 : Finsupp.single q (Δ q) = (Δ q) • Finsupp.single q 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs1, LinearMap.map_smul, smul_apply,
        Finsupp.notMem_support_iff.mp hnot_supp, smul_zero]
    · intro hnot
      exact absurd hp_max_supp hnot
  obtain ⟨q, hq_supp, hq_ne, hr_in_q⟩ := h_other
  rw [diffGraded_single, one_smul, mulMonomialGradedChain_apply_eq_sum] at hr_in_q
  have hr_in_q0 := Finsupp.mem_support_iff.mp hr_in_q
  simp only [finsupp_finset_sum_apply] at hr_in_q0
  obtain ⟨w, hw_supp, hne_w⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_in_q0
  have hr_in_w : r_lead ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i (d + 1) 1
      q.1.val q.1.property.2 (Finsupp.single w 1)).support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    have hs1 : Finsupp.single w (L.γ q.2 w) = (L.γ q.2 w) • Finsupp.single w 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs1, LinearMap.map_smul, smul_apply, h0, smul_zero] at hne_w
    exact hne_w rfl
  have hr_snd : c₁ = w.2 :=
    mulMonomialGradedChain_single_snd_eq hG hG_unit hhom eσ i (d + 1) 1
      q.1.val q.1.property.2 w hr_in_w
  have hr_le_w := (mulMonomialGradedChain_single_bound hG hG_unit hhom eσ i (d + 1) 1
    q.1.val q.1.property.2 w).1 r_lead hr_in_w
  have hw_bound : totExp w ≼[m] chainMonomial q.2 ∧
      (totExp w = chainMonomial q.2 →
        w = chainLeadPair hG hG2 q.2 ∨ chainLt w.2 (chainTail q.2)) := by
    by_cases hw_lead : w = chainLeadPair hG hG2 q.2
    · exact ⟨le_of_eq (by rw [hw_lead, totExp_chainLeadPair]), fun _ ↦ Or.inl hw_lead⟩
    · have hw_lt := L.lead_lt q.2 w hw_supp hw_lead
      rcases Prod.lex_iff.mp hw_lt with hlt | ⟨heq, hch⟩
      · refine ⟨le_of_lt ?_, fun heq0 ↦ absurd (congrArg m.toSyn heq0) (ne_of_lt ?_)⟩
        · rw [← totExp_chainLeadPair hG hG2 q.2]; exact hlt
        · rw [← totExp_chainLeadPair hG hG2 q.2]; exact hlt
      · refine ⟨le_of_eq ?_, fun _ ↦ Or.inr hch⟩
        rw [← totExp_chainLeadPair hG hG2 q.2]; exact heq
  have hp_le_q : totExp p_max ≼[m] totExp q := by
    rw [← hr_lead_tot]
    refine hr_le_w.trans ?_
    conv_rhs => rw [totExp_def]
    rw [map_add, map_add]
    exact add_le_add (le_refl (m.toSyn q.1.val)) hw_bound.1
  have hp_eq_q : totExp p_max = totExp q := by
    apply m.toSyn.injective
    refine le_antisymm hp_le_q ?_
    by_contra hnot
    exact hp_max q hq_supp (Prod.Lex.left _ _ (lt_of_not_ge hnot))
  have hw_tot_eq : totExp w = chainMonomial q.2 := by
    apply m.toSyn.injective
    refine le_antisymm hw_bound.1 ?_
    by_contra hnot
    have hlt_w : m.toSyn (totExp w) < m.toSyn (chainMonomial q.2) := lt_of_not_ge hnot
    have hlt_tot : m.toSyn (totExp p_max) < m.toSyn (totExp q) := by
      rw [← hr_lead_tot]
      refine lt_of_le_of_lt hr_le_w ?_
      conv_rhs => rw [totExp_def]
      rw [map_add, map_add]
      exact add_lt_add_of_le_of_lt (le_refl (m.toSyn q.1.val)) hlt_w
    exact ne_of_lt hlt_tot (congrArg m.toSyn hp_eq_q)
  have hnot_ch_lt : ¬ chainLt p_max.2 q.2 := by
    intro hch
    have hk1 : (pairKey p_max).1 = (pairKey q).1 := by simp only [pairKey_fst, hp_eq_q]
    apply hp_max q hq_supp
    change Prod.Lex _ _ ((pairKey p_max).1, (pairKey p_max).2) ((pairKey q).1, (pairKey q).2)
    rw [← hk1]; exact Prod.Lex.right _ hch
  rcases hw_bound.2 hw_tot_eq with hw_lead | hch_tail
  · have hc₁_eq : c₁ = chainTail q.2 := by rw [hr_snd, hw_lead, chainLeadPair_snd]
    let z₀ := chainHead q.2
    have hq_exp : q.1.val + Finsupp.single z₀ 1 = p_max.1.val + Finsupp.single y₀ 1 := by
      have h1 : q.1.val + (Finsupp.single z₀ 1 + chainMonomial (chainTail q.2)) =
          p_max.1.val + (Finsupp.single y₀ 1 + chainMonomial c₁) := by
        simpa [totExp_def, z₀, y₀, c₁, chainMonomial_eq_single_add_tail] using hp_eq_q.symm
      rw [← hc₁_eq] at h1
      ext x
      have hx := congrArg (fun f : σ →₀ ℕ ↦ f x) h1
      simp only [add_apply] at hx ⊢; omega
    have hzy_ne : z₀ ≠ y₀ := by
      intro hzy
      apply hq_ne
      have hb_eq : q.2 = p_max.2 :=
        chainExt_of_head_tail (by simpa [z₀, y₀] using hzy) hc₁_eq.symm
      have hu_eq : q.1 = p_max.1 := by
        apply Subtype.ext; ext x
        have hx := congrArg (fun f : σ →₀ ℕ ↦ f x) hq_exp
        rw [hzy] at hx; simp only [add_apply] at hx ⊢; omega
      exact Prod.ext hu_eq hb_eq
    have hz₀_lt_y₀ : eσ z₀ < eσ y₀ := by
      rcases lt_trichotomy (eσ z₀) (eσ y₀) with hlt | heq | hgt
      · exact hlt
      · exact absurd (eσ.injective heq) hzy_ne
      · exfalso; apply hnot_ch_lt
        rw [chainLt_def]
        rw [chainVec_eq_cons p_max.2, chainVec_eq_cons q.2]
        change vecRevLexLt (Fin.cons (eσ y₀) (chainVec c₁))
          (Fin.cons (eσ z₀) (chainVec (chainTail q.2)))
        rw [← hc₁_eq]
        exact vecRevLexLt_cons_of_eq_tail hgt (chainVec c₁)
    have hz₀_supp : z₀ ∈ p_max.1.val.support := by
      rw [Finsupp.mem_support_iff]
      have hz := congrArg (fun f : σ →₀ ℕ ↦ f z₀) hq_exp
      simp only [add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hzy_ne] at hz
      omega
    apply hp_nored
    refine ⟨z₀, hz₀_supp, p_max.2.property,
      Or.inl (by simpa [y₀, chainHead_def] using hz₀_lt_y₀), fun _ ↦ ?_⟩
    simp only [Fin.cons_zero, Fin.cons_succ]
    cases i with
    | zero => trivial
    | succ j =>
      have hvec_eq : Fin.cons (eσ z₀) (chainVec (chainTail p_max.2)) = chainVec q.2 := by
        rw [chainVec_eq_cons q.2, ← hc₁_eq]
      change IsBackelinChain eσ (Fin.cons (eσ z₀) (chainVec (chainTail p_max.2)))
      rw [hvec_eq]
      exact q.2.property
  · apply hnot_ch_lt
    rw [chainLt_def]
    rw [chainVec_eq_cons p_max.2, chainVec_eq_cons q.2]
    change vecRevLexLt (Fin.cons (eσ y₀) (chainVec c₁))
      (Fin.cons (eσ (chainHead q.2)) (chainVec (chainTail q.2)))
    rw [hr_snd]
    exact vecRevLexLt_cons_of_vecRevLexLt (eσ y₀) (eσ (chainHead q.2)) hch_tail

private noncomputable def stepLevelData {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ)
    (prev : LevelChain hG hG_unit hG2 hhom eσ i) :
    { c : LevelChain hG hG_unit hG2 hhom eσ (i + 1) // c.prevGamma = prev.curr.γ } := by
  classical
  let L := prev.curr
  have hex := prev.exact
  let δOf (b'' : BackelinChain m I eσ (i + 2)) : GradedChain m I eσ i 2 :=
    diffGraded hG hG_unit hhom eσ i 1 L.γ (Finsupp.single (chainLeadPair hG hG2 b'') 1)
  have hδ_cyc : ∀ b'', diffGraded hG hG_unit hhom eσ i 1 L.γ (L.s 1 (δOf b'')) = δOf b'' := by
    intro b''
    cases i with
    | zero => exact hex 1 (δOf b'') trivial
    | succ j =>
      exact hex 1 (δOf b'') (diffGraded_comp_eq_zero hG hG_unit hG2 hhom eσ j 1
        prev.prevGamma L.γ prev.comp_eq_zero (Finsupp.single (chainLeadPair hG hG2 b'') 1))
  let γ' : BackelinChain m I eσ (i + 2) → GradedChain m I eσ (i + 1) 1 :=
    fun b'' ↦ Finsupp.single (chainLeadPair hG hG2 b'') 1 - L.s 1 (δOf b'')
  have hlead1' : ∀ b'', γ' b'' (chainLeadPair hG hG2 b'') = 1 := by
    intro b''
    have hnot : chainLeadPair hG hG2 b'' ∉ (L.s 1 (δOf b'')).support :=
      fun h ↦ pairLt_irrefl _ (stepLevelData_s_bound hG hG_unit hG2 hhom eσ i L b'' _ h)
    simp [γ', Finsupp.notMem_support_iff.mp hnot]
  have hlead_lt' : ∀ b'' q, q ∈ (γ' b'').support → q ≠ chainLeadPair hG hG2 b'' →
      pairLt q (chainLeadPair hG hG2 b'') := by
    intro b'' q hq hne
    have hq0 : γ' b'' q ≠ 0 := Finsupp.mem_support_iff.mp hq
    simp only [γ', sub_apply, Finsupp.single_eq_of_ne hne, zero_sub, neg_ne_zero] at hq0
    exact stepLevelData_s_bound hG hG_unit hG2 hhom eσ i L b'' q
      (Finsupp.mem_support_iff.mpr hq0)
  let st' := stepS hG hG_unit hG2 hhom eσ (i + 1) γ' hlead1' hlead_lt'
  let L' : LevelData hG hG_unit hG2 hhom eσ (i + 1) := ⟨γ', st'.val, hlead1', hlead_lt', rfl⟩
  have hcomp : ∀ b'', diffGraded hG hG_unit hhom eσ i 1 L.γ (L'.γ b'') = 0 := by
    intro b''; dsimp only [L', γ']; rw [map_sub, hδ_cyc b'', sub_self]
  exact ⟨.succ L.γ L' hcomp (stepLevelData_exact hG hG_unit hG2 hhom eσ i L L' hcomp),
    by simp only [LevelChain.prevGamma, L]⟩

end Froberg

section Main

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k] {σ : Type*} [Finite σ]

/-- **Fröberg's Theorem** (Fröberg 1975; Backelin 1982).
If an ideal `I : Ideal (MvPolynomial σ k)` over a field `k` admits a Gröbner basis `G` consisting
of homogeneous polynomials of total degree `2` with respect to some monomial order `m`, then
`MvPolynomial σ k ⧸ I` is a Koszul algebra. -/
theorem IsKoszulQuotient.of_hasQuadraticGroebnerBasis
    {I : Ideal (MvPolynomial σ k)} {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I)
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2) :
    IsKoszulQuotient k I := by
  classical
  have := Fintype.ofFinite σ
  let 𝒜 := weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))
  have hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g) := fun g _ hg0 ↦
    (m.leadingCoeff_ne_zero_iff.mpr hg0).isUnit
  have hhom : I.IsHomogeneous 𝒜 := hG.isHomogeneous fun g hg ↦ ⟨2, hG2 g hg⟩
  have hI_ne_top : I ≠ ⊤ := by
    intro hI_top
    have h1 : (1 : MvPolynomial σ k) ∈ I := hI_top ▸ Submodule.mem_top
    obtain ⟨g, hgG, hg0, hgle⟩ :=
      ((m.isGroebnerBasis_iff_forall_exists_degree_le_degree hG_unit).mp hG).2
        (1 : MvPolynomial σ k) h1 one_ne_zero
    have hm1 : m.degree (1 : MvPolynomial σ k) = 0 := m.degree_one
    have hg_deg0 : m.degree g = 0 := by
      rw [hm1] at hgle
      exact Finsupp.ext fun z ↦ Nat.eq_zero_of_le_zero (hgle z)
    have hwt2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) (m.degree g) = 2 :=
      hG2 g hgG (MvPolynomial.mem_support_iff.mp (m.degree_mem_support hg0))
    rw [hg_deg0, map_zero] at hwt2
    exact absurd hwt2 (by decide)
  obtain ⟨eσ, _⟩ := exists_monotone_equiv m
  let res : ∀ i : ℕ, LevelChain hG hG_unit hG2 hhom eσ i :=
    Nat.rec (levelDataZero hG hG_unit hG2 hhom eσ) fun i prev ↦
      (stepLevelData hG hG_unit hG2 hhom eσ i prev).val
  have hprev_gamma : ∀ i, (res (i + 1)).prevGamma = (res i).curr.γ := fun i ↦
    (stepLevelData hG hG_unit hG2 hhom eσ i (res i)).property
  have hcomp : ∀ i b',
      diffGraded hG hG_unit hhom eσ i 1 (res i).curr.γ ((res (i + 1)).curr.γ b') = 0 :=
    fun i b' ↦ by
      have h := (res (i + 1)).comp_eq_zero b'
      rwa [hprev_gamma i] at h
  let M : ∀ i, BackelinChain m I eσ (i + 1) → BackelinChain m I eσ i → (σ → k) :=
    fun i ↦ Classical.choose (exists_coeff_of_gradedChain1 hG hG2 eσ i (res i).curr.γ) i
  have hM : ∀ i b', koszulDiff I (BackelinChain m I eσ) M i (Finsupp.single b' 1) =
      evalGraded i 1 ((res i).curr.γ b') :=
    fun i ↦ Classical.choose_spec (exists_coeff_of_gradedChain1 hG hG2 eσ i (res i).curr.γ)
  refine ⟨hI_ne_top, hhom, BackelinChain m I eσ, instFiniteBackelinChain m I eσ,
    backelinChainZeroEquiv m I eσ, M, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.comp_apply]
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | single b' a =>
        have hs : Finsupp.single b' a = a • Finsupp.single b' 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, hM 0 b', map_smul]
        refine Submodule.smul_mem _ a ?_
        rw [← Finsupp.sum_single ((res 0).curr.γ b'), Finsupp.sum, map_sum, map_sum]
        refine Submodule.sum_mem _ fun p _ ↦ ?_
        rw [evalGraded_single, LinearMap.map_smul_of_tower,
          ← algebraMap_smul (MvPolynomial σ k ⧸ I)]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨x, hx⟩ := exists_single_of_weight_eq_one p.1.property.2
        have hmon : (monomial p.1.val (1 : k)) = X x := by rw [hx]; rfl
        rw [map_smul, Finsupp.linearCombination_single, hmon]
        simp only [smul_eq_mul, mul_one]
        exact Ideal.subset_span ⟨x, rfl⟩
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      let b' : BackelinChain m I eσ 1 := ⟨fun _ ↦ eσ x, trivial⟩
      refine ⟨Finsupp.single b' 1, ?_⟩
      rw [LinearMap.comp_apply, hM 0 b']
      have hγ0 : (res 0).curr.γ b' =
          Finsupp.single (chainLeadPair hG hG2 b') (1 : k) :=
        levelDataZero_curr_γ hG hG_unit hG2 hhom eσ b'
      rw [hγ0, evalGraded_single, one_smul]
      have hhead : chainHead b' = x := by rw [chainHead_def]; exact eσ.symm_apply_apply x
      rw [map_smul, Finsupp.linearCombination_single]
      simp [hhead, X]
  · intro i
    have := Fintype.ofFinite (BackelinChain m I eσ (i + 1))
    apply le_antisymm
    · intro w hw
      rw [LinearMap.mem_ker] at hw
      let lift : BackelinChain m I eσ (i + 1) → MvPolynomial σ k :=
        fun b ↦ Classical.choose (Ideal.Quotient.mk_surjective (w b))
      have hlift : ∀ b, Ideal.Quotient.mk I (lift b) = w b :=
        fun b ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective (w b))
      let D : Finset ℕ := Finset.univ.biUnion fun b ↦ (DirectSum.decompose 𝒜 (lift b)).support
      let wd (d : ℕ) : BackelinChain m I eσ (i + 1) →₀ (MvPolynomial σ k ⧸ I) :=
        Finsupp.onFinset Finset.univ
          (fun b ↦ Ideal.Quotient.mk I (DirectSum.decompose 𝒜 (lift b) d : MvPolynomial σ k))
          (fun _ _ ↦ Finset.mem_univ _)
      have hw_sum : w = ∑ d ∈ D, wd d := by
        ext b
        rw [finsupp_finset_sum_apply]
        simp only [wd, Finsupp.onFinset_apply]
        rw [← map_sum, ← hlift b]
        congr 1
        have hsub : (DirectSum.decompose 𝒜 (lift b)).support ⊆ D :=
          Finset.subset_biUnion_of_mem (fun b ↦ (DirectSum.decompose 𝒜 (lift b)).support)
            (Finset.mem_univ b)
        rw [← Finset.sum_subset hsub (fun d _ hd ↦ by
          simp [DFinsupp.notMem_support_iff.mp hd])]
        exact (DirectSum.sum_support_decompose 𝒜 (lift b)).symm
      have hwd_mem : ∀ (d : ℕ) (b : BackelinChain m I eσ (i + 1)),
          wd d b ∈ (𝒜 d).map (Ideal.Quotient.mkₐ k I).toLinearMap := by
        intro d b
        simp only [wd, Finsupp.onFinset_apply]
        exact Submodule.mem_map.mpr
          ⟨(DirectSum.decompose 𝒜 (lift b) d : MvPolynomial σ k),
           (DirectSum.decompose 𝒜 (lift b) d).property, rfl⟩
      let γd (d : ℕ) : GradedChain m I eσ (i + 1) d :=
        Classical.choose
          (exists_gradedChain_of_mem_deg hG hG_unit hhom eσ (i + 1) d (wd d) (hwd_mem d))
      have hγd : ∀ d, evalGraded (i + 1) d (γd d) = wd d :=
        fun d ↦ Classical.choose_spec
          (exists_gradedChain_of_mem_deg hG hG_unit hhom eσ (i + 1) d (wd d) (hwd_mem d))
      have hdiff_zero : ∀ d ∈ D,
          diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d) = 0 := by
        intro d₀ hd₀
        apply evalGraded_injective hG hG_unit hhom eσ i (d₀ + 1)
        rw [map_zero]
        ext b
        rw [zero_apply]
        have hsum_b : (∑ d ∈ D, evalGraded i (d + 1)
            (diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d)) b) = 0 := by
          rw [← finsupp_finset_sum_apply]
          have h1 : (∑ d ∈ D, evalGraded i (d + 1)
              (diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d))) =
              koszulDiff I (BackelinChain m I eσ) M i w := by
            rw [hw_sum, map_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [evalGraded_diffGraded hG hG_unit hhom eσ i d (res i).curr.γ M (hM i) (γd d), hγd d]
          rw [h1, hw, zero_apply]
        let q_of (d : ℕ) : MvPolynomial σ k :=
          Classical.choose (Submodule.mem_map.mp (evalGraded_mem_deg i (d + 1)
            (diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d)) b))
        have hq_mem (d : ℕ) : q_of d ∈ 𝒜 (d + 1) :=
          (Classical.choose_spec (Submodule.mem_map.mp (evalGraded_mem_deg i (d + 1)
            (diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d)) b))).1
        have hq_mk (d : ℕ) : Ideal.Quotient.mk I (q_of d) =
            evalGraded i (d + 1) (diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d)) b :=
          (Classical.choose_spec (Submodule.mem_map.mp (evalGraded_mem_deg i (d + 1)
            (diffGraded hG hG_unit hhom eσ i d (res i).curr.γ (γd d)) b))).2
        have hP_mem : (∑ d ∈ D, q_of d) ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
          simpa [hq_mk] using hsum_b
        have hcomp_mem :
            (DirectSum.decompose 𝒜 (∑ d ∈ D, q_of d) (d₀ + 1) : MvPolynomial σ k) ∈ I :=
          hhom (d₀ + 1) hP_mem
        have hcomp_eq : (DirectSum.decompose 𝒜 (∑ d ∈ D, q_of d) (d₀ + 1) : MvPolynomial σ k) =
            q_of d₀ := by
          change ((DirectSum.decomposeAddEquiv 𝒜 (∑ d ∈ D, q_of d) (d₀ + 1) : MvPolynomial σ k)) = _
          rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum]
          simp only [DirectSum.decomposeAddEquiv_apply]
          rw [Finset.sum_eq_single d₀
            (fun d _ hdd₀ ↦ by
              have hne : d + 1 ≠ d₀ + 1 := Nat.succ_inj.ne.mpr hdd₀
              exact DirectSum.decompose_of_mem_ne 𝒜 (hq_mem d) hne)
            (fun hnot ↦ absurd hd₀ hnot)]
          exact DirectSum.decompose_of_mem_same 𝒜 (hq_mem d₀)
        rw [← hq_mk d₀, Ideal.Quotient.eq_zero_iff_mem, ← hcomp_eq]
        exact hcomp_mem
      have hwd_in_range : ∀ d ∈ D,
          wd d ∈ LinearMap.range (koszulDiff I (BackelinChain m I eσ) M (i + 1)) := by
        intro d hd
        cases d with
        | zero =>
          have hγ0 : γd 0 = 0 := by
            by_contra hγ0_ne
            let S0 := (γd 0).support.image (fun p ↦ chainLeadPair hG hG2 p.2)
            have hS0 : S0.Nonempty :=
              (Finsupp.support_nonempty_iff.mpr hγ0_ne).image _
            obtain ⟨q_lead, hq_lead_mem, hq_lead_max⟩ := exists_pairLt_maximal S0 hS0
            obtain ⟨p_max, hp_max_supp, rfl⟩ := Finset.mem_image.mp hq_lead_mem
            have hp_u0 : p_max.1.val = 0 := by
              have hw0 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p_max.1.val = 0 := p_max.1.property.2
              ext z; by_contra hnz
              have hpos : 1 ≤ p_max.1.val z := Nat.pos_of_ne_zero hnz
              have hle : p_max.1.val z ≤ Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p_max.1.val := by
                simpa [Finsupp.weight_apply, Finsupp.sum] using
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hnz)
              omega
            have heval0 : (diffGraded hG hG_unit hhom eσ i 0 (res i).curr.γ (γd 0))
                (chainLeadPair hG hG2 p_max.2) = 0 := by
              rw [hdiff_zero 0 hd, zero_apply]
            rw [← Finsupp.sum_single (γd 0), Finsupp.sum, map_sum,
              finsupp_finset_sum_apply] at heval0
            have hdiff_single : ∀ p : StdDeg m I 0 × BackelinChain m I eσ (i + 1),
                diffGraded hG hG_unit hhom eσ i 0 (res i).curr.γ (Finsupp.single p 1) =
                  (res i).curr.γ p.2 := by
              intro p
              have hpu0 : p.1.val = 0 := by
                have hw0 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p.1.val = 0 := p.1.property.2
                ext z; by_contra hnz
                have hpos : 1 ≤ p.1.val z := Nat.pos_of_ne_zero hnz
                have hle : p.1.val z ≤ Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p.1.val := by
                  simpa [Finsupp.weight_apply, Finsupp.sum] using
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finsupp.mem_support_iff.mpr hnz)
                omega
              rw [diffGraded_single, one_smul]
              apply evalGraded_injective hG hG_unit hhom eσ i 1
              rw [evalGraded_mulMonomialGradedChain hG hG_unit hhom eσ i 0 1 p.1.val p.1.property.2
                ((res i).curr.γ p.2), hpu0, MvPolynomial.monomial_zero', map_one, map_one, one_smul]
            have hsum_single := Finset.sum_eq_single p_max
              (fun p hp hpne ↦ by
                have hpu0 : p.1.val = 0 := by
                  have hw0 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p.1.val = 0 := p.1.property.2
                  ext z; by_contra hnz
                  have hpos : 1 ≤ p.1.val z := Nat.pos_of_ne_zero hnz
                  have hle : p.1.val z ≤ Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p.1.val := by
                    simpa [Finsupp.weight_apply, Finsupp.sum] using
                      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                        (Finsupp.mem_support_iff.mpr hnz)
                  omega
                have hpb_ne : p.2 ≠ p_max.2 := fun hpb ↦
                  hpne (Prod.ext (Subtype.ext (hpu0.trans hp_u0.symm)) hpb)
                have hs1 : Finsupp.single p ((γd 0) p) = ((γd 0) p) • Finsupp.single p 1 := by
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
                change ((diffGraded hG hG_unit hhom eσ i 0 (res i).curr.γ
                  (Finsupp.single p ((γd 0) p))) (chainLeadPair hG hG2 p_max.2)) = 0
                rw [hs1, LinearMap.map_smul, smul_apply, smul_eq_mul, hdiff_single p]
                have hnot_q : chainLeadPair hG hG2 p_max.2 ∉ ((res i).curr.γ p.2).support := by
                  intro hqin
                  have hq_ne_lead : chainLeadPair hG hG2 p_max.2 ≠ chainLeadPair hG hG2 p.2 := by
                    intro heq
                    apply hpb_ne
                    have hhead_eq : chainHead p_max.2 = chainHead p.2 := by
                      have h1 := congrArg (fun r ↦ r.1.val) heq
                      simp only [chainLeadPair_fst_val] at h1
                      exact (Finsupp.single_left_inj one_ne_zero).mp h1
                    have htail_eq : chainTail p_max.2 = chainTail p.2 := congrArg Prod.snd heq
                    exact (chainExt_of_head_tail hhead_eq htail_eq).symm
                  exact hq_lead_max (chainLeadPair hG hG2 p.2)
                    (Finset.mem_image_of_mem _ hp)
                    ((res i).curr.lead_lt p.2 _ hqin hq_ne_lead)
                rw [Finsupp.notMem_support_iff.mp hnot_q, mul_zero])
              (fun hnot ↦ absurd hp_max_supp hnot)
            have hs_max : Finsupp.single p_max ((γd 0) p_max) =
                ((γd 0) p_max) • Finsupp.single p_max 1 := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hsum_single, hs_max, LinearMap.map_smul, smul_apply,
              smul_eq_mul, hdiff_single p_max, (res i).curr.lead_one p_max.2, mul_one] at heval0
            exact Finsupp.mem_support_iff.mp hp_max_supp heval0
          rw [← hγd 0, hγ0, map_zero]
          exact Submodule.zero_mem _
        | succ d =>
          have hex_d : diffGraded hG hG_unit hhom eσ (i + 1) d (res (i + 1)).curr.γ
              ((res (i + 1)).curr.s d (γd (d + 1))) = γd (d + 1) :=
            (res (i + 1)).exact d (γd (d + 1)) (by
              dsimp only; rw [hprev_gamma i]; exact hdiff_zero (d + 1) hd)
          refine ⟨evalGraded (i + 2) d ((res (i + 1)).curr.s d (γd (d + 1))), ?_⟩
          rw [← evalGraded_diffGraded hG hG_unit hhom eσ (i + 1) d (res (i + 1)).curr.γ
            M (hM (i + 1)), hex_d, hγd (d + 1)]
      rw [hw_sum]
      exact Submodule.sum_mem _ hwd_in_range
    · rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
      | single b'' a =>
        have hs : Finsupp.single b'' a = a • Finsupp.single b'' 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, map_smul, hM (i + 1) b'',
          ← evalGraded_diffGraded hG hG_unit hhom eσ i 1 (res i).curr.γ M (hM i),
          hcomp i b'', map_zero, smul_zero]

/-- Over `ℚ`, the quadratic hypersurface quotient `ℚ[x, y] ⧸ (x * y)` is a Koszul algebra. -/
theorem isKoszulQuotient_witness_quadric :
    IsKoszulQuotient ℚ (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
  classical
  let g₀ : MvPolynomial (Fin 2) ℚ := X 0 * X 1
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span ({g₀} : Set _)
  let G : Set (MvPolynomial (Fin 2) ℚ) := {g₀}
  have hg₀_eq : g₀ = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by simp [g₀, X]
  have hg₀_ne : g₀ ≠ 0 := by rw [hg₀_eq]; exact monomial_eq_zero.not.mpr one_ne_zero
  have hG : (MonomialOrder.lex (σ := Fin 2)).IsGroebnerBasis G I := by
    rw [MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree]
    · refine ⟨Ideal.subset_span, fun p hpI hp0 ↦ ?_⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hpI
      refine ⟨g₀, Set.mem_singleton g₀, hg₀_ne, ?_⟩
      rw [MonomialOrder.degree_mul hg₀_ne (right_ne_zero_of_mul hp0)]
      exact le_self_add
    · rintro g ⟨rfl⟩ _
      rw [hg₀_eq, MonomialOrder.leadingCoeff_monomial]
      exact isUnit_one
  refine IsKoszulQuotient.of_hasQuadraticGroebnerBasis hG ?_
  rintro _ ⟨rfl⟩
  exact (isHomogeneous_X (R := ℚ) (0 : Fin 2)).mul (isHomogeneous_X (R := ℚ) (1 : Fin 2))

end Main

end MvPolynomial

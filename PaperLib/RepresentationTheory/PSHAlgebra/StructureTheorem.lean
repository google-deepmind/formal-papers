module

public import PaperLib.RepresentationTheory.PSHAlgebra.SchurElement
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Corner

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pieri's Rule, Global Tensor-Product Structure Theorem, and Adjoint Row-Length Criterion

Zelevinsky's classification of positive self-adjoint Hopf (PSH) algebras and adjoint row-length
vanishing criterion under standard Lean axioms:
- Pieri's rule (`mul_ofBasis_schurElem`) and its adjoint (`adj_ofBasis_schurElem`) on Schur
  elements, together with the single-primitive bijection `schurBasisEquiv` identifying Young
  diagrams with all pure-$\rho$ basis elements of $P$.
- Finitely supported Young-diagram parameters `Param`, weighted degree `Param.deg`, factorwise
  erasure `Param.erase`, carrier evaluation `Param.evalCarrier`, and the global tensor-product
  bijection `paramEquiv` identifying `{lam : P.Param // lam.deg = n}` with `P.Ω n`.
- Top-row deletion `deleteTopRow` on Young diagrams and Zelevinsky's adjoint row-length theorem:
  $\mathrm{adj}(h_{d_0}(\rho))(w_{\rho, d}) = w_{\rho, \overline{d}}$
  (`adj_compGen_rowLen_zero_schurElem`),
  $\mathrm{adj}(h_k(\rho))(w_{\rho, d}) = 0 \iff d_0 < k$ (`adj_compGen_schurElem_eq_zero_iff`),
  and the global factorwise adjoint formula and vanishing criterion (`adj_compGen_evalCarrier`,
  `adj_compGen_evalCarrier_eq_zero_iff`).

## Main declarations

- `RepresentationTheory.PSHAlgebra.outerCorners`,
  `RepresentationTheory.PSHAlgebra.innerCorners`,
  `RepresentationTheory.PSHAlgebra.mul_ofBasis_schurElem`,
  `RepresentationTheory.PSHAlgebra.adj_ofBasis_schurElem`,
  `RepresentationTheory.PSHAlgebra.schurBasisEquiv`: outer and inner corner extensions/erasures,
  Pieri's rule, and the single-primitive bijection between Young diagrams and pure-$\rho$ basis
  elements.
- `RepresentationTheory.PSHAlgebra.Param`, `RepresentationTheory.PSHAlgebra.Param.support`,
  `RepresentationTheory.PSHAlgebra.Param.deg`, `RepresentationTheory.PSHAlgebra.Param.erase`,
  `RepresentationTheory.PSHAlgebra.Param.evalCarrier`,
  `RepresentationTheory.PSHAlgebra.paramEquiv`,
  `RepresentationTheory.PSHAlgebra.ofBasis_paramEquiv`: finitely supported Young-diagram
  parameters and the global tensor-product structure theorem.
- `RepresentationTheory.PSHAlgebra.deleteTopRow`,
  `RepresentationTheory.PSHAlgebra.rowLen_deleteTopRow`,
  `RepresentationTheory.PSHAlgebra.card_deleteTopRow`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_rowLen_zero_schurElem`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_schurElem_eq_zero_iff`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_evalCarrier`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_evalCarrier_eq_zero_iff`: top-row deletion and
  Zelevinsky's single-primitive and global adjoint row-length criteria.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory.PSHAlgebra

/-! ### Pieri's rule and single-primitive bijection -/

section SinglePrimBijection

variable {P : PSHAlgebra} {ρ : P.Primitive}

private lemma prod_X_pow_eq_monomial_fin {N : ℕ} (f : Fin N → ℕ) :
    (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ f j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : ℤ) := by
  have hprod_mon : ∀ (s : Finset (Fin N)) (g : Fin N → (Fin N →₀ ℕ)),
      ∏ i ∈ s, (MvPolynomial.monomial (g i) (1 : ℤ) : MvPolynomial (Fin N) ℤ) =
        MvPolynomial.monomial (∑ i ∈ s, g i) 1 := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        MvPolynomial.monomial_mul_monomial, mul_one]
  simp_rw [MvPolynomial.X_pow_eq_monomial]
  rw [hprod_mon Finset.univ (fun j ↦ Finsupp.single j (f j))]; congr 2; apply Finsupp.ext; intro j
  simp [Finsupp.single_apply]

private lemma rowLen_eq_zero_of_colLen_le {d : YoungDiagram} {N i : ℕ}
    (hN : d.colLen 0 ≤ N) (hi : N ≤ i) : d.rowLen i = 0 := by
  by_contra hne
  have := d.mem_iff_lt_colLen.mp (d.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
  omega

private lemma inner_ofBasis_mul_schurElem (s : P.PrimSplit ρ) {d d' : YoungDiagram}
    [Decidable (d ≤ d')] (hcard : d'.card = d.card + 1) :
    P.inner (P.ofBasis ρ.val * schurElem s d) (schurElem s d') = if d ≤ d' then 1 else 0 := by
  classical
  set s' := s.swap
  set d₁ := d.transpose
  set d₂ := d'.transpose
  set N := max (d₁.colLen 0) (d₂.colLen 0) + 1
  have hN1 : d₁.colLen 0 ≤ N := by omega
  have hN2 : d₂.colLen 0 ≤ N := by omega
  have hsd : schurElem s d = jacobiTrudi (elemGen s') d := rfl
  have hsd' : schurElem s d' = jacobiTrudi (compGen s') d₂ := by
    rw [← d'.transpose_transpose, ← schurElem_swap]; rfl
  rw [← elemGen_one s', hsd, hsd']
  let μ : Fin N → ℕ := fun j ↦ d₂.rowLen j.val + N - 1 - j.val
  let dμ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  set r := d.colLen 0
  have hLHS :
      P.inner (elemGen s' 1 * jacobiTrudi (elemGen s') d) (jacobiTrudi (compGen s') d₂) =
        (elemSymPoly N 1 * jacobiTrudi (elemSymPoly N) d * vandermondePoly N).coeff dμ := by
    rw [jacobiTrudi_def (elemGen s') d, ← Matrix.det_transpose, Matrix.det_apply,
      jacobiTrudi_eq_det_of_le (compGen_zero s') hN2, ← Matrix.det_transpose, Matrix.det_apply,
      jacobiTrudi_def (elemSymPoly N) d, ← Matrix.det_transpose, Matrix.det_apply,
      vandermondePoly_def, altPoly_def, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    conv_lhs => rw [Finset.mul_sum, inner_sum_left]
    have hmul_sum := Finset.mul_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
      (f := fun σ ↦ Equiv.Perm.sign σ •
        ∏ i : Fin r, if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
          elemSymPoly N ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
        else 0) (a := elemSymPoly N 1)
    rw [hmul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    simp only [Units.smul_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_smul_comm, mul_smul_comm, inner_zsmul_left, inner_sum_right,
      smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [inner_zsmul_right, mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply]
    congr 1
    by_cases hα : ∀ i : Fin r,
        (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)
    · let α₀ : Fin r → ℕ := fun i ↦
        ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
      let α : Fin (r + 1) → ℕ := Fin.cases 1 α₀
      have hpe_P : elemGen s' 1 * (∏ i : Fin r,
          if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
            elemGen s' ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
          else 0) = ∏ i : Fin (r + 1), elemGen s' (α i) := by
        rw [Fin.prod_univ_succ]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hα i)
      have hpe_M : elemSymPoly N 1 * (∏ i : Fin r,
          if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
            elemSymPoly N ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
          else 0) = ∏ i : Fin (r + 1), elemSymPoly N (α i) := by
        rw [Fin.prod_univ_succ]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hα i)
      let ν : Fin N → ℕ := fun j ↦ (⊥ : YoungDiagram).rowLen (τ j).val + N - 1 - (τ j).val
      have hν_eq : ∀ j : Fin N, ν j = N - 1 - (τ j).val := fun j ↦ by simp [ν]
      rw [hpe_P, hpe_M, prod_X_pow_eq_monomial_fin ν]
      by_cases hβ : ∀ j : Fin N,
          (0 : ℤ) ≤ (d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ)
      · let β : Fin N → ℕ := fun j ↦
          ((d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ)).toNat
        have hpy : (∏ j : Fin N,
            if (0 : ℤ) ≤ (d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ) then
              compGen s' ((d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ)).toNat
            else 0) = ∏ j : Fin N, compGen s' (β j) :=
          Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hβ j)
        rw [hpy, inner_prod_elemGen_compGen, ← coeff_prod_elemSymPoly α β]
        have hadd : Finsupp.equivFunOnFinite.symm β + Finsupp.equivFunOnFinite.symm ν = dμ := by
          apply Finsupp.ext; intro j; simp only [dμ, add_apply]
          change β j + ν j = μ j; simp only [β, μ, hν_eq]; have := hβ j; omega
        rw [← hadd, MvPolynomial.coeff_mul_monomial, mul_one]
      · push Not at hβ; obtain ⟨j₀, hj₀⟩ := hβ
        have hpy0 : (∏ j : Fin N,
            if (0 : ℤ) ≤ (d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ) then
              compGen s' ((d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ)).toNat
            else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right (not_le.mpr hj₀))
        rw [hpy0, map_zero]; symm; rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
        rintro ⟨a, b⟩ hab; rw [Finset.mem_antidiagonal] at hab; rw [MvPolynomial.coeff_monomial]
        by_cases hbe : b = Finsupp.equivFunOnFinite.symm ν
        · subst hbe; have hval := congrArg (fun f : Fin N →₀ ℕ ↦ f j₀) hab
          simp only [add_apply] at hval; change a j₀ + ν j₀ = μ j₀ at hval
          simp only [μ, hν_eq] at hval; omega
        · rw [ite_eq_right hbe, mul_zero]
    · push Not at hα; obtain ⟨i₀, hi₀⟩ := hα
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le.mpr hi₀)),
        Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le.mpr hi₀)),
        mul_zero, mul_zero, zero_mul, map_zero, AddMonoidHom.zero_apply,
        AddMonoidAlgebra.coeff_zero, zero_apply]
  rw [hLHS]
  have hdual_M : jacobiTrudi (elemSymPoly N) d = jacobiTrudi (compSymPoly N) d₁ := by
    have h := jacobiTrudi_dual (elemSymPoly_zero N) (compSymPoly_zero N) (fun k hk ↦ by
      have hs := sum_alternating_elemSymPoly_mul_compSymPoly N k
      rwa [ite_eq_right (Nat.pos_iff_ne_zero.mp hk)] at hs) d₁
    simpa [d₁] using h
  rw [hdual_M, mul_assoc, jacobiTrudi_mul_vandermondePoly hN1, elemSymPoly_one,
    altPoly_def, Matrix.det_apply, Finset.sum_mul, MvPolynomial.coeff_sum]
  let lam : Fin N → ℕ := fun i ↦ d₁.rowLen i.val + N - 1 - i.val
  have hlam : StrictAnti lam := fun i₁ i₂ hlt ↦ by
    have := d₁.rowLen_anti i₁.val i₂.val (Fin.lt_def.mp hlt).le; simp only [lam]; omega
  have hμ : StrictAnti μ := fun j₁ j₂ hlt ↦ by
    have := d₂.rowLen_anti j₁.val j₂.val (Fin.lt_def.mp hlt).le; simp only [μ]; omega
  have hterm : ∀ k : Fin N,
      ((MvPolynomial.X k : MvPolynomial (Fin N) ℤ) *
        ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
          ∏ j : Fin N, (Matrix.of fun i j : Fin N ↦
            (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^
              (d₁.rowLen i.val + N - 1 - i.val)) (σ j) j).coeff dμ =
      if (∀ j : Fin N, μ j = lam j + if j = k then 1 else 0) then 1 else 0 := by
    intro k
    simp only [Matrix.of_apply]
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hinner : ∀ σ : Equiv.Perm (Fin N),
        ((MvPolynomial.X k : MvPolynomial (Fin N) ℤ) *
          (Equiv.Perm.sign σ •
            ∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ lam (σ j))).coeff dμ =
        if σ = 1 ∧ (∀ j : Fin N, μ j = lam j + if j = k then 1 else 0) then 1 else 0 := by
      intro σ
      rw [mul_smul_comm, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply,
        prod_X_pow_eq_monomial_fin (fun j ↦ lam (σ j)),
        show (MvPolynomial.X k : MvPolynomial (Fin N) ℤ) =
          MvPolynomial.monomial (Finsupp.single k 1) (1 : ℤ) from by
            rw [← pow_one (MvPolynomial.X k : MvPolynomial (Fin N) ℤ),
              MvPolynomial.X_pow_eq_monomial],
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hkey : Finsupp.single k 1 + Finsupp.equivFunOnFinite.symm (fun j ↦ lam (σ j)) = dμ ↔
          σ = 1 ∧ (∀ j : Fin N, μ j = lam j + if j = k then 1 else 0) := by
        constructor
        · intro heq
          have hpt : ∀ j : Fin N, lam (σ j) + (if j = k then 1 else 0) = μ j := fun j ↦ by
            have hj := congrArg (fun f : Fin N →₀ ℕ ↦ f j) heq
            simp only [add_apply, Finsupp.single_apply, dμ] at hj
            change (if j = k then 1 else 0) + lam (σ j) = μ j at hj
            rw [add_comm] at hj
            exact hj
          have hσ1 : σ = 1 := by
            have hmono : StrictMono σ := fun j₁ j₂ hlt ↦ by
              have h1 := hpt j₁; have h2 := hpt j₂; have hgt := hμ hlt
              by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq' | hlt'
              · exact absurd (σ.injective heq') hlt.ne'
              · have hlam_lt : lam (σ j₁) < lam (σ j₂) := hlam hlt'
                by_cases h1k : j₁ = k <;> by_cases h2k : j₂ = k <;> simp_all <;> omega
            have hle_of_mono :
                ∀ (τ : Equiv.Perm (Fin N)), StrictMono τ → ∀ i : Fin N, i.val ≤ (τ i).val :=
              fun τ hτ i ↦ by
                suffices ∀ n (hn : n < N), n ≤ (τ ⟨n, hn⟩).val from this i.val i.isLt
                intro n; induction n with
                | zero => intro _; exact Nat.zero_le _
                | succ n ihn =>
                  intro hn; have := ihn (Nat.lt_of_succ_lt hn)
                  have : (τ ⟨n, Nat.lt_of_succ_lt hn⟩).val < (τ ⟨n + 1, hn⟩).val :=
                    hτ (Fin.lt_def.mpr (Nat.lt_succ_self n)); omega
            have hσinv : StrictMono σ.symm := fun a b hab ↦ by
              by_contra hle'; rcases eq_or_lt_of_le (not_lt.mp hle') with heq' | hlt'
              · exact absurd (σ.symm.injective heq') hab.ne'
              · exact absurd (by simpa using hmono hlt') (not_lt.mpr hab.le)
            ext i
            exact le_antisymm (by simpa using hle_of_mono σ.symm hσinv (σ i))
              (hle_of_mono σ hmono i)
          refine ⟨hσ1, fun j ↦ ?_⟩
          have hj := hpt j; rw [hσ1, Equiv.Perm.one_apply] at hj; exact hj.symm
        · rintro ⟨rfl, hall⟩
          apply Finsupp.ext; intro j
          simp only [add_apply, Finsupp.single_apply, dμ, Equiv.Perm.one_apply]
          change (if j = k then 1 else 0) + lam j = μ j
          rw [add_comm]
          exact (hall j).symm
      by_cases hcond : σ = 1 ∧ (∀ j : Fin N, μ j = lam j + if j = k then 1 else 0)
      · rw [ite_eq_left (hkey.mpr hcond).symm, ite_eq_left hcond, hcond.1]
        simp only [map_one, Units.val_one, smul_eq_mul, mul_one]
      · rw [ite_eq_right (fun h ↦ hcond (hkey.mp h.symm)), ite_eq_right hcond, smul_zero]
    rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ]
    by_cases hcond : ∀ j : Fin N, μ j = lam j + if j = k then 1 else 0 <;> simp [hcond]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  have hle_iff : d ≤ d' ↔ ∃ k : Fin N, ∀ j : Fin N, μ j = lam j + if j = k then 1 else 0 := by
    have htrans_le : d ≤ d' ↔ d₁ ≤ d₂ :=
      ⟨fun h ⟨i, j⟩ hm ↦ YoungDiagram.mem_transpose.mpr (h (YoungDiagram.mem_transpose.mp hm)),
       fun h ⟨i, j⟩ hm ↦ by
         have hm' : (j, i) ∈ d₁ := YoungDiagram.mem_transpose.mpr (by simpa using hm)
         simpa using YoungDiagram.mem_transpose.mp (h hm')⟩
    rw [htrans_le]
    constructor
    · intro hle
      have hcard' : d₂.card = d₁.card + 1 := by simpa [d₁, d₂] using hcard
      have hsdiff : (d₂.cells \ d₁.cells).card = 1 := by
        rw [Finset.card_sdiff_of_subset fun c hc ↦ hle hc]
        change d₂.card - d₁.card = 1; omega
      obtain ⟨⟨k₀, j₀⟩, hkj⟩ := Finset.card_eq_one.mp hsdiff
      have hk₀_mem : (k₀, j₀) ∈ d₂.cells \ d₁.cells := by
        rw [hkj]; exact Finset.mem_singleton_self _
      have hk₀_in2 : (k₀, j₀) ∈ d₂ := (Finset.mem_sdiff.mp hk₀_mem).1
      have hk₀_N : k₀ < N := by
        have := d₂.mem_iff_lt_colLen.mp (d₂.up_left_mem le_rfl (Nat.zero_le j₀) hk₀_in2); omega
      refine ⟨⟨k₀, hk₀_N⟩, fun j ↦ ?_⟩
      have hrow_eq : d₂.rowLen j.val = d₁.rowLen j.val + if j = ⟨k₀, hk₀_N⟩ then 1 else 0 := by
        have hsub : d₁.rowLen j.val ≤ d₂.rowLen j.val := by
          by_contra hlt; push Not at hlt
          exact (lt_irrefl _) (d₂.mem_iff_lt_rowLen.mp (hle (d₁.mem_iff_lt_rowLen.mpr hlt)))
        by_cases hjk : j = ⟨k₀, hk₀_N⟩
        · subst hjk; rw [ite_eq_left rfl]
          have hj₀_eq : j₀ = d₁.rowLen k₀ := by
            have hge : d₁.rowLen k₀ ≤ j₀ := by
              by_contra hlt; push Not at hlt
              exact (Finset.mem_sdiff.mp hk₀_mem).2 (d₁.mem_iff_lt_rowLen.mpr hlt)
            by_contra hne
            have hin : (k₀, d₁.rowLen k₀) ∈ d₂.cells \ d₁.cells := Finset.mem_sdiff.mpr
              ⟨d₂.up_left_mem le_rfl hge hk₀_in2,
                fun hm ↦ (lt_irrefl _) (d₁.mem_iff_lt_rowLen.mp hm)⟩
            rw [hkj, Finset.mem_singleton] at hin
            exact hne (Prod.mk.inj hin).2.symm
          have hlt2 : d₁.rowLen k₀ < d₂.rowLen k₀ := hj₀_eq ▸ d₂.mem_iff_lt_rowLen.mp hk₀_in2
          by_contra hne
          have hgt : d₁.rowLen k₀ + 1 < d₂.rowLen k₀ := by dsimp only at hne; omega
          have hnot1 : (k₀, d₁.rowLen k₀ + 1) ∉ d₁ := fun hm ↦ by
            have := d₁.mem_iff_lt_rowLen.mp hm; omega
          have hin : (k₀, d₁.rowLen k₀ + 1) ∈ d₂.cells \ d₁.cells :=
            Finset.mem_sdiff.mpr ⟨d₂.mem_iff_lt_rowLen.mpr hgt, hnot1⟩
          rw [hkj, Finset.mem_singleton] at hin
          have := (Prod.mk.inj hin).2; omega
        · rw [ite_eq_right hjk, add_zero]
          by_contra hne
          have hlt : d₁.rowLen j.val < d₂.rowLen j.val := lt_of_le_of_ne hsub (Ne.symm hne)
          have hnot1 : (j.val, d₁.rowLen j.val) ∉ d₁ :=
            fun hm ↦ (lt_irrefl _) (d₁.mem_iff_lt_rowLen.mp hm)
          have hin : (j.val, d₁.rowLen j.val) ∈ d₂.cells \ d₁.cells :=
            Finset.mem_sdiff.mpr ⟨d₂.mem_iff_lt_rowLen.mpr hlt, hnot1⟩
          rw [hkj, Finset.mem_singleton] at hin
          exact hjk (Fin.ext (Prod.mk.inj hin).1)
      simp only [μ, lam]; omega
    · rintro ⟨k, hk⟩ ⟨i, j⟩ hmem
      rw [YoungDiagram.mem_iff_lt_rowLen] at hmem ⊢
      by_cases hiN : i < N
      · have hi := hk ⟨i, hiN⟩; simp only [μ, lam] at hi; omega
      · have h0 := rowLen_eq_zero_of_colLen_le hN1 (not_lt.mp hiN); omega
  by_cases hle : d ≤ d'
  · rw [ite_eq_left hle]
    obtain ⟨k₀, hk₀⟩ := hle_iff.mp hle
    rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left hk₀]
    · intro k _ hne; refine ite_eq_right fun hk ↦ ?_
      have h1 := hk₀ k₀; have h2 := hk k₀
      rw [ite_eq_left rfl] at h1; rw [ite_eq_right (Ne.symm hne)] at h2; omega
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [ite_eq_right hle]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hle (hle_iff.mpr ⟨k, hk⟩)

/-- The finite set of Young diagrams obtained from $d$ by adding one outer-corner cell. -/
def outerCorners (d : YoungDiagram) : Finset YoungDiagram :=
  d.addables.attach.map
    ⟨fun c ↦ d.addCell c.val, fun c₁ c₂ heq ↦ Subtype.ext <| by
      dsimp only at heq
      have hc₁ := YoungDiagram.mem_addables.mp c₁.property
      have hc₂ := YoungDiagram.mem_addables.mp c₂.property
      have hmem : c₁.val ∈ d.addCell c₂.val := by
        rw [← heq]; exact YoungDiagram.mem_addCell_self d c₁.val
      exact (hc₂.mem_addCell_iff.mp hmem).resolve_left hc₁.notMem⟩

/-- The finite set of Young diagrams obtained from $d$ by removing one inner-corner cell. -/
def innerCorners (d : YoungDiagram) : Finset YoungDiagram :=
  d.corners.attach.map
    ⟨fun c ↦ d.erase c.val, fun c₁ _ heq ↦ Subtype.ext <|
      (YoungDiagram.erase_inj (YoungDiagram.mem_corners.mp c₁.property).mem).mp heq⟩

@[simp, grind =]
theorem mem_outerCorners_iff {d d' : YoungDiagram} :
    d' ∈ outerCorners d ↔ d ≤ d' ∧ d'.card = d.card + 1 := by
  constructor
  · intro hm
    rw [outerCorners, Finset.mem_map] at hm
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := hm
    have ha := YoungDiagram.mem_addables.mp hc
    exact ⟨d.le_addCell c, ha.card_addCell⟩
  · rintro ⟨hle, hcard⟩
    obtain ⟨c, hc, herase⟩ := YoungDiagram.exists_isCorner_erase_eq_of_le hle hcard.symm
    have ha : d.IsAddable c := herase ▸ hc.isAddable_erase
    rw [outerCorners, Finset.mem_map]
    exact ⟨⟨c, YoungDiagram.mem_addables.mpr ha⟩, Finset.mem_attach _ _,
      herase ▸ hc.addCell_erase⟩

@[simp, grind =]
theorem mem_innerCorners_iff {d d' : YoungDiagram} :
    d' ∈ innerCorners d ↔ d' ≤ d ∧ d'.card + 1 = d.card := by
  constructor
  · intro hm
    rw [innerCorners, Finset.mem_map] at hm
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := hm
    have hcor := YoungDiagram.mem_corners.mp hc
    exact ⟨d.erase_le c, hcor.card_erase⟩
  · rintro ⟨hle, hcard⟩
    obtain ⟨c, hc, herase⟩ := YoungDiagram.exists_isCorner_erase_eq_of_le hle hcard
    rw [innerCorners, Finset.mem_map]
    exact ⟨⟨c, YoungDiagram.mem_corners.mpr hc⟩, Finset.mem_attach _ _, herase⟩

private lemma card_outerCorners_eq_card_innerCorners_add_one (d : YoungDiagram) :
    (outerCorners d).card = (innerCorners d).card + 1 := by
  rw [outerCorners, Finset.card_map, Finset.card_attach,
    innerCorners, Finset.card_map, Finset.card_attach]
  let f : ↥d.corners ↪ ℕ × ℕ :=
    ⟨fun c ↦ (c.val.1 + 1, d.rowLen (c.val.1 + 1)), fun c₁ c₂ heq ↦
      Subtype.ext <| (YoungDiagram.mem_corners.mp c₁.property).eq_of_fst_eq
        (YoungDiagram.mem_corners.mp c₂.property) (Nat.succ.inj (Prod.mk.inj heq).1)⟩
  have hadd_eq : d.addables = insert (0, d.rowLen 0) (d.corners.attach.map f) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_addables, YoungDiagram.isAddable_iff_rowLen, Finset.mem_insert,
      Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, YoungDiagram.mem_corners,
      f, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hprev⟩
      rcases i with _ | i
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨(i, d.rowLen i - 1), ?_, rfl⟩
        have hlt : d.rowLen (i + 1) < d.rowLen i := hprev i rfl
        rw [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
        dsimp only
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hcor, heq⟩)
      · exact ⟨rfl, fun _ h ↦ by omega⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨rfl, fun i' hi' ↦ ?_⟩
        have ha : i' = a := Nat.succ.inj hi'.symm
        subst ha
        have hrow := hcor.rowLen_eq_snd_add_one
        have hbelow := hcor.below_notMem
        rw [YoungDiagram.mem_iff_lt_rowLen] at hbelow
        dsimp only at hrow hbelow ⊢
        omega
  have hnot : (0, d.rowLen 0) ∉ d.corners.attach.map f := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro _ _ h
    exact Nat.succ_ne_zero _ (Prod.mk.inj h).1
  rw [hadd_eq, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_attach]

private lemma inner_sum_schurElem_self (s : P.PrimSplit ρ) (S : Finset YoungDiagram) :
    P.inner (∑ d₁ ∈ S, schurElem s d₁) (∑ d₂ ∈ S, schurElem s d₂) = (S.card : ℤ) := by
  classical
  rw [inner_sum_left]
  have hsum : ∑ d₁ ∈ S, P.inner (schurElem s d₁) (∑ d₂ ∈ S, schurElem s d₂) =
      ∑ _d₁ ∈ S, (1 : ℤ) :=
    Finset.sum_congr rfl fun d₁ hd₁ ↦ by
      rw [inner_sum_right]; simp_rw [inner_schurElem]
      rw [Finset.sum_eq_single d₁ (fun _ _ hne ↦ ite_eq_right (Ne.symm hne))
        (fun h ↦ absurd hd₁ h), ite_eq_left rfl]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma pieri_and_surj_ind (s : P.PrimSplit ρ) (m : ℕ) :
    (∀ d : YoungDiagram, d.card = m →
      P.adj (P.ofBasis ρ.val) (schurElem s d) = ∑ d' ∈ innerCorners d, schurElem s d' ∧
        P.ofBasis ρ.val * schurElem s d = ∑ d' ∈ outerCorners d, schurElem s d') ∧
    (∀ ω : Σ n, P.Ω n, P.IsPurePrim ρ ω → ω.1 = m * ρ.val.1 →
      ∃ d : YoungDiagram, d.card = m ∧ P.ofBasis ω = schurElem s d) := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hpieri : ∀ d : YoungDiagram, d.card = m →
        P.adj (P.ofBasis ρ.val) (schurElem s d) = ∑ d' ∈ innerCorners d, schurElem s d' ∧
          P.ofBasis ρ.val * schurElem s d = ∑ d' ∈ outerCorners d, schurElem s d' := by
      intro d hd
      have hadj : P.adj (P.ofBasis ρ.val) (schurElem s d) =
          ∑ d' ∈ innerCorners d, schurElem s d' := by
        rcases m with _ | m'
        · have hd_bot : d = ⊥ := by
            ext c; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
            intro hc; rw [← YoungDiagram.mem_cells, Finset.card_eq_zero.mp hd] at hc
            exact Finset.notMem_empty _ hc
          subst hd_bot; rw [schurElem_bot, P.adj_ofBasis_unit ρ.property.1]
          have hemp : innerCorners (⊥ : YoungDiagram) = ∅ := by
            ext d'; simp only [mem_innerCorners_iff, Finset.notMem_empty, iff_false, not_and]
            intro _ hcard; change d'.card + 1 = 0 at hcard; omega
          rw [hemp, Finset.sum_empty]
        · set η : Σ n, P.Ω n := ⟨d.card * ρ.val.1, schurBasis s d⟩
          have hη_eq : P.ofBasis η = schurElem s d := ofBasis_schurBasis s d
          have hη_pure : P.IsPurePrim ρ η := isPurePrim_schurBasis s d
          rw [← hη_eq]
          refine eq_of_inner_eq fun z ↦ ?_
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
          | single ζ c =>
            have hsingle : Finsupp.single ζ c = c • P.ofBasis ζ := by
              simp [ofBasis_def, Finsupp.smul_single]
            rw [hsingle, inner_zsmul_right, inner_zsmul_right]
            congr 1
            by_cases hζ_mem : ζ ∈ (P.adj (P.ofBasis ρ.val) (P.ofBasis η)).support
            · have hζ_pure : P.IsPurePrim ρ ζ := (P.isPurePrim_def ρ _).mpr <|
                P.isSupportedOn_of_mem_support_adj ((P.isPurePrim_def ρ _).mp hη_pure) hζ_mem
              have hζ_deg : ζ.1 = m' * ρ.val.1 := by
                have hsum := add_deg_eq_of_mem_support_adj hζ_mem
                dsimp only [η] at hsum; rw [hd] at hsum; nlinarith [ρ.property.1]
              obtain ⟨d₀, hd₀_card, hd₀_eq⟩ := (ih m' (Nat.lt_succ_self m')).2 ζ hζ_pure hζ_deg
              rw [hd₀_eq, inner_adj, inner_comm, hη_eq,
                inner_ofBasis_mul_schurElem s (by omega : d.card = d₀.card + 1), inner_sum_left]
              simp_rw [inner_schurElem]
              by_cases hle : d₀ ≤ d
              · rw [ite_eq_left hle, Finset.sum_eq_single d₀ (fun _ _ hne ↦ ite_eq_right hne)
                  (fun h ↦ absurd (mem_innerCorners_iff.mpr ⟨hle, by omega⟩) h), ite_eq_left rfl]
              · rw [ite_eq_right hle]; symm
                exact Finset.sum_eq_zero fun d' hd' ↦
                  ite_eq_right fun (heq : d' = d₀) ↦ hle (heq ▸ (mem_innerCorners_iff.mp hd').1)
            · rw [inner_ofBasis_right, Finsupp.notMem_support_iff.mp hζ_mem]; symm
              rw [inner_sum_left]
              refine Finset.sum_eq_zero fun d' hd' ↦ ?_
              obtain ⟨hle', hcard'⟩ := mem_innerCorners_iff.mp hd'
              have h1 : P.inner (P.adj (P.ofBasis ρ.val) (P.ofBasis η)) (schurElem s d') = 1 := by
                rw [inner_adj, inner_comm, hη_eq,
                  inner_ofBasis_mul_schurElem s (by omega : d.card = d'.card + 1),
                  ite_eq_left hle']
              rw [← ofBasis_schurBasis s d'] at h1 ⊢
              rw [inner_ofBasis_ofBasis]
              by_cases heq : (⟨d'.card * ρ.val.1, schurBasis s d'⟩ : Σ n, P.Ω n) = ζ
              · subst heq
                rw [inner_ofBasis_right] at h1
                exact absurd (Finsupp.mem_support_iff.mpr (by omega)) hζ_mem
              · exact ite_eq_right heq
      refine ⟨hadj, ?_⟩
      set x := P.ofBasis ρ.val * schurElem s d
      set y := ∑ d' ∈ outerCorners d, schurElem s d'
      have hxx : P.inner x x = (outerCorners d).card := by
        calc P.inner x x
            = P.inner (P.adj (P.ofBasis ρ.val) x) (schurElem s d) := by rw [inner_adj]
          _ = P.inner (schurElem s d) (schurElem s d) +
                P.inner (P.ofBasis ρ.val * P.adj (P.ofBasis ρ.val) (schurElem s d))
                  (schurElem s d) := by
              rw [P.adj_ofBasis_mul_of_isPrimitive ρ.property, adj_ofBasis_self, one_mul, map_add,
                AddMonoidHom.add_apply]
          _ = 1 + P.inner (P.adj (P.ofBasis ρ.val) (schurElem s d))
                (P.adj (P.ofBasis ρ.val) (schurElem s d)) := by
              rw [inner_schurElem, ite_eq_left rfl, inner_comm, ← inner_adj]
          _ = 1 + ((innerCorners d).card : ℤ) := by
              rw [hadj, inner_sum_schurElem_self]
          _ = ((outerCorners d).card : ℤ) := by
              rw [card_outerCorners_eq_card_innerCorners_add_one, Nat.cast_add, Nat.cast_one]
              ring
      have hxy : P.inner x y = (outerCorners d).card := by
        rw [inner_sum_right]
        have hsum : ∑ d' ∈ outerCorners d, P.inner x (schurElem s d') =
            ∑ _d' ∈ outerCorners d, (1 : ℤ) :=
          Finset.sum_congr rfl fun d' hd' ↦ by
            obtain ⟨hle', hcard'⟩ := mem_outerCorners_iff.mp hd'
            rw [inner_ofBasis_mul_schurElem s hcard', ite_eq_left hle']
        rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hyy : P.inner y y = (outerCorners d).card :=
        inner_sum_schurElem_self s (outerCorners d)
      have hzero : P.inner (x - y) (x - y) = 0 := by
        rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, inner_comm y x,
          hxx, hxy, hyy]; ring
      exact eq_of_sub_eq_zero ((inner_self_eq_zero_iff (x - y)).mp hzero)
    refine ⟨hpieri, fun ω hω_pure hω_deg ↦ ?_⟩
    rcases m with _ | m'
    · rw [zero_mul] at hω_deg
      refine ⟨⊥, by simp, ?_⟩
      rcases ω with ⟨n, ω⟩; dsimp only at hω_deg; subst hω_deg
      rw [P.sigma_eq_unit_of_zero rfl ω, ofBasis_unit, schurElem_bot]
    · obtain ⟨ζ, hζ⟩ := Finsupp.support_nonempty_iff.mpr
        (adj_ne_zero_of_isPurePrim hω_pure (by nlinarith [ρ.property.1]))
      have hζ_pure : P.IsPurePrim ρ ζ := (P.isPurePrim_def ρ _).mpr <|
        P.isSupportedOn_of_mem_support_adj ((P.isPurePrim_def ρ _).mp hω_pure) hζ
      have hζ_deg : ζ.1 = m' * ρ.val.1 := by
        have hsum := add_deg_eq_of_mem_support_adj hζ; rw [hω_deg] at hsum; nlinarith [ρ.property.1]
      obtain ⟨d, hd_card, hd_eq⟩ := (ih m' (Nat.lt_succ_self m')).2 ζ hζ_pure hζ_deg
      have hpos_in : 0 < P.inner (P.ofBasis ω) (P.ofBasis ρ.val * schurElem s d) := by
        rw [← hd_eq, ← inner_adj, inner_ofBasis_right]
        have := isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis ω) ζ
        have := Finsupp.mem_support_iff.mp hζ; omega
      rw [((ih m' (Nat.lt_succ_self m')).1 d hd_card).2, inner_sum_right] at hpos_in
      have hex_d' : ∃ d' ∈ outerCorners d, 0 < P.inner (P.ofBasis ω) (schurElem s d') := by
        by_contra hnone; push Not at hnone; linarith [Finset.sum_nonpos hnone]
      obtain ⟨d', hd'_mem, hd'_pos⟩ := hex_d'
      rw [← ofBasis_schurBasis s d', inner_ofBasis_ofBasis] at hd'_pos
      have heq : ω = ⟨d'.card * ρ.val.1, schurBasis s d'⟩ := by
        by_contra hne; rw [ite_eq_right hne] at hd'_pos; omega
      exact ⟨d', by have := (mem_outerCorners_iff.mp hd'_mem).2; omega,
        by rw [heq, ofBasis_schurBasis]⟩

/-- Pieri's rule for adding one box to a Schur element:
$e_\rho \cdot w_{\rho, d} = \sum_{d' \in \mathrm{outerCorners}(d)} w_{\rho, d'}$. -/
theorem mul_ofBasis_schurElem (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.ofBasis ρ.val * schurElem s d = ∑ d' ∈ outerCorners d, schurElem s d' :=
  ((pieri_and_surj_ind s d.card).1 d rfl).2

/-- Adjoint Pieri's rule for removing one box from a Schur element:
$\mathrm{adj}(e_\rho)(w_{\rho, d}) = \sum_{d' ∈ \mathrm{innerCorners}(d)} w_{\rho, d'}$. -/
theorem adj_ofBasis_schurElem (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.adj (P.ofBasis ρ.val) (schurElem s d) = ∑ d' ∈ innerCorners d, schurElem s d' :=
  ((pieri_and_surj_ind s d.card).1 d rfl).1

/-- Every pure-$\rho$ basis element of $P$ is realized by a Schur element $w_{\rho, d}$. -/
theorem exists_schurElem_of_isPurePrim (s : P.PrimSplit ρ) {ω : Σ n, P.Ω n}
    (hω : P.IsPurePrim ρ ω) : ∃ d : YoungDiagram, P.ofBasis ω = schurElem s d := by
  obtain ⟨m, hm⟩ := dvd_deg_of_isPurePrim hω
  obtain ⟨d, _, hd⟩ := (pieri_and_surj_ind s m).2 ω hω (by rw [hm, mul_comm])
  exact ⟨d, hd⟩

/-- Canonical bijection between Young diagrams and pure-$\rho$ basis elements of $P$, sending
each Young diagram $d$ to $\langle |d| \deg(\rho), \omega_{\rho, d} \rangle$. -/
noncomputable def schurBasisEquiv (s : P.PrimSplit ρ) :
    YoungDiagram ≃ {ω : Σ n, P.Ω n // P.IsPurePrim ρ ω} :=
  Equiv.ofBijective
    (fun d ↦ ⟨⟨d.card * ρ.val.1, schurBasis s d⟩, isPurePrim_schurBasis s d⟩)
    ⟨fun d₁ d₂ heq ↦ by
      classical
      have h := congrArg (fun x : {ω : Σ n, P.Ω n // P.IsPurePrim ρ ω} ↦ P.ofBasis x.val) heq
      simp only [ofBasis_schurBasis] at h
      have h1 : P.inner (schurElem s d₁) (schurElem s d₂) = 1 := by
        rw [← h, inner_schurElem, ite_eq_left rfl]
      rw [inner_schurElem] at h1
      by_contra hne; rw [ite_eq_right hne] at h1; omega,
     fun ⟨ω, hω⟩ ↦ by
      obtain ⟨d, hd⟩ := exists_schurElem_of_isPurePrim s hω
      refine ⟨d, Subtype.ext (P.ofBasis_injective ?_)⟩
      rw [ofBasis_schurBasis, hd]⟩

@[simp, grind =] theorem coe_schurBasisEquiv (s : P.PrimSplit ρ) (d : YoungDiagram) :
    (schurBasisEquiv s d : Σ n, P.Ω n) = ⟨d.card * ρ.val.1, schurBasis s d⟩ := rfl

theorem ofBasis_schurBasisEquiv (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.ofBasis (schurBasisEquiv s d).val = schurElem s d := ofBasis_schurBasis s d

@[simp, grind =] theorem deg_schurBasisEquiv (s : P.PrimSplit ρ) (d : YoungDiagram) :
    (schurBasisEquiv s d).val.1 = d.card * ρ.val.1 := rfl

theorem schurBasisEquiv_bot (s : P.PrimSplit ρ) :
    (schurBasisEquiv s ⊥).val = ⟨0, P.unit⟩ := sigma_schurBasis_bot s

end SinglePrimBijection

/-! ### Finitely supported Young-diagram parameters and global structure theorem -/

section GlobalStructure

/-- A finitely supported family of Young diagrams indexed by the primitives of `P`. -/
@[ext]
structure Param (P : PSHAlgebra) where
  /-- The Young diagram assigned to each primitive element of `P`. -/
  toFun : P.Primitive → YoungDiagram
  /-- Only finitely many primitives are assigned a nonempty Young diagram. -/
  finite_support : {ρ : P.Primitive | toFun ρ ≠ ⊥}.Finite

namespace Param

variable {P : PSHAlgebra}

/-- Function-like coercion evaluating a PSH parameter at a primitive element. -/
instance instFunLike (P : PSHAlgebra) : FunLike P.Param P.Primitive YoungDiagram where
  coe := Param.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] lemma toFun_eq_coe (lam : P.Param) : lam.toFun = ⇑lam := rfl

/-- The empty parameter assigning $\bot$ to every primitive. -/
instance instBot (P : PSHAlgebra) : Bot P.Param := ⟨⟨fun _ ↦ ⊥, by simp⟩⟩

/-- `P.Param` is inhabited by the empty parameter $\bot$. -/
instance instInhabited (P : PSHAlgebra) : Inhabited P.Param := ⟨⊥⟩

@[simp, grind =] lemma bot_apply (P : PSHAlgebra) (ρ : P.Primitive) : (⊥ : P.Param) ρ = ⊥ := rfl

/-- Finite support `{ρ | lam ρ ≠ ⊥}` of a parameter `lam : P.Param` as a `Finset`. -/
noncomputable def support (lam : P.Param) : Finset P.Primitive := lam.finite_support.toFinset

lemma support_def (lam : P.Param) : lam.support = lam.finite_support.toFinset := rfl

@[simp, grind =]
lemma mem_support_iff {lam : P.Param} {ρ : P.Primitive} : ρ ∈ lam.support ↔ lam ρ ≠ ⊥ := by
  simp [support]

@[simp, grind =] lemma support_bot (P : PSHAlgebra) : (⊥ : P.Param).support = ∅ := by ext ρ; simp

/-- Weighted degree $\sum_{\rho \in \mathrm{supp}(\lambda)} \deg(\rho)\, |\lambda(\rho)|$ of a
PSH parameter. -/
noncomputable def deg (lam : P.Param) : ℕ := ∑ ρ ∈ lam.support, ρ.val.1 * (lam ρ).card

lemma deg_def (lam : P.Param) : lam.deg = ∑ ρ ∈ lam.support, ρ.val.1 * (lam ρ).card := rfl

@[simp, grind =] lemma deg_bot (P : PSHAlgebra) : (⊥ : P.Param).deg = 0 := by simp [deg]

/-- Update a PSH parameter at a single primitive `ρ` to assign the Young diagram `d`. -/
def update (lam : P.Param) (ρ : P.Primitive) (d : YoungDiagram) : P.Param where
  toFun σ := if σ = ρ then d else lam σ
  finite_support := (lam.finite_support.insert ρ).subset fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq] at hσ
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    by_cases h : σ = ρ
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hσ)

lemma update_def (lam : P.Param) (ρ : P.Primitive) (d : YoungDiagram) (σ : P.Primitive) :
    lam.update ρ d σ = if σ = ρ then d else lam σ := rfl

@[simp, grind =]
lemma update_self (lam : P.Param) (ρ : P.Primitive) (d : YoungDiagram) :
    lam.update ρ d ρ = d := ite_eq_left rfl

lemma update_of_ne (lam : P.Param) {ρ σ : P.Primitive} (d : YoungDiagram) (h : σ ≠ ρ) :
    lam.update ρ d σ = lam σ := ite_eq_right h

/-- Erase the Young diagram at a primitive `ρ` by setting `(lam.erase ρ) ρ = ⊥` and leaving all
other primitives unchanged. -/
def erase (lam : P.Param) (ρ : P.Primitive) : P.Param := lam.update ρ ⊥

lemma erase_def (lam : P.Param) (ρ : P.Primitive) : lam.erase ρ = lam.update ρ ⊥ := rfl

@[simp, grind =] lemma erase_self (lam : P.Param) (ρ : P.Primitive) : lam.erase ρ ρ = ⊥ :=
  update_self lam ρ ⊥

lemma erase_of_ne (lam : P.Param) {ρ σ : P.Primitive} (h : σ ≠ ρ) : lam.erase ρ σ = lam σ :=
  update_of_ne lam ⊥ h

@[simp, grind =]
lemma support_erase (lam : P.Param) (ρ : P.Primitive) :
    (lam.erase ρ).support = lam.support.erase ρ := by
  ext σ; simp only [mem_support_iff, Finset.mem_erase, erase_def, update_def]
  by_cases h : σ = ρ <;> simp [h]

/-- Evaluate a parameter `lam` in `P.Carrier` as the product of Schur elements across its support
with respect to a family `split` of ordered primitive splittings. -/
noncomputable def evalCarrier (lam : P.Param) (split : ∀ ρ, P.PrimSplit ρ) : P.Carrier :=
  ∏ ρ ∈ lam.support, schurElem (split ρ) (lam ρ)

lemma evalCarrier_def (lam : P.Param) (split : ∀ ρ, P.PrimSplit ρ) :
    lam.evalCarrier split = ∏ ρ ∈ lam.support, schurElem (split ρ) (lam ρ) := rfl

@[simp, grind =]
lemma evalCarrier_bot (P : PSHAlgebra) (split : ∀ ρ, P.PrimSplit ρ) :
    (⊥ : P.Param).evalCarrier split = 1 := by simp [evalCarrier]

lemma evalCarrier_eq_prod_of_subset (lam : P.Param) {s : Finset P.Primitive}
    (hs : lam.support ⊆ s) (split : ∀ ρ, P.PrimSplit ρ) :
    lam.evalCarrier split = ∏ ρ ∈ s, schurElem (split ρ) (lam ρ) :=
  Finset.prod_subset hs fun ρ _ hnot ↦ by
    rw [not_not.mp (mt mem_support_iff.mpr hnot), schurElem_bot]

/-- Factor out the `ρ`-th Schur element from `lam.evalCarrier split`. -/
theorem evalCarrier_eq_mul_erase (lam : P.Param) (split : ∀ ρ, P.PrimSplit ρ) (ρ : P.Primitive) :
    lam.evalCarrier split = schurElem (split ρ) (lam ρ) * (lam.erase ρ).evalCarrier split := by
  by_cases hρ : ρ ∈ lam.support
  · rw [evalCarrier_def, ← Finset.mul_prod_erase lam.support _ hρ]
    congr 1; rw [evalCarrier_def, support_erase]
    exact Finset.prod_congr rfl fun σ hσ ↦ by rw [erase_of_ne lam (Finset.mem_erase.mp hσ).1]
  · have hbot : lam ρ = ⊥ := not_not.mp (mt mem_support_iff.mpr hρ)
    rw [hbot, schurElem_bot, one_mul, evalCarrier_def, evalCarrier_def, support_erase,
      Finset.erase_eq_of_notMem hρ]
    exact Finset.prod_congr rfl fun σ hσ ↦ by
      rw [erase_of_ne lam (fun (heq : σ = ρ) ↦ hρ (heq ▸ hσ))]

end Param

private lemma exists_mem_support_prod_insert {P : PSHAlgebra} (ρ : P.Primitive)
    (s : Finset P.Primitive) (f : P.Primitive → Σ n, P.Ω n) {ω : Σ n, P.Ω n}
    (hω : ω ∈ (P.ofBasis (f ρ) * ∏ τ ∈ s, P.ofBasis (f τ)).support) :
    ∃ η ∈ (∏ τ ∈ s, P.ofBasis (f τ)).support, ω ∈ (P.ofBasis (f ρ) * P.ofBasis η).support := by
  by_contra hnone; push Not at hnone; apply Finsupp.mem_support_iff.mp hω; rw [mul_apply]
  refine Finset.sum_eq_zero fun ζ hζ ↦ Finset.sum_eq_zero fun η hη ↦ ?_
  rw [support_ofBasis, Finset.mem_singleton] at hζ; subst hζ
  have h0 := Finsupp.notMem_support_iff.mp (hnone η hη)
  rw [ofBasis_mul_apply] at h0; rw [h0, mul_zero]

private lemma isSupportedOn_prod_purePrim {P : PSHAlgebra} {S : P.Primitive → Prop}
    (s : Finset P.Primitive) (f : P.Primitive → Σ n, P.Ω n)
    (hf_pure : ∀ ρ ∈ s, P.IsPurePrim ρ (f ρ)) (hf_mem : ∀ ρ ∈ s, S ρ) :
    ∀ ω ∈ (∏ ρ ∈ s, P.ofBasis (f ρ)).support, P.IsSupportedOn S ω := by
  induction s using Finset.induction_on with
  | empty =>
    intro ω hω
    rw [Finset.prod_empty, ← ofBasis_unit, support_ofBasis, Finset.mem_singleton] at hω
    subst hω; exact P.isSupportedOn_unit S
  | insert ρ s hρ ih =>
    intro ω hω; rw [Finset.prod_insert hρ] at hω
    obtain ⟨η, hη, hωη⟩ := exists_mem_support_prod_insert ρ s f hω
    have hρS : P.IsSupportedOn S (f ρ) := fun τ hτ ↦
      (P.isPurePrim_iff ρ (f ρ)).mp (hf_pure ρ (Finset.mem_insert_self _ _)) τ
        (fun heq ↦ hτ (heq ▸ hf_mem ρ (Finset.mem_insert_self _ _)))
    exact P.isSupportedOn_of_mem_support_mul hρS
      (ih (fun τ hτ ↦ hf_pure τ (Finset.mem_insert_of_mem hτ))
        (fun τ hτ ↦ hf_mem τ (Finset.mem_insert_of_mem hτ)) η hη) hωη

private lemma deg_prod_purePrim {P : PSHAlgebra} (s : Finset P.Primitive)
    (f : P.Primitive → Σ n, P.Ω n) {ω : Σ n, P.Ω n}
    (hω : ω ∈ (∏ ρ ∈ s, P.ofBasis (f ρ)).support) :
    ω.1 = ∑ ρ ∈ s, (f ρ).1 := by
  induction s using Finset.induction_on generalizing ω with
  | empty =>
    rw [Finset.prod_empty, ← ofBasis_unit, support_ofBasis, Finset.mem_singleton] at hω
    subst hω; simp
  | insert ρ s hρ ih =>
    rw [Finset.prod_insert hρ] at hω
    obtain ⟨η, hη, hωη⟩ := exists_mem_support_prod_insert ρ s f hω
    rw [Finset.sum_insert hρ, deg_eq_add_of_mem_support_mul hωη, ih hη]

private lemma inner_prod_purePrim {P : PSHAlgebra} (s : Finset P.Primitive)
    (f g : P.Primitive → Σ n, P.Ω n)
    (hf : ∀ ρ ∈ s, P.IsPurePrim ρ (f ρ)) (hg : ∀ ρ ∈ s, P.IsPurePrim ρ (g ρ)) :
    P.inner (∏ ρ ∈ s, P.ofBasis (f ρ)) (∏ ρ ∈ s, P.ofBasis (g ρ)) =
      if ∀ ρ ∈ s, f ρ = g ρ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [← ofBasis_unit]
  | insert ρ s hρ ih =>
    rw [Finset.prod_insert hρ, Finset.prod_insert hρ]
    have hdisj : ∀ τ, ¬ ((τ = ρ) ∧ (τ ∈ s)) := fun τ ⟨h1, h2⟩ ↦ hρ (h1 ▸ h2)
    have hsupp_f := isSupportedOn_prod_purePrim s f
      (fun τ hτ ↦ hf τ (Finset.mem_insert_of_mem hτ)) (fun _ hτ ↦ hτ)
    have hsupp_g := isSupportedOn_prod_purePrim s g
      (fun τ hτ ↦ hg τ (Finset.mem_insert_of_mem hτ)) (fun _ hτ ↦ hτ)
    rw [P.inner_mul_of_disjoint hdisj
      ((P.isPurePrim_def ρ _).mp (hf ρ (Finset.mem_insert_self _ _)))
      ((P.isPurePrim_def ρ _).mp (hg ρ (Finset.mem_insert_self _ _))) hsupp_f hsupp_g,
      ih (fun τ hτ ↦ hf τ (Finset.mem_insert_of_mem hτ))
        (fun τ hτ ↦ hg τ (Finset.mem_insert_of_mem hτ))]
    by_cases h1 : f ρ = g ρ
    · by_cases h2 : ∀ τ ∈ s, f τ = g τ
      · rw [ite_eq_left h1, ite_eq_left h2, one_mul,
          ite_eq_left fun τ hτ ↦ (Finset.mem_insert.mp hτ).elim (fun h ↦ h ▸ h1) (h2 τ)]
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
          ite_eq_right fun h ↦ h2 fun τ hτ ↦ h τ (Finset.mem_insert_of_mem hτ)]
    · rw [ite_eq_right h1, zero_mul,
        ite_eq_right fun h ↦ h1 (h ρ (Finset.mem_insert_self _ _))]

/-- Every evaluated PSH parameter `lam.evalCarrier split` is a genuine graded basis element of
degree `lam.deg` supported on `lam.support`. -/
theorem exists_ofBasis_eq_evalCarrier {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ)
    (lam : P.Param) :
    ∃ ω : P.Ω lam.deg,
      P.IsSupportedOn (· ∈ lam.support) ⟨lam.deg, ω⟩ ∧
        P.ofBasis ⟨lam.deg, ω⟩ = lam.evalCarrier split := by
  let f : P.Primitive → Σ n, P.Ω n := fun ρ ↦ ⟨(lam ρ).card * ρ.val.1, schurBasis (split ρ) (lam ρ)⟩
  have hf_eq : lam.evalCarrier split = ∏ ρ ∈ lam.support, P.ofBasis (f ρ) :=
    Finset.prod_congr rfl fun ρ _ ↦ (ofBasis_schurBasis (split ρ) (lam ρ)).symm
  have hf_pure : ∀ ρ ∈ lam.support, P.IsPurePrim ρ (f ρ) :=
    fun ρ _ ↦ isPurePrim_schurBasis (split ρ) (lam ρ)
  have hpos : IsPos (∏ ρ ∈ lam.support, P.ofBasis (f ρ)) :=
    isPos_prod fun ρ _ ↦ P.isPos_ofBasis (f ρ)
  have hnorm : P.inner (∏ ρ ∈ lam.support, P.ofBasis (f ρ))
      (∏ ρ ∈ lam.support, P.ofBasis (f ρ)) = 1 := by
    rw [inner_prod_purePrim lam.support f f hf_pure hf_pure, ite_eq_left (fun _ _ ↦ rfl)]
  obtain ⟨ω', hω'⟩ := inner_self_eq_one_of_isPos hpos hnorm
  have hmem : ω' ∈ (∏ ρ ∈ lam.support, P.ofBasis (f ρ)).support := by
    rw [hω', support_ofBasis]; exact Finset.mem_singleton_self ω'
  have hsupp : P.IsSupportedOn (· ∈ lam.support) ω' :=
    isSupportedOn_prod_purePrim lam.support f hf_pure (fun _ h ↦ h) ω' hmem
  have hdeg : lam.deg = ω'.1 := by
    rw [deg_prod_purePrim lam.support f hmem, Param.deg_def]
    exact Finset.sum_congr rfl fun ρ _ ↦ Nat.mul_comm _ _
  have hcast := P.sigma_castΩ_eq ω' hdeg
  exact ⟨P.castΩ hdeg.symm ω'.2, hcast.symm ▸ hsupp, by rw [hcast, ← hω', hf_eq]⟩

lemma evalCarrier_injective {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ)
    {lam₁ lam₂ : P.Param} (h : lam₁.evalCarrier split = lam₂.evalCarrier split) :
    lam₁ = lam₂ := by
  set s := lam₁.support ∪ lam₂.support
  let f₁ : P.Primitive → Σ n, P.Ω n :=
    fun ρ ↦ ⟨(lam₁ ρ).card * ρ.val.1, schurBasis (split ρ) (lam₁ ρ)⟩
  let f₂ : P.Primitive → Σ n, P.Ω n :=
    fun ρ ↦ ⟨(lam₂ ρ).card * ρ.val.1, schurBasis (split ρ) (lam₂ ρ)⟩
  have hp₁ : ∏ ρ ∈ s, P.ofBasis (f₁ ρ) = lam₁.evalCarrier split := by
    rw [Param.evalCarrier_eq_prod_of_subset lam₁ Finset.subset_union_left split]
    exact Finset.prod_congr rfl fun ρ _ ↦ ofBasis_schurBasis (split ρ) (lam₁ ρ)
  have hp₂ : ∏ ρ ∈ s, P.ofBasis (f₂ ρ) = lam₂.evalCarrier split := by
    rw [Param.evalCarrier_eq_prod_of_subset lam₂ Finset.subset_union_right split]
    exact Finset.prod_congr rfl fun ρ _ ↦ ofBasis_schurBasis (split ρ) (lam₂ ρ)
  have hin : P.inner (∏ ρ ∈ s, P.ofBasis (f₁ ρ)) (∏ ρ ∈ s, P.ofBasis (f₂ ρ)) = 1 := by
    rw [hp₁, hp₂, ← h, ← hp₁,
      inner_prod_purePrim s f₁ f₁ (fun ρ _ ↦ isPurePrim_schurBasis _ _)
        (fun ρ _ ↦ isPurePrim_schurBasis _ _),
      ite_eq_left (fun _ _ ↦ rfl)]
  rw [inner_prod_purePrim s f₁ f₂ (fun ρ _ ↦ isPurePrim_schurBasis _ _)
    (fun ρ _ ↦ isPurePrim_schurBasis _ _)] at hin
  have hall : ∀ ρ ∈ s, f₁ ρ = f₂ ρ := by
    by_contra hnot; rw [ite_eq_right hnot] at hin; omega
  apply DFunLike.coe_injective
  funext ρ
  by_cases hρ : ρ ∈ s
  · exact (schurBasisEquiv (split ρ)).injective (Subtype.ext (hall ρ hρ))
  · have h1 : lam₁ ρ = ⊥ :=
      not_not.mp (mt Param.mem_support_iff.mpr fun hm ↦ hρ (Finset.mem_union_left _ hm))
    have h2 : lam₂ ρ = ⊥ :=
      not_not.mp (mt Param.mem_support_iff.mpr fun hm ↦ hρ (Finset.mem_union_right _ hm))
    rw [h1, h2]

private lemma exists_param_ofBasis_eq {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ) :
    ∀ n (ω : P.Ω n), ∃ lam : P.Param, lam.deg = n ∧ P.ofBasis ⟨n, ω⟩ = lam.evalCarrier split := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ω
    rcases eq_or_ne n 0 with rfl | hne
    · exact ⟨⊥, Param.deg_bot P, by
        rw [P.sigma_eq_unit_of_zero rfl ω, ofBasis_unit, Param.evalCarrier_bot]⟩
    · obtain ⟨ρ, hρ⟩ := P.exists_primitive_adj_ne_zero ⟨n, ω⟩ (Nat.pos_of_ne_zero hne)
      obtain ⟨⟨α, β⟩, ⟨hα_pure, hβ_not, hω_eq⟩, _⟩ :=
        P.exists_unique_mul_of_partition (· = ρ) ⟨n, ω⟩
      have hα_pos : 1 ≤ α.1 := by
        by_contra h0; push Not at h0
        rcases α with ⟨m, α⟩; have hm0 : m = 0 := by dsimp only at h0; omega
        subst hm0; rw [P.sigma_eq_unit_of_zero rfl α, ofBasis_unit, one_mul] at hω_eq
        exact hρ (P.ofBasis_injective hω_eq ▸ hβ_not ρ (not_not.mpr rfl))
      have hdeg_sum : n = α.1 + β.1 :=
        deg_eq_add_of_mem_support_mul (by
          rw [← hω_eq, support_ofBasis]; exact Finset.mem_singleton_self _)
      obtain ⟨μ, hμ_deg, hμ_eq⟩ := ih β.1 (by omega) β.2
      have hμ_ρ : μ ρ = ⊥ := by
        by_contra hne_bot
        have hcard_pos : 1 ≤ (μ ρ).card := by
          refine Nat.pos_of_ne_zero fun hc ↦ hne_bot ?_
          ext c; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
          intro hcm; rw [← YoungDiagram.mem_cells, Finset.card_eq_zero.mp hc] at hcm
          exact Finset.notMem_empty _ hcm
        obtain ⟨γ, hγ_supp, hγ_eq⟩ := exists_ofBasis_eq_evalCarrier split (μ.erase ρ)
        have hγ_not : P.IsSupportedOn (· ≠ ρ) ⟨(μ.erase ρ).deg, γ⟩ := fun τ hτ ↦
          hγ_supp τ fun hm ↦ hτ (by
            rw [Param.support_erase] at hm; exact (Finset.mem_erase.mp hm).1)
        have hβ_fac : P.ofBasis β =
            P.ofBasis ⟨(μ ρ).card * ρ.val.1, schurBasis (split ρ) (μ ρ)⟩ *
              P.ofBasis ⟨(μ.erase ρ).deg, γ⟩ := by
          rw [hμ_eq, Param.evalCarrier_eq_mul_erase μ split ρ, ofBasis_schurBasis, hγ_eq]
        have hdisj : ∀ τ : P.Primitive, ¬ ((τ = ρ) ∧ (τ ≠ ρ)) := fun _ ⟨h1, h2⟩ ↦ h2 h1
        have hadj_ne : P.adj (P.ofBasis ⟨(μ ρ).card * ρ.val.1, schurBasis (split ρ) (μ ρ)⟩)
            (P.ofBasis β) ≠ 0 := by
          rw [hβ_fac, P.adj_ofBasis_mul_of_disjoint hdisj
            ((P.isPurePrim_def ρ _).mp (isPurePrim_schurBasis (split ρ) (μ ρ))) _ _
            (fun η hη ↦ by rw [support_ofBasis, Finset.mem_singleton] at hη; rwa [hη]),
            adj_ofBasis_self, one_mul]
          exact P.ofBasis_ne_zero _
        exact hadj_ne <| P.adj_ofBasis_eq_zero_of_disjoint hdisj
          ((P.isPurePrim_def ρ _).mp (isPurePrim_schurBasis (split ρ) (μ ρ))) hβ_not
          (Nat.mul_pos hcard_pos ρ.property.1)
      obtain ⟨d, hd_eq⟩ :=
        exists_schurElem_of_isPurePrim (split ρ) ((P.isPurePrim_def ρ _).mpr hα_pure)
      have hd_deg : α.1 = d.card * ρ.val.1 := by
        rw [← ofBasis_schurBasis (split ρ) d] at hd_eq
        exact congrArg Sigma.fst (P.ofBasis_injective hd_eq)
      have hbot_card : (⊥ : YoungDiagram).card = 0 := rfl
      have hd_ne_bot : d ≠ ⊥ := fun hbot ↦ by
        rw [hbot, hbot_card, zero_mul] at hd_deg; omega
      let lam := μ.update ρ d
      have hlam_supp : lam.support = insert ρ μ.support := by
        ext σ; simp only [Param.mem_support_iff, Finset.mem_insert, lam, Param.update_def]
        by_cases h : σ = ρ
        · subst h; simp [hd_ne_bot]
        · simp [h]
      have hρ_not_μ : ρ ∉ μ.support := fun hm ↦ (Param.mem_support_iff.mp hm) hμ_ρ
      refine ⟨lam, ?_, ?_⟩
      · rw [Param.deg_def, hlam_supp, Finset.sum_insert hρ_not_μ, Param.update_self]
        have hrest : ∑ σ ∈ μ.support, σ.val.1 * (lam σ).card = μ.deg :=
          Finset.sum_congr rfl fun σ hσ ↦ by
            rw [Param.update_of_ne _ _ (fun (heq : σ = ρ) ↦ hρ_not_μ (heq ▸ hσ))]
        rw [hrest, hμ_deg, hdeg_sum, hd_deg, Nat.mul_comm]
      · rw [Param.evalCarrier_def, hlam_supp, Finset.prod_insert hρ_not_μ, Param.update_self,
          ← hd_eq, hω_eq, hμ_eq, Param.evalCarrier_def]
        congr 1
        exact Finset.prod_congr rfl fun σ hσ ↦ by
          rw [Param.update_of_ne _ _ (fun (heq : σ = ρ) ↦ hρ_not_μ (heq ▸ hσ))]

/-- The graded basis element in `P.Ω n` corresponding to `lam : {μ : P.Param // μ.deg = n}`. -/
noncomputable def basisOfParam {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ)
    (n : ℕ) (lam : {μ : P.Param // μ.deg = n}) : P.Ω n :=
  P.castΩ lam.property (exists_ofBasis_eq_evalCarrier split lam.val).choose

lemma ofBasis_basisOfParam {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ)
    (n : ℕ) (lam : {μ : P.Param // μ.deg = n}) :
    P.ofBasis ⟨n, basisOfParam split n lam⟩ = lam.val.evalCarrier split := by
  dsimp only [basisOfParam]; rw [P.sigma_castΩ_eq ⟨lam.val.deg, _⟩ lam.property.symm]
  exact (exists_ofBasis_eq_evalCarrier split lam.val).choose_spec.2

/-- Global tensor-product structure theorem: for every choice `split` of ordered primitive
splittings and every degree $n \in \mathbb{N}$, `paramEquiv split n` is the canonical bijection
`{lam : P.Param // lam.deg = n} ≃ P.Ω n` characterized by
`P.ofBasis ⟨n, paramEquiv split n lam⟩ = lam.1.evalCarrier split`. -/
noncomputable def paramEquiv {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ) (n : ℕ) :
    {lam : P.Param // lam.deg = n} ≃ P.Ω n :=
  Equiv.ofBijective (basisOfParam split n)
    ⟨fun lam₁ lam₂ heq ↦ Subtype.ext <| evalCarrier_injective split <| by
      rw [← ofBasis_basisOfParam split n lam₁, ← ofBasis_basisOfParam split n lam₂, heq],
     fun ω ↦ by
      obtain ⟨lam, hdeg, heq⟩ := exists_param_ofBasis_eq split n ω
      refine ⟨⟨lam, hdeg⟩, eq_of_heq (Sigma.mk.inj (P.ofBasis_injective ?_)).2⟩
      rw [ofBasis_basisOfParam, ← heq]⟩

/-- Characterization of `paramEquiv`: embedding `paramEquiv split n lam` into `P.Carrier` yields
the factorized Schur product `lam.1.evalCarrier split`. -/
@[simp, grind =] theorem ofBasis_paramEquiv {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ)
    (n : ℕ) (lam : {μ : P.Param // μ.deg = n}) :
    P.ofBasis ⟨n, paramEquiv split n lam⟩ = lam.val.evalCarrier split :=
  ofBasis_basisOfParam split n lam

end GlobalStructure

/-! ### Top-row deletion and Zelevinsky's adjoint row-length criterion -/

section RowCriterion

/-- Delete the top row (row $0$) of a Young diagram $d$, shifting row $i + 1$ down to row $i$. -/
def deleteTopRow (d : YoungDiagram) : YoungDiagram where
  cells := (d.cells.filter fun c ↦ 1 ≤ c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, e⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      YoungDiagram.mem_cells] at hmem ⊢
    obtain ⟨⟨x, y⟩, ⟨hxy, hx1⟩, heq⟩ := hmem
    have ha : x - 1 = a := (Prod.mk.inj heq).1
    have hb : y = b := (Prod.mk.inj heq).2
    have hca : c ≤ a := hle.1; have heb : e ≤ b := hle.2
    refine ⟨(c + 1, e), ⟨d.up_left_mem (by omega) (by omega) hxy, by omega⟩, by simp⟩

lemma deleteTopRow_def (d : YoungDiagram) :
    (deleteTopRow d).cells = (d.cells.filter fun c ↦ 1 ≤ c.1).image fun c ↦ (c.1 - 1, c.2) := rfl

@[simp, grind =]
theorem mem_deleteTopRow {d : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ deleteTopRow d ↔ (i + 1, j) ∈ d := by
  change (i, j) ∈ (deleteTopRow d).cells ↔ (i + 1, j) ∈ d.cells
  rw [deleteTopRow_def, Finset.mem_image]
  refine ⟨fun ⟨⟨x, y⟩, hmem, heq⟩ ↦ ?_, fun h ↦ ⟨(i + 1, j), Finset.mem_filter.mpr ⟨h, by omega⟩,
    by simp⟩⟩
  obtain ⟨hxy, hx1⟩ := Finset.mem_filter.mp hmem
  have hx : x = i + 1 := by have := (Prod.mk.inj heq).1; dsimp only at this; omega
  have hy : y = j := (Prod.mk.inj heq).2
  rwa [← hx, ← hy]

/-- Row $i$ of `deleteTopRow d` has length `d.rowLen (i + 1)`. -/
@[simp, grind =]
theorem rowLen_deleteTopRow (d : YoungDiagram) (i : ℕ) :
    (deleteTopRow d).rowLen i = d.rowLen (i + 1) := by
  have h1 : ¬ (deleteTopRow d).rowLen i < d.rowLen (i + 1) := fun hlt ↦
    (lt_irrefl _) ((deleteTopRow d).mem_iff_lt_rowLen.mp
      (mem_deleteTopRow.mpr (d.mem_iff_lt_rowLen.mpr hlt)))
  have h2 : ¬ d.rowLen (i + 1) < (deleteTopRow d).rowLen i := fun hlt ↦
    (lt_irrefl _) (d.mem_iff_lt_rowLen.mp
      (mem_deleteTopRow.mp ((deleteTopRow d).mem_iff_lt_rowLen.mpr hlt)))
  omega

private lemma colLen_deleteTopRow_of_lt {d : YoungDiagram} {j : ℕ} (hj : j < d.rowLen 0) :
    (deleteTopRow d).colLen j = d.colLen j - 1 := by
  have hc_pos : 1 ≤ d.colLen j := Nat.pos_of_ne_zero (by
    have := d.mem_iff_lt_colLen.mp (d.mem_iff_lt_rowLen.mpr hj); omega)
  have h1 : ¬ (deleteTopRow d).colLen j < d.colLen j - 1 := fun hlt ↦
    (lt_irrefl _) (((deleteTopRow d).mem_iff_lt_colLen (j := j)).mp
      (mem_deleteTopRow.mpr ((d.mem_iff_lt_colLen (j := j)).mpr (by omega))))
  have h2 : ¬ d.colLen j - 1 < (deleteTopRow d).colLen j := fun hlt ↦ by
    have hm_del : ((deleteTopRow d).colLen j - 1, j) ∈ deleteTopRow d :=
      ((deleteTopRow d).mem_iff_lt_colLen
        (i := (deleteTopRow d).colLen j - 1) (j := j)).mpr (by omega)
    have := d.mem_iff_lt_colLen.mp (mem_deleteTopRow.mp hm_del)
    omega
  omega

/-- Deleting the top row removes `d.rowLen 0` cells from $d$. -/
theorem card_deleteTopRow (d : YoungDiagram) :
    (deleteTopRow d).card + d.rowLen 0 = d.card := by
  change (deleteTopRow d).cells.card + d.rowLen 0 = d.cells.card
  rw [← Finset.card_filter_add_card_filter_not (fun c : ℕ × ℕ ↦ 1 ≤ c.1) (s := d.cells)]
  congr 1
  · rw [deleteTopRow_def, Finset.card_image_of_injOn]
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    have hx₁ := (Finset.mem_filter.mp h₁).2; have hx₂ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext (by have := (Prod.mk.inj heq).1; dsimp only at this; omega) (Prod.mk.inj heq).2
  · rw [← Finset.card_range (d.rowLen 0)]
    refine Finset.card_bij (fun j _ ↦ (0, j))
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨d.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj), by simp⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun ⟨x, y⟩ hxy ↦ by
        obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hxy
        have hx0 : x = 0 := by dsimp only at hnot; omega
        subst hx0; exact ⟨y, Finset.mem_range.mpr (d.mem_iff_lt_rowLen.mp hmem), rfl⟩)

variable {P : PSHAlgebra} {ρ : P.Primitive}

private lemma finset_sum_coeff_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private noncomputable def psiPoly (s : P.PrimSplit ρ) (x : P.Carrier) : Polynomial P.Carrier :=
  ∑ k ∈ Finset.range (x.support.sup Sigma.fst + 1), Polynomial.monomial k (P.adj (compGen s k) x)

private lemma coeff_psiPoly (s : P.PrimSplit ρ) (x : P.Carrier) (k : ℕ) :
    (psiPoly s x).coeff k = P.adj (compGen s k) x := by
  rw [psiPoly, finset_sum_coeff_poly]; simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < x.support.sup Sigma.fst + 1
  · rw [Finset.sum_eq_single k (fun _ _ hne ↦ ite_eq_right (Ne.symm hne))
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun i hi ↦
      ite_eq_right fun (heq : k = i) ↦ hk (heq.symm ▸ Finset.mem_range.mp hi)]
    symm; rw [eq_sum_support x, map_sum]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hle : ω.1 ≤ x.support.sup Sigma.fst := Finset.le_sup (f := Sigma.fst) hω
    rw [map_zsmul, compGen_def,
      P.adj_ofBasis_eq_zero_of_lt (by dsimp; have := ρ.property.1; nlinarith), smul_zero]

private noncomputable def psiRingHom (s : P.PrimSplit ρ) :
    P.Carrier →+* Polynomial P.Carrier where
  toFun := psiPoly s
  map_zero' := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rw [coeff_psiPoly, map_zero, Polynomial.coeff_zero]
  map_add' x y := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rw [coeff_psiPoly, map_add, Polynomial.coeff_add, coeff_psiPoly, coeff_psiPoly]
  map_one' := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rw [coeff_psiPoly, Polynomial.coeff_one]; rcases k with _ | k
    · simp
    · rw [ite_eq_right (Nat.succ_ne_zero k), compGen_def]
      exact P.adj_ofBasis_unit (by dsimp; nlinarith [ρ.property.1])
  map_mul' x y := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rw [coeff_psiPoly, adj_compGen_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (psiPoly s x).coeff a * (psiPoly s y).coeff b)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [coeff_psiPoly, coeff_psiPoly]

private noncomputable def extElemGen (s : P.PrimSplit ρ) (m : ℤ) : P.Carrier :=
  if 0 ≤ m then elemGen s m.toNat else 0

private lemma psiRingHom_extElemGen (s : P.PrimSplit ρ) (m : ℤ) :
    psiRingHom s (extElemGen s m) =
      Polynomial.C (extElemGen s m) + Polynomial.X * Polynomial.C (extElemGen s (m - 1)) := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
  change (psiPoly s (extElemGen s m)).coeff k = _
  rw [coeff_psiPoly, Polynomial.coeff_add, Polynomial.coeff_C, mul_comm Polynomial.X,
    Polynomial.coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), zero_add, ite_eq_left rfl]
    by_cases hm1 : 1 ≤ m
    · rw [extElemGen, ite_eq_left (by omega : 0 ≤ m), extElemGen,
        ite_eq_left (by omega : 0 ≤ m - 1), adj_compGen_elemGen,
        ite_eq_right (by omega : (1 : ℕ) ≠ 0), zero_add,
        ite_eq_left ⟨rfl, by omega⟩, show m.toNat - 1 = (m - 1).toNat by omega]
    · by_cases hm0 : m = 0
      · subst hm0; simp [extElemGen, P.adj_ofBasis_unit ρ.property.1]
      · rw [extElemGen, ite_eq_right (by omega : ¬ 0 ≤ m), map_zero, extElemGen,
          ite_eq_right (by omega : ¬ 0 ≤ m - 1), add_zero]
  · rw [ite_eq_right (by omega : k + 2 ≠ 0), ite_eq_right (by omega : k + 2 ≠ 1), add_zero]
    by_cases hm : 0 ≤ m
    · rw [extElemGen, ite_eq_left hm]
      exact adj_compGen_elemGen_of_two_le s (by omega) m.toNat
    · rw [extElemGen, ite_eq_right hm, map_zero]

private lemma coeff_prod_linear_eq_zero {R : Type*} [CommRing R] :
    ∀ (q : ℕ) (a b : Fin q → R) {k : ℕ}, q < k →
      (∏ i : Fin q, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff k = 0
  | 0, _, _, k, hk => by
    rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 i), Polynomial.coeff_one, ite_eq_right (by omega)]
  | q + 1, a, b, k, hk => by
    rw [Fin.prod_univ_castSucc, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      coeff_prod_linear_eq_zero q _ _ (by omega : q < k), zero_mul, zero_add]
    rcases k with _ | k'
    · omega
    · rw [mul_left_comm _ Polynomial.X, Polynomial.coeff_X_mul, Polynomial.coeff_mul_C,
        coeff_prod_linear_eq_zero q _ _ (by omega : q < k'), zero_mul]

private lemma coeff_prod_linear_top {R : Type*} [CommRing R] :
    ∀ (q : ℕ) (a b : Fin q → R),
      (∏ i : Fin q, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff q =
        ∏ i : Fin q, b i
  | 0, _, _ => by simp
  | q + 1, a, b => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_C, coeff_prod_linear_eq_zero q _ _ (Nat.lt_succ_self q), zero_mul,
      zero_add, mul_left_comm _ Polynomial.X, Polynomial.coeff_X_mul, Polynomial.coeff_mul_C,
      coeff_prod_linear_top q]

private lemma psiRingHom_schurElem_coeff (s : P.PrimSplit ρ) (d : YoungDiagram) (k : ℕ) :
    P.adj (compGen s k) (schurElem s d) =
      ∑ σ : Equiv.Perm (Fin (d.transpose.colLen 0)),
        Equiv.Perm.sign σ •
          (∏ i : Fin (d.transpose.colLen 0),
            (Polynomial.C (extElemGen s ((d.transpose.rowLen (σ i).val : ℤ) - (σ i).val + i.val)) +
              Polynomial.X * Polynomial.C
                (extElemGen s
                  ((d.transpose.rowLen (σ i).val : ℤ) - (σ i).val + i.val - 1)))).coeff k := by
  rw [← coeff_psiPoly]
  change (psiRingHom s (schurElem s d)).coeff k = _
  rw [schurElem_eq_jacobiTrudi_elemGen_transpose, map_jacobiTrudi, jacobiTrudi_def,
    Matrix.det_apply, finset_sum_coeff_poly]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul P.Carrier,
    ← Int.cast_smul_eq_zsmul P.Carrier, AddMonoidAlgebra.coeff_smul_apply]
  refine congrArg (fun p : Polynomial P.Carrier ↦
    ((Equiv.Perm.sign σ : ℤ) : P.Carrier) • p.coeff k) ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Matrix.of_apply, Function.comp_apply, ← psiRingHom_extElemGen]
  simp only [extElemGen]; split_ifs <;> simp

private lemma adj_compGen_schurElem_eq_zero_of_lt (s : P.PrimSplit ρ) (d : YoungDiagram) {k : ℕ}
    (hk : d.rowLen 0 < k) : P.adj (compGen s k) (schurElem s d) = 0 := by
  rw [psiRingHom_schurElem_coeff]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [coeff_prod_linear_eq_zero _ _ _ (by rwa [d.colLen_transpose]), smul_zero]

/-- Single-primitive top-row deletion: applying $\mathrm{adj}(h_{d_0}(\rho))$ to $w_{\rho, d}$
deletes the top row of $d$, yielding $w_{\rho, \overline{d}}$. -/
theorem adj_compGen_rowLen_zero_schurElem (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.adj (compGen s (d.rowLen 0)) (schurElem s d) = schurElem s (deleteTopRow d) := by
  set q := d.transpose.colLen 0
  have hq : d.rowLen 0 = q := (d.colLen_transpose 0).symm
  rw [hq, psiRingHom_schurElem_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin q),
      Equiv.Perm.sign σ •
        (∏ i : Fin q,
          (Polynomial.C (extElemGen s ((d.transpose.rowLen (σ i).val : ℤ) - (σ i).val + i.val)) +
            Polynomial.X * Polynomial.C
              (extElemGen s ((d.transpose.rowLen (σ i).val : ℤ) -
                (σ i).val + i.val - 1)))).coeff q =
      Equiv.Perm.sign σ • ∏ i : Fin q,
        extElemGen s (((deleteTopRow d).transpose.rowLen (σ i).val : ℤ) - (σ i).val + i.val) := by
    intro σ; rw [coeff_prod_linear_top]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    have hlt : (σ i).val < d.rowLen 0 := by rw [hq]; exact (σ i).isLt
    have hc_pos : 1 ≤ d.colLen (σ i).val := Nat.pos_of_ne_zero (by
      have := d.mem_iff_lt_colLen.mp (d.mem_iff_lt_rowLen.mpr hlt); omega)
    rw [d.rowLen_transpose, (deleteTopRow d).rowLen_transpose, colLen_deleteTopRow_of_lt hlt]
    omega
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  have hle_q : (deleteTopRow d).transpose.colLen 0 ≤ q := by
    rw [(deleteTopRow d).colLen_transpose, rowLen_deleteTopRow, ← hq]
    exact d.rowLen_anti 0 1 (Nat.zero_le 1)
  rw [schurElem_eq_jacobiTrudi_elemGen_transpose s (deleteTopRow d),
    jacobiTrudi_eq_det_of_le (elemGen_zero s) hle_q, Matrix.det_apply]
  simp only [Matrix.of_apply, extElemGen]

private def twoRowDiagram (u v : ℕ) : YoungDiagram where
  cells := ((Finset.range 2 ×ˢ Finset.range u).filter
    fun c ↦ (c.1 = 0 ∧ c.2 < u) ∨ (c.1 = 1 ∧ c.2 < v))
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, e⟩ ⟨hac, hbe⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    rcases hmem.2 with ⟨rfl, hbu⟩ | ⟨rfl, hbv⟩
    · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · rcases eq_or_lt_of_le hac with rfl | hlt
      · exact ⟨⟨by omega, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩

private lemma schurElem_twoRowDiagram (s : P.PrimSplit ρ) {u v : ℕ} (huv : v ≤ u) (hv : 1 ≤ v) :
    schurElem s (twoRowDiagram u v) =
      compGen s u * compGen s v - compGen s (u + 1) * compGen s (v - 1) := by
  let D := twoRowDiagram u v
  have hmemD : ∀ i j : ℕ, (i, j) ∈ D ↔ (i = 0 ∧ j < u) ∨ (i = 1 ∧ j < v) := fun i j ↦ by
    change (i, j) ∈ D.cells ↔ _
    simp only [D, twoRowDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hrow0 : D.rowLen 0 = u := by
    have h1 : ¬ D.rowLen 0 < u := fun h ↦
      (lt_irrefl _) (D.mem_iff_lt_rowLen.mp ((hmemD 0 (D.rowLen 0)).mpr (Or.inl ⟨rfl, h⟩)))
    have h2 : ¬ u < D.rowLen 0 := fun h ↦ by
      have := (hmemD 0 u).mp (D.mem_iff_lt_rowLen.mpr h); omega
    omega
  have hrow1 : D.rowLen 1 = v := by
    have h1 : ¬ D.rowLen 1 < v := fun h ↦
      (lt_irrefl _) (D.mem_iff_lt_rowLen.mp ((hmemD 1 (D.rowLen 1)).mpr (Or.inr ⟨rfl, h⟩)))
    have h2 : ¬ v < D.rowLen 1 := fun h ↦ by
      have := (hmemD 1 v).mp (D.mem_iff_lt_rowLen.mpr h); omega
    omega
  have hcol0 : D.colLen 0 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have := (hmemD 2 0).mp (D.mem_iff_lt_colLen.mpr hgt); omega
  rw [schurElem_def]
  change jacobiTrudi (compGen s) D = _
  rw [jacobiTrudi_eq_det_of_le (compGen_zero s) hcol0, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    sub_zero, add_zero, hrow0, hrow1]
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 1 <;> congr 1 <;> congr 1 <;> omega

private lemma exists_isPos_compGen_mul_eq_add (s : P.PrimSplit ρ) (q : ℕ) :
    ∀ m : ℕ, 2 * m ≤ q →
      ∃ w : P.Carrier, IsPos w ∧ compGen s (q - m) * compGen s m = compGen s q + w
  | 0, _ => ⟨0, fun _ ↦ le_rfl, by simp⟩
  | m + 1, hm => by
    obtain ⟨w₀, hw₀, heq₀⟩ := exists_isPos_compGen_mul_eq_add s q m (by omega)
    let D := twoRowDiagram (q - (m + 1)) (m + 1)
    have h2 := schurElem_twoRowDiagram s (u := q - (m + 1)) (v := m + 1) (by omega) (by omega)
    rw [show q - (m + 1) + 1 = q - m by omega, Nat.add_sub_cancel] at h2
    refine ⟨w₀ + schurElem s D, isPos_add hw₀ (isPos_schurElem s D), ?_⟩
    calc compGen s (q - (m + 1)) * compGen s (m + 1)
        = compGen s (q - m) * compGen s m + schurElem s D := by rw [h2]; ring
      _ = compGen s q + (w₀ + schurElem s D) := by rw [heq₀, add_assoc]

/-- Single-primitive row-length vanishing criterion: $\mathrm{adj}(h_k(\rho))(w_{\rho, d}) = 0$
if and only if $d_0 < k$. -/
theorem adj_compGen_schurElem_eq_zero_iff (s : P.PrimSplit ρ) (d : YoungDiagram) (k : ℕ) :
    P.adj (compGen s k) (schurElem s d) = 0 ↔ d.rowLen 0 < k := by
  refine ⟨fun h0 ↦ ?_, adj_compGen_schurElem_eq_zero_of_lt s d⟩
  by_contra hge; push Not at hge
  set q := d.rowLen 0
  set m := min k (q - k)
  have hmul_eq : compGen s k * compGen s (q - k) = compGen s (q - m) * compGen s m := by
    by_cases hkb : k ≤ q - k
    · rw [show m = k from min_eq_left hkb, mul_comm]
    · have hbk : q - k ≤ k := by omega
      rw [show m = q - k from min_eq_right hbk, show q - (q - k) = k by omega]
  obtain ⟨w, hw, hw_eq⟩ := exists_isPos_compGen_mul_eq_add s q m (by omega)
  have hsum0 : schurElem s (deleteTopRow d) + P.adj w (schurElem s d) = 0 := by
    calc schurElem s (deleteTopRow d) + P.adj w (schurElem s d)
        = P.adj (compGen s q + w) (schurElem s d) := by
          rw [map_add, AddMonoidHom.add_apply, adj_compGen_rowLen_zero_schurElem]
      _ = P.adj (compGen s (q - k)) (P.adj (compGen s k) (schurElem s d)) := by
          rw [← hw_eq, ← hmul_eq, adj_mul]
      _ = 0 := by rw [h0, map_zero]
  have hdel0 := ((add_eq_zero_iff_of_isPos (isPos_schurElem s (deleteTopRow d))
    (isPos_adj hw (isPos_schurElem s d))).mp hsum0).1
  rw [← ofBasis_schurBasis] at hdel0
  exact P.ofBasis_ne_zero _ hdel0

/-- Global factorwise adjoint formula: $\mathrm{adj}(h_k(\rho))$ acts solely on the $\rho$-factor
of a globally factorized carrier element `lam.evalCarrier split`. -/
theorem adj_compGen_evalCarrier {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ) (lam : P.Param)
    (ρ : P.Primitive) (k : ℕ) :
    P.adj (compGen (split ρ) k) (lam.evalCarrier split) =
      P.adj (compGen (split ρ) k) (schurElem (split ρ) (lam ρ)) *
        (lam.erase ρ).evalCarrier split := by
  obtain ⟨β, hβ_supp, hβ_eq⟩ := exists_ofBasis_eq_evalCarrier split (lam.erase ρ)
  have hβ_not : P.IsSupportedOn (· ≠ ρ) ⟨(lam.erase ρ).deg, β⟩ := fun τ hτ ↦
    hβ_supp τ fun hm ↦ hτ (by rw [Param.support_erase] at hm; exact (Finset.mem_erase.mp hm).1)
  have hdisj : ∀ τ : P.Primitive, ¬ ((τ = ρ) ∧ (τ ≠ ρ)) := fun _ ⟨h1, h2⟩ ↦ h2 h1
  rw [Param.evalCarrier_eq_mul_erase lam split ρ, ← hβ_eq, compGen_def,
    P.adj_ofBasis_mul_of_disjoint hdisj
      ((P.isPurePrim_def ρ _).mp (isPurePrim_compBasis (split ρ) k)) _ _
      (fun η hη ↦ by rw [support_ofBasis, Finset.mem_singleton] at hη; rwa [hη])]

/-- Global Zelevinsky row-length vanishing criterion:
$\mathrm{adj}(h_k(\rho))(\lambda.\mathrm{evalCarrier}\;\mathrm{split}) = 0 \iff
(\lambda\;\rho)_0 < k$. -/
theorem adj_compGen_evalCarrier_eq_zero_iff {P : PSHAlgebra} (split : ∀ ρ, P.PrimSplit ρ)
    (lam : P.Param) (ρ : P.Primitive) (k : ℕ) :
    P.adj (compGen (split ρ) k) (lam.evalCarrier split) = 0 ↔ (lam ρ).rowLen 0 < k := by
  rw [adj_compGen_evalCarrier, ← adj_compGen_schurElem_eq_zero_iff (split ρ) (lam ρ) k]
  set x := P.adj (compGen (split ρ) k) (schurElem (split ρ) (lam ρ))
  obtain ⟨β, hβ_supp, hβ_eq⟩ := exists_ofBasis_eq_evalCarrier split (lam.erase ρ)
  have hβ_not : P.IsSupportedOn (· ≠ ρ) ⟨(lam.erase ρ).deg, β⟩ := fun τ hτ ↦
    hβ_supp τ fun hm ↦ hτ (by rw [Param.support_erase] at hm; exact (Finset.mem_erase.mp hm).1)
  have hx_pure : ∀ α ∈ x.support, P.IsPurePrim ρ α := fun α hα ↦ by
    have hα' : α ∈ (P.adj (compGen (split ρ) k)
        (P.ofBasis ⟨(lam ρ).card * ρ.val.1, schurBasis (split ρ) (lam ρ)⟩)).support := by
      rw [ofBasis_schurBasis]; exact hα
    exact (P.isPurePrim_def ρ _).mpr <| P.isSupportedOn_of_mem_support_adj
      ((P.isPurePrim_def ρ _).mp (isPurePrim_schurBasis (split ρ) (lam ρ))) hα'
  have hdisj : ∀ τ : P.Primitive, ¬ ((τ = ρ) ∧ (τ ≠ ρ)) := fun _ ⟨h1, h2⟩ ↦ h2 h1
  set y := P.ofBasis ⟨(lam.erase ρ).deg, β⟩
  have hy_supp : ∀ η ∈ y.support, P.IsSupportedOn (· ≠ ρ) η := fun η hη ↦ by
    rw [support_ofBasis, Finset.mem_singleton] at hη; rwa [hη]
  rw [← hβ_eq, ← inner_self_eq_zero_iff (x * y), ← inner_self_eq_zero_iff x]
  have hnorm_eq : P.inner (x * y) (x * y) = P.inner x x := by
    conv_lhs => rw [eq_sum_support x, Finset.sum_mul, inner_sum_left]
    conv_rhs => rw [eq_sum_support x, inner_sum_left]
    refine Finset.sum_congr rfl fun α₁ hα₁ ↦ ?_
    rw [smul_mul_assoc, inner_zsmul_left, inner_zsmul_left, inner_sum_right, inner_sum_right]
    congr 1
    refine Finset.sum_congr rfl fun α₂ hα₂ ↦ ?_
    rw [smul_mul_assoc, inner_zsmul_right, inner_zsmul_right]
    congr 1
    rw [P.inner_mul_of_disjoint hdisj ((P.isPurePrim_def ρ _).mp (hx_pure α₁ hα₁))
      ((P.isPurePrim_def ρ _).mp (hx_pure α₂ hα₂)) hy_supp hy_supp,
      inner_ofBasis_ofBasis, ite_eq_left rfl, mul_one, inner_ofBasis_ofBasis]
  rw [hnorm_eq]

end RowCriterion

end RepresentationTheory.PSHAlgebra

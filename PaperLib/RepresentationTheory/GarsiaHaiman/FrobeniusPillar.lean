/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
Stephen Griffeth, The n! theorem via quaternionic rotation of Cherednik algebras,
https://arxiv.org/abs/2611.27113v2 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted to the real regular representation and the bigraded character calculation.
-/

public import PaperLib.RepresentationTheory.GarsiaHaiman.FrobeniusSeries

import Mathlib.Algebra.MvPolynomial.Funext
import PaperLib.RepresentationTheory.Character.Filtration
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.CharacterUniqueness
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundCharacter
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundFrobenius
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.ModelCharacter

/-!
# Haiman's bigraded Frobenius series

For each Young diagram `μ`, the Frobenius characteristic of its bigraded Garsia–Haiman module
agrees on every finite alphabet with the Haglund–Haiman–Loehr filling sum. In PaperLib the two
grading variables have indices `0` and `1`. The first records row degree (`t`, major index) and
the second records column degree (`q`, inversion number).

## Main results

* `PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH` identifies the
  two series. Haiman proves the Frobenius formula in §3.9 of the published paper, (57)
  and Theorem 3.2. Haglund, Haiman and Loehr give the filling formula in Theorem 2.2.
* `PaperLib.YoungDiagram.transformedMacdonaldEval_eq_sum_schurPoly` identifies the Schur
  coefficients with bigraded multiplicities, proving Macdonald positivity.
* `PaperLib.YoungDiagram.sum_garsiaHaimanBidegreeRep_character_eq_regular` specializes both
  grading variables to one and recovers the regular character by injectivity of the
  Frobenius characteristic.
* `PaperLib.YoungDiagram.bergeronGarsiaConjecture_one` applies this character formula to a
  diagram with a corner removed, giving the single-corner case of the Bergeron–Garsia conjecture.

## Proof

We compare two class functions at real parameters `0 < t < 1 < q`. For a permutation
of cycle lengths $k_1,\ldots,k_r$, weight its value by $\prod_i (u^{k_i}-1)$ and sum
over a column stabilizer. These sums need only be tested on diagrams of at most the
given total content (the sum of column index minus row index), excluding the diagram
itself. Use $u=q$ for $\mu$ and $u=t$ for $\mu'$. Together with mean one, vanishing
in both tests determines the character by a definite pairing (`character_unique`).

* On the module side, balancing a shrinking orbit of the cells produces two commuting
  families on the real regular representation. The alternating matrix coefficient
  gives the apolar pairing with the determinant (`exists_regularModel`). The column
  sums are signed traces on a Koszul complex. A Laplacian identity bounds the total
  content of any diagram contributing to homology. In case of equality a triangular
  lift of the Jucys–Murphy operators recovers every power sum of the contents, forcing
  the two diagrams to agree (`harmonic_eq_zero`).
* On the filling side, the cycle weight amounts to substituting a difference of
  alphabets. Summing over signs in two orders gives the row and column restrictions
  of Haglund, Haiman and Loehr (`columnVanishing_haglund`).

Finally we interpolate on the infinite sets of allowed values of both parameters.

The regular model uses Griffeth's rotation argument. The alternant and apolar
calculations build on the Lean formalization of Folkerts's Higher Specht bases.
The exterior operators adapt the creation and contraction calculus from his
formalization of two-fermion coinvariants.

## References

* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  [arXiv:2611.27113v2](https://arxiv.org/abs/2611.27113v2), §§2–4.
* C. Folkerts, *Higher Specht bases for Springer and Δ-Springer rings*,
  [doi:10.5281/zenodo.24168184](https://doi.org/10.5281/zenodo.24168184).
* C. Folkerts, *Monomial bases for two-fermion coinvariants*,
  [doi:10.5281/zenodo.24168002](https://doi.org/10.5281/zenodo.24168002).
* M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. **14** (2001), no. 4, 941–1006, `doi:10.1090/s0894-0347-01-00373-3`.
* M. Haiman, *Macdonald polynomials and geometry*, New Perspectives in Algebraic Combinatorics,
  MSRI Publ. **38**, Cambridge Univ. Press, 1999, 207–254, `doi:10.1017/9781009701587.007`.
* J. Haglund, M. Haiman, and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), no. 3, 735–761, `doi:10.1090/s0894-0347-05-00485-6`.
* F. Bergeron and A. M. Garsia, *Science fiction and Macdonald's polynomials*,
  Algebraic Methods and $q$-Special Functions, CRM Proc. Lecture Notes **22**,
  Amer. Math. Soc., 1999, 1–52, `doi:10.1090/crmp/022/01`.
* J. Haglund, *The $q,t$-Catalan Numbers and the Space of Diagonal Harmonics*,
  Univ. Lecture Ser. **41**, Amer. Math. Soc., 2007, `doi:10.1090/ulect/041`.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
  Oxford Univ. Press, 1995, `doi:10.1093/oso/9780198534891.001.0001`.
* Sam Armon, *A proof of the $\frac{n!}{2}$ conjecture for hook shapes*, arXiv:2203.15146 (2022)
  (source licensed under CC BY 4.0).

## Tags

Garsia-Haiman module, Macdonald polynomials, Frobenius series, Schur-positivity, Bergeron-Garsia
-/

public section

namespace PaperLib.YoungDiagram

/-! ### Small diagrams and alphabet symmetry -/

/-- The Frobenius formula for the empty diagram and for a single cell. -/
theorem garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_card_le_one
    {μ : YoungDiagram} (h : μ.card ≤ 1) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have hbot : μ = ⊥ := by
      ext c
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hc
      have hne : μ.cells.Nonempty := ⟨c, (YoungDiagram.mem_cells c).mpr hc⟩
      exact absurd h0 hne.card_pos.ne'
    subst hbot
    exact YoungDiagram.garsiaHaimanFrobeniusSeries_bot
  · exact YoungDiagram.garsiaHaimanFrobeniusSeries_of_card_eq_one h1

/-- Specializing the bivariate parameters `(t, q)` of `μ.garsiaHaimanFrobeniusEval d` at any
complex values `tq : Fin 2 → ℂ` yields a symmetric polynomial in `MvPolynomial (Fin d) ℂ`. -/
theorem isSymmetric_aeval_garsiaHaimanFrobeniusEval (μ : YoungDiagram) (d : ℕ)
    (tq : Fin 2 → ℂ) :
    MvPolynomial.IsSymmetric
      (MvPolynomial.aeval
        (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.C (tq k) : MvPolynomial (Fin d) ℂ))
          (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ))
        (μ.garsiaHaimanFrobeniusEval d)) := by
  intro τ
  let ev : MvPolynomial (Fin 2 ⊕ Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
    MvPolynomial.aeval
      (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.C (tq k) : MvPolynomial (Fin d) ℂ))
        (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ))
  have halg : (MvPolynomial.rename (R := ℂ) τ).comp ev =
      ev.comp (MvPolynomial.rename (R := ℂ) (Equiv.sumCongr (Equiv.refl (Fin 2)) τ)) := by
    ext x
    cases x <;> simp [ev]
  exact (DFunLike.congr_fun halg (μ.garsiaHaimanFrobeniusEval d)).trans
    (congrArg ev (μ.rename_sumCongr_garsiaHaimanFrobeniusEval d τ))

/-- The exponents `![(0, 0), (2, 0)]` do not form a lower set. Their harmonic space has dimension
`4 ≠ 2!`, violating the `(t, q) = (1, 1)` specialization of the Frobenius formula. -/
example :
    Module.finrank ℚ (MvPolynomial.biexponentHarmonic ![(0, 0), (2, 0)]) ≠ (2 : ℕ).factorial :=
  YoungDiagram.finrank_biexponentHarmonic_nonLowerSet_ne_factorial.2.2.2

/-! ### The Frobenius formula and Macdonald positivity -/

section Comparison

open Finset MvPolynomial Equiv GarsiaHaiman

private theorem eval_frobenius (μ : YoungDiagram) {d : ℕ} (t q : ℂ) (z : Fin d → ℂ) :
    eval (Sum.elim ![t, q] z) (μ.garsiaHaimanFrobeniusEval d) =
      (μ.card.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin μ.card),
        (∑ i ∈ range (μ.garsiaHaimanBidegX + 1), ∑ j ∈ range (μ.garsiaHaimanBidegY + 1),
          t ^ i * q ^ j * ((μ.garsiaHaimanBidegreeRep i j).character σ : ℂ)) *
            (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod := by
  rw [μ.garsiaHaimanFrobeniusEval_eq_sum_psumPart]
  simp only [map_sum, map_mul, map_pow, eval_X, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_rename, smul_eq_C_mul, eval_C, eval_psumPart,
    Function.comp_def, Sum.elim_inr, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun σ _ ↦ ?_
  ring

private theorem eq_of_eval {d : ℕ} {p q : MvPolynomial (Fin 2 ⊕ Fin d) ℂ}
    (h : ∀ t u : ℝ, 0 < t → t < 1 → 1 < u → ∀ z : Fin d → ℂ,
      eval (Sum.elim ![(t : ℂ), u] z) p = eval (Sum.elim ![(t : ℂ), u] z) q) :
    p = q := by
  let S : Fin 2 ⊕ Fin d → Set ℂ :=
    Sum.elim ![Complex.ofReal '' Set.Ioo 0 1, Complex.ofReal '' Set.Ioi 1] (fun _ ↦ Set.univ)
  have hinf (i) : (S i).Infinite := by
    rcases i with i | i
    · fin_cases i
      · exact (Set.Ioo_infinite zero_lt_one).image Complex.ofReal_injective.injOn
      · exact (Set.Ioi_infinite 1).image Complex.ofReal_injective.injOn
    · exact Set.infinite_univ
  apply MvPolynomial.funext_set S hinf
  intro x hx
  obtain ⟨t, ⟨ht, ht'⟩, htx⟩ := hx (.inl 0) (Set.mem_univ _)
  obtain ⟨u, hu, hux⟩ := hx (.inl 1) (Set.mem_univ _)
  have he : x = Sum.elim ![(t : ℂ), u] (x ∘ Sum.inr) := by
    funext i
    rcases i with i | i
    · fin_cases i
      · exact htx.symm
      · exact hux.symm
    · rfl
  rw [he]
  exact h t u ht ht' hu _

/-- **Haiman's bigraded Frobenius formula** (JAMS 2001, §3.9, (57) and Theorem 3.2).
The Frobenius series of the Garsia–Haiman module of `μ` is the transformed Macdonald polynomial,
expressed by the filling formula of Haglund, Haiman and Loehr (2005, Theorem 2.2). -/
theorem garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH (μ : YoungDiagram) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH := by
  funext d
  rw [μ.garsiaHaimanFrobeniusSeries_apply, μ.transformedMacdonaldH_apply]
  apply eq_of_eval
  intro t q ht ht' hq z
  have hq₀ := (zero_lt_one.trans hq).ne'
  obtain ⟨hf, hfn, hfq, hft⟩ := gradedCharacter_conditions μ t q
  obtain ⟨g, hg, hgn, hF⟩ := exists_haglund_frobenius μ t q
  obtain ⟨hgq, hgt⟩ := columnVanishing_haglund (t := t) hq₀ hg hF
  have he := character_unique rfl ht ht' hq hf hg hfn hgn hfq hft hgq hgt
  rw [eval_frobenius, ← μ.haglundSigned_pos _ _ (Complex.ofReal_ne_zero.mpr hq₀), hF, ← he]

end Comparison

/-- The implication in Haiman (1999, Theorem 5.4) in the filling formulation of
Haglund, Haiman and Loehr (2005, Theorem 2.2). Here it follows directly from the
unconditional Frobenius formula. -/
theorem garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_finrank
    (μ : YoungDiagram) (hdim : Module.finrank ℚ μ.GarsiaHaimanModule = μ.card.factorial) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH := by
  have _ := hdim
  exact garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH μ

/-- Haiman's Frobenius formula on an alphabet of size `d`. -/
theorem garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ) :
    μ.garsiaHaimanFrobeniusEval d = μ.transformedMacdonaldEval d := by
  simpa using congrFun (garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH μ) d

/-- **Schur-positivity of transformed Macdonald polynomials**: for every Young diagram `μ` and
alphabet size `d : ℕ`, Haglund's transformed Macdonald polynomial `μ.transformedMacdonaldEval d`
expands in the Schur basis `TauCeti.schurPoly (Fin d) ℂ lam` with nonnegative integer
$(q, t)$-Kostka multiplicity polynomials `μ.garsiaHaimanKostkaPoly lam : MvPolynomial (Fin 2) ℕ`. -/
theorem transformedMacdonaldEval_eq_sum_schurPoly (μ : YoungDiagram) (d : ℕ) :
    μ.transformedMacdonaldEval d =
      ∑ lam : μ.card.Partition,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.map (Nat.castRingHom ℂ) (μ.garsiaHaimanKostkaPoly lam)) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := by
  rw [← garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ d,
    μ.garsiaHaimanFrobeniusEval_eq_sum_schurPoly]

/-- Haglund's combinatorial transformed Macdonald polynomial `μ.transformedMacdonaldEval d` is
invariant under every permutation `τ : Equiv.Perm (Fin d)` of the alphabet variables `Z`. -/
theorem rename_sumCongr_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ)
    (τ : Equiv.Perm (Fin d)) :
    MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin 2)) τ)
        (μ.transformedMacdonaldEval d) =
      μ.transformedMacdonaldEval d := by
  rw [← garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ d,
    μ.rename_sumCongr_garsiaHaimanFrobeniusEval]

/-- Specializing `(t, q)` at any `tq : Fin 2 → ℂ` in Haglund's `μ.transformedMacdonaldEval d`
produces a symmetric polynomial in `MvPolynomial (Fin d) ℂ`. -/
theorem isSymmetric_aeval_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ)
    (tq : Fin 2 → ℂ) :
    MvPolynomial.IsSymmetric
      (MvPolynomial.aeval
        (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.C (tq k) : MvPolynomial (Fin d) ℂ))
          (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ))
        (μ.transformedMacdonaldEval d)) := by
  rw [← garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval μ d]
  exact isSymmetric_aeval_garsiaHaimanFrobeniusEval μ d tq

open Equiv MvPolynomial Finset TauCeti GarsiaHaiman in
/-- Specializing `garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH` at `(t, q) = (1, 1)` in
`μ.card` variables and inverting the Frobenius characteristic isomorphism shows that the summed
bigraded character of `μ.GarsiaHaimanModule` equals the regular character of
`Equiv.Perm (Fin μ.card)`. -/
theorem sum_garsiaHaimanBidegreeRep_character_eq_regular (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin μ.card)) :
    (∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
      ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
        (μ.garsiaHaimanBidegreeRep i j).character σ) =
      if σ = 1 then (μ.card.factorial : ℚ) else 0 := by
  let f : ClassFunction ℂ (Perm (Fin μ.card)) :=
    ⟨fun τ ↦ ∑ i ∈ range (μ.garsiaHaimanBidegX + 1),
      ∑ j ∈ range (μ.garsiaHaimanBidegY + 1),
        ((μ.garsiaHaimanBidegreeRep i j).character τ : ℂ),
      ClassFunction.mem_iff.mpr fun τ g ↦ by simp [Representation.char_conj]⟩
  let g := ClassFunction.ofCharacter (Representation.leftRegular ℂ (Perm (Fin μ.card)))
  let F := frobeniusCharacteristic (Fin μ.card) μ.card (by simp)
  have hg (τ) : g.val τ = if τ = 1 then (μ.card.factorial : ℂ) else 0 := by
    rw [ClassFunction.ofCharacter_apply, Representation.char_leftRegular,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hreg : (F g).val = psumPart (Fin μ.card) ℂ (1 : Perm (Fin μ.card)).partition := by
    have hn : (μ.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr μ.card.factorial_ne_zero
    simp only [F, frobeniusCharacteristic_eq_sum_psumPart, hg, ite_smul, zero_smul,
      sum_ite_eq', mem_univ, ite_true, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have h : f = g := by
    apply F.injective
    refine Subtype.ext (MvPolynomial.funext fun z ↦ ?_)
    have he : eval z (F f).val =
        eval (Sum.elim ![1, 1] z) (μ.garsiaHaimanFrobeniusEval μ.card) := by
      rw [eval_frobenius]
      simp only [F, frobeniusCharacteristic_eq_sum_psumPart, smul_eq_C_mul, map_mul, eval_C,
        map_sum, eval_psumPart, f, one_pow, one_mul]
    rw [he, garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval, hreg,
      YoungDiagram.transformedMacdonaldEval_def, eval_psumPart, Perm.parts_partition_one]
    simp only [map_sum, map_mul, map_pow, map_prod, eval_X, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, Multiset.map_replicate,
      pow_one, Multiset.prod_replicate]
    rw [← Fintype.prod_sum (fun _ : ↥μ.cells ↦ z)]
    simp
  apply Rat.cast_injective (α := ℂ)
  have hv := congrArg (fun u : ClassFunction ℂ (Perm (Fin μ.card)) ↦ u.val σ) h
  simpa [f, hg, apply_ite] using hv

/-! ### The single-corner case of the Bergeron–Garsia conjecture -/

/-- Deleting any removable corner `u` from a Young diagram `lam` of cardinality `n + 1` produces a
Young diagram whose harmonic derivative space has `ℚ`-dimension `n.factorial`. -/
theorem finrank_garsiaHaimanHarmonic_erase_of_isCorner {n : ℕ} {lam : YoungDiagram}
    (hlam : lam.card = n + 1) {u : ℕ × ℕ} (hu : lam.IsCorner u) :
    Module.finrank ℚ (lam.erase u).garsiaHaimanHarmonic = n.factorial := by
  have hcard : (lam.erase u).card = n := by
    have h := hu.card_erase
    omega
  have hdim : Module.finrank ℚ (lam.erase u).GarsiaHaimanModule = (lam.erase u).card.factorial := by
    have h1 := sum_garsiaHaimanBidegreeRep_character_eq_regular (lam.erase u) 1
    simp only [Representation.char_one, ite_true] at h1
    rw [(lam.erase u).finrank_garsiaHaimanModule_eq_sum_bidegree]
    exact Nat.cast_injective (R := ℚ) (by simpa using h1)
  rw [← (lam.erase u).finrank_garsiaHaimanModule_eq_finrank_harmonic, hdim, hcard]

/-- **Single-corner ($k = 1$) specialization of the Bergeron–Garsia $\frac{n!}{k}$ conjecture**:
for every `n : ℕ`, every Young diagram `lam` of cardinality `n + 1`, and every single-element
corner embedding `c : Fin 1 ↪ ↥lam.corners`, the $1$-fold harmonic intersection has dimension
`n.factorial`. -/
theorem bergeronGarsiaConjecture_one (n : ℕ) (lam : YoungDiagram)
    (hlam : lam.card = n + 1) (c : Fin 1 ↪ ↥lam.corners) :
    1 * Module.finrank ℚ
      ↥(⨅ i : Fin 1,
        (lam.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
          (YoungDiagram.card_erase_of_mem_corners hlam (c i))) =
      n.factorial := by
  rw [one_mul, ciInf_unique]
  have hdef : (default : Fin 1) = 0 := rfl
  rw [hdef, YoungDiagram.finrank_garsiaHaimanHarmonicOfCard,
    finrank_garsiaHaimanHarmonic_erase_of_isCorner hlam
      (YoungDiagram.mem_corners.mp (c 0).property)]

end PaperLib.YoungDiagram

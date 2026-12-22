module

public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerCosets
public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerElliptic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.NumberTheory.Modular.Stabilizer

/-!
# Fixed-Point Locus Counts and Signed Sums for Atkin--Lehner Involutions

For a squarefree level $N \ge 1$ and an exact divisor $d \parallel N$ with $d \neq 1$, computes
the cardinality and signed fixed-point sums of the fixed locus of the Atkin--Lehner involution
$w_d$ on $X_0(N)$ under standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.interiorStabOrder`: stabilizer order in $\Gamma_0(N)/\{\pm 1\}$ at
  interior points of $X_0(N)$ (and $0$ at cusps).

## Main results

* `PaperLib.ModularForm.finite_fixedPoints_atkinLehnerBiholomorph`,
  `PaperLib.ModularForm.card_fixedPoints_atkinLehnerBiholomorph`: finiteness and decomposition
  into regular, order-$2$ elliptic ($d = 2$), and order-$3$ elliptic ($d = 3$) fixed points.
* `PaperLib.ModularForm.sum_fixedPoints_atkinLehnerBiholomorph`: signed Lefschetz-type fixed-point
  sum over `PaperLib.ModularForm.atkinLehnerBiholomorph hd` fixed points for all weights
  $2k \ge 2$.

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

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction PaperLib.ModularCurve Subgroup
  Subgroup.CompactifiedQuotient TauCeti TauCeti.Fuchsian UpperHalfPlane
open scoped MatrixGroups PaperLib.ModularCurve TauCeti.ExactDivisor

namespace PaperLib.ModularForm

/-- The `Γ₀(N)/±1` stabilizer order at an interior point of `X_0(N)`, and `0` at cusps. -/
def interiorStabOrder (N : ℕ) : X0 N → ℕ
  | .ofQuotient q => cardStabilizerOnOrbit q
  | .ofCusp _ => 0

@[simp]
theorem interiorStabOrder_ofQuotient_mk (N : ℕ) (z : ℍ) :
    interiorStabOrder N (.ofQuotient (Quotient.mk'' z)) =
      Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) := by
  simp [interiorStabOrder, cardStabilizerOnOrbit_mk]

private lemma euler_prod_erase_two_eq {N : ℕ} [NeZero N] (hsq : Squarefree N) (h2 : 2 ∣ N) :
    (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2 } : ℚ) =
      ∏ p ∈ (N / 2).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)) := by
  have hnot4 : ¬ 4 ∣ N := fun h4 ↦
    Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 (by simpa [sq] using h4)))
  have hprod : (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2 } : ℚ) =
      ∏ p ∈ N.primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)) := by
    have hz := TauCeti.card_orderTwoElliptic_Gamma0_eq_prod N
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot4] at hz
    exact_mod_cast hz
  have hm0 : N / 2 ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by decide, Nat.le_of_dvd (NeZero.pos N) h2⟩
  have h2nmem : ¬ 2 ∣ N / 2 := fun hd2 ↦
    Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 (by obtain ⟨m, hm⟩ := hd2; exact ⟨m, by omega⟩)))
  have hpf : N.primeFactors = insert 2 (N / 2).primeFactors := by
    conv_lhs => rw [← Nat.mul_div_cancel' h2]
    rw [Nat.primeFactors_mul (by decide) hm0, Nat.Prime.primeFactors Nat.prime_two,
      Finset.singleton_union]
  have h2nmem_pf : 2 ∉ (N / 2).primeFactors := fun h ↦ h2nmem (Nat.dvd_of_mem_primeFactors h)
  rw [hprod, hpf, Finset.prod_insert h2nmem_pf]
  have hχ2 : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by
    have h := ZMod.χ₄_int_eq_if_mod_four 2
    simp only [Int.cast_ofNat] at h
    exact h
  rw [hχ2]
  simp

private lemma euler_prod_erase_three_eq {N : ℕ} [NeZero N] (hsq : Squarefree N) (h3 : 3 ∣ N) :
    (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3 } : ℚ) =
      ∏ p ∈ (N / 3).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) := by
  have hnot9 : ¬ 9 ∣ N := fun h9 ↦
    Nat.prime_three.ne_one (Nat.isUnit_iff.mp (hsq 3 (by simpa [sq] using h9)))
  have hprod : (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3 } : ℚ) =
      ∏ p ∈ N.primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)) := by
    have hz := TauCeti.card_orderThreeElliptic_Gamma0_eq_prod N
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot9] at hz
    exact_mod_cast hz
  have hm0 : N / 3 ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by decide, Nat.le_of_dvd (NeZero.pos N) h3⟩
  have h3nmem : ¬ 3 ∣ N / 3 := fun hd3 ↦
    Nat.prime_three.ne_one
      (Nat.isUnit_iff.mp (hsq 3 (by obtain ⟨m, hm⟩ := hd3; exact ⟨m, by omega⟩)))
  have hpf : N.primeFactors = insert 3 (N / 3).primeFactors := by
    conv_lhs => rw [← Nat.mul_div_cancel' h3]
    rw [Nat.primeFactors_mul (by decide) hm0, Nat.Prime.primeFactors Nat.prime_three,
      Finset.singleton_union]
  have h3nmem_pf : 3 ∉ (N / 3).primeFactors := fun h ↦ h3nmem (Nat.dvd_of_mem_primeFactors h)
  rw [hprod, hpf, Finset.prod_insert h3nmem_pf]
  have hleg3 : legendreSym 3 ((3 : ℕ) : ℤ) = 0 :=
    (legendreSym.eq_zero_iff 3 3).mpr (by decide)
  change (1 + (legendreSym 3 ((3 : ℕ) : ℤ) : ℚ)) * _ = _
  rw [hleg3]
  simp

private lemma fixedPoints_decomposition {N d : ℕ} [NeZero N] (hsq : Squarefree N) (hd : d ∥ N)
    (hd1 : d ≠ 1) :
    let Fix := { x : X0 N // atkinLehnerBiholomorph hd x = x }
    let Fix1 := { x : Fix // interiorStabOrder N x.val = 1 }
    let Fix2 := { x : Fix // interiorStabOrder N x.val = 2 }
    let Fix3 := { x : Fix // interiorStabOrder N x.val = 3 }
    Finite Fix ∧
      (∀ x : Fix, interiorStabOrder N x.val = 1 ∨ interiorStabOrder N x.val = 2 ∨
        interiorStabOrder N x.val = 3) ∧
      ((Nat.card Fix1 : ℚ) + (1 / 3 : ℚ) * (Nat.card Fix3 : ℚ) =
        (if 2 ∣ N / d then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
          else TauCeti.hurwitzClassNumber (4 * d)) *
          ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ))) ∧
      (Nat.card Fix2 : ℚ) = (if d = 2 then
        (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2 } : ℚ) else 0) ∧
      (Nat.card Fix3 : ℚ) = (if d = 3 then
        (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3 } : ℚ) else 0) := by
  intro Fix Fix1 Fix2 Fix3
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  let toPt : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd) → Fix :=
    Quotient.lift (fun M ↦ ⟨.ofQuotient (Quotient.mk'' (alZeroRoot hd M)),
      (atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1 _).mpr
        ⟨⟨M.val, M.isAtkinLehner, M.zero_lt_apply_one_zero⟩,
          atkinLehnerMatrixPSL_smul_alZeroRoot hd M⟩⟩)
      fun M₁ M₂ ⟨g, hg⟩ ↦ Subtype.ext (congrArg Subgroup.CompactifiedQuotient.ofQuotient
        (Quotient.sound' ((Subgroup.orbitRel_map_sl2zToPSL2R_iff _).mpr
          ⟨((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ)), (ConjAct.ofConjAct g).property, by
            dsimp only at hg
            rw [← hg, alZeroRoot_smul hd]⟩)))
  have htoPt_inj : Function.Injective toPt := fun X₁ X₂ h ↦ by
    refine Quotient.inductionOn X₁ (fun M₁ ↦ Quotient.inductionOn X₂ (fun M₂ heq ↦ ?_)) h
    have hq : (Quotient.mk'' (alZeroRoot hd M₁) :
        orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ) =
        Quotient.mk'' (alZeroRoot hd M₂) :=
      Subgroup.CompactifiedQuotient.ofQuotient.inj (congrArg Subtype.val heq)
    obtain ⟨γ, hγ, hγz⟩ := (Subgroup.orbitRel_map_sl2zToPSL2R_iff _).mp (Quotient.exact' hq)
    refine Quotient.sound' ⟨ConjAct.toConjAct ⟨γ, hγ⟩, alZeroRoot_injective hd ?_⟩
    rw [alZeroRoot_smul hd, ConjAct.ofConjAct_toConjAct]
    exact hγz
  have htoPt_stab (X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd)) :
      (cardStabilizerOnOrbit X : ℚ) = 2 * (interiorStabOrder N (toPt X).val : ℚ) := by
    refine Quotient.inductionOn X fun M ↦ ?_
    change (cardStabilizerOnOrbit (Quotient.mk'' M) : ℚ) =
      2 * (interiorStabOrder N (.ofQuotient (Quotient.mk'' (alZeroRoot hd M))) : ℚ)
    rw [cardStabilizerOnOrbit_mk, interiorStabOrder_ofQuotient_mk]
    exact_mod_cast card_stabilizer_alZeroMatrix hd M
  have hcases : ∀ x : Fix, interiorStabOrder N x.val = 1 ∨ interiorStabOrder N x.val = 2 ∨
      interiorStabOrder N x.val = 3 := fun ⟨x, hx⟩ ↦ by
    cases x with
    | ofCusp C => exact absurd hx (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C)
    | ofQuotient q =>
      refine Quotient.inductionOn q (fun z _ ↦ ?_) hx
      rw [interiorStabOrder_ofQuotient_mk]
      by_cases h1 : Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) = 1
      · exact Or.inl h1
      · right
        rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one h1 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩
        · exact Or.inl h2
        · exact Or.inr h3
  have hFix1_equiv :
      { X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd) //
          interiorStabOrder N (toPt X).val = 1 } ≃ Fix1 :=
    Equiv.ofBijective (fun X ↦ ⟨toPt X.val, X.property⟩)
      ⟨fun a b h ↦ Subtype.ext (htoPt_inj (Subtype.mk.inj h)),
       fun ⟨⟨x, hx⟩, hx1⟩ ↦ by
         cases x with
         | ofCusp C => exact absurd hx (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C)
         | ofQuotient q =>
           refine Quotient.inductionOn q (fun z hfz hfz1 ↦ ?_) hx hx1
           obtain ⟨M, hMz⟩ := (atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1 z).mp hfz
           have htr0 : M.val.trace = 0 := by
             by_contra htr
             have hne1 := cardStabilizer_ne_one_of_atkinLehner_trace_ne_zero hd hd1
               M.isAtkinLehner hMz htr
             rw [interiorStabOrder_ofQuotient_mk] at hfz1
             exact hne1 hfz1
           let M0 : ALZeroMatrix hd.dvd := ⟨M.val, M.isAtkinLehner, htr0, M.zero_lt_apply_one_zero⟩
           have hz_eq := alZeroRoot_eq_of_trace_eq_zero hd htr0 hMz
           refine ⟨⟨Quotient.mk'' M0, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
           · change interiorStabOrder N (.ofQuotient (Quotient.mk'' (alZeroRoot hd M0))) = 1
             dsimp only [M0]
             simpa [hz_eq] using hfz1
           · dsimp only [M0]
             simp [toPt, hz_eq]⟩
  have hFix2_equiv : Fix2 ≃ { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      d = 2 ∧ cardStabilizerOnOrbit q = 2 } :=
    { toFun := fun ⟨⟨x, hx⟩, hx2⟩ ↦ match x, hx, hx2 with
        | .ofCusp C, hx, _ => False.elim (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C hx)
        | .ofQuotient q, hx, hx2 => ⟨q, Quotient.inductionOn q (fun z hfz hfz2 ↦ by
            rw [interiorStabOrder_ofQuotient_mk] at hfz2
            exact ⟨((atkinLehner_orderTwo_fixed_iff hd hd1 hfz2).1).mp hfz,
              by simpa [cardStabilizerOnOrbit_mk] using hfz2⟩) hx hx2⟩
      invFun := fun ⟨q, hd2, hq2⟩ ↦ ⟨⟨.ofQuotient q, Quotient.inductionOn q (fun z hq2' ↦ by
          rw [cardStabilizerOnOrbit_mk] at hq2'
          exact ((atkinLehner_orderTwo_fixed_iff hd hd1 hq2').1).mpr hd2) hq2⟩, hq2⟩
      left_inv := fun ⟨⟨x, hx⟩, hx2⟩ ↦ by
        cases x
        · rfl
        · exact False.elim (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 _ hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hFix3_equiv : Fix3 ≃ { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      d = 3 ∧ cardStabilizerOnOrbit q = 3 } :=
    { toFun := fun ⟨⟨x, hx⟩, hx3⟩ ↦ match x, hx, hx3 with
        | .ofCusp C, hx, _ => False.elim (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C hx)
        | .ofQuotient q, hx, hx3 => ⟨q, Quotient.inductionOn q (fun z hfz hfz3 ↦ by
            rw [interiorStabOrder_ofQuotient_mk] at hfz3
            exact ⟨((atkinLehner_orderThree_fixed_iff hd hd1 hfz3).1).mp hfz,
              by simpa [cardStabilizerOnOrbit_mk] using hfz3⟩) hx hx3⟩
      invFun := fun ⟨q, hd3, hq3⟩ ↦ ⟨⟨.ofQuotient q, Quotient.inductionOn q (fun z hq3' ↦ by
          rw [cardStabilizerOnOrbit_mk] at hq3'
          exact ((atkinLehner_orderThree_fixed_iff hd hd1 hq3').1).mpr hd3) hq3⟩, hq3⟩
      left_inv := fun ⟨⟨x, hx⟩, hx3⟩ ↦ by
        cases x
        · rfl
        · exact False.elim (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 _ hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hFix3_al0 :
      { X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd) //
          interiorStabOrder N (toPt X).val = 3 } ≃ Fix3 :=
    Equiv.ofBijective (fun X ↦ ⟨toPt X.val, X.property⟩)
      ⟨fun a b h ↦ Subtype.ext (htoPt_inj (Subtype.mk.inj h)),
       fun ⟨⟨x, hx⟩, hx3⟩ ↦ by
         cases x with
         | ofCusp C => exact absurd hx (atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 C)
         | ofQuotient q =>
           refine Quotient.inductionOn q (fun z hfz hfz3 ↦ ?_) hx hx3
           rw [interiorStabOrder_ofQuotient_mk] at hfz3
           have hd3 : d = 3 := ((atkinLehner_orderThree_fixed_iff hd hd1 hfz3).1).mp hfz
           obtain ⟨M0, hM0⟩ := ((atkinLehner_orderThree_fixed_iff hd hd1 hfz3).2).mpr hd3
           refine ⟨⟨Quotient.mk'' M0, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
           · change interiorStabOrder N (.ofQuotient (Quotient.mk'' (alZeroRoot hd M0))) = 3
             rw [hM0, interiorStabOrder_ofQuotient_mk]
             exact hfz3
           · simp [toPt, hM0]⟩
  have hfin_al0 : Finite (orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd)) :=
    finite_alZeroMatrix_orbit hsq hd.dvd
  have hfin2 : Finite { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2 } :=
    Finite.of_equiv { x : ZMod N // x ^ 2 + 1 = 0 } (TauCeti.gamma0OrderTwoEllipticEquiv N)
  have hfin3 : Finite { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3 } :=
    Finite.of_equiv { x : ZMod N // x ^ 2 - x + 1 = 0 } (TauCeti.gamma0OrderThreeEllipticEquiv N)
  have hfin_Fix1 : Finite Fix1 := Finite.of_equiv _ hFix1_equiv
  have hfin_Fix2 : Finite Fix2 := Finite.of_equiv
    { q : { q // cardStabilizerOnOrbit q = 2 } // d = 2 }
    ⟨fun x ↦ hFix2_equiv.symm ⟨x.val.val, x.property, x.val.property⟩,
     fun x ↦ ⟨⟨(hFix2_equiv x).val, (hFix2_equiv x).property.2⟩, (hFix2_equiv x).property.1⟩,
     fun x ↦ by
       have hr : (hFix2_equiv (hFix2_equiv.symm ⟨x.val.val, x.property, x.val.property⟩)).val =
           x.val.val :=
         congrArg Subtype.val (hFix2_equiv.right_inv ⟨x.val.val, x.property, x.val.property⟩)
       exact Subtype.ext (Subtype.ext hr),
     fun x ↦ hFix2_equiv.left_inv x⟩
  have hfin_Fix3 : Finite Fix3 := Finite.of_equiv
    { q : { q // cardStabilizerOnOrbit q = 3 } // d = 3 }
    ⟨fun x ↦ hFix3_equiv.symm ⟨x.val.val, x.property, x.val.property⟩,
     fun x ↦ ⟨⟨(hFix3_equiv x).val, (hFix3_equiv x).property.2⟩, (hFix3_equiv x).property.1⟩,
     fun x ↦ by
       have hr : (hFix3_equiv (hFix3_equiv.symm ⟨x.val.val, x.property, x.val.property⟩)).val =
           x.val.val :=
         congrArg Subtype.val (hFix3_equiv.right_inv ⟨x.val.val, x.property, x.val.property⟩)
       exact Subtype.ext (Subtype.ext hr),
     fun x ↦ hFix3_equiv.left_inv x⟩
  have hFix_equiv_sum : Fix ≃ Fix1 ⊕ Fix2 ⊕ Fix3 :=
    { toFun := fun x ↦
        if h1 : interiorStabOrder N x.val = 1 then .inl ⟨x, h1⟩
        else if h2 : interiorStabOrder N x.val = 2 then .inr (.inl ⟨x, h2⟩)
        else .inr (.inr ⟨x, ((hcases x).resolve_left h1).resolve_left h2⟩)
      invFun := fun s ↦ match s with
        | .inl x => x.val
        | .inr (.inl x) => x.val
        | .inr (.inr x) => x.val
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨x, h1⟩ | ⟨x, h2⟩ | ⟨x, h3⟩
        · simp [h1]
        · simp [h2]
        · simp [h3] }
  have hfin_Fix : Finite Fix := Finite.of_equiv _ hFix_equiv_sum.symm
  refine ⟨hfin_Fix, hcases, ?_, ?_, ?_⟩
  · have hsum_al0 := finsum_alZeroMatrix_eq hsq hd
    let instFinAL0 : Fintype (orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd)) :=
      Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype] at hsum_al0
    have hpt_cases : ∀ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
        interiorStabOrder N (toPt X).val = 1 ∨ interiorStabOrder N (toPt X).val = 3 := fun X ↦ by
      refine Quotient.inductionOn X fun M ↦ ?_
      change interiorStabOrder N (.ofQuotient (Quotient.mk'' (alZeroRoot hd M))) = 1 ∨
        interiorStabOrder N (.ofQuotient (Quotient.mk'' (alZeroRoot hd M))) = 3
      rw [interiorStabOrder_ofQuotient_mk]
      rcases cardStabilizer_alZeroRoot_cases hd M with h1 | h2 | h3
      · exact Or.inl h1
      · exact False.elim (((atkinLehner_orderTwo_fixed_iff hd hd1 h2).2) ⟨M, rfl⟩)
      · exact Or.inr h3
    have hsplit : (∑ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
        (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ)) =
        (Nat.card Fix1 : ℚ) + (1 / 3 : ℚ) * (Nat.card Fix3 : ℚ) := by
      have hterm : ∀ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
          (2 : ℚ) / (cardStabilizerOnOrbit X : ℚ) =
            (if interiorStabOrder N (toPt X).val = 1 then (1 : ℚ) else 0) +
            (if interiorStabOrder N (toPt X).val = 3 then (1 / 3 : ℚ) else 0) := fun X ↦ by
        rw [htoPt_stab X]
        rcases hpt_cases X with h1 | h3
        · simp [h1]
        · simp [h3]; norm_num
      have hsum3 : (∑ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
          if interiorStabOrder N (toPt X).val = 3 then (1 / 3 : ℚ) else 0) =
          (1 / 3 : ℚ) * ∑ X : orbitRel.Quotient (ConjAct ↥(Gamma0 N)) (ALZeroMatrix hd.dvd),
            if interiorStabOrder N (toPt X).val = 3 then (1 : ℚ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hsum3, Finset.sum_boole, Finset.sum_boole]
      have hc1 : (Finset.univ.filter (fun X ↦ interiorStabOrder N (toPt X).val = 1)).card =
          Nat.card Fix1 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr hFix1_equiv
      have hc3 : (Finset.univ.filter (fun X ↦ interiorStabOrder N (toPt X).val = 3)).card =
          Nat.card Fix3 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr hFix3_al0
      rw [hc1, hc3]
    linarith [hsum_al0, hsplit]
  · by_cases hd2 : d = 2
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hd2 hn]
      have he : Fix2 ≃ { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2 } :=
        hFix2_equiv.trans ⟨fun q ↦ ⟨q.val, q.property.2⟩, fun q ↦ ⟨q.val, hd2, q.property⟩,
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [Nat.card_congr he]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd2]
      have h0 : Nat.card Fix2 = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ hd2 (hFix2_equiv x).property.1⟩)
      simp [h0]
  · by_cases hd3 : d = 3
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hd3 hn]
      have he : Fix3 ≃ { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3 } :=
        hFix3_equiv.trans ⟨fun q ↦ ⟨q.val, q.property.2⟩, fun q ↦ ⟨q.val, hd3, q.property⟩,
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [Nat.card_congr he]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd3]
      have h0 : Nat.card Fix3 = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ hd3 (hFix3_equiv x).property.1⟩)
      simp [h0]

/-- Finiteness of the fixed-point locus of `atkinLehnerBiholomorph hd` at squarefree level
`N` with `d ∥ N`, `d ≠ 1`. -/
theorem finite_fixedPoints_atkinLehnerBiholomorph {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) :
    Finite { x : X0 N // atkinLehnerBiholomorph hd x = x } :=
  (fixedPoints_decomposition hsq hd hd1).1

/-- Number of fixed points of the Atkin--Lehner involution `w_d` on `X_0(N)` ($N$ squarefree,
`d ∥ N`, `d ≠ 1`), expressed via `ALZeroMatrix` Hurwitz sums and elliptic-point counts. -/
theorem card_fixedPoints_atkinLehnerBiholomorph {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) :
    (Nat.card { x : X0 N // atkinLehnerBiholomorph hd x = x } : ℚ) =
      (if 2 ∣ N / d then TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
        else TauCeti.hurwitzClassNumber (4 * d)) *
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) +
      (if d = 2 then
        (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2 } : ℚ) else 0) +
      (if d = 3 then
        (2 / 3 : ℚ) *
          (Nat.card { q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            cardStabilizerOnOrbit q = 3 } : ℚ) else 0) := by
  obtain ⟨hfin, hcases, h13, h2, h3⟩ := fixedPoints_decomposition hsq hd hd1
  let instFinFix : Fintype { x : X0 N // atkinLehnerBiholomorph hd x = x } := Fintype.ofFinite _
  let Fix := { x : X0 N // atkinLehnerBiholomorph hd x = x }
  have hcard_split : (Nat.card Fix : ℚ) =
      (Nat.card { x : Fix // interiorStabOrder N x.val = 1 } : ℚ) +
      (Nat.card { x : Fix // interiorStabOrder N x.val = 2 } : ℚ) +
      (Nat.card { x : Fix // interiorStabOrder N x.val = 3 } : ℚ) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := Fix)]
    have hsum1 : ((Finset.univ : Finset Fix).card : ℚ) = ∑ _x : Fix, (1 : ℚ) := by
      simp [Finset.sum_const]
    have hpt : ∀ x : Fix, (1 : ℚ) =
        (if interiorStabOrder N x.val = 1 then (1 : ℚ) else 0) +
        (if interiorStabOrder N x.val = 2 then (1 : ℚ) else 0) +
        (if interiorStabOrder N x.val = 3 then (1 : ℚ) else 0) := fun x ↦ by
      rcases hcases x with h | h | h <;> simp [h]
    rw [hsum1]
    have hc : ∀ (p : Fix → Prop) [DecidablePred p],
        ((Finset.univ.filter p).card : ℚ) = (Nat.card { x : Fix // p x } : ℚ) := fun p _ ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_boole, hc, hc, hc]
  have hgoal : (Nat.card Fix : ℚ) =
      ((Nat.card { x : Fix // interiorStabOrder N x.val = 1 } : ℚ) +
        (1 / 3 : ℚ) * (Nat.card { x : Fix // interiorStabOrder N x.val = 3 } : ℚ)) +
      (Nat.card { x : Fix // interiorStabOrder N x.val = 2 } : ℚ) +
      (2 / 3 : ℚ) * (Nat.card { x : Fix // interiorStabOrder N x.val = 3 } : ℚ) := by
    linarith [hcard_split]
  change (Nat.card Fix : ℚ) = _
  rw [hgoal, h13, h2, h3]
  by_cases hd3 : d = 3 <;> simp [hd3]

private lemma neg_one_pow_k_add_half (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℚ) ^ (k + k / 2) / 2 = -TauCeti.hurwitzClassNumber 4 * (-1 : ℚ) ^ ((k - 1) / 2) := by
  rw [TauCeti.hurwitzClassNumber_four]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
  obtain ⟨q, r, hqr, hlt⟩ : ∃ q r, k' = 2 * q + r ∧ r < 2 :=
    ⟨k' / 2, k' % 2, (Nat.div_add_mod k' 2).symm, Nat.mod_lt _ (by decide)⟩
  subst hqr
  rw [hsub]
  have hev : ∀ n : ℕ, (-1 : ℚ) ^ (2 * n) = 1 := fun n ↦ by rw [pow_mul]; norm_num
  have hdiv2 : ∀ a : ℕ, (2 * q + a) / 2 = q + a / 2 := fun a ↦ by omega
  interval_cases r
  · simp only [Nat.add_zero]
    rw [show (2 * q + 1) / 2 = q by omega,
      show 2 * q + 1 + q = 2 * q + (q + 1) by ring, pow_add, hev q, one_mul,
      show (2 * q) / 2 = q by omega, pow_add, pow_one]
    ring
  · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega,
      show 2 * q + 1 + 1 + (q + 1) = 2 * (q + 1) + (q + 1) by ring, pow_add, hev (q + 1), one_mul,
      show (2 * q + 1) / 2 = q by omega, pow_add, pow_one]
    ring

private lemma neg_one_pow_k_add_two_thirds (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℚ) ^ (k + 2 * k / 3) / 2 =
      (1 / 3 : ℚ) * ((-1 : ℚ) ^ k / 2) -
        TauCeti.hurwitzClassNumber 3 *
          ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) := by
  rw [TauCeti.hurwitzClassNumber_three]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
  obtain ⟨q, r, hqr, hlt⟩ : ∃ q r, k' = 6 * q + r ∧ r < 6 :=
    ⟨k' / 6, k' % 6, (Nat.div_add_mod k' 6).symm, Nat.mod_lt _ (by decide)⟩
  subst hqr
  rw [hsub]
  have hdiv6 : ∀ a : ℕ, (6 * q + a) / 3 = 2 * q + a / 3 := fun a ↦ by omega
  have hdiv26 : ∀ a : ℕ, (2 * (6 * q + a)) / 3 = 4 * q + 2 * a / 3 := fun a ↦ by omega
  have hmod6 : ∀ a : ℕ, (6 * q + a) % 3 = a % 3 := fun a ↦ by omega
  interval_cases r <;>
    simp only [Nat.add_assoc, hdiv6, hdiv26, hmod6] <;>
    norm_num [pow_add, pow_mul]

/-- Signed fixed-point sum of the Atkin--Lehner involution `w_d` on `X_0(N)` ($N$ squarefree,
`d ∥ N`, `d ≠ 1`, `1 ≤ k`) corresponding to the Eichler--Selberg / Lefschetz trace terms on
$S_{2k}(\Gamma_0(N))$. -/
theorem sum_fixedPoints_atkinLehnerBiholomorph {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℚ) *
        ∑ᶠ x : { x : X0 N // atkinLehnerBiholomorph hd x = x },
          (-1 : ℚ) ^ (k +
            (if interiorStabOrder N x.val = 2 then k / 2 else 0) +
            (if interiorStabOrder N x.val = 3 then 2 * k / 3 else 0)) =
      ((-1 : ℚ) ^ k / 2) *
        (if 2 ∣ N / d then
          TauCeti.hurwitzClassNumber (4 * d) + 2 * TauCeti.hurwitzClassNumber d
        else TauCeti.hurwitzClassNumber (4 * d)) *
        ∏ p ∈ (N / d).primeFactors.erase 2, (1 + (jacobiSym (-(d : ℤ)) p : ℚ)) -
      (if d = 2 then
        TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
          (∏ p ∈ (N / d).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)))
      else 0) -
      (if d = 3 then
        TauCeti.hurwitzClassNumber 3 *
          ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
          (∏ p ∈ (N / d).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)))
      else 0) := by
  obtain ⟨hfin, hcases, h13, h2, h3⟩ := fixedPoints_decomposition hsq hd hd1
  let instFinFix : Fintype { x : X0 N // atkinLehnerBiholomorph hd x = x } := Fintype.ofFinite _
  let Fix := { x : X0 N // atkinLehnerBiholomorph hd x = x }
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  have hterm : ∀ x : Fix,
      (1 / 2 : ℚ) * (-1 : ℚ) ^ (k +
        (if interiorStabOrder N x.val = 2 then k / 2 else 0) +
        (if interiorStabOrder N x.val = 3 then 2 * k / 3 else 0)) =
      (if interiorStabOrder N x.val = 1 then (-1 : ℚ) ^ k / 2 else 0) +
      (if interiorStabOrder N x.val = 2 then
        -TauCeti.hurwitzClassNumber 4 * (-1 : ℚ) ^ ((k - 1) / 2) else 0) +
      (if interiorStabOrder N x.val = 3 then
        (1 / 3 : ℚ) * ((-1 : ℚ) ^ k / 2) -
          TauCeti.hurwitzClassNumber 3 *
            ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) else 0) := fun x ↦ by
    rcases hcases x with h | h | h
    · simp [h]; ring
    · simp [h]
      have h4 := neg_one_pow_k_add_half k hk
      rw [TauCeti.hurwitzClassNumber_four] at h4
      linear_combination h4
    · simp [h]
      have h3e := neg_one_pow_k_add_two_thirds k hk
      rw [TauCeti.hurwitzClassNumber_three] at h3e
      by_cases hk3 : k % 3 = 2 <;> simp [hk3] at h3e ⊢ <;> linear_combination h3e
  have hconst_sum : ∀ (p : Fix → Prop) [DecidablePred p] (c : ℚ),
      (∑ x : Fix, if p x then c else 0) =
        c * ∑ x : Fix, if p x then (1 : ℚ) else 0 := fun p _ c ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hconst_sum (fun x : Fix ↦ interiorStabOrder N x.val = 1),
    hconst_sum (fun x : Fix ↦ interiorStabOrder N x.val = 2),
    hconst_sum (fun x : Fix ↦ interiorStabOrder N x.val = 3),
    Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
  simp only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have h2prod : (if d = 2 then
      TauCeti.hurwitzClassNumber 4 * ((-1 : ℚ) ^ ((k - 1) / 2)) *
        (∏ p ∈ (N / d).primeFactors, (1 + (ZMod.χ₄ (p : ZMod 4) : ℚ)))
      else 0) =
      (TauCeti.hurwitzClassNumber 4 * (-1 : ℚ) ^ ((k - 1) / 2)) *
        (Nat.card { x : Fix // interiorStabOrder N x.val = 2 } : ℚ) := by
    rw [h2]
    by_cases hd2 : d = 2
    · subst hd2
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        euler_prod_erase_two_eq hsq hd.dvd]
    · simp [hd2]
  have h3prod : (if d = 3 then
      TauCeti.hurwitzClassNumber 3 *
        ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1)) *
        (∏ p ∈ (N / d).primeFactors, (1 + (legendreSym 3 (p : ℤ) : ℚ)))
      else 0) =
      (TauCeti.hurwitzClassNumber 3 *
          ((-1 : ℚ) ^ ((k - 1) / 3) * (if k % 3 = 2 then 2 else 1))) *
        (Nat.card { x : Fix // interiorStabOrder N x.val = 3 } : ℚ) := by
    rw [h3]
    by_cases hd3 : d = 3
    · subst hd3
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        euler_prod_erase_three_eq hsq hd.dvd]
    · simp [hd3]
  rw [h2prod, h3prod]
  linear_combination ((-1 : ℚ) ^ k / 2) * h13

end PaperLib.ModularForm

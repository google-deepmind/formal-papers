module

public import PaperLib.NumberTheory.Multiquadratic.Signature
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant

import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.Multiquadratic.CMField.Basic
import TauCeti.NumberTheory.Multiquadratic.Galois.Kummer
import TauCeti.NumberTheory.NumberField.Discriminant.Relative

/-!
# Subfield-Product Discriminant Formula and Biquadratic Specializations

For a finite Galois extension $K / \mathbb{Q}$ whose Galois group has exponent dividing $2$, this
module establishes the unsigned and signed subfield-product discriminant formulas
$
  \lvert \mathrm{discr}(K) \rvert
    = \prod_{F \in \mathrm{quadraticSubfields}(\mathbb{Q}, K)} \lvert \mathrm{discr}(F) \rvert,
  \qquad
  \mathrm{discr}(K)
    = \prod_{F \in \mathrm{quadraticSubfields}(\mathbb{Q}, K)} \mathrm{discr}(F),
$
by combining the global Artin conductor--discriminant product over complex characters of
$\mathrm{Gal}(K / \mathbb{Q})$ with the character--subfield bijection of
`PaperLib.NumberTheory.Multiquadratic.Signature` and the archimedean sign parity of real and
imaginary quadratic subfields. We then deduce the radical subset-product discriminant formula, the
biquadratic three-factor formula $\mathrm{discr}(\mathbb{Q}(x, y)) = \mathrm{discr}(\mathbb{Q}(x))
\mathrm{discr}(\mathbb{Q}(y)) \mathrm{discr}(\mathbb{Q}(x y))$, and the worked shared-ramification
discriminants $\mathrm{discr}(\mathbb{Q}(i, \sqrt{2})) = 256$ and
$\mathrm{discr}(\mathbb{Q}(\sqrt{2}, \sqrt{3})) = 2304$.

## Main declarations

- `TauCeti.Multiquadratic.natAbs_discr_eq_prod_quadraticSubfields`,
  `TauCeti.Multiquadratic.discr_eq_prod_quadraticSubfields`: unsigned and signed subfield-product
  discriminant formulas across all degrees $[K : \mathbb{Q}] = 2^n$ ($n \ge 0$).
- `TauCeti.Multiquadratic.numberField_adjoin_of_sq_eq`,
  `TauCeti.Multiquadratic.discr_adjoin_sq_eq`,
  `TauCeti.Multiquadratic.discr_adjoin_range_eq_prod_nonempty_finset`,
  `TauCeti.Multiquadratic.discr_biquadratic_eq_mul`: radical-presentation and biquadratic
  discriminant specializations.
- `TauCeti.Multiquadratic.discr_adjoin_I_sqrt_two`,
  `TauCeti.Multiquadratic.finiteDimensional_adjoin_sqrt_two_three`,
  `TauCeti.Multiquadratic.discr_adjoin_sqrt_two_three`,
  `TauCeti.Multiquadratic.exists_biquadratic_shared_ramification_witness`,
  `TauCeti.Multiquadratic.exists_totallyReal_biquadratic_witness`: worked shared-ramification
  discriminants ($256$ and $2304$) and active `[Nontrivial]` witnesses.
-/

public section

open IntermediateField Module NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

/-! ### 1. Subfield-product discriminant formula -/

section CompositumDiscriminant

/-- `Type 0` helper for the unsigned subfield-product discriminant formula, before universe
transport via complex embedding. -/
private lemma natAbs_discr_eq_prod_quadraticSubfields_zero {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    (NumberField.discr K).natAbs =
      ∏ F ∈ quadraticSubfields ℚ K, (NumberField.discr F).natAbs := by
  classical
  let _ : IsAbelianGalois ℚ K := isAbelianGalois_of_exponent_dvd_two hexp
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (K ≃ₐ[ℚ] K)) :=
    HasEnoughRootsOfUnity.of_dvd ℂ hexp
  let _ : Fintype ((K ≃ₐ[ℚ] K) →* ℂˣ) := Fintype.ofFinite ((K ≃ₐ[ℚ] K) →* ℂˣ)
  have hcd := TauCeti.ClassFieldTheory.relDiscr_eq_finprod_finitePart_abelianConductor
    (K := ℚ) (L := K) ℂ
  rw [finprod_eq_prod_of_fintype] at hcd
  have hnorm := congrArg Ideal.absNorm hcd
  rw [TauCeti.NumberField.absNorm_relDiscr_ringOfIntegers_rat K, map_prod] at hnorm
  rw [hnorm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : (K ≃ₐ[ℚ] K) →* ℂˣ))]
  have htriv : Ideal.absNorm
      (TauCeti.ClassFieldTheory.abelianConductor ℚ
        (fixedField (1 : (K ≃ₐ[ℚ] K) →* ℂˣ).ker)).finitePart = 1 := by
    rw [MonoidHom.ker_one, IsGalois.fixedField_top,
      TauCeti.ClassFieldTheory.abelianConductor_eq_of_algEquiv (IntermediateField.botEquiv ℚ K),
      TauCeti.ClassFieldTheory.abelianConductor_self,
      TauCeti.GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top]
  rw [htriv, one_mul]
  let e1 : {χ : (K ≃ₐ[ℚ] K) →* ℂˣ // χ ∈ Finset.univ.erase 1} ≃
      {χ : (K ≃ₐ[ℚ] K) →* ℂˣ // χ ≠ 1} :=
    Equiv.subtypeEquivRight fun χ ↦ by simp
  rw [← Finset.prod_coe_sort (Finset.univ.erase (1 : (K ≃ₐ[ℚ] K) →* ℂˣ)),
    ← Finset.prod_coe_sort (quadraticSubfields ℚ K)]
  refine Fintype.prod_equiv (e1.trans (nontrivialCharEquivQuadraticSubfieldsMem hexp)) _ _
    fun χ ↦ ?_
  have hdeg : finrank ℚ (fixedField χ.val.ker) = 2 :=
    (finrank_fixedField_ker_eq_two_iff_ne_one hexp χ.val).mpr (e1 χ).property
  have hrel := TauCeti.ClassFieldTheory.relDiscr_eq_finitePart_abelianConductor_pow
    ℚ (fixedField χ.val.ker) (hdeg ▸ Nat.prime_two)
  rw [hdeg, pow_one] at hrel
  rw [← hrel]
  exact TauCeti.NumberField.absNorm_relDiscr_ringOfIntegers_rat (fixedField χ.val.ker)

/-- **Unsigned subfield-product discriminant formula.** For any finite Galois extension
$K / \mathbb{Q}$ whose Galois group has exponent dividing $2$, the absolute value of the
discriminant of $K$ equals the product of the absolute values of the discriminants of its
quadratic subfields. -/
theorem natAbs_discr_eq_prod_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    (NumberField.discr K).natAbs =
      ∏ F ∈ quadraticSubfields ℚ K, (NumberField.discr F).natAbs := by
  classical
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  set K₀ : IntermediateField ℚ ℂ := φ.fieldRange
  let e : K ≃ₐ[ℚ] K₀ := φ.equivFieldRange
  let _ : NumberField K₀ := { to_finiteDimensional := e.toLinearEquiv.finiteDimensional }
  let _ : IsGalois ℚ K₀ := IsGalois.of_algEquiv e
  have hexp₀ : Monoid.exponent (K₀ ≃ₐ[ℚ] K₀) ∣ 2 := by
    rw [Monoid.exponent_eq_of_mulEquiv (AlgEquiv.autCongr e).symm]
    exact hexp
  have hK₀ := natAbs_discr_eq_prod_quadraticSubfields_zero (K := K₀) hexp₀
  rw [NumberField.discr_eq_discr_of_algEquiv K e, hK₀]
  rw [← Finset.prod_coe_sort (quadraticSubfields ℚ K₀),
    ← Finset.prod_coe_sort (quadraticSubfields ℚ K)]
  let eqSub : {F // F ∈ quadraticSubfields ℚ K} ≃ {F // F ∈ quadraticSubfields ℚ K₀} :=
    ((quadraticSubfieldsEquivSubtype ℚ K).trans (quadraticSubfieldsCongr e)).trans
      (quadraticSubfieldsEquivSubtype ℚ K₀).symm
  refine Fintype.prod_equiv eqSub.symm _ _ fun F₀ ↦ ?_
  let F := eqSub.symm F₀
  have hmap : F.val.map e.toAlgHom = F₀.val := congrArg Subtype.val (eqSub.apply_symm_apply F₀)
  let eF : F.val ≃ₐ[ℚ] F₀.val :=
    (IntermediateField.equivMap F.val e.toAlgHom).trans (IntermediateField.equivOfEq hmap)
  rw [NumberField.discr_eq_discr_of_algEquiv F.val eF]

/-- Sign parity of `NumberField.discr K`: $\mathrm{discr}(K) > 0$ holds if and only if the number of
quadratic subfields of $K$ with negative discriminant is even. -/
private lemma discr_pos_iff_even_card_filter_discr_neg {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    0 < NumberField.discr K ↔
      Even ((quadraticSubfields ℚ K).filter
        (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0)).card := by
  set S_neg := (quadraticSubfields ℚ K).filter
    (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0)
  rcases isTotallyReal_or_isTotallyComplex K with hreal | hcomp
  · have hposK : 0 < NumberField.discr K := by
      let _ := hreal
      rw [← InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr,
        IsTotallyReal.nrComplexPlaces_eq_zero]
      exact Even.zero
    have hemp : S_neg = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro F hF
      rw [Finset.mem_filter] at hF
      have hposF := (isTotallyReal_iff_forall_discr_pos hexp).mp hreal F hF.1
      omega
    rw [hemp, Finset.card_empty]
    exact ⟨fun _ ↦ Even.zero, fun _ ↦ hposK⟩
  · let _ := hcomp
    have hcount : 2 * S_neg.card = finrank ℚ K := two_mul_card_filter_discr_neg_eq_finrank hexp
    obtain ⟨n, -, -, -, -, -, hfin⟩ := exists_root_adjoin_range_eq_top (K := ℚ) (L := K) hexp
    rcases n with _ | _ | n
    · have h2r2 := IsTotallyComplex.finrank K
      omega
    · have hdeg2 : finrank ℚ K = 2 := by rw [hfin]; norm_num
      have hnegK : NumberField.discr K < 0 :=
        (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hdeg2).mpr hcomp
      have hcard1 : S_neg.card = 1 := by omega
      rw [hcard1]
      exact ⟨fun _ ↦ by omega, fun hev ↦ absurd hev Nat.not_even_one⟩
    · have hdeg4 : 4 ≤ finrank ℚ K := by
        rw [hfin]
        exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hposK : 0 < NumberField.discr K := discr_pos_of_four_le_finrank hexp hdeg4
      have hdvd4 : 4 ∣ finrank ℚ K := by
        rw [hfin]
        exact (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 (by omega : 2 ≤ n + 2)
      obtain ⟨k, hk⟩ := hdvd4
      exact ⟨fun _ ↦ ⟨k, by omega⟩, fun _ ↦ hposK⟩

/-- Sign parity of a finite product of nonzero integers: $\prod_{x \in s} f(x) > 0$ holds if and
only if the number of negative factors is even. -/
private lemma prod_pos_iff_even_card_filter_neg {α : Type*} (s : Finset α)
    (f : α → ℤ) (hne : ∀ x ∈ s, f x ≠ 0) :
    0 < (∏ x ∈ s, f x) ↔ Even (s.filter (fun x ↦ f x < 0)).card := by
  set S_neg := s.filter (fun x ↦ f x < 0)
  set S_pos := s.filter (fun x ↦ 0 < f x)
  have hpart : ∏ x ∈ s, f x = (∏ x ∈ S_pos, f x) * (∏ x ∈ S_neg, f x) := by
    have hcompl : S_neg = s.filter (fun x ↦ ¬ 0 < f x) := by
      refine Finset.filter_congr fun x hx ↦ ?_
      have := hne x hx
      omega
    rw [hcompl, ← Finset.prod_filter_mul_prod_filter_not s (fun x ↦ 0 < f x)]
  have hpos_part : 0 < ∏ x ∈ S_pos, f x :=
    Finset.prod_pos fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hneg_rewrite : ∏ x ∈ S_neg, f x = (-1 : ℤ) ^ S_neg.card * ∏ x ∈ S_neg, (-f x) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hneg_abs_pos : 0 < ∏ x ∈ S_neg, (-f x) :=
    Finset.prod_pos fun x hx ↦ neg_pos.mpr (Finset.mem_filter.mp hx).2
  rw [hpart, hneg_rewrite, ← mul_assoc, mul_comm _ ((-1 : ℤ) ^ _), mul_assoc]
  set P := (∏ x ∈ S_pos, f x) * ∏ x ∈ S_neg, (-f x)
  have hP : 0 < P := mul_pos hpos_part hneg_abs_pos
  rcases Nat.even_or_odd S_neg.card with hev | hodd
  · rw [hev.neg_one_pow, one_mul]
    exact ⟨fun _ ↦ hev, fun _ ↦ hP⟩
  · rw [hodd.neg_one_pow, neg_one_mul]
    have hnot_ev : ¬ Even S_neg.card := Nat.not_even_iff_odd.mpr hodd
    exact ⟨fun _ ↦ by omega, fun h ↦ absurd h hnot_ev⟩

/-- **Signed subfield-product discriminant formula.** For any finite Galois extension
$K / \mathbb{Q}$ whose Galois group has exponent dividing $2$, the signed discriminant of $K$
equals the product of the signed discriminants of its quadratic subfields:
$\mathrm{discr}(K) = \prod_{F \in \mathrm{quadraticSubfields}(\mathbb{Q}, K)} \mathrm{discr}(F).$
This holds unconditionally across all degrees $[K : \mathbb{Q}] = 2^n$ ($n \ge 0$), including
$\mathbb{Q}$, quadratic fields, biquadratic fields, and higher multiquadratic extensions with
arbitrary shared dyadic or odd ramification. -/
theorem discr_eq_prod_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    NumberField.discr K = ∏ F ∈ quadraticSubfields ℚ K, NumberField.discr F := by
  have hnat' : (NumberField.discr K).natAbs =
      (∏ F ∈ quadraticSubfields ℚ K, NumberField.discr F).natAbs := by
    rw [natAbs_discr_eq_prod_quadraticSubfields hexp, Int.natAbs_prod]
  have hsign_lhs := discr_pos_iff_even_card_filter_discr_neg hexp
  have hsign_rhs := prod_pos_iff_even_card_filter_neg (quadraticSubfields ℚ K)
    (fun F : IntermediateField ℚ K ↦ NumberField.discr F)
    (fun F _ ↦ NumberField.discr_ne_zero F)
  have hK_ne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hprod_ne : (∏ F ∈ quadraticSubfields ℚ K, NumberField.discr F) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun F _ ↦ NumberField.discr_ne_zero F
  by_cases hpos : 0 < NumberField.discr K
  · have hrhs_pos : 0 < ∏ F ∈ quadraticSubfields ℚ K, NumberField.discr F :=
      hsign_rhs.mpr (hsign_lhs.mp hpos)
    have h1 := Int.natAbs_of_nonneg hpos.le
    have h2 := Int.natAbs_of_nonneg hrhs_pos.le
    omega
  · have hrhs_not_pos := mt (hsign_lhs.mpr ∘ hsign_rhs.mp) hpos
    have h1 := Int.ofNat_natAbs_of_nonpos (by omega : NumberField.discr K ≤ 0)
    have h2 := Int.ofNat_natAbs_of_nonpos
      (by omega : (∏ F ∈ quadraticSubfields ℚ K, NumberField.discr F) ≤ 0)
    omega

/-- Every intermediate field generated by a square root of a rational number in characteristic
zero is a number field. -/
theorem numberField_adjoin_of_sq_eq {L : Type*} [Field L] [CharZero L] {z : L} {r : ℚ}
    (hz : z ^ 2 = algebraMap ℚ L r) : NumberField ℚ⟮z⟯ :=
  { to_finiteDimensional := adjoin.finiteDimensional
      (IsIntegral.of_pow two_pos (by rw [hz]; exact isIntegral_algebraMap)) }

/-- For a squarefree integer $d$ that is not a rational square and a root $x \in L$ of $x^2 = d$,
the quadratic field $\mathbb{Q}(x)$ has discriminant `fundamentalDiscriminant d`. -/
theorem discr_adjoin_sq_eq {L : Type*} [Field L] [CharZero L] {d : ℤ} {x : L}
    (hsf : Squarefree d) (hx : x ^ 2 = algebraMap ℚ L (d : ℚ)) (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    @NumberField.discr ℚ⟮x⟯ _ (numberField_adjoin_of_sq_eq hx) = fundamentalDiscriminant d := by
  have hd := discr_adjoin_singleton_eq_fundamentalDiscriminant hsf
    (by rw [hx, IsScalarTower.algebraMap_apply ℤ ℚ L]; simp) hnsq
  dsimp only at hd
  exact (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans hd

/-- **Subset-product discriminant formula for a radical presentation.** Let
$d : \iota \to \mathbb{Q}$ be a finite family of square-class independent rational radicands with
square roots $\mathrm{root} : \iota \to L$ in a characteristic-zero field $L$. Then the
discriminant of $\mathbb{Q}(\mathrm{root}_i : i \in \iota)$ equals the product over all nonempty
subsets $S \subseteq \iota$ of the discriminants of
$\mathbb{Q}(\prod_{i \in S} \mathrm{root}_i)$. -/
theorem discr_adjoin_range_eq_prod_nonempty_finset {L : Type*} [Field L] [CharZero L]
    {ι : Type*} [Fintype ι] {d : ι → ℚ} {root : ι → L}
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    let _ : NumberField (adjoin ℚ (Set.range root)) :=
      { to_finiteDimensional := finiteDimensional_adjoin_range hroot }
    NumberField.discr (adjoin ℚ (Set.range root)) =
      ∏ S : {S : Finset ι // S.Nonempty},
        @NumberField.discr ℚ⟮∏ i ∈ S.val, root i⟯ _
          (numberField_adjoin_of_sq_eq (prod_root_sq hroot S.val)) := by
  let nfM : NumberField (adjoin ℚ (Set.range root)) :=
    { to_finiteDimensional := finiteDimensional_adjoin_range hroot }
  let galM : IsGalois ℚ (adjoin ℚ (Set.range root)) := isGalois hroot
  change @NumberField.discr (adjoin ℚ (Set.range root)) _ nfM = _
  rw [@discr_eq_prod_quadraticSubfields (adjoin ℚ (Set.range root)) _ nfM galM
      (aut_exponent_dvd_two hroot),
    ← Finset.prod_coe_sort (quadraticSubfields ℚ (adjoin ℚ (Set.range root)))]
  refine (Fintype.prod_equiv (nonemptyFinsetEquivQuadraticSubfields hroot hindep) _ _
    fun S ↦ ?_).symm
  let nfS : NumberField ℚ⟮∏ i ∈ S.val, root i⟯ :=
    numberField_adjoin_of_sq_eq (prod_root_sq hroot S.val)
  let F_in : IntermediateField ℚ (adjoin ℚ (Set.range root)) :=
    adjoin ℚ {prodRootMem (K := ℚ) root S.val}
  have hlift : IntermediateField.lift F_in = ℚ⟮∏ i ∈ S.val, root i⟯ := by
    rw [lift_adjoin_simple, prodRootMem_coe]
  let eS : F_in ≃ₐ[ℚ] ℚ⟮∏ i ∈ S.val, root i⟯ :=
    (liftAlgEquiv F_in).trans (equivOfEq hlift)
  have heqF : ((nonemptyFinsetEquivQuadraticSubfields hroot hindep S :
      {F // F ∈ quadraticSubfields ℚ (adjoin ℚ (Set.range root))}) :
      IntermediateField ℚ (adjoin ℚ (Set.range root))) = F_in :=
    nonemptyFinsetEquivQuadraticSubfields_apply hroot hindep S
  let eTot : ((nonemptyFinsetEquivQuadraticSubfields hroot hindep S :
      {F // F ∈ quadraticSubfields ℚ (adjoin ℚ (Set.range root))}) :
      IntermediateField ℚ (adjoin ℚ (Set.range root))) ≃ₐ[ℚ] ℚ⟮∏ i ∈ S.val, root i⟯ :=
    (equivOfEq heqF).trans eS
  exact (@NumberField.discr_eq_discr_of_algEquiv _ _ _ _ _ nfS eTot).symm

private lemma indep_fin_two_of_not_isSquare {a b : ℚ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, (![a, b] : Fin 2 → ℚ) i) := by
  intro S hS
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_pair (by decide)]
    exact hab
  · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]
    exact ha
  · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]
    exact hb
  · exfalso
    obtain ⟨i, hi⟩ := hS
    fin_cases i <;> contradiction

private lemma univ_nonempty_fin_two :
    (Finset.univ : Finset {S : Finset (Fin 2) // S.Nonempty}) =
      {⟨{0}, Finset.singleton_nonempty 0⟩, ⟨{1}, Finset.singleton_nonempty 1⟩,
        ⟨{0, 1}, by simp⟩} := by
  ext ⟨S, hS⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1]
  · left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1]
  · exfalso
    obtain ⟨i, hi⟩ := hS
    fin_cases i <;> contradiction

/-- **Biquadratic discriminant formula.** Let $x, y$ be square roots in a characteristic-zero field
$L$ of rational numbers $a, b \in \mathbb{Q}$ such that none of $a$, $b$, or $a b$ is a square in
$\mathbb{Q}$. Then the biquadratic field $\mathbb{Q}(x, y)$ has signed discriminant
$\mathrm{discr}(\mathbb{Q}(x, y)) =
  \mathrm{discr}(\mathbb{Q}(x)) \cdot \mathrm{discr}(\mathbb{Q}(y)) \cdot
  \mathrm{discr}(\mathbb{Q}(x y)).$ -/
theorem discr_biquadratic_eq_mul {L : Type*} [Field L] [CharZero L] {a b : ℚ} {x y : L}
    (hx : x ^ 2 = algebraMap ℚ L a) (hy : y ^ 2 = algebraMap ℚ L b)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    let _ : NumberField ℚ⟮x, y⟯ :=
      { to_finiteDimensional := by
          have hset : ({x, y} : Set L) = Set.range (![x, y] : Fin 2 → L) := by
            ext z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
              Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            tauto
          rw [hset]
          exact finiteDimensional_adjoin_range (d := ![a, b])
            (fun i ↦ by fin_cases i <;> assumption) }
    NumberField.discr ℚ⟮x, y⟯ =
      @NumberField.discr ℚ⟮x⟯ _ (numberField_adjoin_of_sq_eq hx) *
      @NumberField.discr ℚ⟮y⟯ _ (numberField_adjoin_of_sq_eq hy) *
      @NumberField.discr ℚ⟮x * y⟯ _
        (numberField_adjoin_of_sq_eq (r := a * b) (by rw [mul_pow, hx, hy, ← map_mul])) := by
  classical
  set d : Fin 2 → ℚ := ![a, b]
  set root : Fin 2 → L := ![x, y]
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i) := fun i ↦ by fin_cases i <;> assumption
  have hindep := indep_fin_two_of_not_isSquare ha hb hab
  have hrange : Set.range root = ({x, y} : Set L) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, root, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  let nfM : NumberField (adjoin ℚ (Set.range root)) :=
    { to_finiteDimensional := finiteDimensional_adjoin_range hroot }
  let nfXY : NumberField ℚ⟮x, y⟯ :=
    { to_finiteDimensional := by rw [hrange.symm]; exact finiteDimensional_adjoin_range hroot }
  change @NumberField.discr ℚ⟮x, y⟯ _ nfXY = _
  have hmain := discr_adjoin_range_eq_prod_nonempty_finset hroot hindep
  change @NumberField.discr (adjoin ℚ (Set.range root)) _ nfM = _ at hmain
  rw [@NumberField.discr_eq_discr_of_algEquiv _ _ nfXY _ _ nfM
      (equivOfEq (congrArg (adjoin ℚ) hrange.symm)), hmain]
  let g (S : {S : Finset (Fin 2) // S.Nonempty}) : ℤ :=
    @NumberField.discr ℚ⟮∏ i ∈ S.val, root i⟯ _
      (numberField_adjoin_of_sq_eq (prod_root_sq hroot S.val))
  change ∏ S ∈ Finset.univ, g S = _
  rw [univ_nonempty_fin_two, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have hcongr {u v : L} {ru rv : ℚ} (hu : u ^ 2 = algebraMap ℚ L ru)
      (hv : v ^ 2 = algebraMap ℚ L rv) (huv : u = v) :
      @NumberField.discr ℚ⟮u⟯ _ (numberField_adjoin_of_sq_eq hu) =
        @NumberField.discr ℚ⟮v⟯ _ (numberField_adjoin_of_sq_eq hv) :=
    @NumberField.discr_eq_discr_of_algEquiv _ _ (numberField_adjoin_of_sq_eq hu) _ _
      (numberField_adjoin_of_sq_eq hv) (equivOfEq (congrArg (adjoin ℚ ∘ Set.singleton) huv))
  let s0 : {S : Finset (Fin 2) // S.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
  let s1 : {S : Finset (Fin 2) // S.Nonempty} := ⟨{1}, Finset.singleton_nonempty 1⟩
  let s01 : {S : Finset (Fin 2) // S.Nonempty} := ⟨{0, 1}, by simp⟩
  have heq0 := hcongr (prod_root_sq hroot s0.val) hx (by simp [s0, root])
  have heq1 := hcongr (prod_root_sq hroot s1.val) hy (by simp [s1, root])
  have heq01 := hcongr (v := x * y) (rv := a * b) (prod_root_sq hroot s01.val)
    (by rw [mul_pow, hx, hy, ← map_mul])
    (by change ∏ i ∈ ({0, 1} : Finset (Fin 2)), root i = x * y
        rw [Finset.prod_pair (by decide)]; rfl)
  dsimp only [g]
  rw [heq0, heq1, heq01, mul_assoc]

/-! ### 2. Worked shared-ramification examples and `[Nontrivial]` witnesses -/

/-- **Worked example: $\mathrm{discr}(\mathbb{Q}(i, \sqrt{2})) = 256$.** All three quadratic
subfields $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{2})$, and $\mathbb{Q}(\sqrt{-2})$ ramify wildly at $2$
with discriminants $-4$, $8$, and $-8$ (pairwise non-coprime), and the biquadratic subfield-product
formula yields $(-4) \cdot 8 \cdot (-8) = 256 = 2^8$. -/
theorem discr_adjoin_I_sqrt_two :
    let _ : NumberField (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) :=
      { to_finiteDimensional := FiniteDimensional.of_finrank_pos
          (by rw [finrank_adjoin_I_sqrt_two]; omega) }
    NumberField.discr (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) = 256 := by
  have hx : Complex.I ^ 2 = algebraMap ℚ ℂ ((-1 : ℤ) : ℚ) := by simp [Complex.I_sq]
  have hy : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = algebraMap ℚ ℂ ((2 : ℤ) : ℚ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha : ¬ IsSquare ((-1 : ℤ) : ℚ) := not_isSquare_of_neg (by norm_num)
  have hb : ¬ IsSquare ((2 : ℤ) : ℚ) :=
    Int.prime_two.squarefree.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hab : ¬ IsSquare (((-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ)) := not_isSquare_of_neg (by norm_num)
  have hbiq := discr_biquadratic_eq_mul hx hy ha hb hab
  have hd1 := discr_adjoin_sq_eq squarefree_one.neg hx ha
  have hd2 := discr_adjoin_sq_eq Int.prime_two.squarefree hy hb
  have hxy : (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = algebraMap ℚ ℂ ((-2 : ℤ) : ℚ) := by
    rw [mul_pow, hx, hy, ← map_mul]; norm_num
  have hd3 : @NumberField.discr ℚ⟮Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⟯ _
      (numberField_adjoin_of_sq_eq (r := ((-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ))
        (by rw [mul_pow, hx, hy, ← map_mul])) = fundamentalDiscriminant (-2) :=
    (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans
      (discr_adjoin_sq_eq Int.prime_two.squarefree.neg hxy (not_isSquare_of_neg (by norm_num)))
  rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at hd1 hd2 hd3
  let nfTarget : NumberField ℚ⟮Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)⟯ :=
    { to_finiteDimensional := FiniteDimensional.of_finrank_pos
        (by rw [finrank_adjoin_I_sqrt_two]; omega) }
  change @NumberField.discr _ _ nfTarget = 256
  refine ((congrArg (@NumberField.discr _ _) (Subsingleton.elim nfTarget _)).trans hbiq).trans ?_
  rw [hd1, hd2, hd3]
  norm_num

/-- The biquadratic subfield $\mathbb{Q}(\sqrt{2}, \sqrt{3}) \subseteq \mathbb{R}$ is
finite-dimensional over $\mathbb{Q}$. -/
theorem finiteDimensional_adjoin_sqrt_two_three :
    FiniteDimensional ℚ (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)) := by
  have hset : ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) =
      Set.range (![Real.sqrt 2, Real.sqrt 3] : Fin 2 → ℝ) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hset]
  refine finiteDimensional_adjoin_range (d := ![(2 : ℚ), 3]) fun i ↦ ?_
  fin_cases i
  · simp
  · simp

/-- **Worked example: $\mathrm{discr}(\mathbb{Q}(\sqrt{2}, \sqrt{3})) = 2304$.** The three real
quadratic subfields $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{3})$, and $\mathbb{Q}(\sqrt{6})$ have
discriminants $8$, $12$, and $24$, all sharing dyadic and ternary ramification, and their product is
$8 \cdot 12 \cdot 24 = 2304 = 2^8 \cdot 3^2$. -/
theorem discr_adjoin_sqrt_two_three :
    let _ : NumberField (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)) :=
      { to_finiteDimensional := finiteDimensional_adjoin_sqrt_two_three }
    NumberField.discr (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)) = 2304 := by
  have hx : Real.sqrt 2 ^ 2 = algebraMap ℚ ℝ ((2 : ℤ) : ℚ) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hy : Real.sqrt 3 ^ 2 = algebraMap ℚ ℝ ((3 : ℤ) : ℚ) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsf6 : Squarefree (6 : ℤ) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, squarefree_mul_iff]
    exact ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime, Int.prime_two.squarefree,
      Int.prime_three.squarefree⟩
  have ha : ¬ IsSquare ((2 : ℤ) : ℚ) :=
    Int.prime_two.squarefree.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hb : ¬ IsSquare ((3 : ℤ) : ℚ) :=
    Int.prime_three.squarefree.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hnsq6 : ¬ IsSquare ((6 : ℤ) : ℚ) :=
    hsf6.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hab : ¬ IsSquare (((2 : ℤ) : ℚ) * ((3 : ℤ) : ℚ)) := by
    rw [show ((2 : ℤ) : ℚ) * ((3 : ℤ) : ℚ) = ((6 : ℤ) : ℚ) by norm_num]
    exact hnsq6
  have hbiq := discr_biquadratic_eq_mul hx hy ha hb hab
  have hd1 := discr_adjoin_sq_eq Int.prime_two.squarefree hx ha
  have hd2 := discr_adjoin_sq_eq Int.prime_three.squarefree hy hb
  have hxy6 : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = algebraMap ℚ ℝ ((6 : ℤ) : ℚ) := by
    rw [mul_pow, hx, hy, ← map_mul]; norm_num
  have hd3 : @NumberField.discr ℚ⟮Real.sqrt 2 * Real.sqrt 3⟯ _
      (numberField_adjoin_of_sq_eq (r := ((2 : ℤ) : ℚ) * ((3 : ℤ) : ℚ))
        (by rw [mul_pow, hx, hy, ← map_mul])) = fundamentalDiscriminant 6 :=
    (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans
      (discr_adjoin_sq_eq hsf6 hxy6 hnsq6)
  rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at hd1 hd2 hd3
  let nfTarget : NumberField ℚ⟮Real.sqrt 2, Real.sqrt 3⟯ :=
    { to_finiteDimensional := finiteDimensional_adjoin_sqrt_two_three }
  change @NumberField.discr _ _ nfTarget = 2304
  refine ((congrArg (@NumberField.discr _ _) (Subsingleton.elim nfTarget _)).trans hbiq).trans ?_
  rw [hd1, hd2, hd3]
  norm_num

/-- Active totally complex `[Nontrivial]` witness: $\mathbb{Q}(i, \sqrt{2}) \subseteq \mathbb{C}$
is Galois of exponent dividing $2$ and degree $4$, totally complex with $3$ quadratic subfields,
unit rank $1$, and positive discriminant $256$. -/
theorem exists_biquadratic_shared_ramification_witness :
    ∃ (K : IntermediateField ℚ ℂ) (hfd : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K),
      let _ : NumberField K := { to_finiteDimensional := hfd }
      have := hgal
      Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧
      finrank ℚ K = 4 ∧
      IsTotallyComplex K ∧
      (quadraticSubfields ℚ K).card = 3 ∧
      NumberField.Units.rank K = 1 ∧
      NumberField.discr K = 256 := by
  let p : Unit → ℕ := fun _ ↦ 2
  let K : IntermediateField ℚ ℂ := adjoin ℚ (Set.range (cmRoot p))
  have hrange : Set.range (cmRoot p) = ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ) := by
    rw [range_cmRoot]; ext z; simp [p]
  have hfd : FiniteDimensional ℚ K := finiteDimensional_adjoin_range (cmRoot_sq p)
  have hgal : IsGalois ℚ K := isGalois (cmRoot_sq p)
  let _ : NumberField K := { to_finiteDimensional := hfd }
  have hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := aut_exponent_dvd_two (cmRoot_sq p)
  have hdeg : finrank ℚ K = 4 := by
    have h := finrank_adjoin_I_sqrt_two; rwa [← hrange] at h
  have hcomp : IsTotallyComplex K := by
    refine isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨Complex.I, subset_adjoin ℚ _ (by rw [hrange]; simp)⟩ : K)) (r := -1) ?_ (by norm_num)
    apply Subtype.ext; simp [Complex.I_sq]
  let _ := hcomp
  refine ⟨K, hfd, hgal, hexp, hdeg, hcomp, ?_, ?_, ?_⟩
  · rw [card_quadraticSubfields hexp, hdeg]
  · have h2r2 := IsTotallyComplex.finrank K
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  · let nf2 : NumberField ℚ⟮Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)⟯ :=
      { to_finiteDimensional := FiniteDimensional.of_finrank_pos
          (by rw [finrank_adjoin_I_sqrt_two]; omega) }
    exact (@NumberField.discr_eq_discr_of_algEquiv K _ _ _ _ nf2
      (equivOfEq (congrArg (adjoin ℚ) hrange))).trans discr_adjoin_I_sqrt_two

/-- Active totally real `[Nontrivial]` witness:
$\mathbb{Q}(\sqrt{2}, \sqrt{3}) \subseteq \mathbb{R}$ is Galois of exponent dividing $2$ and
degree $4$, totally real with $3$ real quadratic subfields,
unit rank $3$, torsion order $2$, and discriminant $8 \cdot 12 \cdot 24 = 2304$. -/
theorem exists_totallyReal_biquadratic_witness :
    ∃ (K : IntermediateField ℚ ℝ) (hfd : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K),
      let _ : NumberField K := { to_finiteDimensional := hfd }
      have := hgal
      Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧
      finrank ℚ K = 4 ∧
      IsTotallyReal K ∧
      (quadraticSubfields ℚ K).card = 3 ∧
      NumberField.Units.rank K = 3 ∧
      NumberField.Units.torsionOrder K = 2 ∧
      NumberField.discr K = 2304 := by
  set d : Fin 2 → ℚ := ![(2 : ℚ), 3]
  set root : Fin 2 → ℝ := ![Real.sqrt 2, Real.sqrt 3]
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ ℝ (d i) := fun i ↦ by
    fin_cases i
    · simp [root, d]
    · simp [root, d]
  have hsf6 : Squarefree (6 : ℤ) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, squarefree_mul_iff]
    exact ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime, Int.prime_two.squarefree,
      Int.prime_three.squarefree⟩
  have hnsq2 : ¬ IsSquare (2 : ℚ) := by
    simpa using Int.prime_two.squarefree.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hnsq3 : ¬ IsSquare (3 : ℚ) := by
    simpa using Int.prime_three.squarefree.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hnsq6 : ¬ IsSquare ((2 : ℚ) * 3) := by
    rw [show (2 : ℚ) * 3 = ((6 : ℤ) : ℚ) by norm_num]
    exact hsf6.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hindep := indep_fin_two_of_not_isSquare hnsq2 hnsq3 hnsq6
  let K : IntermediateField ℚ ℝ := adjoin ℚ (Set.range root)
  have hfd : FiniteDimensional ℚ K := finiteDimensional_adjoin_range hroot
  have hgal : IsGalois ℚ K := isGalois hroot
  let nfK : NumberField K := { to_finiteDimensional := hfd }
  have hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := aut_exponent_dvd_two hroot
  have hdeg : finrank ℚ K = 4 := by
    have h := finrank_adjoin_range hroot hindep
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hrealK : IsTotallyReal K := ⟨fun w ↦ by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
      (Complex.ofRealHom.comp K.val) w.embedding (by ext; simp)
    rw [← hσ]; ext z; simp⟩
  let _ := hrealK
  have hrange : Set.range root = ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, root, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  let nf23 : NumberField ℚ⟮Real.sqrt 2, Real.sqrt 3⟯ :=
    { to_finiteDimensional := by rw [← hrange]; exact hfd }
  have hdiscrK : @NumberField.discr K _ nfK = 2304 :=
    (@NumberField.discr_eq_discr_of_algEquiv K _ nfK _ _ nf23
      (equivOfEq (congrArg (adjoin ℚ) hrange))).trans
      ((congrArg (@NumberField.discr _ _) (Subsingleton.elim nf23 _)).trans
        discr_adjoin_sqrt_two_three)
  refine ⟨K, hfd, hgal, hexp, hdeg, hrealK, ?_, ?_,
    torsionOrder_eq_two_of_isTotallyReal K, hdiscrK⟩
  · rw [card_quadraticSubfields hexp, hdeg]
  · rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank K, hdeg]

end CompositumDiscriminant

end TauCeti.Multiquadratic

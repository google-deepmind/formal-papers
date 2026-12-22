module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.Cyclotomic.Growth
import TauCeti.RingTheory.Iwasawa.Cyclotomic.Primary
import TauCeti.RingTheory.Iwasawa.VerticalBlock
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Horizontal Weierstrass Blocks and Iwasawa's Asymptotic Growth Theorem

Over a complete discrete valuation ring $\mathcal{O}$ of characteristic $0$ with finite residue
field $k = \mathcal{O} / \mathfrak{m}$ of characteristic $p$, residue cardinality $q = p^f$, and
absolute ramification index $e = v_{\mathcal{O}}(p) \ge 1$, this module establishes exact
horizontal Weierstrass block cardinality laws for $\nu_{p, n_0, n}$ and $\omega_{p, n}$, the
unconditional relative Iwasawa growth theorem for torsion $\Lambda$-modules, Iwasawa's asymptotic
cardinality and $p$-adic valuation growth formulas for coinvariant towers over
$\mathcal{O}\llbracket X \rrbracket$ and $\mathbb{Z}_p\llbracket X \rrbracket$, and asymptotic
uniqueness of $(\mu, \lambda, \nu)$ with realizations over $\mathbb{Z}_p\llbracket X \rrbracket$.

## Main declarations

* `Iwasawa.ramificationIndex`, `Iwasawa.residueDegree`: absolute ramification index
  $e = v_{\mathcal{O}}(p)$ and residue degree $f = [k : \mathbb{F}_p]$.
* `Iwasawa.torsionBy_nuSeries_quotient_span_eq_bot`,
  `Iwasawa.finite_quotSMulTop_nuSeries_quotient_span`,
  `Iwasawa.natCard_quotSMulTop_nuSeries_quotient_span`: horizontal block laws for $\nu_{p, n_0, n}$.
* `Iwasawa.torsionBy_omegaSeries_quotient_span_eq_bot`,
  `Iwasawa.finite_quotSMulTop_omegaSeries_quotient_span`,
  `Iwasawa.natCard_quotSMulTop_omegaSeries_quotient_span`: horizontal laws for $\omega_{p, n}$.
* `Iwasawa.exists_natCard_quotSMulTop_nuSeries`: unconditional relative Iwasawa growth theorem.
* `Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries`,
  `Iwasawa.exists_natCard_quotSMulTop_omegaSeries`,
  `Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries`,
  `Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_finrank`,
  `Iwasawa.exists_natCard_quotSMulTop_omegaSeries_padicInt`,
  `Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt`: coinvariant growth laws.
* `Iwasawa.eq_of_forall_ge_pow_mul_add_mul_add_eq`,
  `Iwasawa.padicInt_vertical_growth_witness`,
  `Iwasawa.padicInt_horizontal_growth_witness`,
  `Iwasawa.padicInt_augmentation_nu_growth_witness`: uniqueness and explicit realizations.

## References

* Debanjana Kundu, Katharina Mueller, *Understanding ramification of branched
  {$\mathbb{Z}_p$}-covers*, arXiv:2508.15677 (2025) (source licensed under CC BY 4.0).
-/

public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace Iwasawa

/-! ### 1. Mixed-Characteristic DVR Ramification Index and Residue Degree -/

section DVRInvariants

/-- The absolute ramification index $e = v_{\mathcal{O}}(p) \in \mathbb{N}$ of a discrete valuation
ring $\mathcal{O}$ at a natural number $p$, defined as the natural-number projection of
`IsDiscreteValuationRing.addVal O (p : O)`. When $(p : \mathcal{O}) \neq 0$ (in particular when
$\mathcal{O}$ has characteristic $0$ and $p$ is prime), `addVal O (p : O)` is finite and coincides
with `(ramificationIndex p O : ℕ∞)`. -/
noncomputable def ramificationIndex (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : ℕ :=
  (IsDiscreteValuationRing.addVal O (p : O)).toNat

/-- Definitional expansion of `Iwasawa.ramificationIndex`. -/
theorem ramificationIndex_def (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    ramificationIndex p O = (IsDiscreteValuationRing.addVal O (p : O)).toNat :=
  (rfl)

/-- The residue degree $f = [\mathcal{O} / \mathfrak{m} : \mathbb{F}_p]$ of a local commutative
ring $\mathcal{O}$ whose residue field has characteristic $p$, defined via the canonical
`ZMod p`-algebra structure on `IsLocalRing.ResidueField O`. -/
noncomputable def residueDegree (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] : ℕ :=
  let := ZMod.algebra (ResidueField O) p
  Module.finrank (ZMod p) (ResidueField O)

/-- Definitional expansion of `Iwasawa.residueDegree`. -/
theorem residueDegree_def (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] :
    residueDegree p O =
      (let := ZMod.algebra (ResidueField O) p
       Module.finrank (ZMod p) (ResidueField O)) :=
  (rfl)

/-- Any `Module (ZMod p) (ResidueField O)` structure agrees with the canonical one, so
`Iwasawa.residueDegree p O` equals `Module.finrank (ZMod p) (ResidueField O)`. -/
@[simp, grind =]
theorem residueDegree_eq_finrank (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] [m : Module (ZMod p) (ResidueField O)] :
    residueDegree p O = Module.finrank (ZMod p) (ResidueField O) := by
  change @Module.finrank (ZMod p) (ResidueField O) _ _ (ZMod.algebra (ResidueField O) p).toModule =
    @Module.finrank (ZMod p) (ResidueField O) _ _ m
  congr 1
  exact Subsingleton.elim _ _

private lemma natCast_mem_maximalIdeal (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] : (p : O) ∈ maximalIdeal O := by
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

section MixedCharDVR

variable (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O]

/-- In a characteristic-$0$ discrete valuation ring $\mathcal{O}$, `addVal O (p : O)` is finite and
equals `(ramificationIndex p O : ℕ∞)`. -/
@[simp, grind =]
theorem coe_ramificationIndex :
    (ramificationIndex p O : ℕ∞) = IsDiscreteValuationRing.addVal O (p : O) := by
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have htop : IsDiscreteValuationRing.addVal O (p : O) ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hp0
  exact ENat.natCast_toNat htop

/-- In a characteristic-$0$ discrete valuation ring $\mathcal{O}$, the principal ideal $(p)$ equals
$\mathfrak{m}^{e}$, where $e = \mathrm{ramificationIndex}(p, \mathcal{O})$. -/
theorem span_natCast_eq_maximalIdeal_pow_ramificationIndex :
    Ideal.span {(p : O)} = maximalIdeal O ^ ramificationIndex p O := by
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hk : ramificationIndex p O = k := by
    rw [ramificationIndex_def, IsDiscreteValuationRing.addVal_def (p : O) u hϖ k hu,
      ENat.toNat_natCast]
  rw [hk, hu, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq]

/-- In a mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$, the absolute
ramification index $e = v_{\mathcal{O}}(p)$ is strictly positive. -/
theorem ramificationIndex_pos [CharP (ResidueField O) p] : 0 < ramificationIndex p O := by
  have hmem : (p : O) ∈ maximalIdeal O ^ 1 := by
    rw [pow_one]
    exact natCast_mem_maximalIdeal p O
  rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
    ← coe_ramificationIndex p O, Nat.cast_le] at hmem
  exact hmem

end MixedCharDVR

/-- For $\mathcal{O} = \mathbb{Z}_p$, the absolute ramification index $v_{\mathbb{Z}_p}(p)$ is
$1$. -/
@[simp, grind =]
theorem ramificationIndex_padicInt (p : ℕ) [Fact p.Prime] :
    ramificationIndex p ℤ_[p] = 1 := by
  rw [ramificationIndex_def,
    TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr PadicInt.irreducible_p,
    ENat.toNat_one]

/-- Over a local ring $\mathcal{O}$ with finite residue field $k$ of characteristic $p$ ($p$ prime),
$\lvert k \rvert = p^f$ where $f = \mathrm{residueDegree}(p, \mathcal{O})$. -/
theorem natCard_residueField_eq_pow_residueDegree (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O]
    [IsLocalRing O] [Finite (ResidueField O)] [CharP (ResidueField O) p] :
    Nat.card (ResidueField O) = p ^ residueDegree p O := by
  let := ZMod.algebra (ResidueField O) p
  have : Module.Finite (ZMod p) (ResidueField O) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (ResidueField O)
  rw [residueDegree_def, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Over a local ring $\mathcal{O}$ with finite residue field $k$ of characteristic $p$ ($p$ prime),
the residue degree $f = [k : \mathbb{F}_p]$ is strictly positive. -/
theorem residueDegree_pos (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] [CharP (ResidueField O) p] :
    0 < residueDegree p O := by
  by_contra h
  have h0 : residueDegree p O = 0 := Nat.eq_zero_of_not_pos h
  have hcard := natCard_residueField_eq_pow_residueDegree p O
  rw [h0, pow_zero] at hcard
  exact (Finite.one_lt_card (α := ResidueField O)).ne' hcard

/-- For $\mathcal{O} = \mathbb{Z}_p$, the residue field has characteristic $p$. -/
instance instCharPResidueFieldPadicInt (p : ℕ) [Fact p.Prime] :
    CharP (ResidueField ℤ_[p]) p :=
  ((PadicInt.residueField (p := p)).toRingHom.charP_iff_charP p).mpr inferInstance

/-- For $\mathcal{O} = \mathbb{Z}_p$, the residue degree $[\mathbb{F}_p : \mathbb{F}_p]$ is $1$. -/
@[simp, grind =]
theorem residueDegree_padicInt (p : ℕ) [Fact p.Prime] :
    residueDegree p ℤ_[p] = 1 := by
  have hcard := natCard_residueField_eq_pow_residueDegree p ℤ_[p]
  rw [PadicInt.card_residueField p] at hcard
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hcard.symm)

end DVRInvariants

/-! ### 2. Horizontal Weierstrass Block Cardinality Laws -/

section HorizontalBlock

private lemma natCard_quotient_span_of_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {δ : O} (hδ : δ ≠ 0) :
    ∃ c : ℕ, IsDiscreteValuationRing.addVal O δ = c ∧
      Nat.card (O ⧸ Ideal.span {δ}) = Nat.card (ResidueField O) ^ c := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨c, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  refine ⟨c, IsDiscreteValuationRing.addVal_def' u hϖ c, ?_⟩
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

private lemma associated_norm_nuSeries {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [CharP (ResidueField O) p] {G : O[X]} (hG : G.IsDistinguishedAt (maximalIdeal O))
    {n₀ : ℕ} (hn₀ : G.natDegree * ramificationIndex p O < n₀) (n : ℕ) :
    Associated
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)}) (nuSeries p O n₀ n)))
      ((p : O) ^ (G.natDegree * (n - n₀))) := by
  rw [nuSeries_eq_prod_cyclotomic]
  exact hG.associated_norm_mk_prod_cyclotomic_prime_pow_comp_X_add_one
    (span_natCast_eq_maximalIdeal_pow_ramificationIndex p O).symm.le hn₀ n

section UnconditionalNu

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]

/-- **Horizontal block injectivity for $\nu_{p, n_0, n}$.** Over a complete mixed-characteristic
$(0, p)$ discrete valuation ring $\mathcal{O}$, if $G \in \mathcal{O}[X]$ is distinguished at
$\mathfrak{m}$ and $n_0 > e \deg G$, then multiplication by $\nu_{p, n_0, n}$ on
$H = \mathcal{O}\llbracket X \rrbracket / (G)$ has trivial kernel for every $n \in \mathbb{N}$. -/
theorem torsionBy_nuSeries_quotient_span_eq_bot {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ : ℕ}
    (hn₀ : G.natDegree * ramificationIndex p O < n₀) (n : ℕ) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) (nuSeries p O n₀ n) = ⊥ := by
  have H := hG.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hassoc := associated_norm_nuSeries hG hn₀ n
  rw [H.torsionBy_eq_bot_iff]
  exact hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)

/-- **Horizontal block cardinality formula for $\nu_{p, n_0, n}$.** Over a complete
mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$ with residue field $k$ of
cardinality $q$ and absolute ramification index $e = v_{\mathcal{O}}(p)$, if
$G \in \mathcal{O}[X]$ is distinguished at $\mathfrak{m}$ and $n_0 > e \deg G$, then
$\lvert H / \nu_{p, n_0, n} H \rvert = q^{e \deg G (n - n_0)}$ for every $n \in \mathbb{N}$
(in particular for all $n \ge n_0$). -/
theorem natCard_quotSMulTop_nuSeries_quotient_span {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ : ℕ}
    (hn₀ : G.natDegree * ramificationIndex p O < n₀) (n : ℕ) :
    Nat.card (QuotSMulTop (nuSeries p O n₀ n) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) =
      Nat.card (ResidueField O) ^ (ramificationIndex p O * G.natDegree * (n - n₀)) := by
  have H := hG.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hassoc := associated_norm_nuSeries hG hn₀ n
  have hδ : Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)}) (nuSeries p O n₀ n)) ≠ 0 :=
    hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)
  rw [H.natCard_quotSMulTop hδ]
  obtain ⟨c, hc_val, hc_card⟩ := natCard_quotient_span_of_ne_zero hδ
  have hval : IsDiscreteValuationRing.addVal O
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)}) (nuSeries p O n₀ n))) =
      ((ramificationIndex p O * G.natDegree * (n - n₀) : ℕ) : ℕ∞) := by
    rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_pow, ← coe_ramificationIndex p O, nsmul_eq_mul]
    push_cast
    ring
  have hc_eq : c = ramificationIndex p O * G.natDegree * (n - n₀) :=
    ENat.natCast_inj.mp (hc_val.symm.trans hval)
  rw [hc_card, hc_eq]

end UnconditionalNu

section FiniteResidue

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Horizontal block finiteness for $\nu_{p, n_0, n}$.** Over a complete mixed-characteristic
$(0, p)$ discrete valuation ring $\mathcal{O}$ with finite residue field, if $G \in \mathcal{O}[X]$
is distinguished at $\mathfrak{m}$ and $n_0 > e \deg G$, the cokernel $H / \nu_{p, n_0, n} H$ is
finite for every $n \in \mathbb{N}$. -/
theorem finite_quotSMulTop_nuSeries_quotient_span {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ : ℕ}
    (hn₀ : G.natDegree * ramificationIndex p O < n₀) (n : ℕ) :
    Finite (QuotSMulTop (nuSeries p O n₀ n) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) := by
  have H := hG.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hassoc := associated_norm_nuSeries hG hn₀ n
  rw [H.finite_quotSMulTop_iff]
  exact hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)

/-- **Horizontal block injectivity for $\omega_{p, n}$.** Over a complete mixed-characteristic
$(0, p)$ discrete valuation ring $\mathcal{O}$ with finite residue field, if $G \in \mathcal{O}[X]$
is distinguished at $\mathfrak{m}$, $n_0 > e \deg G$, and $H / \omega_{p, n_0} H$ is finite for
$H = \mathcal{O}\llbracket X \rrbracket / (G)$, then multiplication by $\omega_{p, n}$ on $H$ has
trivial kernel for every $n \ge n_0$. -/
theorem torsionBy_omegaSeries_quotient_span_eq_bot {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ n : ℕ}
    (hn₀ : G.natDegree * ramificationIndex p O < n₀)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) (omegaSeries p O n) = ⊥ := by
  have H := hG.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hδ₀ : Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)})
      (omegaSeries p O n₀)) ≠ 0 :=
    (H.finite_quotSMulTop_iff (omegaSeries p O n₀)).mp hfin₀
  have hδν : Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)})
      (nuSeries p O n₀ n)) ≠ 0 :=
    (associated_norm_nuSeries hG hn₀ n).ne_zero_iff.mpr (pow_ne_zero _ hp0)
  rw [H.torsionBy_eq_bot_iff, ← nuSeries_mul_omegaSeries p O hn, map_mul, map_mul]
  exact mul_ne_zero hδν hδ₀

/-- **Horizontal block finiteness for $\omega_{p, n}$.** Under the hypotheses of
`Iwasawa.torsionBy_omegaSeries_quotient_span_eq_bot`, $H / \omega_{p, n} H$ is finite for every
$n \ge n_0$. -/
theorem finite_quotSMulTop_omegaSeries_quotient_span {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ n : ℕ}
    (hn₀ : G.natDegree * ramificationIndex p O < n₀)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Finite (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) := by
  have H := hG.isWeierstrassFactorizationAt
  rw [H.finite_quotSMulTop_iff, ← H.torsionBy_eq_bot_iff]
  exact torsionBy_omegaSeries_quotient_span_eq_bot hG hn₀ hfin₀ hn

/-- **Horizontal block growth formula for $\omega_{p, n}$.** Under the hypotheses of
`Iwasawa.torsionBy_omegaSeries_quotient_span_eq_bot`, for every $n \ge n_0$ one has
$\lvert H / \omega_{p, n} H \rvert =
  \lvert H / \omega_{p, n_0} H \rvert \cdot q^{e \deg G (n - n_0)}$. -/
theorem natCard_quotSMulTop_omegaSeries_quotient_span {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ n : ℕ}
    (hn₀ : G.natDegree * ramificationIndex p O < n₀)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Nat.card (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) =
      Nat.card (QuotSMulTop (omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) *
        Nat.card (ResidueField O) ^ (ramificationIndex p O * G.natDegree * (n - n₀)) := by
  have H := hG.isWeierstrassFactorizationAt
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set δ₀ := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)}) (omegaSeries p O n₀))
  set δν := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)}) (nuSeries p O n₀ n))
  set δn := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(G : O⟦X⟧)}) (omegaSeries p O n))
  have hδ₀ : δ₀ ≠ 0 := (H.finite_quotSMulTop_iff (omegaSeries p O n₀)).mp hfin₀
  have hassoc := associated_norm_nuSeries hG hn₀ n
  have hδν : δν ≠ 0 := hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)
  have hmul : δn = δν * δ₀ := by
    simp only [δn, δν, δ₀, ← nuSeries_mul_omegaSeries p O hn, map_mul]
  have hδn : δn ≠ 0 := hmul ▸ mul_ne_zero hδν hδ₀
  rw [H.natCard_quotSMulTop hδn, H.natCard_quotSMulTop hδ₀]
  obtain ⟨c₀, hc₀_val, hc₀_card⟩ := natCard_quotient_span_of_ne_zero hδ₀
  obtain ⟨cn, hcn_val, hcn_card⟩ := natCard_quotient_span_of_ne_zero hδn
  have hval : IsDiscreteValuationRing.addVal O δn =
      ((c₀ + ramificationIndex p O * G.natDegree * (n - n₀) : ℕ) : ℕ∞) := by
    rw [hmul, IsDiscreteValuationRing.addVal_mul, hc₀_val,
      (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_pow, ← coe_ramificationIndex p O, nsmul_eq_mul]
    push_cast
    ring
  have hcn_eq : cn = c₀ + ramificationIndex p O * G.natDegree * (n - n₀) :=
    ENat.natCast_inj.mp (hcn_val.symm.trans hval)
  rw [hc₀_card, hcn_card, hcn_eq, pow_add]

end FiniteResidue

end HorizontalBlock

/-! ### 3. Unconditional Relative Growth and Coinvariant Tower Growth -/

section GrowthTheorems

private noncomputable def quotSMulTopProdEquiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (r : R) :
    QuotSMulTop r (M₁ × M₂) ≃ₗ[R] QuotSMulTop r M₁ × QuotSMulTop r M₂ :=
  QuotSMulTop.equivQuotTensor r (M₁ × M₂) ≪≫ₗ
    TensorProduct.prodRight R R (R ⧸ Ideal.span {r}) M₁ M₂ ≪≫ₗ
    (QuotSMulTop.equivQuotTensor r M₁).symm.prodCongr
      (QuotSMulTop.equivQuotTensor r M₂).symm

private noncomputable def quotSMulTopPiEquiv {R ι : Type*} [CommRing R] [Fintype ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (r : R) :
    QuotSMulTop r (∀ i, N i) ≃ₗ[R] ∀ i, QuotSMulTop r (N i) := by
  classical
  exact QuotSMulTop.equivQuotTensor r (∀ i, N i) ≪≫ₗ
    TensorProduct.piRight R R (R ⧸ Ideal.span {r}) N ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ (QuotSMulTop.equivQuotTensor r (N i)).symm

private lemma torsionBy_prod_eq_bot {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] {r : R}
    (h₁ : Submodule.torsionBy R M₁ r = ⊥) (h₂ : Submodule.torsionBy R M₂ r = ⊥) :
    Submodule.torsionBy R (M₁ × M₂) r = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ hxy
  rw [Submodule.mem_torsionBy_iff, Prod.smul_mk, Prod.mk_eq_zero] at hxy
  have hx : x = 0 := (Submodule.mem_bot R).mp (h₁ ▸ (Submodule.mem_torsionBy_iff _ _).mpr hxy.1)
  have hy : y = 0 := (Submodule.mem_bot R).mp (h₂ ▸ (Submodule.mem_torsionBy_iff _ _).mpr hxy.2)
  subst hx hy
  exact Submodule.zero_mem _

private lemma torsionBy_pi_eq_bot {R ι : Type*} [CommRing R] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {r : R}
    (h : ∀ i, Submodule.torsionBy R (N i) r = ⊥) :
    Submodule.torsionBy R (∀ i, N i) r = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_torsionBy_iff] at hx
  have hx0 : x = 0 := by
    funext i
    have hi : r • x i = 0 := congrFun hx i
    exact (Submodule.mem_bot R).mp (h i ▸ (Submodule.mem_torsionBy_iff _ _).mpr hi)
  subst hx0
  exact Submodule.zero_mem _

private lemma torsionBy_quotient_span_C_pow_of_isDistinguishedAt {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (m : ℕ) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)}) (P : O⟦X⟧) = ⊥ := by
  refine PowerSeries.torsionBy_quotient_span_C_pow_eq_bot hϖ.prime (fun h0 ↦ ?_) m
  have hc := congrArg (PowerSeries.coeff P.natDegree) h0
  rw [PowerSeries.coeff_map, map_zero, Polynomial.coeff_coe,
    hP.monic.coeff_natDegree, map_one] at hc
  exact one_ne_zero hc

private lemma monotone_nat_stabilizes_of_le {c : ℕ → ℕ} {B : ℕ} (hmono : Monotone c)
    (hle : ∀ k, c k ≤ B) : ∃ K : ℕ, ∀ k ≥ K, c k = c K := by
  by_contra! h
  have hstep : ∀ K, ∃ k, K ≤ k ∧ c K < c k := fun K ↦ by
    obtain ⟨k, hk, hne⟩ := h K
    exact ⟨k, hk, lt_of_le_of_ne (hmono hk) hne.symm⟩
  choose nxt _ hnxt_lt using hstep
  let idx : ℕ → ℕ := fun j ↦ nxt^[j] 0
  have hgrow : ∀ j, j ≤ c (idx j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : c (idx j) < c (idx (j + 1)) := by
        simpa [idx, Function.iterate_succ_apply'] using hnxt_lt (idx j)
      omega
  exact absurd (hgrow (B + 1)) (not_le.mpr (Nat.lt_succ_of_le (hle (idx (B + 1)))))

private lemma exists_stabilized_euler_card {O M E : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup E] [Module O⟦X⟧ E]
    {f : M →ₗ[O⟦X⟧] E} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) {n₀ : ℕ}
    {r : ℕ → O⟦X⟧} (hdvd : ∀ {m n}, n₀ ≤ m → m ≤ n → r m ∣ r n)
    (htorsE : ∀ {n}, n₀ ≤ n → Submodule.torsionBy O⟦X⟧ E (r n) = ⊥) :
    ∃ N ≥ n₀, ∀ n ≥ N,
      Nat.card (QuotSMulTop (r n) M) =
        Nat.card (QuotSMulTop (r n) E) * Nat.card (Submodule.torsionBy O⟦X⟧ M (r N)) ∧
      (Finite (QuotSMulTop (r n) E) → Finite (QuotSMulTop (r n) M)) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have ⟨hker_fin, hcoker_fin⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  have hle_ker : ∀ {n}, n₀ ≤ n → Submodule.torsionBy O⟦X⟧ M (r n) ≤ LinearMap.ker f := by
    intro n hn x hx
    rw [Submodule.mem_torsionBy_iff] at hx
    rw [LinearMap.mem_ker]
    have hfx : f x ∈ Submodule.torsionBy O⟦X⟧ E (r n) := by
      rw [Submodule.mem_torsionBy_iff, ← map_smul, hx, map_zero]
    exact (Submodule.mem_bot O⟦X⟧).mp (htorsE hn ▸ hfx)
  have hmono_sub : ∀ {m n}, n₀ ≤ m → m ≤ n →
      Submodule.torsionBy O⟦X⟧ M (r m) ≤ Submodule.torsionBy O⟦X⟧ M (r n) := by
    intro m n hm hmn x hx
    obtain ⟨q, hq⟩ := hdvd hm hmn
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [hq, mul_comm, mul_smul, hx, smul_zero]
  have hcard_le : ∀ k, Nat.card (Submodule.torsionBy O⟦X⟧ M (r (n₀ + k))) ≤
      Nat.card (LinearMap.ker f) :=
    fun k ↦ Nat.card_le_card_of_injective _ (Submodule.inclusion_injective
      (hle_ker (Nat.le_add_right n₀ k)))
  have hmono_card : Monotone (fun k ↦ Nat.card (Submodule.torsionBy O⟦X⟧ M (r (n₀ + k)))) := by
    intro k₁ k₂ hk
    have : Finite (Submodule.torsionBy O⟦X⟧ M (r (n₀ + k₂))) :=
      Finite.of_injective _ (Submodule.inclusion_injective (hle_ker (Nat.le_add_right n₀ k₂)))
    exact Nat.card_le_card_of_injective _ (Submodule.inclusion_injective
      (hmono_sub (Nat.le_add_right n₀ k₁) (Nat.add_le_add_left hk n₀)))
  obtain ⟨K, hK⟩ := monotone_nat_stabilizes_of_le hmono_card hcard_le
  refine ⟨n₀ + K, Nat.le_add_right n₀ K, fun n hn ↦ ⟨?_, fun hfinE ↦
    (hf.finite_quotSMulTop_iff hdim (r n)).mpr hfinE⟩⟩
  have hn₀ : n₀ ≤ n := (Nat.le_add_right n₀ K).trans hn
  have hE1 : Nat.card (Submodule.torsionBy O⟦X⟧ E (r n)) = 1 := by
    have : Subsingleton (Submodule.torsionBy O⟦X⟧ E (r n)) :=
      Submodule.subsingleton_iff_eq_bot.mpr (htorsE hn₀)
    exact Nat.card_unique
  have heuler :=
    TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_finite_ker_of_finite_coker (r n) f
  rw [hE1, mul_one] at heuler
  have hstab : Nat.card (Submodule.torsionBy O⟦X⟧ M (r n)) =
      Nat.card (Submodule.torsionBy O⟦X⟧ M (r (n₀ + K))) := by
    have hk : K ≤ n - n₀ := by omega
    simpa [Nat.add_sub_of_le hn₀] using hK (n - n₀) hk
  rw [heuler, hstab]

private lemma exists_elementary_torsion {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ (a b : ℕ) (m : Fin a → ℕ) (F : Fin b → O[X]) (k : Fin b → ℕ),
      (∀ i, m i ≠ 0) ∧
      (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ k j ≠ 0) ∧
      TauCeti.Iwasawa.muInvariant O M = ∑ i, m i ∧
      TauCeti.Iwasawa.lambdaInvariant O M = ∑ j, k j * (F j).natDegree ∧
      ∃ f : M →ₗ[O⟦X⟧]
          ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
           (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)})),
        TauCeti.Iwasawa.IsPseudoIsomorphism f := by
  obtain ⟨r, a, b, m, F, k, hm, hFk, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hcoker_tors : Module.IsTorsion O⟦X⟧
      (TauCeti.Iwasawa.Elementary O ϖ r m F k ⧸ LinearMap.range f) :=
    hf.isPseudoNull_coker.isTorsion
  have hE_tors : Module.IsTorsion O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ r m F k) := by
    intro y
    obtain ⟨c₁, hc₁⟩ := @hcoker_tors (Submodule.Quotient.mk y)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc₁
    obtain ⟨x, hx⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := @hM x
    refine ⟨c₂ * c₁, ?_⟩
    rw [mul_smul, Submonoid.smul_def c₁, ← hx, Submonoid.smul_def, ← map_smul,
      ← Submonoid.smul_def, hc₂, map_zero]
  have hr0 : r = 0 := by
    by_contra hr
    have i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hfst : Function.Surjective
        (LinearMap.fst O⟦X⟧ (Fin r → O⟦X⟧)
          ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
            (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}))) :=
      Prod.fst_surjective
    have hF_tors : Module.IsTorsion O⟦X⟧ (Fin r → O⟦X⟧) := hE_tors.of_surjective hfst
    have h1_tors : Module.IsTorsion O⟦X⟧ O⟦X⟧ :=
      hF_tors.of_surjective (LinearMap.proj_surjective i₀)
    obtain ⟨⟨s, hs⟩, hs1⟩ := @h1_tors 1
    exact nonZeroDivisors.ne_zero hs (by simpa [Submonoid.smul_def] using hs1)
  subst hr0
  have hmu : TauCeti.Iwasawa.muInvariant O M = ∑ i, m i :=
    hf.muInvariant_eq_sum hϖ fun j ↦ (hFk j).1.monic
  have hlam : TauCeti.Iwasawa.lambdaInvariant O M = ∑ j, k j * (F j).natDegree :=
    hf.lambdaInvariant_eq_sum hϖ (fun j ↦ (hFk j).1) (fun j ↦ (hFk j).2.1)
  let eProj : TauCeti.Iwasawa.Elementary O ϖ 0 m F k ≃ₗ[O⟦X⟧]
      ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
       (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)})) :=
    LinearEquiv.uniqueProd
  exact ⟨a, b, m, F, k, hm, hFk, hmu, hlam, eProj.toLinearMap ∘ₗ f,
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eProj.bijective).comp hf⟩

/-- **Coinvariant finiteness implies $\Lambda$-torsion.** Over a complete mixed-characteristic
$(0, p)$ discrete valuation ring $\mathcal{O}$, any finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ with $M / \omega_{p, n} M$ finite for all
$n \in \mathbb{N}$ (in fact, even at a single level) is a torsion
$\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_forall_finite_quotSMulTop_omegaSeries {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p] {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p O n) M)) :
    Module.IsTorsion O⟦X⟧ M := by
  let : Module O M := Module.compHom M (algebraMap O O⟦X⟧)
  have : IsScalarTower O O⟦X⟧ M := ⟨fun r s m ↦ by
    change (r • s) • m = algebraMap O O⟦X⟧ r • (s • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have h0 : Finite (QuotSMulTop ((1 + PowerSeries.X) ^ p ^ 0 - 1 : O⟦X⟧) M) := by
    rw [← omegaSeries_eq_one_add_X_pow_sub_one p O 0]
    exact hfin 0
  exact isTorsion_of_finite_quotSMulTop_one_add_X_pow_sub_one (Fact.out : p.Prime)
    (natCast_mem_maximalIdeal p O) h0

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Unconditional relative Iwasawa growth theorem for torsion $\Lambda$-modules.** Over a
complete mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$ with finite residue
field $k$ of cardinality $q$ and absolute ramification index $e = v_{\mathcal{O}}(p)$, for every
finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ there exist natural
numbers $n_0 \le N$ such that for every $n \ge N$, the quotient $M / \nu_{p, n_0, n} M$ is finite
and satisfies
$\lvert M / \nu_{p, n_0, n} M \rvert = \lvert M / \nu_{p, n_0, N} M \rvert \cdot
  q^{\mu_{\mathcal{O}}(M)(p^n - p^N) + e \lambda_{\mathcal{O}}(M)(n - N)}$. -/
theorem exists_natCard_quotSMulTop_nuSeries {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    ∃ n₀ N : ℕ, n₀ ≤ N ∧ ∀ n ≥ N,
      Finite (QuotSMulTop (nuSeries p O n₀ n) M) ∧
      Nat.card (QuotSMulTop (nuSeries p O n₀ n) M) =
        Nat.card (QuotSMulTop (nuSeries p O n₀ N) M) *
          Nat.card (ResidueField O) ^
            (TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ N) +
              ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨a, b, m, F, k, _, hFk, hmu, hlam, f, hf⟩ := exists_elementary_torsion hM hϖ
  set e := ramificationIndex p O
  set q := Nat.card (ResidueField O)
  have hq_pos : 0 < q := Nat.card_pos
  set n₀ := TauCeti.Iwasawa.lambdaInvariant O M * e + 1
  let V := fun i : Fin a ↦ O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}
  let H := fun j : Fin b ↦ O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}
  have hG_dist : ∀ j : Fin b, (F j ^ k j).IsDistinguishedAt (maximalIdeal O) :=
    fun j ↦ (hFk j).1.pow (k j)
  have hG_deg : ∀ j : Fin b, (F j ^ k j).natDegree * e < n₀ := fun j ↦ by
    rw [(hFk j).1.monic.natDegree_pow]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right e (hlam ▸
      Finset.single_le_sum (f := fun j ↦ k j * (F j).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))
  have htorsE : ∀ {n}, n₀ ≤ n →
      Submodule.torsionBy O⟦X⟧ ((∀ i, V i) × (∀ j, H j)) (nuSeries p O n₀ n) = ⊥ := by
    intro n _
    refine torsionBy_prod_eq_bot (torsionBy_pi_eq_bot fun i ↦ ?_)
      (torsionBy_pi_eq_bot fun j ↦
        torsionBy_nuSeries_quotient_span_eq_bot (hG_dist j) (hG_deg j) n)
    rw [nuSeries_def]
    exact torsionBy_quotient_span_C_pow_of_isDistinguishedAt hϖ
      (isDistinguishedAt_nuPoly p (natCast_mem_maximalIdeal p O) n₀ n) (m i)
  have hcardE : ∀ {n}, n₀ ≤ n →
      Finite (QuotSMulTop (nuSeries p O n₀ n) ((∀ i, V i) × (∀ j, H j))) ∧
      Nat.card (QuotSMulTop (nuSeries p O n₀ n) ((∀ i, V i) × (∀ j, H j))) =
        q ^ (TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ n₀) +
          e * TauCeti.Iwasawa.lambdaInvariant O M * (n - n₀)) := by
    intro n hn
    have hν_dist := isDistinguishedAt_nuPoly p (natCast_mem_maximalIdeal p O) n₀ n
    have hV_card : ∀ i : Fin a,
        Nat.card (QuotSMulTop (nuSeries p O n₀ n) (V i)) = q ^ (m i * (p ^ n - p ^ n₀)) := by
      intro i
      rw [nuSeries_def, TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow hϖ
        hν_dist.isWeierstrassFactorizationAt (m i), natDegree_nuPoly p O hn]
    have hV_fin : ∀ i : Fin a, Finite (QuotSMulTop (nuSeries p O n₀ n) (V i)) :=
      fun i ↦ Nat.finite_of_card_ne_zero (by rw [hV_card i]; exact pow_ne_zero _ hq_pos.ne')
    have hH_fin : ∀ j : Fin b, Finite (QuotSMulTop (nuSeries p O n₀ n) (H j)) :=
      fun j ↦ finite_quotSMulTop_nuSeries_quotient_span (hG_dist j) (hG_deg j) n
    have hH_card : ∀ j : Fin b,
        Nat.card (QuotSMulTop (nuSeries p O n₀ n) (H j)) =
          q ^ (e * (k j * (F j).natDegree) * (n - n₀)) := by
      intro j
      rw [natCard_quotSMulTop_nuSeries_quotient_span (hG_dist j) (hG_deg j) n,
        (hFk j).1.monic.natDegree_pow]
    let eEq := quotSMulTopProdEquiv (nuSeries p O n₀ n) (M₁ := ∀ i, V i) (M₂ := ∀ j, H j) ≪≫ₗ
      (quotSMulTopPiEquiv (nuSeries p O n₀ n)).prodCongr (quotSMulTopPiEquiv (nuSeries p O n₀ n))
    have hfin_tot : Finite (QuotSMulTop (nuSeries p O n₀ n) ((∀ i, V i) × (∀ j, H j))) :=
      Finite.of_equiv _ eEq.symm.toEquiv
    refine ⟨hfin_tot, ?_⟩
    rw [Nat.card_congr eEq.toEquiv, Nat.card_prod, Nat.card_pi, Nat.card_pi]
    simp only [hV_card, hH_card]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add,
      ← Finset.sum_mul, ← hmu]
    have hsum_lam : (∑ j : Fin b, e * (k j * (F j).natDegree) * (n - n₀)) =
        e * TauCeti.Iwasawa.lambdaInvariant O M * (n - n₀) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hlam]
    rw [hsum_lam]
  obtain ⟨N, hN₀, hstab⟩ := exists_stabilized_euler_card hf
    (fun hm hmn ↦ nuSeries_dvd_nuSeries_left p O hm hmn) htorsE
  refine ⟨n₀, N, hN₀, fun n hn ↦ ?_⟩
  have hn₀ : n₀ ≤ n := hN₀.trans hn
  obtain ⟨hEn_fin, hEn_card⟩ := hcardE hn₀
  obtain ⟨_, hEN_card⟩ := hcardE hN₀
  obtain ⟨hMn_eq, hMn_fin⟩ := hstab n hn
  obtain ⟨hMN_eq, _⟩ := hstab N le_rfl
  refine ⟨hMn_fin hEn_fin, ?_⟩
  have hp_pow_le : p ^ n₀ ≤ p ^ N ∧ p ^ N ≤ p ^ n :=
    ⟨Nat.pow_le_pow_right (Fact.out : p.Prime).pos hN₀,
     Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn⟩
  have hexp : TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ n₀) +
      e * TauCeti.Iwasawa.lambdaInvariant O M * (n - n₀) =
      (TauCeti.Iwasawa.muInvariant O M * (p ^ N - p ^ n₀) +
        e * TauCeti.Iwasawa.lambdaInvariant O M * (N - n₀)) +
      (TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ N) +
        e * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
    have hp_split : p ^ n - p ^ n₀ = (p ^ N - p ^ n₀) + (p ^ n - p ^ N) := by omega
    have hn_split : n - n₀ = (N - n₀) + (n - N) := by omega
    rw [hp_split, hn_split]
    ring
  rw [hMn_eq, hMN_eq, hEn_card, hEN_card, hexp, pow_add]
  ring

/-- **Iwasawa's asymptotic cardinality formula for coinvariant towers.** Let $\mathcal{O}$ be a
complete discrete valuation ring of characteristic $0$ with finite residue field $k$ of
characteristic $p$ and cardinality $q = \lvert k \rvert$, and let $e = v_{\mathcal{O}}(p)$. If $M$
is a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module such that $M / \omega_{p, n} M$
is finite for every $n \in \mathbb{N}$, then $M$ is $\mathcal{O}\llbracket X \rrbracket$-torsion
and there exists $N \in \mathbb{N}$ such that for every $n \ge N$,
$\lvert M / \omega_{p, n} M \rvert = \lvert M / \omega_{p, N} M \rvert \cdot
  q^{\mu_{\mathcal{O}}(M)(p^n - p^N) + e \lambda_{\mathcal{O}}(M)(n - N)}$. -/
theorem exists_natCard_quotSMulTop_omegaSeries {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p O n) M)) :
    Module.IsTorsion O⟦X⟧ M ∧
      ∃ N : ℕ, ∀ n ≥ N,
        Nat.card (QuotSMulTop (omegaSeries p O n) M) =
          Nat.card (QuotSMulTop (omegaSeries p O N) M) *
            Nat.card (ResidueField O) ^
              (TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ N) +
                ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
  have hM : Module.IsTorsion O⟦X⟧ M := isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfin
  refine ⟨hM, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨a, b, m, F, k, _, hFk, hmu, hlam, f, hf⟩ := exists_elementary_torsion hM hϖ
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  set e := ramificationIndex p O
  set q := Nat.card (ResidueField O)
  set n₀ := TauCeti.Iwasawa.lambdaInvariant O M * e + 1
  let V := fun i : Fin a ↦ O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}
  let H := fun j : Fin b ↦ O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}
  have hG_dist : ∀ j : Fin b, (F j ^ k j).IsDistinguishedAt (maximalIdeal O) :=
    fun j ↦ (hFk j).1.pow (k j)
  have hG_deg : ∀ j : Fin b, (F j ^ k j).natDegree * e < n₀ := fun j ↦ by
    rw [(hFk j).1.monic.natDegree_pow]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right e (hlam ▸
      Finset.single_le_sum (f := fun j ↦ k j * (F j).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))
  have hH_fin₀ : ∀ j : Fin b, Finite (QuotSMulTop (omegaSeries p O n₀) (H j)) := by
    intro j
    have hE_fin : Finite (QuotSMulTop (omegaSeries p O n₀) ((∀ i, V i) × (∀ j, H j))) :=
      (hf.finite_quotSMulTop_iff hdim (omegaSeries p O n₀)).mp (hfin n₀)
    have hsnd : Function.Surjective (LinearMap.snd O⟦X⟧ (∀ i, V i) (∀ j, H j)) :=
      Prod.snd_surjective
    have hHpi_fin : Finite (QuotSMulTop (omegaSeries p O n₀) (∀ j, H j)) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective (omegaSeries p O n₀) hsnd)
    exact Finite.of_surjective _
      (QuotSMulTop.map_surjective (omegaSeries p O n₀) (LinearMap.proj_surjective j))
  have htorsE : ∀ {n}, n₀ ≤ n →
      Submodule.torsionBy O⟦X⟧ ((∀ i, V i) × (∀ j, H j)) (omegaSeries p O n) = ⊥ := by
    intro n hn
    refine torsionBy_prod_eq_bot (torsionBy_pi_eq_bot fun i ↦ ?_)
      (torsionBy_pi_eq_bot fun j ↦
        torsionBy_omegaSeries_quotient_span_eq_bot (hG_dist j) (hG_deg j) (hH_fin₀ j) hn)
    rw [omegaSeries_def]
    exact torsionBy_quotient_span_C_pow_of_isDistinguishedAt hϖ
      (isDistinguishedAt_omegaPoly p (natCast_mem_maximalIdeal p O) n) (m i)
  have hcardE : ∀ {n}, n₀ ≤ n →
      Nat.card (QuotSMulTop (omegaSeries p O n) ((∀ i, V i) × (∀ j, H j))) =
        (∏ j : Fin b, Nat.card (QuotSMulTop (omegaSeries p O n₀) (H j))) *
          q ^ (TauCeti.Iwasawa.muInvariant O M * p ^ n +
            e * TauCeti.Iwasawa.lambdaInvariant O M * (n - n₀)) := by
    intro n hn
    have hV_card : ∀ i : Fin a,
        Nat.card (QuotSMulTop (omegaSeries p O n) (V i)) = q ^ (m i * p ^ n) := by
      intro i
      rw [omegaSeries_eq_one_add_X_pow_sub_one]
      exact TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one hϖ
        (Fact.out : p.Prime) (natCast_mem_maximalIdeal p O) (m i) n
    have hH_card : ∀ j : Fin b,
        Nat.card (QuotSMulTop (omegaSeries p O n) (H j)) =
          Nat.card (QuotSMulTop (omegaSeries p O n₀) (H j)) *
            q ^ (e * (k j * (F j).natDegree) * (n - n₀)) := by
      intro j
      rw [natCard_quotSMulTop_omegaSeries_quotient_span (hG_dist j) (hG_deg j) (hH_fin₀ j) hn,
        (hFk j).1.monic.natDegree_pow]
    let eEq := quotSMulTopProdEquiv (omegaSeries p O n) (M₁ := ∀ i, V i) (M₂ := ∀ j, H j) ≪≫ₗ
      (quotSMulTopPiEquiv (omegaSeries p O n)).prodCongr (quotSMulTopPiEquiv (omegaSeries p O n))
    rw [Nat.card_congr eEq.toEquiv, Nat.card_prod, Nat.card_pi, Nat.card_pi]
    simp only [hV_card, hH_card, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, ← hmu]
    have hsum_lam : (∑ j : Fin b, e * (k j * (F j).natDegree) * (n - n₀)) =
        e * TauCeti.Iwasawa.lambdaInvariant O M * (n - n₀) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hlam]
    rw [hsum_lam, mul_left_comm (q ^ _), ← pow_add]
  obtain ⟨N, hN₀, hstab⟩ := exists_stabilized_euler_card hf
    (fun _ hmn ↦ omegaSeries_dvd_omegaSeries p O hmn) htorsE
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn₀ : n₀ ≤ n := hN₀.trans hn
  obtain ⟨hMn_eq, _⟩ := hstab n hn
  obtain ⟨hMN_eq, _⟩ := hstab N le_rfl
  have hp_pow_le : p ^ N ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
  have hexp : TauCeti.Iwasawa.muInvariant O M * p ^ n +
      e * TauCeti.Iwasawa.lambdaInvariant O M * (n - n₀) =
      (TauCeti.Iwasawa.muInvariant O M * p ^ N +
        e * TauCeti.Iwasawa.lambdaInvariant O M * (N - n₀)) +
      (TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ N) +
        e * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
    have hp_split : p ^ n = p ^ N + (p ^ n - p ^ N) := (Nat.add_sub_of_le hp_pow_le).symm
    have hn_split : n - n₀ = (N - n₀) + (n - N) := by omega
    conv_lhs => rw [hp_split, hn_split]
    ring
  rw [hMn_eq, hMN_eq, hcardE hn₀, hcardE hN₀, hexp, pow_add]
  ring

/-- **Iwasawa's $p$-adic valuation growth formula for coinvariant towers.** Under the hypotheses of
`Iwasawa.exists_natCard_quotSMulTop_omegaSeries`, with residue degree
$f = \mathrm{residueDegree}(p, \mathcal{O}) = [k : \mathbb{F}_p]$ and ramification index
$e = v_{\mathcal{O}}(p)$, there exist $N \in \mathbb{N}$ and $\nu \in \mathbb{Z}$ such that for
every $n \ge N$, $\lvert M / \omega_{p, n} M \rvert > 0$ and
$v_p(\lvert M / \omega_{p, n} M \rvert) = f \mu_{\mathcal{O}}(M) p^n +
  f e \lambda_{\mathcal{O}}(M) n + \nu$. -/
theorem exists_padicValNat_natCard_quotSMulTop_omegaSeries {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p O n) M)) :
    ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      0 < Nat.card (QuotSMulTop (omegaSeries p O n) M) ∧
      (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p O n) M)) : ℤ) =
        (residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n +
          (residueDegree p O : ℤ) * (ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν := by
  obtain ⟨_, N, hN⟩ := exists_natCard_quotSMulTop_omegaSeries hfin
  set C_N := Nat.card (QuotSMulTop (omegaSeries p O N) M)
  have hCN_pos : 0 < C_N := by
    have := hfin N
    exact Nat.card_pos
  set f := residueDegree p O
  set e := ramificationIndex p O
  set μ := TauCeti.Iwasawa.muInvariant O M
  set l := TauCeti.Iwasawa.lambdaInvariant O M
  refine ⟨N, (padicValNat p C_N : ℤ) - (f : ℤ) * (μ : ℤ) * (p : ℤ) ^ N -
    (f : ℤ) * (e : ℤ) * (l : ℤ) * (N : ℤ), fun n hn ↦ ⟨by
      have := hfin n
      exact Nat.card_pos, ?_⟩⟩
  have hcard := hN n hn
  rw [natCard_residueField_eq_pow_residueDegree p O, ← pow_mul, mul_comm C_N] at hcard
  have hval : padicValNat p (Nat.card (QuotSMulTop (omegaSeries p O n) M)) =
      padicValNat p C_N + f * (μ * (p ^ n - p ^ N) + e * l * (n - N)) := by
    rw [hcard, Nat.padicValNat_def,
      multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hCN_pos.ne', ← Nat.padicValNat_def]
  have hp_le : p ^ N ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
  rw [hval]
  push_cast [hp_le, hn]
  ring

/-- Variant of `Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries` stated directly in
terms of `Module.finrank (ZMod p) (ResidueField O)` when a `ZMod p`-module structure on
`ResidueField O` is in scope. -/
theorem exists_padicValNat_natCard_quotSMulTop_omegaSeries_finrank
    [Module (ZMod p) (ResidueField O)] {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p O n) M)) :
    ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      0 < Nat.card (QuotSMulTop (omegaSeries p O n) M) ∧
      (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p O n) M)) : ℤ) =
        (Module.finrank (ZMod p) (ResidueField O) : ℤ) *
          (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n +
          (Module.finrank (ZMod p) (ResidueField O) : ℤ) * (ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν := by
  simpa only [← residueDegree_eq_finrank p O] using
    exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin

end GrowthTheorems

/-! ### 4. Classical $\mathbb{Z}_p\llbracket X \rrbracket$ Specialization -/

section PadicIntSpecialization

variable (p : ℕ) [Fact p.Prime]

/-- **Iwasawa's coinvariant cardinality growth formula over $\mathbb{Z}_p\llbracket X \rrbracket$.**
For a finitely generated $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with $M / \omega_{p, n} M$
finite for every $n \in \mathbb{N}$, $M$ is $\mathbb{Z}_p\llbracket X \rrbracket$-torsion and there
exists $N \in \mathbb{N}$ such that for all $n \ge N$,
$\lvert M / \omega_{p, n} M \rvert = \lvert M / \omega_{p, N} M \rvert \cdot
  p^{\mu_{\mathbb{Z}_p}(M)(p^n - p^N) + \lambda_{\mathbb{Z}_p}(M)(n - N)}$. -/
theorem exists_natCard_quotSMulTop_omegaSeries_padicInt {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M)) :
    Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      ∃ N : ℕ, ∀ n ≥ N,
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M) =
          Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] N) M) *
            p ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M * (p ^ n - p ^ N) +
              TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M * (n - N)) := by
  simpa only [PadicInt.card_residueField p, ramificationIndex_padicInt p, one_mul] using
    exists_natCard_quotSMulTop_omegaSeries (p := p) (O := ℤ_[p]) hfin

/-- **Iwasawa's $p$-adic valuation formula over $\mathbb{Z}_p\llbracket X \rrbracket$.** For a
finitely generated $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with $M / \omega_{p, n} M$
finite for every $n \in \mathbb{N}$, $M$ is $\mathbb{Z}_p\llbracket X \rrbracket$-torsion and there
exist $N \in \mathbb{N}$ and $\nu \in \mathbb{Z}$ such that for every $n \ge N$,
$v_p(\lvert M / \omega_{p, n} M \rvert) = \mu_{\mathbb{Z}_p}(M) p^n +
  \lambda_{\mathbb{Z}_p}(M) n + \nu$. -/
theorem exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M)) :
    Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        0 < Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M) ∧
        (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M)) : ℤ) =
          (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℤ) * (p : ℤ) ^ n +
            (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + ν := by
  refine ⟨isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfin, ?_⟩
  simpa only [residueDegree_padicInt p, ramificationIndex_padicInt p, Nat.cast_one, one_mul] using
    exists_padicValNat_natCard_quotSMulTop_omegaSeries (p := p) (O := ℤ_[p]) hfin

end PadicIntSpecialization

/-! ### 5. Asymptotic Uniqueness of $(\mu, \lambda, \nu)$ and Explicit Realizations -/

section UniquenessAndWitnesses

/-- **Asymptotic uniqueness of Iwasawa's $(\mu, \lambda, \nu)$ triple.** Let $p \ge 2$ and
$N \in \mathbb{N}$ be natural numbers, and let $\mu_1, \mu_2, \lambda_1, \lambda_2, \nu_1, \nu_2
\in \mathbb{Z}$. If $\mu_1 p^n + \lambda_1 n + \nu_1 = \mu_2 p^n + \lambda_2 n + \nu_2$ for all
$n \ge N$, then $\mu_1 = \mu_2$, $\lambda_1 = \lambda_2$, and $\nu_1 = \nu_2$. -/
theorem eq_of_forall_ge_pow_mul_add_mul_add_eq {p : ℕ} (hp : 2 ≤ p) {N : ℕ}
    {μ₁ μ₂ l₁ l₂ ν₁ ν₂ : ℤ}
    (h : ∀ n ≥ N,
      μ₁ * (p : ℤ) ^ n + l₁ * (n : ℤ) + ν₁ = μ₂ * (p : ℤ) ^ n + l₂ * (n : ℤ) + ν₂) :
    μ₁ = μ₂ ∧ l₁ = l₂ ∧ ν₁ = ν₂ := by
  have h0 := h N le_rfl
  have h1 := h (N + 1) (Nat.le_add_right N 1)
  have h2 := h (N + 2) (Nat.le_add_right N 2)
  rw [pow_succ, Nat.cast_add, Nat.cast_one] at h1
  rw [show N + 2 = N + 1 + 1 from rfl, pow_succ, pow_succ, Nat.cast_add, Nat.cast_add,
    Nat.cast_one] at h2
  have hdiff2 : (μ₁ - μ₂) * ((p : ℤ) ^ N * ((p : ℤ) - 1) ^ 2) = 0 := by
    linear_combination h2 - 2 * h1 + h0
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := Nat.ofNat_le_cast.mpr hp
  have hpN_pos : (0 : ℤ) < (p : ℤ) ^ N := pow_pos (by omega) N
  have hp1_pos : (0 : ℤ) < ((p : ℤ) - 1) ^ 2 := sq_pos_of_pos (by omega)
  have hfac_ne : (p : ℤ) ^ N * ((p : ℤ) - 1) ^ 2 ≠ 0 := (mul_pos hpN_pos hp1_pos).ne'
  have hμ : μ₁ = μ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff2).resolve_right hfac_ne)
  subst hμ
  have hl : l₁ = l₂ := by linear_combination h1 - h0
  subst hl
  have hν : ν₁ = ν₂ := by linear_combination h0
  exact ⟨rfl, rfl, hν⟩

/-- **Explicit vertical growth witness over $\mathbb{Z}_p\llbracket X \rrbracket$.** For every prime
$p$, $M_{\mathrm{vert}} = \mathbb{Z}_p\llbracket X \rrbracket / (p)$ is nontrivial and torsion with
$\mu_{\mathbb{Z}_p}(M_{\mathrm{vert}}) = 1$, $\lambda_{\mathbb{Z}_p}(M_{\mathrm{vert}}) = 0$,
$\lvert M_{\mathrm{vert}} / \omega_{p, n} M_{\mathrm{vert}} \rvert = p^{p^n}$, and
$v_p(\lvert M_{\mathrm{vert}} / \omega_{p, n} M_{\mathrm{vert}} \rvert) = p^n$ for all
$n \in \mathbb{N}$ ($\nu = 0$). -/
theorem padicInt_vertical_growth_witness (p : ℕ) [Fact p.Prime] :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}
    Nontrivial M ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 0 ∧
      ∀ n : ℕ,
        Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M) ∧
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M) = p ^ p ^ n ∧
        padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M)) = p ^ n := by
  intro M
  obtain ⟨hnontriv, htors, hmu, hlam, _, _⟩ := padicInt_quotient_C_p_mu_one_witness p
  refine ⟨hnontriv, htors, hmu, hlam, fun n ↦ ?_⟩
  have hcard : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M) = p ^ p ^ n := by
    change Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])})) = p ^ p ^ n
    rw [omegaSeries_eq_one_add_X_pow_sub_one, ← pow_one (p : ℤ_[p]),
      TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one
        PadicInt.irreducible_p Fact.out (natCast_mem_maximalIdeal p ℤ_[p]) 1 n,
      PadicInt.card_residueField p, one_mul]
  have hfin : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  refine ⟨hfin, hcard, ?_⟩
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

/-- **Explicit horizontal Eisenstein growth witness over $\mathbb{Z}_p\llbracket X \rrbracket$.**
For every odd prime $p$, $M_{\mathrm{hor}} = \mathbb{Z}_p\llbracket X \rrbracket / (X - p)$ is
nontrivial and torsion with $\mu_{\mathbb{Z}_p}(M_{\mathrm{hor}}) = 0$,
$\lambda_{\mathbb{Z}_p}(M_{\mathrm{hor}}) = 1$,
$\lvert M_{\mathrm{hor}} / \omega_{p, n} M_{\mathrm{hor}} \rvert = p^{n + 1}$, and
$v_p(\lvert M_{\mathrm{hor}} / \omega_{p, n} M_{\mathrm{hor}} \rvert) = n + 1$ for all
$n \in \mathbb{N}$ ($\nu = 1$). -/
theorem padicInt_horizontal_growth_witness (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) :
      ℤ_[p]⟦X⟧)}
    Nontrivial M ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 ∧
      ∀ n : ℕ,
        Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M) ∧
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M) = p ^ (n + 1) ∧
        padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M)) = n + 1 := by
  intro M
  obtain ⟨hnontriv, _, _, htors, hmu, hlam, _⟩ := padicInt_quotient_X_sub_p_mu_zero_witness p
  refine ⟨hnontriv, htors, hmu, hlam, fun n ↦ ?_⟩
  have hG : (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
    subst hk
    simp [PadicInt.maximalIdeal_eq_span_p]
  have H := hG.isWeierstrassFactorizationAt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpos : 0 < (p + 1) ^ p ^ n - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (pow_ne_zero n hp0) (by omega))
  have hnorm : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) :
        ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] n)) = (((p + 1) ^ p ^ n - 1 : ℕ) : ℤ_[p]) := by
    rw [omegaSeries_def, H.norm_mk_coe_eq_resultant, omegaPoly_def, Polynomial.natDegree_X_sub_C,
      add_comm (1 : ℤ_[p][X]) Polynomial.X, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl,
      Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    simp
  have hval : padicValNat p ((p + 1) ^ p ^ n - 1) = n + 1 := by
    have h := Nat.multiplicity_pow_sub_pow hp (x := p + 1) (y := 1) (by omega) (by simp)
      (by simp [Nat.dvd_add_right (dvd_refl p), (Fact.out : p.Prime).one_lt.ne'])
      (pow_ne_zero n hp0)
    rw [one_pow, Nat.add_sub_cancel, Nat.Prime.multiplicity_self,
      multiplicity_pow_self_of_prime (Nat.prime_iff.mp Fact.out)] at h
    rw [Nat.padicValNat_def, h, add_comm]
  have hne : (((p + 1) ^ p ^ n - 1 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hcard : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M) = p ^ (n + 1) := by
    rw [H.natCard_quotSMulTop (hnorm ▸ hne), hnorm, PadicInt.natCard_quotient_span hne,
      PadicInt.valuation_natCast, hval]
  have hfin : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M) :=
    (H.finite_quotSMulTop_iff (omegaSeries p ℤ_[p] n)).mpr (hnorm ▸ hne)
  refine ⟨hfin, hcard, ?_⟩
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

/-- **Explicit augmentation witness separating $\omega_{p, n}$ from $\nu_{p, 2, n}$.** For every
prime $p$, $M_0 = \mathbb{Z}_p\llbracket X \rrbracket / (X)$ is nontrivial and
$\mathbb{Z}_p\llbracket X \rrbracket$-torsion with $\mu_{\mathbb{Z}_p}(M_0) = 0$ and
$\lambda_{\mathbb{Z}_p}(M_0) = 1$, every coinvariant quotient $M_0 / \omega_{p, n} M_0$ is
infinite, and yet for every $n \ge 2$ the relative quotient $M_0 / \nu_{p, 2, n} M_0$ is finite of
exact cardinality $p^{n - 2}$. -/
theorem padicInt_augmentation_nu_growth_witness (p : ℕ) [Fact p.Prime] :
    let M₀ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Polynomial.X : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
    Nontrivial M₀ ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ M₀ ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M₀ = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M₀ = 1 ∧
      (∀ n : ℕ, Infinite (QuotSMulTop (omegaSeries p ℤ_[p] n) M₀) ∧
        ¬ Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) M₀)) ∧
      (∀ n ≥ 2, Finite (QuotSMulTop (nuSeries p ℤ_[p] 2 n) M₀) ∧
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 2 n) M₀) = p ^ (n - 2)) := by
  intro M₀
  have hG : (Polynomial.X : ℤ_[p][X]).IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X⟩
    rw [Polynomial.natDegree_X, Nat.lt_one_iff] at hk
    simp [hk]
  have hirr : Irreducible (Polynomial.X : ℤ_[p][X]) := Polynomial.irreducible_X
  have H := hG.isWeierstrassFactorizationAt
  have hfin_O : Module.Finite ℤ_[p] M₀ := H.finite_quotient
  have hfree_O : Module.Free ℤ_[p] M₀ := H.free_quotient
  have hrank : Module.finrank ℤ_[p] M₀ = 1 := H.finrank_quotient.trans Polynomial.natDegree_X
  have hnontriv : Nontrivial M₀ := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : Module.finrank ℤ_[p] M₀ = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨htors, hmu⟩ := (module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := M₀)).mp hfin_O
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M₀ = 1 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hG hirr 1
    rw [pow_one, one_mul, Polynomial.natDegree_X] at h1
    exact h1
  have hinf : ∀ n : ℕ, Infinite (QuotSMulTop (omegaSeries p ℤ_[p] n) M₀) := by
    intro n
    rw [← not_finite_iff_infinite, H.finite_quotSMulTop_iff, not_ne_iff]
    have hres := Polynomial.resultant_X_pow_left (omegaPoly p ℤ_[p] n) 1 _ le_rfl
    rw [pow_one] at hres
    rw [omegaSeries_def, H.norm_mk_coe_eq_resultant, Polynomial.natDegree_X, hres,
      coeff_zero_omegaPoly, zero_pow (Nat.one_ne_zero)]
  have hn₀ : (Polynomial.X : ℤ_[p][X]).natDegree * ramificationIndex p ℤ_[p] < 2 := by
    rw [Polynomial.natDegree_X, ramificationIndex_padicInt p]
    norm_num
  refine ⟨hnontriv, htors, hmu, hlam,
    fun n ↦ ⟨hinf n, not_finite_iff_infinite.mpr (hinf n)⟩, fun n _ ↦ ⟨?_, ?_⟩⟩
  · exact finite_quotSMulTop_nuSeries_quotient_span hG hn₀ n
  · rw [natCard_quotSMulTop_nuSeries_quotient_span hG hn₀ n, PadicInt.card_residueField p,
      ramificationIndex_padicInt p, Polynomial.natDegree_X, one_mul, one_mul]

end UniquenessAndWitnesses

end Iwasawa

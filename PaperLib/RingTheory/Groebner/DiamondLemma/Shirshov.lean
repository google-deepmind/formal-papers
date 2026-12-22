module

public import PaperLib.RingTheory.Groebner.WordReduction
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.Groebner.DiamondLemma.Basic
import PaperLib.RingTheory.Groebner.DiamondLemma.QuotientBasis
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Gröbner–Shirshov Bases, the Composition-Diamond Lemma, and Presented Monoid Normal Forms

This module formalizes monomial well-orders on `FreeMonoid X`, leading words and monicity in
`MonoidAlgebra R (FreeMonoid X)`, Shirshov intersection and inclusion compositions, the
Bokut–Shirshov Composition-Diamond Lemma over commutative rings and fields, and the canonical
semigroup-algebra isomorphism and normal-form transversal for `PresentedMonoid`.

## Main declarations

- `FreeMonoid.IsMonomialOrder`, `FreeMonoid.DegLex.isMonomialOrder`,
  `FreeMonoid.DegLex.isMonomialOrder_of_finite`: monomial well-orders on `FreeMonoid X`.
- `MonoidAlgebra.leadingWord`, `MonoidAlgebra.leadingCoeff`, `MonoidAlgebra.IsMonicPoly`,
  `MonoidAlgebra.IsMonicSet`, `MonoidAlgebra.isMonicPoly_single_sub_rhs`,
  `MonoidAlgebra.isMonicPoly_single_sub_of_lt`: leading words, leading coefficients, and monicity.
- `MonoidAlgebra.shirshovModLT`, `MonoidAlgebra.ShirshovCongrMod`, `MonoidAlgebra.IsTrivialMod`,
  `MonoidAlgebra.intersectionComp`, `MonoidAlgebra.inclusionComp`,
  `MonoidAlgebra.IsGrobnerShirshovBasis`, `MonoidAlgebra.shirshovIrreducibles`: compositions,
  congruence modulo `(S, w)`, Gröbner–Shirshov bases, and irreducible words.
- `MonoidAlgebra.span_shirshovIrreducibles_eq_top`, `MonoidAlgebra.composition_diamond_tfae`,
  `MonoidAlgebra.composition_diamond_field_tfae`,
  `MonoidAlgebra.isGrobnerShirshovBasis_of_linearIndependent_shirshovIrreducibles`,
  `MonoidAlgebra.IsGrobnerShirshovBasis.basisQuotient`: Bokut–Shirshov Composition-Diamond Lemma
  and associative quotient normal-word basis.
- `MonoidAlgebra.presentedMonoidRelSet`, `MonoidAlgebra.monoidAlgebraPresentedMonoidAlgEquiv`,
  `MonoidAlgebra.IsGrobnerShirshovBasis.basisMonoidAlgebra`,
  `MonoidAlgebra.IsGrobnerShirshovBasis.bijective_presentedMonoidMk`,
  `MonoidAlgebra.IsGrobnerShirshovBasis.equivPresentedMonoid`,
  `MonoidAlgebra.IsGrobnerShirshovBasis.existsUnique_shirshovIrreducibles_mk`: presented monoid
  semigroup-algebra isomorphism and normal-form transversal.

## References

* Jianjun Qiu, Yuqun Chen, *Gröbner-Shirshov basis for the finitely presented algebras defined
  by permutation relations of symmetric type*, arXiv:1403.8076 (2014) (source licensed under CC
  BY 3.0).
-/

public section

namespace FreeMonoid

section MonomialOrder

/-- A linear order on `FreeMonoid X` is a monomial well-order if `<` is well-founded and strictly
monotone under multiplication on both sides: $u < v \implies w_1 u w_2 < w_1 v w_2$. -/
def IsMonomialOrder (X : Type*) [LinearOrder (FreeMonoid X)] : Prop :=
  WellFoundedLT (FreeMonoid X) ∧
    ∀ u v w₁ w₂ : FreeMonoid X, u < v → w₁ * u * w₂ < w₁ * v * w₂

lemma isMonomialOrder_def (X : Type*) [LinearOrder (FreeMonoid X)] :
    IsMonomialOrder X = (WellFoundedLT (FreeMonoid X) ∧
      ∀ u v w₁ w₂ : FreeMonoid X, u < v → w₁ * u * w₂ < w₁ * v * w₂) := by rfl

@[grind =]
lemma isMonomialOrder_iff {X : Type*} [LinearOrder (FreeMonoid X)] :
    IsMonomialOrder X ↔ WellFoundedLT (FreeMonoid X) ∧
      ∀ u v w₁ w₂ : FreeMonoid X, u < v → w₁ * u * w₂ < w₁ * v * w₂ := by rfl

namespace IsMonomialOrder

variable {X : Type*} [LinearOrder (FreeMonoid X)]

/-- Well-foundedness of `<` extracted from `FreeMonoid.IsMonomialOrder`. -/
theorem wellFoundedLT (h : IsMonomialOrder X) : WellFoundedLT (FreeMonoid X) := h.1

/-- Two-sided strict multiplication monotonicity of a monomial well-order. -/
theorem mul_lt_mul_both (h : IsMonomialOrder X) (w₁ w₂ : FreeMonoid X) {u v : FreeMonoid X}
    (huv : u < v) : w₁ * u * w₂ < w₁ * v * w₂ := h.2 u v w₁ w₂ huv

/-- Left strict multiplication monotonicity of a monomial well-order. -/
theorem mul_lt_mul_left (h : IsMonomialOrder X) (w : FreeMonoid X) {u v : FreeMonoid X}
    (huv : u < v) : w * u < w * v := by simpa using h.mul_lt_mul_both w 1 huv

/-- Right strict multiplication monotonicity of a monomial well-order. -/
theorem mul_lt_mul_right (h : IsMonomialOrder X) {u v : FreeMonoid X} (huv : u < v)
    (w : FreeMonoid X) : u * w < v * w := by simpa using h.mul_lt_mul_both 1 w huv

/-- Two-sided weak multiplication monotonicity of a monomial well-order. -/
theorem mul_le_mul_both (h : IsMonomialOrder X) (w₁ w₂ : FreeMonoid X) {u v : FreeMonoid X}
    (huv : u ≤ v) : w₁ * u * w₂ ≤ w₁ * v * w₂ := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h.mul_lt_mul_both w₁ w₂ hlt).le

/-- Under any monomial well-order on `FreeMonoid X`, the empty word `1` is the least element. -/
theorem one_le (h : IsMonomialOrder X) (u : FreeMonoid X) : 1 ≤ u := by
  by_contra! hu
  let _ := h.wellFoundedLT
  let wf : WellFounded ((· < ·) : FreeMonoid X → FreeMonoid X → Prop) := wellFounded_lt
  let s : Set (FreeMonoid X) := Set.range fun n : ℕ ↦ u ^ n
  have hs : s.Nonempty := ⟨1, 0, pow_zero u⟩
  rcases wf.min_mem s hs with ⟨n, hn⟩
  have hmem : u ^ (n + 1) ∈ s := ⟨n + 1, rfl⟩
  have hlt : u ^ (n + 1) < wf.min s hs := by
    rw [pow_succ, ← hn]
    simpa using h.mul_lt_mul_left (u ^ n) hu
  exact wf.not_lt_min s hmem hlt

/-- Every non-empty word `u ≠ 1` is strictly greater than `1` under a monomial well-order. -/
theorem one_lt_of_ne_one (h : IsMonomialOrder X) {u : FreeMonoid X} (hu : u ≠ 1) : 1 < u :=
  lt_of_le_of_ne (h.one_le u) hu.symm

end IsMonomialOrder

namespace DegLex

open scoped FreeMonoid.DegLex

/-- Under `open scoped FreeMonoid.DegLex`, the length-lexicographic order on `FreeMonoid X` is a
monomial well-order whenever `(X, <)` is a well-ordered linear order. -/
theorem isMonomialOrder (X : Type*) [LinearOrder X] [WellFoundedLT X] :
    FreeMonoid.IsMonomialOrder X :=
  ⟨wellFoundedLT_freeMonoid X, fun _ _ w₁ w₂ h ↦ freeMonoid_mul_lt_mul_both w₁ w₂ h⟩

/-- Under `open scoped FreeMonoid.DegLex`, the length-lexicographic order on `FreeMonoid X` is a
monomial well-order for every finite linearly ordered alphabet `X`. -/
theorem isMonomialOrder_of_finite (X : Type*) [LinearOrder X] [Finite X] :
    FreeMonoid.IsMonomialOrder X := isMonomialOrder X

/-- Positive witness: `FreeMonoid.DegLex` on `Bool` satisfies `FreeMonoid.IsMonomialOrder`. -/
theorem isMonomialOrder_bool : FreeMonoid.IsMonomialOrder Bool := isMonomialOrder Bool

end DegLex

/-- Reverse length-lexicographic linear order on `FreeMonoid Bool`, used as a negative benchmark
for `FreeMonoid.IsMonomialOrder`. -/
@[instance_reducible]
noncomputable def reverseDegLexLinearOrderBool : LinearOrder (FreeMonoid Bool) :=
  LinearOrder.lift' (fun u : FreeMonoid Bool ↦ OrderDual.toDual (toDegLex u))
    (OrderDual.toDual.injective.comp toDegLex.injective)

/-- Negative witness: reversing `DegLex` on `FreeMonoid Bool` fails `FreeMonoid.IsMonomialOrder`. -/
theorem not_isMonomialOrder_reverseDegLex_bool :
    ¬ @IsMonomialOrder Bool reverseDegLexLinearOrderBool := by
  let _ : LinearOrder (FreeMonoid Bool) := reverseDegLexLinearOrderBool
  intro h
  have hle : (1 : FreeMonoid Bool) ≤ FreeMonoid.of false := h.one_le (FreeMonoid.of false)
  have hlt : (FreeMonoid.of false : FreeMonoid Bool) < 1 := by
    change toDegLex (1 : FreeMonoid Bool) < toDegLex (FreeMonoid.of false)
    rw [DegLex.lt_iff]
    left
    decide
  exact hlt.not_ge hle

end MonomialOrder

end FreeMonoid

noncomputable section

namespace MonoidAlgebra

section LeadingSemiring

variable {R X : Type*} [Semiring R] [LinearOrder (FreeMonoid X)]

/-- The leading word $\bar{f} = \max \mathrm{supp}(f)$ of a nonzero polynomial
$f \in R\langle X \rangle$ with respect to a linear order on `FreeMonoid X`. -/
def leadingWord (f : MonoidAlgebra R (FreeMonoid X)) (hf : f ≠ 0) : FreeMonoid X :=
  f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr fun h ↦ hf (coeff_inj.mp h))

lemma leadingWord_def (f : MonoidAlgebra R (FreeMonoid X)) (hf : f ≠ 0) :
    f.leadingWord hf =
      f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr fun h ↦ hf (coeff_inj.mp h)) := by rfl

lemma leadingWord_mem_support (f : MonoidAlgebra R (FreeMonoid X)) (hf : f ≠ 0) :
    f.leadingWord hf ∈ f.coeff.support := Finset.max'_mem _ _

lemma le_leadingWord_of_mem_support {f : MonoidAlgebra R (FreeMonoid X)} (hf : f ≠ 0)
    {u : FreeMonoid X} (hu : u ∈ f.coeff.support) : u ≤ f.leadingWord hf := Finset.le_max' _ _ hu

lemma leadingWord_le_iff {f : MonoidAlgebra R (FreeMonoid X)} (hf : f ≠ 0) {w : FreeMonoid X} :
    f.leadingWord hf ≤ w ↔ ∀ u ∈ f.coeff.support, u ≤ w := Finset.max'_le_iff _ _

lemma leadingWord_lt_iff {f : MonoidAlgebra R (FreeMonoid X)} (hf : f ≠ 0) {w : FreeMonoid X} :
    f.leadingWord hf < w ↔ ∀ u ∈ f.coeff.support, u < w := Finset.max'_lt_iff _ _

lemma leadingWord_eq_iff {f : MonoidAlgebra R (FreeMonoid X)} (hf : f ≠ 0) {w : FreeMonoid X} :
    f.leadingWord hf = w ↔ w ∈ f.coeff.support ∧ ∀ u ∈ f.coeff.support, u ≤ w :=
  ⟨fun h ↦ h ▸ ⟨f.leadingWord_mem_support hf, fun _ hu ↦ f.le_leadingWord_of_mem_support hf hu⟩,
    fun ⟨hw, hle⟩ ↦ le_antisymm ((f.leadingWord_le_iff hf).mpr hle)
      (f.le_leadingWord_of_mem_support hf hw)⟩

lemma coeff_eq_zero_of_leadingWord_lt {f : MonoidAlgebra R (FreeMonoid X)} (hf : f ≠ 0)
    {u : FreeMonoid X} (hu : f.leadingWord hf < u) : f.coeff u = 0 := by
  by_contra hne
  exact hu.not_ge (f.le_leadingWord_of_mem_support hf (Finsupp.mem_support_iff.mpr hne))

@[simp, grind =] lemma leadingWord_single (u : FreeMonoid X) {c : R} (h : single u c ≠ 0) :
    (single u c).leadingWord h = u := by
  rw [leadingWord_eq_iff]
  have hc : c ≠ 0 := by rintro rfl; exact h (single_zero u)
  refine ⟨?_, fun v hv ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hv)).le⟩
  classical exact Finsupp.mem_support_iff.mpr (by simp [hc])

/-- The leading coefficient $c_{\bar{f}}$ of a nonzero polynomial $f \in R\langle X \rangle$. -/
def leadingCoeff (f : MonoidAlgebra R (FreeMonoid X)) (hf : f ≠ 0) : R := f.coeff (f.leadingWord hf)

lemma leadingCoeff_def (f : MonoidAlgebra R (FreeMonoid X)) (hf : f ≠ 0) :
    f.leadingCoeff hf = f.coeff (f.leadingWord hf) := by rfl

lemma leadingCoeff_ne_zero (f : MonoidAlgebra R (FreeMonoid X)) (hf : f ≠ 0) :
    f.leadingCoeff hf ≠ 0 := Finsupp.mem_support_iff.mp (f.leadingWord_mem_support hf)

@[simp, grind =] lemma leadingCoeff_single (u : FreeMonoid X) {c : R} (h : single u c ≠ 0) :
    (single u c).leadingCoeff h = c := by
  rw [leadingCoeff_def, leadingWord_single u h]; classical simp

/-- A polynomial $f \in R\langle X \rangle$ is monic if $f \neq 0$ and its leading coefficient
equals $1$. -/
def IsMonicPoly (f : MonoidAlgebra R (FreeMonoid X)) : Prop := ∃ hf : f ≠ 0, f.leadingCoeff hf = 1

lemma isMonicPoly_def (f : MonoidAlgebra R (FreeMonoid X)) :
    f.IsMonicPoly = ∃ hf : f ≠ 0, f.leadingCoeff hf = 1 := by rfl

@[grind =] lemma isMonicPoly_iff {f : MonoidAlgebra R (FreeMonoid X)} :
    f.IsMonicPoly ↔ ∃ hf : f ≠ 0, f.leadingCoeff hf = 1 := by rfl

lemma IsMonicPoly.ne_zero {f : MonoidAlgebra R (FreeMonoid X)} (hf : f.IsMonicPoly) : f ≠ 0 := hf.1

lemma IsMonicPoly.leadingCoeff_eq_one {f : MonoidAlgebra R (FreeMonoid X)} (hf : f.IsMonicPoly)
    (h : f ≠ 0 := hf.ne_zero) : f.leadingCoeff h = 1 := hf.2

@[simp] lemma not_isMonicPoly_zero : ¬ (0 : MonoidAlgebra R (FreeMonoid X)).IsMonicPoly :=
  fun h ↦ h.ne_zero rfl

lemma isMonicPoly_single_one [Nontrivial R] (u : FreeMonoid X) : (single u (1 : R)).IsMonicPoly :=
  ⟨single_ne_zero.mpr one_ne_zero, leadingCoeff_single u _⟩

/-- A subset $S \subseteq R\langle X \rangle$ is monic if every element of $S$ is monic. -/
def IsMonicSet (S : Set (MonoidAlgebra R (FreeMonoid X))) : Prop := ∀ s ∈ S, s.IsMonicPoly

lemma isMonicSet_def (S : Set (MonoidAlgebra R (FreeMonoid X))) :
    IsMonicSet S = ∀ s ∈ S, s.IsMonicPoly := by rfl

@[grind =] lemma isMonicSet_iff {S : Set (MonoidAlgebra R (FreeMonoid X))} :
    IsMonicSet S ↔ ∀ s ∈ S, s.IsMonicPoly := by rfl

@[simp] lemma isMonicSet_empty : IsMonicSet (∅ : Set (MonoidAlgebra R (FreeMonoid X))) :=
  fun _ h ↦ False.elim h

lemma IsMonicSet.mono {S T : Set (MonoidAlgebra R (FreeMonoid X))} (hST : S ⊆ T)
    (hT : IsMonicSet T) : IsMonicSet S := fun s hs ↦ hT s (hST hs)

end LeadingSemiring

section LeadingRing

variable {R X : Type*} [Ring R] [LinearOrder (FreeMonoid X)]

/-- For any monic polynomial `f`, every word in the support of
`single (f.leadingWord _) 1 - f` is strictly below `f.leadingWord _`. -/
theorem lt_leadingWord_of_mem_support_single_sub {f : MonoidAlgebra R (FreeMonoid X)}
    (hf : f.IsMonicPoly) {u : FreeMonoid X}
    (hu : u ∈ (single (f.leadingWord hf.ne_zero) 1 - f).coeff.support) :
    u < f.leadingWord hf.ne_zero := by
  set w := f.leadingWord hf.ne_zero
  have hne : (single w (1 : R) - f).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
  have hu_ne : u ≠ w := by
    rintro rfl; apply hne
    rw [coeff_sub, FunLike.coe_sub, Pi.sub_apply]
    classical
    have h1 : (single w (1 : R)).coeff w = 1 := by simp
    have h2 : f.coeff w = 1 := hf.leadingCoeff_eq_one hf.ne_zero
    rw [h1, h2, sub_self]
  have hu_le : u ≤ w := by
    by_contra! hwlt; apply hne
    rw [coeff_sub, FunLike.coe_sub, Pi.sub_apply, coeff_eq_zero_of_leadingWord_lt hf.ne_zero hwlt]
    classical simp [hu_ne.symm]
  exact lt_of_le_of_ne hu_le hu_ne

lemma single_sub_ne_zero_of_support_lt [Nontrivial R] {u : FreeMonoid X}
    {rhs : MonoidAlgebra R (FreeMonoid X)} (hrhs : ∀ v ∈ rhs.coeff.support, v < u) :
    single u (1 : R) - rhs ≠ 0 := by
  intro h0
  have hcoeff : (single u (1 : R) - rhs).coeff u = 0 := by rw [h0]; simp
  have hrhs_u : rhs.coeff u = 0 := by
    by_contra hne; exact lt_irrefl u (hrhs u (Finsupp.mem_support_iff.mpr hne))
  rw [coeff_sub, FunLike.coe_sub, Pi.sub_apply, hrhs_u, sub_zero] at hcoeff
  classical simp at hcoeff

/-- Over a nontrivial ring `R`, if every word in `rhs.coeff.support` is `< u`, then
`single u 1 - rhs` has leading word `u`. -/
theorem leadingWord_single_sub_of_support_lt [Nontrivial R] {u : FreeMonoid X}
    {rhs : MonoidAlgebra R (FreeMonoid X)} (hrhs : ∀ v ∈ rhs.coeff.support, v < u)
    (h : single u (1 : R) - rhs ≠ 0 := single_sub_ne_zero_of_support_lt hrhs) :
    (single u (1 : R) - rhs).leadingWord h = u := by
  rw [leadingWord_eq_iff]
  have hrhs_u : rhs.coeff u = 0 := by
    by_contra hne; exact lt_irrefl u (hrhs u (Finsupp.mem_support_iff.mpr hne))
  refine ⟨?_, fun v hv ↦ ?_⟩
  · apply Finsupp.mem_support_iff.mpr
    rw [coeff_sub, FunLike.coe_sub, Pi.sub_apply, hrhs_u, sub_zero]; classical simp
  · rw [coeff_sub] at hv
    rcases Finset.mem_union.mp (Finsupp.support_sub hv) with hv₁ | hv₂
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hv₁)).le
    · exact (hrhs v hv₂).le

/-- Over a nontrivial ring `R`, if every word in `rhs.coeff.support` is `< u`, then
`single u 1 - rhs` is monic. -/
theorem isMonicPoly_single_sub_rhs [Nontrivial R] {u : FreeMonoid X}
    {rhs : MonoidAlgebra R (FreeMonoid X)} (hrhs : ∀ v ∈ rhs.coeff.support, v < u) :
    (single u (1 : R) - rhs).IsMonicPoly := by
  have hne := single_sub_ne_zero_of_support_lt (R := R) hrhs
  refine ⟨hne, ?_⟩
  rw [leadingCoeff_def, leadingWord_single_sub_of_support_lt hrhs hne, coeff_sub,
    FunLike.coe_sub, Pi.sub_apply]
  have hrhs_u : rhs.coeff u = 0 := by
    by_contra h0; exact lt_irrefl u (hrhs u (Finsupp.mem_support_iff.mpr h0))
  rw [hrhs_u, sub_zero]; classical simp

lemma single_sub_single_ne_zero_of_lt [Nontrivial R] {u v : FreeMonoid X} (hvu : v < u) :
    single u (1 : R) - single v 1 ≠ 0 :=
  single_sub_ne_zero_of_support_lt fun _ hw ↦
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hw)) ▸ hvu

/-- Over a nontrivial ring `R`, `single u 1 - single v 1` has leading word `u` whenever `v < u`. -/
theorem leadingWord_single_sub_single_of_lt [Nontrivial R] {u v : FreeMonoid X} (hvu : v < u)
    (h : single u (1 : R) - single v 1 ≠ 0 := single_sub_single_ne_zero_of_lt hvu) :
    (single u (1 : R) - single v 1).leadingWord h = u :=
  leadingWord_single_sub_of_support_lt
    (fun _ hw ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hw)) ▸ hvu) h

/-- Over a nontrivial ring `R`, `single u 1 - single v 1` is monic whenever `v < u`. -/
theorem isMonicPoly_single_sub_of_lt [Nontrivial R] {u v : FreeMonoid X} (hvu : v < u) :
    (single u (1 : R) - single v 1).IsMonicPoly :=
  isMonicPoly_single_sub_rhs fun _ hw ↦
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hw)) ▸ hvu

end LeadingRing

section Compositions

variable {R X : Type*} [CommRing R]

/-- Intersection composition $(f, g)_w = f b - a g$ of polynomials $f, g \in R\langle X \rangle$. -/
def intersectionComp (f g : MonoidAlgebra R (FreeMonoid X)) (a b : FreeMonoid X) :
    MonoidAlgebra R (FreeMonoid X) :=
  f * single b 1 - single a 1 * g

lemma intersectionComp_def (f g : MonoidAlgebra R (FreeMonoid X)) (a b : FreeMonoid X) :
    intersectionComp f g a b = f * single b 1 - single a 1 * g := by rfl

/-- Inclusion composition $(f, g)_w = f - a g b$ of polynomials $f, g \in R\langle X \rangle$. -/
def inclusionComp (f g : MonoidAlgebra R (FreeMonoid X)) (a b : FreeMonoid X) :
    MonoidAlgebra R (FreeMonoid X) :=
  f - single a 1 * g * single b 1

lemma inclusionComp_def (f g : MonoidAlgebra R (FreeMonoid X)) (a b : FreeMonoid X) :
    inclusionComp f g a b = f - single a 1 * g * single b 1 := by rfl

end Compositions

section ShirshovDefs

variable {R X : Type*} [CommRing R] [LinearOrder (FreeMonoid X)]

variable (R) in
/-- The `(S, w)`-bounded `R`-submodule $J_{< w}(S)$ spanned by all two-sided word multiples
$a s b$ with $s \in S$, $s \neq 0$, and $a \bar{s} b < w$. -/
def shirshovModLT (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X) :
    Submodule R (MonoidAlgebra R (FreeMonoid X)) :=
  Submodule.span R {p | ∃ s ∈ S, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid X,
    a * s.leadingWord hs * b < w ∧ p = single a 1 * s * single b 1}

variable (R) in
lemma shirshovModLT_def (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X) :
    shirshovModLT R S w = Submodule.span R {p | ∃ s ∈ S, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid X,
      a * s.leadingWord hs * b < w ∧ p = single a 1 * s * single b 1} := by rfl

lemma mul_mem_shirshovModLT_of_lt {S : Set (MonoidAlgebra R (FreeMonoid X))}
    {s : MonoidAlgebra R (FreeMonoid X)} (hsS : s ∈ S) (hs : s ≠ 0) {a b w : FreeMonoid X}
    (hlt : a * s.leadingWord hs * b < w) :
    single a 1 * s * single b 1 ∈ shirshovModLT R S w :=
  Submodule.subset_span ⟨s, hsS, hs, a, b, hlt, rfl⟩

@[elab_as_elim]
lemma shirshovModLT_induction {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {motive : MonoidAlgebra R (FreeMonoid X) → Prop}
    (gen : ∀ s ∈ S, ∀ (hs : s ≠ 0) (a b : FreeMonoid X),
      a * s.leadingWord hs * b < w → motive (single a 1 * s * single b 1))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x))
    {p : MonoidAlgebra R (FreeMonoid X)} (hp : p ∈ shirshovModLT R S w) : motive p :=
  Submodule.span_induction
    (by rintro _ ⟨s, hsS, hs, a, b, hlt, rfl⟩; exact gen s hsS hs a b hlt)
    zero (fun x y _ _ hx hy ↦ add x y hx hy) (fun r x _ hx ↦ smul r x hx) hp

/-- Under a monomial well-order, two-sided word multiplication maps `shirshovModLT R S w` into
`shirshovModLT R S (c * w * d)`. -/
theorem mul_mem_shirshovModLT (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (c d : FreeMonoid X) {w : FreeMonoid X}
    {p : MonoidAlgebra R (FreeMonoid X)} (hp : p ∈ shirshovModLT R S w) :
    single c 1 * p * single d 1 ∈ shirshovModLT R S (c * w * d) := by
  refine shirshovModLT_induction
    (motive := fun x ↦ single c 1 * x * single d 1 ∈ shirshovModLT R S (c * w * d))
    (fun s hsS hs a b hlt ↦ ?_) (by simp)
    (fun x y hx hy ↦ by rw [mul_add, add_mul]; exact add_mem hx hy)
    (fun r x hx ↦ by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hp
  have hmul : single c (1 : R) * (single a 1 * s * single b 1) * single d 1 =
      single (c * a) 1 * s * single (b * d) 1 := by
    rw [← mul_assoc (single c 1), ← mul_assoc (single c 1), single_mul_single, one_mul,
      mul_assoc (single (c * a) 1 * s), single_mul_single, one_mul]
  rw [hmul]
  refine mul_mem_shirshovModLT_of_lt hsS hs ?_
  simpa only [mul_assoc] using hord.mul_lt_mul_both c d hlt

lemma shirshovModLT_mono {S₁ S₂ : Set (MonoidAlgebra R (FreeMonoid X))} (hS : S₁ ⊆ S₂)
    {w₁ w₂ : FreeMonoid X} (hw : w₁ ≤ w₂) :
    shirshovModLT R S₁ w₁ ≤ shirshovModLT R S₂ w₂ :=
  Submodule.span_mono fun _ ⟨s, hsS, hs, a, b, hlt, hp⟩ ↦ ⟨s, hS hsS, hs, a, b, hlt.trans_le hw, hp⟩

/-- Every element of `shirshovModLT R S w` lies in the two-sided ideal `TwoSidedIdeal.span S`. -/
theorem shirshovModLT_le_twoSidedIdeal_span (S : Set (MonoidAlgebra R (FreeMonoid X)))
    (w : FreeMonoid X) :
    shirshovModLT R S w ≤ (TwoSidedIdeal.span S).asIdeal.restrictScalars R := by
  rw [shirshovModLT_def, Submodule.span_le]
  rintro _ ⟨s, hsS, _, a, b, _, rfl⟩
  exact TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hsS))

/-- Congruence modulo $(S, w)$: $p \equiv q \pmod{S, w}$ holds if $p - q \in J_{< w}(S)$. -/
def ShirshovCongrMod (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X)
    (p q : MonoidAlgebra R (FreeMonoid X)) : Prop := p - q ∈ shirshovModLT R S w

lemma shirshovCongrMod_def (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X)
    (p q : MonoidAlgebra R (FreeMonoid X)) :
    ShirshovCongrMod S w p q = (p - q ∈ shirshovModLT R S w) := by rfl

@[grind =]
lemma shirshovCongrMod_iff {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p q : MonoidAlgebra R (FreeMonoid X)} :
    ShirshovCongrMod S w p q ↔ p - q ∈ shirshovModLT R S w := by rfl

namespace ShirshovCongrMod

@[refl] lemma refl (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X)
    (p : MonoidAlgebra R (FreeMonoid X)) : ShirshovCongrMod S w p p := by simp [ShirshovCongrMod]

@[symm] lemma symm {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p q : MonoidAlgebra R (FreeMonoid X)} (h : ShirshovCongrMod S w p q) :
    ShirshovCongrMod S w q p := by rw [shirshovCongrMod_iff, ← neg_sub]; exact neg_mem h

lemma trans {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p q r : MonoidAlgebra R (FreeMonoid X)} (hpq : ShirshovCongrMod S w p q)
    (hqr : ShirshovCongrMod S w q r) : ShirshovCongrMod S w p r := by
  rw [shirshovCongrMod_iff, ← sub_add_sub_cancel p q r]; exact add_mem hpq hqr

lemma add {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p₁ q₁ p₂ q₂ : MonoidAlgebra R (FreeMonoid X)} (h₁ : ShirshovCongrMod S w p₁ q₁)
    (h₂ : ShirshovCongrMod S w p₂ q₂) : ShirshovCongrMod S w (p₁ + p₂) (q₁ + q₂) := by
  rw [shirshovCongrMod_iff, show (p₁ + p₂) - (q₁ + q₂) = (p₁ - q₁) + (p₂ - q₂) by abel]
  exact add_mem h₁ h₂

lemma neg {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p q : MonoidAlgebra R (FreeMonoid X)} (h : ShirshovCongrMod S w p q) :
    ShirshovCongrMod S w (-p) (-q) := by
  rw [shirshovCongrMod_iff, show -p - -q = -(p - q) by abel]; exact neg_mem h

lemma sub {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p₁ q₁ p₂ q₂ : MonoidAlgebra R (FreeMonoid X)} (h₁ : ShirshovCongrMod S w p₁ q₁)
    (h₂ : ShirshovCongrMod S w p₂ q₂) : ShirshovCongrMod S w (p₁ - p₂) (q₁ - q₂) := by
  rw [shirshovCongrMod_iff, show (p₁ - p₂) - (q₁ - q₂) = (p₁ - q₁) - (p₂ - q₂) by abel]
  exact sub_mem h₁ h₂

lemma smul {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X} (c : R)
    {p q : MonoidAlgebra R (FreeMonoid X)} (h : ShirshovCongrMod S w p q) :
    ShirshovCongrMod S w (c • p) (c • q) := by
  rw [shirshovCongrMod_iff, ← smul_sub]; exact Submodule.smul_mem _ c h

lemma mul_single_both (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X} (c d : FreeMonoid X)
    {p q : MonoidAlgebra R (FreeMonoid X)} (h : ShirshovCongrMod S w p q) :
    ShirshovCongrMod S (c * w * d) (single c 1 * p * single d 1)
      (single c 1 * q * single d 1) := by
  rw [shirshovCongrMod_iff, show single c (1 : R) * p * single d 1 -
      single c 1 * q * single d 1 = single c 1 * (p - q) * single d 1 by noncomm_ring]
  exact mul_mem_shirshovModLT hord c d h

lemma mono {S₁ S₂ : Set (MonoidAlgebra R (FreeMonoid X))} (hS : S₁ ⊆ S₂)
    {w₁ w₂ : FreeMonoid X} (hw : w₁ ≤ w₂) {p q : MonoidAlgebra R (FreeMonoid X)}
    (h : ShirshovCongrMod S₁ w₁ p q) : ShirshovCongrMod S₂ w₂ p q := shirshovModLT_mono hS hw h

end ShirshovCongrMod

/-- Triviality of a polynomial (or composition) modulo $(S, w)$: $p \equiv 0 \pmod{S, w}$. -/
def IsTrivialMod (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X)
    (p : MonoidAlgebra R (FreeMonoid X)) : Prop := p ∈ shirshovModLT R S w

lemma isTrivialMod_def (S : Set (MonoidAlgebra R (FreeMonoid X))) (w : FreeMonoid X)
    (p : MonoidAlgebra R (FreeMonoid X)) : IsTrivialMod S w p = (p ∈ shirshovModLT R S w) := by rfl

@[grind =] lemma isTrivialMod_iff {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p : MonoidAlgebra R (FreeMonoid X)} : IsTrivialMod S w p ↔ p ∈ shirshovModLT R S w := by rfl

lemma isTrivialMod_iff_shirshovCongrMod_zero {S : Set (MonoidAlgebra R (FreeMonoid X))}
    {w : FreeMonoid X} {p : MonoidAlgebra R (FreeMonoid X)} :
    IsTrivialMod S w p ↔ ShirshovCongrMod S w p 0 := by simp [IsTrivialMod, ShirshovCongrMod]

/-- A set $S \subseteq R\langle X \rangle$ is a Gröbner–Shirshov basis if $S$ is monic and every
intersection and inclusion composition in $S$ is trivial modulo $(S, w)$. -/
def IsGrobnerShirshovBasis (S : Set (MonoidAlgebra R (FreeMonoid X))) : Prop :=
  IsMonicSet S ∧
    (∀ f ∈ S, ∀ hf : f ≠ 0, ∀ g ∈ S, ∀ hg : g ≠ 0, ∀ w a b : FreeMonoid X,
      w = f.leadingWord hf * b → w = a * g.leadingWord hg →
      w.toList.length < (f.leadingWord hf).toList.length + (g.leadingWord hg).toList.length →
      IsTrivialMod S w (intersectionComp f g a b)) ∧
    (∀ f ∈ S, ∀ hf : f ≠ 0, ∀ g ∈ S, ∀ hg : g ≠ 0, ∀ w a b : FreeMonoid X,
      w = f.leadingWord hf → w = a * g.leadingWord hg * b →
      IsTrivialMod S w (inclusionComp f g a b))

lemma isGrobnerShirshovBasis_def (S : Set (MonoidAlgebra R (FreeMonoid X))) :
    IsGrobnerShirshovBasis S = (IsMonicSet S ∧
      (∀ f ∈ S, ∀ hf : f ≠ 0, ∀ g ∈ S, ∀ hg : g ≠ 0, ∀ w a b : FreeMonoid X,
        w = f.leadingWord hf * b → w = a * g.leadingWord hg →
        w.toList.length < (f.leadingWord hf).toList.length + (g.leadingWord hg).toList.length →
        IsTrivialMod S w (intersectionComp f g a b)) ∧
      (∀ f ∈ S, ∀ hf : f ≠ 0, ∀ g ∈ S, ∀ hg : g ≠ 0, ∀ w a b : FreeMonoid X,
        w = f.leadingWord hf → w = a * g.leadingWord hg * b →
        IsTrivialMod S w (inclusionComp f g a b))) := by rfl

@[grind =]
lemma isGrobnerShirshovBasis_iff {S : Set (MonoidAlgebra R (FreeMonoid X))} :
    IsGrobnerShirshovBasis S ↔ IsMonicSet S ∧
      (∀ f ∈ S, ∀ hf : f ≠ 0, ∀ g ∈ S, ∀ hg : g ≠ 0, ∀ w a b : FreeMonoid X,
        w = f.leadingWord hf * b → w = a * g.leadingWord hg →
        w.toList.length < (f.leadingWord hf).toList.length + (g.leadingWord hg).toList.length →
        IsTrivialMod S w (intersectionComp f g a b)) ∧
      (∀ f ∈ S, ∀ hf : f ≠ 0, ∀ g ∈ S, ∀ hg : g ≠ 0, ∀ w a b : FreeMonoid X,
        w = f.leadingWord hf → w = a * g.leadingWord hg * b →
        IsTrivialMod S w (inclusionComp f g a b)) := by rfl

lemma IsGrobnerShirshovBasis.isMonicSet {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (h : IsGrobnerShirshovBasis S) : IsMonicSet S := h.1

lemma IsGrobnerShirshovBasis.intersection_trivial {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (h : IsGrobnerShirshovBasis S) {f : MonoidAlgebra R (FreeMonoid X)} (hfS : f ∈ S) (hf : f ≠ 0)
    {g : MonoidAlgebra R (FreeMonoid X)} (hgS : g ∈ S) (hg : g ≠ 0) {w a b : FreeMonoid X}
    (hw₁ : w = f.leadingWord hf * b) (hw₂ : w = a * g.leadingWord hg)
    (hlen : w.toList.length <
      (f.leadingWord hf).toList.length + (g.leadingWord hg).toList.length) :
    IsTrivialMod S w (intersectionComp f g a b) :=
  h.2.1 f hfS hf g hgS hg w a b hw₁ hw₂ hlen

lemma IsGrobnerShirshovBasis.inclusion_trivial {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (h : IsGrobnerShirshovBasis S) {f : MonoidAlgebra R (FreeMonoid X)} (hfS : f ∈ S) (hf : f ≠ 0)
    {g : MonoidAlgebra R (FreeMonoid X)} (hgS : g ∈ S) (hg : g ≠ 0) {w a b : FreeMonoid X}
    (hw₁ : w = f.leadingWord hf) (hw₂ : w = a * g.leadingWord hg * b) :
    IsTrivialMod S w (inclusionComp f g a b) :=
  h.2.2 f hfS hf g hgS hg w a b hw₁ hw₂

/-- The set $\mathrm{Irr}(S) = \{u \in \mathrm{FreeMonoid}\, X \mid \forall s \in S,\ \forall a, b,
\ u \neq a \bar{s} b\}$ of $S$-irreducible words. -/
def shirshovIrreducibles (S : Set (MonoidAlgebra R (FreeMonoid X))) : Set (FreeMonoid X) :=
  {u | ∀ s ∈ S, ∀ hs : s ≠ 0, ∀ a b : FreeMonoid X, u ≠ a * s.leadingWord hs * b}

lemma shirshovIrreducibles_def (S : Set (MonoidAlgebra R (FreeMonoid X))) :
    shirshovIrreducibles S =
      {u | ∀ s ∈ S, ∀ hs : s ≠ 0, ∀ a b : FreeMonoid X, u ≠ a * s.leadingWord hs * b} := by rfl

@[simp, grind =]
lemma mem_shirshovIrreducibles_iff {S : Set (MonoidAlgebra R (FreeMonoid X))} {u : FreeMonoid X} :
    u ∈ shirshovIrreducibles S ↔
      ∀ s ∈ S, ∀ hs : s ≠ 0, ∀ a b : FreeMonoid X, u ≠ a * s.leadingWord hs * b := by rfl

lemma shirshovIrreducibles_antitone {S₁ S₂ : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : S₁ ⊆ S₂) : shirshovIrreducibles S₂ ⊆ shirshovIrreducibles S₁ :=
  fun _ hu s hsS ↦ hu s (hS hsS)

end ShirshovDefs

private lemma mul_eq_mul_of_length_le_shirshov {X : Type*} {u₁ v₁ u₂ v₂ : FreeMonoid X}
    (h : u₁ * v₁ = u₂ * v₂) (hlen : u₁.toList.length ≤ u₂.toList.length) :
    ∃ m : FreeMonoid X, u₂ = u₁ * m ∧ v₁ = m * v₂ := by
  rcases List.append_eq_append_iff.mp (congr_arg FreeMonoid.toList h) with
    ⟨m, hm₁, hm₂⟩ | ⟨m, hm₁, hm₂⟩
  · exact ⟨FreeMonoid.ofList m, FreeMonoid.ext hm₁, FreeMonoid.ext hm₂⟩
  · have hlen' := congr_arg List.length hm₁
    rw [List.length_append] at hlen'
    have hm0 : m = [] := List.length_eq_zero_iff.mp (by omega)
    subst hm0
    exact ⟨1, FreeMonoid.ext (by simpa using hm₁.symm), FreeMonoid.ext (by simpa using hm₂.symm)⟩

section CompositionDiamond

variable {R X : Type*} [CommRing R] [LinearOrder (FreeMonoid X)]

private def shirshovRuleWord {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S)
    (s : S) : FreeMonoid X := s.val.leadingWord (hS s.val s.property).ne_zero

private lemma shirshovRuleWord_mk {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S)
    {f : MonoidAlgebra R (FreeMonoid X)} (hfS : f ∈ S) (hf : f ≠ 0) :
    shirshovRuleWord hS ⟨f, hfS⟩ = f.leadingWord hf := rfl

private def shirshovRuleRhs {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S)
    (s : S) : MonoidAlgebra R (FreeMonoid X) := single (shirshovRuleWord hS s) 1 - s.val

private lemma single_shirshovRuleWord_sub_rhs {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) (s : S) :
    single (shirshovRuleWord hS s) 1 - shirshovRuleRhs hS s = s.val := sub_sub_cancel _ _

private lemma isCompatibleSemigroupOrder_shirshov (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S) :
    IsCompatibleSemigroupOrder (shirshovRuleWord hS) (shirshovRuleRhs hS) := by
  rw [isCompatibleSemigroupOrder_iff]
  exact ⟨fun A _ _ C h ↦ hord.mul_lt_mul_both A C h,
    fun s _ hU ↦ lt_leadingWord_of_mem_support_single_sub (hS s.val s.property) hU⟩

private lemma shirshovModLT_eq_ruleSubmoduleLT {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) (w : FreeMonoid X) :
    shirshovModLT R S w = ruleSubmoduleLT R (shirshovRuleWord hS) (shirshovRuleRhs hS) w := by
  rw [shirshovModLT_def, ruleSubmoduleLT_def]
  congr 1; ext p
  constructor
  · rintro ⟨s, hsS, _, a, b, hlt, rfl⟩
    exact ⟨a, b, ⟨s, hsS⟩, hlt, by rw [single_shirshovRuleWord_sub_rhs]⟩
  · rintro ⟨a, b, s, hlt, rfl⟩
    rw [single_shirshovRuleWord_sub_rhs]
    exact ⟨s.val, s.property, (hS s.val s.property).ne_zero, a, b, hlt, rfl⟩

private lemma mem_twoSidedIdeal_span_iff_mem_ruleSubmodule
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S)
    {p : MonoidAlgebra R (FreeMonoid X)} :
    p ∈ TwoSidedIdeal.span S ↔
      p ∈ ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS) := by
  constructor
  · intro hp
    refine TwoSidedIdeal.span_induction
      (p := fun x _ ↦ x ∈ ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS))
      (fun s hsS ↦ ?_) (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun _ _ hx ↦ neg_mem hx) (fun a _ _ hx ↦ mul_mem_ruleSubmodule_left a hx)
      (fun b _ _ hx ↦ mul_mem_ruleSubmodule_right hx b) hp
    have hmem := rule_sub_rhs_mem_ruleSubmodule (R := R)
      (w := shirshovRuleWord hS) (rhs := shirshovRuleRhs hS) ⟨s, hsS⟩
    rwa [single_shirshovRuleWord_sub_rhs] at hmem
  · intro hp
    refine ruleSubmodule_induction (motive := fun x ↦ x ∈ TwoSidedIdeal.span S)
      (fun a b s ↦ ?_) (TwoSidedIdeal.zero_mem _) (fun _ _ hx hy ↦ TwoSidedIdeal.add_mem _ hx hy)
      (fun r x hx ↦ by rw [Algebra.smul_def]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx) hp
    rw [single_shirshovRuleWord_sub_rhs]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span s.property))

private lemma isIrreducibleWord_shirshov_iff {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) {u : FreeMonoid X} :
    FreeMonoid.IsIrreducibleWord (shirshovRuleWord hS) u ↔ u ∈ shirshovIrreducibles S := by
  rw [FreeMonoid.isIrreducibleWord_iff, mem_shirshovIrreducibles_iff]
  exact ⟨fun h s hsS _ a b ↦ h a b ⟨s, hsS⟩, fun h a b s ↦ h s.val s.property
      (hS s.val s.property).ne_zero a b⟩

private lemma intersectionComp_eq_neg_rhs_sub {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) (i j : S) {a b : FreeMonoid X}
    (hw : shirshovRuleWord hS i * b = a * shirshovRuleWord hS j) :
    intersectionComp i.val j.val a b =
      -(shirshovRuleRhs hS i * single b 1 - single a 1 * shirshovRuleRhs hS j) := by
  rw [intersectionComp_def]
  nth_rw 1 [← single_shirshovRuleWord_sub_rhs hS i, ← single_shirshovRuleWord_sub_rhs hS j]
  have hprod : single (shirshovRuleWord hS i) (1 : R) * single b 1 =
      single a 1 * single (shirshovRuleWord hS j) 1 := by
    rw [single_mul_single, single_mul_single, hw]
  rw [sub_mul, mul_sub, hprod]; abel

private lemma inclusionComp_eq_neg_rhs_sub {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) (i j : S) {a b : FreeMonoid X}
    (hw : shirshovRuleWord hS i = a * shirshovRuleWord hS j * b) :
    inclusionComp i.val j.val a b =
      -(shirshovRuleRhs hS i - single a 1 * shirshovRuleRhs hS j * single b 1) := by
  rw [inclusionComp_def]
  nth_rw 1 [← single_shirshovRuleWord_sub_rhs hS i, ← single_shirshovRuleWord_sub_rhs hS j]
  have hprod : single (shirshovRuleWord hS i) (1 : R) =
      single a 1 * single (shirshovRuleWord hS j) 1 * single b 1 := by
    rw [single_mul_single, single_mul_single, one_mul, one_mul, hw]
  rw [mul_sub, sub_mul, ← hprod]; abel

private lemma inclusionComp_mem_of_inclusionTrivialModLT {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S)
    (hincl : IsInclusionTrivialModLT (shirshovRuleWord hS) (shirshovRuleRhs hS))
    {f : MonoidAlgebra R (FreeMonoid X)} (hfS : f ∈ S) (hf : f ≠ 0)
    {g : MonoidAlgebra R (FreeMonoid X)} (hgS : g ∈ S) (hg : g ≠ 0)
    {w a b : FreeMonoid X} (hw₁ : w = f.leadingWord hf)
    (hw₂ : w = a * g.leadingWord hg * b) :
    IsTrivialMod S w (inclusionComp f g a b) := by
  rw [isTrivialMod_iff, shirshovModLT_eq_ruleSubmoduleLT hS]
  by_cases hfg : f = g
  · subst hfg
    have hlen := congr_arg (fun u : FreeMonoid X ↦ u.toList.length) (hw₁.symm.trans hw₂)
    have hle_eq : f.leadingWord hg = f.leadingWord hf := rfl
    rw [hle_eq] at hlen; simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    simp [inclusionComp_def, ← one_def]
  · have hij : (⟨f, hfS⟩ : S) ≠ ⟨g, hgS⟩ := fun h ↦ hfg (congr_arg Subtype.val h)
    rw [← shirshovRuleWord_mk hS hfS hf] at hw₁; rw [← shirshovRuleWord_mk hS hgS hg] at hw₂
    have hwi := hw₁.symm.trans hw₂
    change inclusionComp (⟨f, hfS⟩ : S).val (⟨g, hgS⟩ : S).val a b ∈ _
    rw [inclusionComp_eq_neg_rhs_sub hS ⟨f, hfS⟩ ⟨g, hgS⟩ hwi, hw₂]
    exact neg_mem (isInclusionTrivialModLT_iff.mp hincl ⟨f, hfS⟩ ⟨g, hgS⟩ a b hij hwi)

private lemma isGrobnerShirshovBasis_iff_trivialModLT {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) :
    IsGrobnerShirshovBasis S ↔
      IsOverlapTrivialModLT (shirshovRuleWord hS) (shirshovRuleRhs hS) ∧
        IsInclusionTrivialModLT (shirshovRuleWord hS) (shirshovRuleRhs hS) := by
  constructor
  · intro hGS
    rw [isOverlapTrivialModLT_iff, isInclusionTrivialModLT_iff]
    refine ⟨fun i j A B C _ hB _ hi hj ↦ ?_, fun i j A C _ hwi ↦ ?_⟩
    · have hB_pos : 0 < B.toList.length :=
        List.length_pos_iff.mpr fun h0 ↦ hB (FreeMonoid.ext h0)
      have hlen : (A * B * C).toList.length <
          (shirshovRuleWord hS i).toList.length + (shirshovRuleWord hS j).toList.length := by
        rw [hi, hj]; simp only [FreeMonoid.toList_mul, List.length_append]; omega
      have hw₁ : A * B * C = shirshovRuleWord hS i * C := by rw [hi]
      have hw₂ : A * B * C = A * shirshovRuleWord hS j := by rw [hj, mul_assoc]
      have hmem := isTrivialMod_iff.mp (hGS.intersection_trivial i.property
          (hS i.val i.property).ne_zero j.property
        (hS j.val j.property).ne_zero hw₁ hw₂ hlen)
      rwa [shirshovModLT_eq_ruleSubmoduleLT hS,
        intersectionComp_eq_neg_rhs_sub hS i j (hw₁.symm.trans hw₂), neg_mem_iff] at hmem
    · have hmem := isTrivialMod_iff.mp (hGS.inclusion_trivial i.property
        (hS i.val i.property).ne_zero j.property
        (hS j.val j.property).ne_zero hwi.symm rfl)
      rwa [shirshovModLT_eq_ruleSubmoduleLT hS, inclusionComp_eq_neg_rhs_sub hS i j hwi,
        neg_mem_iff] at hmem
  · rintro ⟨hoverlap, hincl⟩
    rw [isGrobnerShirshovBasis_iff]
    refine ⟨hS, fun f hfS hf g hgS hg w a b hw₁ hw₂ hlen ↦ ?_,
      fun f hfS hf g hgS hg w a b hw₁ hw₂ ↦
        inclusionComp_mem_of_inclusionTrivialModLT hS hincl hfS hf hgS hg hw₁ hw₂⟩
    by_cases hb1 : b = 1
    · subst hb1
      simpa [intersectionComp_def, inclusionComp_def, ← one_def] using
        inclusionComp_mem_of_inclusionTrivialModLT hS hincl hfS hf hgS hg
          (w := w) (a := a) (b := 1) (by simpa using hw₁) (by simpa using hw₂)
    · by_cases ha1 : a = 1
      · subst ha1
        have hinc := isTrivialMod_iff.mp
          (inclusionComp_mem_of_inclusionTrivialModLT hS hincl hgS hg hfS hf
            (w := w) (a := 1) (b := b) (by simpa using hw₂) (by simpa using hw₁))
        rw [isTrivialMod_iff, show intersectionComp f g 1 b = -inclusionComp g f 1 b by
          simp only [intersectionComp_def, inclusionComp_def, ← one_def, one_mul]; abel]
        exact neg_mem hinc
      · rw [← shirshovRuleWord_mk hS hfS hf] at hw₁ hlen
        rw [← shirshovRuleWord_mk hS hgS hg] at hw₂ hlen
        have hal : a.toList.length < (shirshovRuleWord hS ⟨f, hfS⟩).toList.length := by
          have h₂ := congr_arg (fun u : FreeMonoid X ↦ u.toList.length) hw₂
          simp only [FreeMonoid.toList_mul, List.length_append] at h₂
          omega
        have heq_w : a * shirshovRuleWord hS ⟨g, hgS⟩ = shirshovRuleWord hS ⟨f, hfS⟩ * b :=
          hw₂.symm.trans hw₁
        obtain ⟨u, hwi, hwj⟩ := mul_eq_mul_of_length_le_shirshov heq_w hal.le
        have hu1 : u ≠ 1 := by
          rintro rfl; rw [mul_one] at hwi
          exact hal.ne (congr_arg (fun v : FreeMonoid X ↦ v.toList.length) hwi.symm)
        have hw_aub : w = a * u * b := by rw [hw₁, hwi]
        rw [isTrivialMod_iff, shirshovModLT_eq_ruleSubmoduleLT hS, hw_aub]
        change intersectionComp (⟨f, hfS⟩ : S).val (⟨g, hgS⟩ : S).val a b ∈ _
        rw [intersectionComp_eq_neg_rhs_sub hS ⟨f, hfS⟩ ⟨g, hgS⟩ heq_w.symm]
        exact neg_mem (isOverlapTrivialModLT_iff.mp hoverlap ⟨f, hfS⟩ ⟨g, hgS⟩ a u b
          ha1 hu1 hb1 hwi hwj)

private def quotientRuleSubmoduleEquivTwoSidedQuotient
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S) :
    (MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS))
      ≃ₗ[R] (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span S) :=
  LinearEquiv.ofBijective
    ((ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS)).liftQ
      (TwoSidedIdeal.Quotient.mkₐ R (TwoSidedIdeal.span S)).toLinearMap fun x hx ↦ by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, TwoSidedIdeal.Quotient.coe_mkₐ,
          TwoSidedIdeal.Quotient.eq_zero_iff_mem]
        exact (mem_twoSidedIdeal_span_iff_mem_ruleSubmodule hS).mpr hx)
    (show Function.Bijective _ from ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨a, rfl⟩
      rw [LinearMap.mem_ker, Submodule.liftQ_apply, AlgHom.toLinearMap_apply,
        TwoSidedIdeal.Quotient.coe_mkₐ, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
        mem_twoSidedIdeal_span_iff_mem_ruleSubmodule hS] at hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr hq,
      fun q ↦ by
        rcases TwoSidedIdeal.Quotient.mk_surjective (TwoSidedIdeal.span S) q with ⟨a, rfl⟩
        exact ⟨Submodule.Quotient.mk a, by
          rw [Submodule.liftQ_apply, AlgHom.toLinearMap_apply,
            TwoSidedIdeal.Quotient.coe_mkₐ]⟩⟩)

private lemma quotientRuleSubmoduleEquivTwoSidedQuotient_mk
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S)
    (a : MonoidAlgebra R (FreeMonoid X)) :
    quotientRuleSubmoduleEquivTwoSidedQuotient hS (Submodule.Quotient.mk a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) a := by
  rw [quotientRuleSubmoduleEquivTwoSidedQuotient, LinearEquiv.ofBijective_apply,
    Submodule.liftQ_apply, AlgHom.toLinearMap_apply, TwoSidedIdeal.Quotient.coe_mkₐ]

/-- Unconditional spanning by irreducible-word cosets: for any monic set $S \subseteq
R\langle X \rangle$ under a monomial well-order on `FreeMonoid X`, the cosets
$\{u + \mathrm{Id}(S) \mid u \in \mathrm{Irr}(S)\}$ span $R\langle X \rangle / \mathrm{Id}(S)$ as
an `R`-module. -/
theorem span_shirshovIrreducibles_eq_top (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S) :
    Submodule.span R
        (Set.range fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) = ⊤ := by
  let _ := hord.wellFoundedLT
  have hcompat := isCompatibleSemigroupOrder_shirshov hord hS
  rw [eq_top_iff]
  intro q _
  rcases TwoSidedIdeal.Quotient.mk_surjective (TwoSidedIdeal.span S) q with ⟨a, rfl⟩
  obtain ⟨b, hb_irr, hab⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat a
  have hab_mem : a - b ∈ TwoSidedIdeal.span S :=
    (mem_twoSidedIdeal_span_iff_mem_ruleSubmodule hS).mpr
      (sub_mem_ruleSubmodule_of_reducesTo hab)
  have hb_eq : b = b.coeff.sum single := b.sum_coeff_single.symm
  rw [TwoSidedIdeal.Quotient.eq.mpr hab_mem, ← TwoSidedIdeal.Quotient.coe_mkₐ (R := R),
    hb_eq, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  have hu_irr : u ∈ shirshovIrreducibles S :=
    (isIrreducibleWord_shirshov_iff hS).mp (mem_irreducibleSubmodule_iff.mp hb_irr u hu)
  have hsc : single u (b.coeff u) = b.coeff u • single u (1 : R) := by simp
  rw [hsc, map_smul, TwoSidedIdeal.Quotient.coe_mkₐ]
  exact Submodule.smul_mem _ (b.coeff u) (Submodule.subset_span ⟨⟨u, hu_irr⟩, rfl⟩)

private lemma coeff_eq_and_le_of_reducesTo_of_irreducible (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S) {m : FreeMonoid X}
    (hm : m ∈ shirshovIrreducibles S) {p q : MonoidAlgebra R (FreeMonoid X)}
    (hp_le : ∀ u ∈ p.coeff.support, u ≤ m)
    (hpq : ReducesTo (shirshovRuleWord hS) (shirshovRuleRhs hS) p q) :
    q.coeff m = p.coeff m ∧ ∀ u ∈ q.coeff.support, u ≤ m := by
  have hcompat := isCompatibleSemigroupOrder_shirshov hord hS
  refine hpq.tail_induction ⟨rfl, hp_le⟩ fun x A i C _ ⟨hcoeff, hx_le⟩ ↦ ?_
  by_cases hmem : A * shirshovRuleWord hS i * C ∈ x.coeff.support
  · have hne_m : A * shirshovRuleWord hS i * C ≠ m :=
      (hm i.val i.property (hS i.val i.property).ne_zero A C).symm
    have hlt_m : A * shirshovRuleWord hS i * C < m := lt_of_le_of_ne (hx_le _ hmem) hne_m
    have hrhs_lt : ∀ u ∈ (single A 1 * shirshovRuleRhs hS i * single C 1).coeff.support,
        u < m := fun u hu ↦ (hcompat.lt_of_mem_support_mul_rhs_mul A i C hu).trans hlt_m
    have hrhs_m : (single A (1 : R) * shirshovRuleRhs hS i * single C 1).coeff m = 0 := by
      by_contra hne; exact lt_irrefl m (hrhs_lt m (Finsupp.mem_support_iff.mpr hne))
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [elemReduce_apply, coeff_add, FunLike.coe_add, Pi.add_apply, coeff_erase,
        Finsupp.erase_ne hne_m.symm, coeff_smul_apply, hrhs_m, smul_zero, add_zero, hcoeff]
    · rw [elemReduce_apply, coeff_add] at hu
      rcases Finset.mem_union.mp (Finsupp.support_add hu) with hu₁ | hu₂
      · have hu_ne : (x.erase (A * shirshovRuleWord hS i * C)).coeff u ≠ 0 :=
          Finsupp.mem_support_iff.mp hu₁
        rw [coeff_erase] at hu_ne
        by_cases hEq : u = A * shirshovRuleWord hS i * C
        · simp [hEq] at hu_ne
        · rw [Finsupp.erase_ne hEq] at hu_ne
          exact hx_le u (Finsupp.mem_support_iff.mpr hu_ne)
      · rw [coeff_smul] at hu₂
        exact (hrhs_lt u (Finsupp.support_smul hu₂)).le
  · rwa [elemReduce_eq_self_of_notMem_support hmem]

/-- **Bokut–Shirshov Composition-Diamond Lemma (`List.TFAE` form)**: over any commutative ring `R`,
for a monic subset $S \subseteq R\langle X \rangle$ under a monomial well-order on `FreeMonoid X`,
the following three statements are equivalent:
1. $S$ is a Gröbner–Shirshov basis in $R\langle X \rangle$;
2. every nonzero $f \in \mathrm{Id}(S)$ has leading word $\bar{f} = a \bar{s} b$ for some $s \in S$
   and $a, b \in \mathrm{FreeMonoid}\, X$;
3. the family $(u + \mathrm{Id}(S))_{u \in \mathrm{Irr}(S)}$ is `R`-linearly independent and spans
   $R\langle X \rangle / \mathrm{Id}(S)$. -/
theorem composition_diamond_tfae (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hS : IsMonicSet S) :
    [IsGrobnerShirshovBasis S,
      ∀ f ∈ TwoSidedIdeal.span S, ∀ hf : f ≠ 0,
        ∃ s ∈ S, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid X,
          f.leadingWord hf = a * s.leadingWord hs * b,
      LinearIndependent R (fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) ∧
        Submodule.span R (Set.range fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) = ⊤].TFAE := by
  let _ := hord.wellFoundedLT
  have hcompat := isCompatibleSemigroupOrder_shirshov hord hS
  tfae_have 1 → 2 := by
    intro hGS f hfI hf
    obtain ⟨ho, hi⟩ := (isGrobnerShirshovBasis_iff_trivialModLT hS).mp hGS
    have hcompl := isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT hcompat ho hi
    obtain ⟨b, hb_irr, hfb⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat f
    have hf_rule : f ∈ ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS) :=
      (mem_twoSidedIdeal_span_iff_mem_ruleSubmodule hS).mp hfI
    have hb_rule : b ∈ ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS) := by
      rw [show b = f - (f - b) by abel]
      exact sub_mem hf_rule (sub_mem_ruleSubmodule_of_reducesTo hfb)
    have hb0 : b = 0 := Submodule.disjoint_def.mp hcompl.disjoint b hb_irr hb_rule
    rw [hb0] at hfb
    by_contra hnot
    have hm_irr : f.leadingWord hf ∈ shirshovIrreducibles S :=
      mem_shirshovIrreducibles_iff.mpr fun s hsS hs a b hEq ↦ hnot ⟨s, hsS, hs, a, b, hEq⟩
    have h0_coeff := (coeff_eq_and_le_of_reducesTo_of_irreducible hord hS hm_irr
      (fun _ hu ↦ f.le_leadingWord_of_mem_support hf hu) hfb).1
    simp only [coeff_zero, FunLike.coe_zero, Pi.zero_apply] at h0_coeff
    exact f.leadingCoeff_ne_zero hf h0_coeff.symm
  tfae_have 2 → 3 := by
    intro hlead
    have hdisj : Disjoint (irreducibleSubmodule R (shirshovRuleWord hS))
        (ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS)) := by
      rw [Submodule.disjoint_def]
      intro f hf_irr hf_rule
      by_contra hf
      obtain ⟨s, hsS, hs, a, b, hEq⟩ :=
        hlead f ((mem_twoSidedIdeal_span_iff_mem_ruleSubmodule hS).mpr hf_rule) hf
      exact (isIrreducibleWord_shirshov_iff hS).mp
        (mem_irreducibleSubmodule_iff.mp hf_irr _ (f.leadingWord_mem_support hf)) s hsS hs a b hEq
    obtain ⟨ho, hi⟩ :=
      (resolvable_iff_trivialModLT hcompat).mp
        (resolvable_of_disjoint_irreducibleSubmodule_ruleSubmodule hcompat hdisj)
    have hcompl := isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT hcompat ho hi
    let B := ((basisQuotientRuleSubmodule hcompl).reindex
      (Equiv.subtypeEquivRight fun _ ↦ isIrreducibleWord_shirshov_iff hS)).map
      (quotientRuleSubmoduleEquivTwoSidedQuotient hS)
    have hB : (B : shirshovIrreducibles S → _) = fun u : shirshovIrreducibles S ↦
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1) := by
      ext u; simp [B, quotientRuleSubmoduleEquivTwoSidedQuotient_mk]
    rw [← hB]
    exact ⟨B.linearIndependent, B.span_eq⟩
  tfae_have 3 → 1 := by
    rintro ⟨hli, _⟩
    have hdisj : Disjoint (irreducibleSubmodule R (shirshovRuleWord hS))
        (ruleSubmodule R (shirshovRuleWord hS) (shirshovRuleRhs hS)) := by
      rw [Submodule.disjoint_def]
      intro f hf_irr hf_rule
      have hfI : f ∈ TwoSidedIdeal.span S :=
        (mem_twoSidedIdeal_span_iff_mem_ruleSubmodule hS).mpr hf_rule
      let eSub := Equiv.subtypeEquivRight fun (u : FreeMonoid X) ↦
        isIrreducibleWord_shirshov_iff hS (u := u)
      let c : shirshovIrreducibles S →₀ R :=
        ((basisIrreducibleSubmodule R (shirshovRuleWord hS)).repr ⟨f, hf_irr⟩).equivMapDomain eSub
      have hcomb : Finsupp.linearCombination R
          (fun u : shirshovIrreducibles S ↦
            TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) c = 0 := by
        rw [Finsupp.linearCombination_apply]
        have hf_sum : f = c.sum fun u r ↦ r • single u.val 1 := by
          have hval := congr_arg Subtype.val
            ((basisIrreducibleSubmodule R (shirshovRuleWord hS)).linearCombination_repr ⟨f, hf_irr⟩)
          rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hval
          simp only [SetLike.val_smul, coe_basisIrreducibleSubmodule_apply] at hval
          rw [Finsupp.sum_equivMapDomain, Finsupp.sum]; exact hval.symm
        have hmk0 : TwoSidedIdeal.Quotient.mkₐ R (TwoSidedIdeal.span S) f = 0 := by
          rw [TwoSidedIdeal.Quotient.coe_mkₐ, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hfI
        rw [hf_sum, Finsupp.sum, map_sum] at hmk0
        simpa only [Finsupp.sum, map_smul, TwoSidedIdeal.Quotient.coe_mkₐ] using hmk0
      have hc0 : c = 0 := hli (by rw [hcomb, map_zero])
      have hrepr0 : (basisIrreducibleSubmodule R (shirshovRuleWord hS)).repr ⟨f, hf_irr⟩ = 0 := by
        ext v; have hv := DFunLike.congr_fun hc0 (eSub v)
        rwa [Finsupp.equivMapDomain_apply, FunLike.coe_zero, Pi.zero_apply] at hv
      exact congr_arg Subtype.val
        ((basisIrreducibleSubmodule R (shirshovRuleWord hS)).repr.map_eq_zero_iff.mp hrepr0)
    exact (isGrobnerShirshovBasis_iff_trivialModLT hS).mpr
      ((resolvable_iff_trivialModLT hcompat).mp
        (resolvable_of_disjoint_irreducibleSubmodule_ruleSubmodule hcompat hdisj))
  tfae_finish

/-- Specialization of the **Bokut–Shirshov Composition-Diamond Lemma** (`composition_diamond_tfae`)
to free associative algebras $\mathbf{k}\langle X \rangle$ over a field $\mathbf{k}$. -/
theorem composition_diamond_field_tfae {k : Type*} [Field k] (hord : FreeMonoid.IsMonomialOrder X)
    {S : Set (MonoidAlgebra k (FreeMonoid X))} (hS : IsMonicSet S) :
    [IsGrobnerShirshovBasis S,
      ∀ f ∈ TwoSidedIdeal.span S, ∀ hf : f ≠ 0,
        ∃ s ∈ S, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid X,
          f.leadingWord hf = a * s.leadingWord hs * b,
      LinearIndependent k (fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) ∧
        Submodule.span k (Set.range fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) = ⊤].TFAE :=
  composition_diamond_tfae hord hS

/-- Pairwise equivalence `(1) ↔ (2)` in the Composition-Diamond Lemma. -/
theorem isGrobnerShirshovBasis_iff_forall_leadingWord_mem_span
    (hord : FreeMonoid.IsMonomialOrder X) {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) :
    IsGrobnerShirshovBasis S ↔ ∀ f ∈ TwoSidedIdeal.span S, ∀ hf : f ≠ 0,
      ∃ s ∈ S, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid X,
        f.leadingWord hf = a * s.leadingWord hs * b := (composition_diamond_tfae hord hS).out 1 2

/-- Pairwise equivalence `(1) ↔ (3)` in the Composition-Diamond Lemma. -/
theorem isGrobnerShirshovBasis_iff_linearIndependent_and_span_shirshovIrreducibles
    (hord : FreeMonoid.IsMonomialOrder X) {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) :
    IsGrobnerShirshovBasis S ↔
      LinearIndependent R (fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) ∧
        Submodule.span R (Set.range fun u : shirshovIrreducibles S ↦
          TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) = ⊤ :=
  (composition_diamond_tfae hord hS).out 1 3

/-- `IsGrobnerShirshovBasis S` is equivalent to `R`-linear independence of
$(u + \mathrm{Id}(S))_{u \in \mathrm{Irr}(S)}$ alone. -/
theorem isGrobnerShirshovBasis_iff_linearIndependent_shirshovIrreducibles
    (hord : FreeMonoid.IsMonomialOrder X) {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) :
    IsGrobnerShirshovBasis S ↔ LinearIndependent R (fun u : shirshovIrreducibles S ↦
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) := by
  rw [isGrobnerShirshovBasis_iff_linearIndependent_and_span_shirshovIrreducibles hord hS]
  exact ⟨And.left, fun hli ↦ ⟨hli, span_shirshovIrreducibles_eq_top hord hS⟩⟩

/-- Standalone linear-independence criterion for a monic set `S` to be a Gröbner–Shirshov basis. -/
theorem isGrobnerShirshovBasis_of_linearIndependent_shirshovIrreducibles
    (hord : FreeMonoid.IsMonomialOrder X) {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hS : IsMonicSet S) (hli : LinearIndependent R (fun u : shirshovIrreducibles S ↦
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1))) :
    IsGrobnerShirshovBasis S :=
  (isGrobnerShirshovBasis_iff_linearIndependent_shirshovIrreducibles hord hS).mpr hli

/-- Canonical free `R`-module basis of `MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span S`
indexed by `shirshovIrreducibles S` for any Gröbner–Shirshov basis `S`. -/
def IsGrobnerShirshovBasis.basisQuotient {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hGS : IsGrobnerShirshovBasis S) (hord : FreeMonoid.IsMonomialOrder X) :
    Module.Basis (shirshovIrreducibles S) R
      (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span S) := by
  let _ := hord.wellFoundedLT
  have hS := hGS.isMonicSet
  obtain ⟨ho, hi⟩ := (isGrobnerShirshovBasis_iff_trivialModLT hS).mp hGS
  have hcompl := isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT
    (isCompatibleSemigroupOrder_shirshov hord hS) ho hi
  exact ((basisQuotientRuleSubmodule hcompl).reindex
    (Equiv.subtypeEquivRight fun _ ↦ isIrreducibleWord_shirshov_iff hS)).map
    (quotientRuleSubmoduleEquivTwoSidedQuotient hS)

@[simp, grind =] lemma IsGrobnerShirshovBasis.basisQuotient_apply
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) (u : shirshovIrreducibles S) :
    hGS.basisQuotient hord u =
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1) := by
  simp [IsGrobnerShirshovBasis.basisQuotient, quotientRuleSubmoduleEquivTwoSidedQuotient_mk]

/-- Over a nontrivial commutative ring `R`, distinct `S`-irreducible words project to distinct
cosets in `MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span S` for any Gröbner–Shirshov basis. -/
theorem IsGrobnerShirshovBasis.injective_quotientMk_shirshovIrreducibles [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) :
    Function.Injective (fun u : shirshovIrreducibles S ↦
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) := by
  have heq : (fun u : shirshovIrreducibles S ↦
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1)) =
      ⇑(hGS.basisQuotient hord) := by ext u; exact (hGS.basisQuotient_apply hord u).symm
  rw [heq]; exact (hGS.basisQuotient hord).injective

end CompositionDiamond

section PresentedMonoid

section AlgEquiv

variable {X : Type*}

/-- The set of binomials $\{u - v \mid \mathrm{rels}\, u\, v\} \subseteq R\langle X \rangle$
presenting the semigroup algebra of `PresentedMonoid rels`. -/
def presentedMonoidRelSet (R : Type*) [CommRing R] (rels : FreeMonoid X → FreeMonoid X → Prop) :
    Set (MonoidAlgebra R (FreeMonoid X)) :=
  {p | ∃ u v : FreeMonoid X, rels u v ∧ p = single u 1 - single v 1}

lemma presentedMonoidRelSet_def (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) : presentedMonoidRelSet R rels =
      {p | ∃ u v : FreeMonoid X, rels u v ∧ p = single u 1 - single v 1} := by rfl

@[simp, grind =] lemma mem_presentedMonoidRelSet_iff {R : Type*} [CommRing R]
    {rels : FreeMonoid X → FreeMonoid X → Prop} {p : MonoidAlgebra R (FreeMonoid X)} :
    p ∈ presentedMonoidRelSet R rels ↔
      ∃ u v : FreeMonoid X, rels u v ∧ p = single u 1 - single v 1 := by rfl

lemma single_sub_single_mem_presentedMonoidRelSet (R : Type*) [CommRing R]
    {rels : FreeMonoid X → FreeMonoid X → Prop} {u v : FreeMonoid X} (h : rels u v) :
    single u 1 - single v 1 ∈ presentedMonoidRelSet R rels := ⟨u, v, h, rfl⟩

private def freeMonoidToPresentedQuotient (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) :
    FreeMonoid X →*
      (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :=
  (TwoSidedIdeal.Quotient.mkₐ R (TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :
    MonoidAlgebra R (FreeMonoid X) →* _).comp (of R (FreeMonoid X))

private lemma freeMonoidToPresentedQuotient_apply (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (u : FreeMonoid X) :
    freeMonoidToPresentedQuotient R rels u = TwoSidedIdeal.Quotient.mk
      (TwoSidedIdeal.span (presentedMonoidRelSet R rels)) (single u 1) := by
  change TwoSidedIdeal.Quotient.mkₐ R (TwoSidedIdeal.span (presentedMonoidRelSet R rels))
    (of R (FreeMonoid X) u) = _; rw [of_apply, TwoSidedIdeal.Quotient.coe_mkₐ]

private lemma freeMonoid_lift_eq_toPresentedQuotient (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (u : FreeMonoid X) :
    FreeMonoid.lift (fun x : X ↦ TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.span (presentedMonoidRelSet R rels)) (single (FreeMonoid.of x) 1)) u =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (presentedMonoidRelSet R rels))
        (single u 1) := by
  have hhom := FreeMonoid.hom_eq (g := freeMonoidToPresentedQuotient R rels) fun x ↦ by
    rw [FreeMonoid.lift_eval_of, freeMonoidToPresentedQuotient_apply]
  rw [DFunLike.congr_fun hhom u, freeMonoidToPresentedQuotient_apply]

private def presentedMonoidToQuotientMonoidHom (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) :
    PresentedMonoid rels →*
      (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :=
  PresentedMonoid.lift
    (fun x : X ↦ TwoSidedIdeal.Quotient.mk
      (TwoSidedIdeal.span (presentedMonoidRelSet R rels)) (single (FreeMonoid.of x) 1))
    fun u v hrel ↦ by
      rw [freeMonoid_lift_eq_toPresentedQuotient, freeMonoid_lift_eq_toPresentedQuotient]
      exact TwoSidedIdeal.Quotient.eq.mpr
        (TwoSidedIdeal.subset_span (single_sub_single_mem_presentedMonoidRelSet R hrel))

private lemma presentedMonoidToQuotientMonoidHom_mk (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (u : FreeMonoid X) :
    presentedMonoidToQuotientMonoidHom R rels (PresentedMonoid.mk rels u) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (presentedMonoidRelSet R rels))
        (single u 1) := by
  have hhom : (presentedMonoidToQuotientMonoidHom R rels).comp (PresentedMonoid.mk rels) =
      freeMonoidToPresentedQuotient R rels := FreeMonoid.hom_eq fun x ↦ by
    change presentedMonoidToQuotientMonoidHom R rels (PresentedMonoid.of rels x) = _
    rw [presentedMonoidToQuotientMonoidHom, PresentedMonoid.lift_of,
      freeMonoidToPresentedQuotient_apply]
  rw [← MonoidHom.comp_apply, DFunLike.congr_fun hhom u, freeMonoidToPresentedQuotient_apply]

private def presentedMonoidToQuotientAlgHom (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) :
    MonoidAlgebra R (PresentedMonoid rels) →ₐ[R]
      (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :=
  lift R _ (PresentedMonoid rels) (presentedMonoidToQuotientMonoidHom R rels)

private def quotientToPresentedMonoidAlgHom (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) :
    (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span (presentedMonoidRelSet R rels)) →ₐ[R]
      MonoidAlgebra R (PresentedMonoid rels) :=
  let π := mapDomainAlgHom R R (PresentedMonoid.mk rels)
  Ideal.Quotient.liftₐ (TwoSidedIdeal.span (presentedMonoidRelSet R rels)).asIdeal π fun p hp ↦ by
    rw [TwoSidedIdeal.mem_asIdeal] at hp
    refine TwoSidedIdeal.span_induction (p := fun x _ ↦ π x = 0) (fun x hx ↦ ?_) (map_zero π)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ hx ↦ by rw [map_neg, hx, neg_zero])
      (fun a _ _ hx ↦ by rw [map_mul, hx, mul_zero])
      (fun b _ _ hx ↦ by rw [map_mul, hx, zero_mul]) hp
    rcases hx with ⟨u, v, hrel, rfl⟩
    rw [map_sub, mapDomainAlgHom_apply, mapDomainAlgHom_apply, mapDomain_single, mapDomain_single,
      PresentedMonoid.mk_eq_mk_of_rel hrel, sub_self]

private lemma quotientToPresentedMonoidAlgHom_mk (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (a : MonoidAlgebra R (FreeMonoid X)) :
    quotientToPresentedMonoidAlgHom R rels
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (presentedMonoidRelSet R rels)) a) =
      mapDomain (PresentedMonoid.mk rels) a := by
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]; rfl

/-- Canonical `R`-algebra isomorphism $R[\langle X \mid \mathcal{R} \rangle] \simeq_R
R\langle X \rangle / \mathrm{Id}(S_{\mathcal{R}})$ between the semigroup algebra of
`PresentedMonoid rels` and the quotient of `MonoidAlgebra R (FreeMonoid X)` by
`TwoSidedIdeal.span (presentedMonoidRelSet R rels)`. -/
def monoidAlgebraPresentedMonoidAlgEquiv (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) :
    MonoidAlgebra R (PresentedMonoid rels) ≃ₐ[R]
      (MonoidAlgebra R (FreeMonoid X) ⧸ TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :=
  AlgEquiv.ofAlgHom (presentedMonoidToQuotientAlgHom R rels)
    (quotientToPresentedMonoidAlgHom R rels)
    (by
      apply AlgHom.ext
      refine TwoSidedIdeal.Quotient.forall.mpr fun a ↦ ?_
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y ihx ihy =>
        rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := R), map_add, map_add, map_add,
          TwoSidedIdeal.Quotient.coe_mkₐ]
        exact congr_arg₂ (· + ·) ihx ihy
      | single u c =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, quotientToPresentedMonoidAlgHom_mk,
          mapDomain_single, presentedMonoidToQuotientAlgHom, lift_single,
          presentedMonoidToQuotientMonoidHom_mk]
        rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := R), ← map_smul, smul_single', mul_one,
          TwoSidedIdeal.Quotient.coe_mkₐ])
    (by
      apply algHom_ext
      · intro g
        induction g using PresentedMonoid.inductionOn with
        | _ u =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, presentedMonoidToQuotientAlgHom,
            lift_single, one_smul, presentedMonoidToQuotientMonoidHom_mk,
            quotientToPresentedMonoidAlgHom_mk, mapDomain_single]
      · ext)

@[simp, grind =]
lemma monoidAlgebraPresentedMonoidAlgEquiv_single (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (u : FreeMonoid X) (c : R) :
    monoidAlgebraPresentedMonoidAlgEquiv R rels (single (PresentedMonoid.mk rels u) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (presentedMonoidRelSet R rels))
        (single u c) := by
  change lift R _ (PresentedMonoid rels) (presentedMonoidToQuotientMonoidHom R rels)
    (single (PresentedMonoid.mk rels u) c) = _
  rw [lift_single, presentedMonoidToQuotientMonoidHom_mk,
    ← TwoSidedIdeal.Quotient.coe_mkₐ (R := R), ← map_smul, smul_single', mul_one,
    TwoSidedIdeal.Quotient.coe_mkₐ]

@[simp, grind =]
lemma monoidAlgebraPresentedMonoidAlgEquiv_symm_mk (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (a : MonoidAlgebra R (FreeMonoid X)) :
    (monoidAlgebraPresentedMonoidAlgEquiv R rels).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (presentedMonoidRelSet R rels)) a) =
      mapDomain (PresentedMonoid.mk rels) a :=
  quotientToPresentedMonoidAlgHom_mk R rels a

lemma monoidAlgebraPresentedMonoidAlgEquiv_symm_mk_single (R : Type*) [CommRing R]
    (rels : FreeMonoid X → FreeMonoid X → Prop) (u : FreeMonoid X) (c : R) :
    (monoidAlgebraPresentedMonoidAlgEquiv R rels).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (presentedMonoidRelSet R rels))
          (single u c)) =
      single (PresentedMonoid.mk rels u) c := by simp

end AlgEquiv

section NormalForm

variable {R X : Type*} [CommRing R] [LinearOrder (FreeMonoid X)]

private def twoSidedQuotLinearEquivOfEq {I J : TwoSidedIdeal (MonoidAlgebra R (FreeMonoid X))}
    (h : I = J) :
    (MonoidAlgebra R (FreeMonoid X) ⧸ I) ≃ₗ[R] (MonoidAlgebra R (FreeMonoid X) ⧸ J) where
  __ := TwoSidedIdeal.quotEquivOfEq h
  map_smul' r := TwoSidedIdeal.Quotient.forall.mpr fun a ↦ by
    change TwoSidedIdeal.quotEquivOfEq h (r • TwoSidedIdeal.Quotient.mk I a) =
      r • TwoSidedIdeal.quotEquivOfEq h (TwoSidedIdeal.Quotient.mk I a)
    rw [TwoSidedIdeal.quotEquivOfEq_mk, ← TwoSidedIdeal.Quotient.coe_mkₐ (R := R), ← map_smul,
      TwoSidedIdeal.Quotient.coe_mkₐ, TwoSidedIdeal.quotEquivOfEq_mk,
      ← TwoSidedIdeal.Quotient.coe_mkₐ (R := R), map_smul, TwoSidedIdeal.Quotient.coe_mkₐ]

/-- Given a Gröbner–Shirshov basis `S` generating the same two-sided ideal as
`presentedMonoidRelSet R rels`, the projected words `single (PresentedMonoid.mk rels u.1) 1`
($u \in \mathrm{Irr}(S)$) form a free `R`-module basis of `MonoidAlgebra R (PresentedMonoid rels)`.
-/
def IsGrobnerShirshovBasis.basisMonoidAlgebra {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hGS : IsGrobnerShirshovBasis S) (hord : FreeMonoid.IsMonomialOrder X)
    {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :
    Module.Basis (shirshovIrreducibles S) R (MonoidAlgebra R (PresentedMonoid rels)) :=
  ((hGS.basisQuotient hord).map (twoSidedQuotLinearEquivOfEq hspan)).map
    (monoidAlgebraPresentedMonoidAlgEquiv R rels).symm.toLinearEquiv

@[simp, grind =]
lemma IsGrobnerShirshovBasis.basisMonoidAlgebra_apply {S : Set (MonoidAlgebra R (FreeMonoid X))}
    (hGS : IsGrobnerShirshovBasis S) (hord : FreeMonoid.IsMonomialOrder X)
    {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels))
    (u : shirshovIrreducibles S) :
    hGS.basisMonoidAlgebra hord hspan u = single (PresentedMonoid.mk rels u.val) 1 := by
  simp only [IsGrobnerShirshovBasis.basisMonoidAlgebra, Module.Basis.map_apply,
    hGS.basisQuotient_apply]
  change (monoidAlgebraPresentedMonoidAlgEquiv R rels).symm
    (TwoSidedIdeal.quotEquivOfEq hspan
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span S) (single u.val 1))) = _
  rw [TwoSidedIdeal.quotEquivOfEq_mk, monoidAlgebraPresentedMonoidAlgEquiv_symm_mk_single]

/-- **Presented Monoid Normal-Form Bijection**: over any nontrivial commutative ring `R`, if `S` is
a Gröbner–Shirshov basis with `TwoSidedIdeal.span S =
TwoSidedIdeal.span (presentedMonoidRelSet R rels)`, then `u ↦ PresentedMonoid.mk rels u.1` maps
`shirshovIrreducibles S` bijectively onto `PresentedMonoid rels`. -/
theorem IsGrobnerShirshovBasis.bijective_presentedMonoidMk [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :
    Function.Bijective (fun u : shirshovIrreducibles S ↦ PresentedMonoid.mk rels u.val) := by
  let B := hGS.basisMonoidAlgebra hord hspan
  refine ⟨fun u v huv ↦ ?_, fun g ↦ ?_⟩
  · apply B.injective; simp only [B, hGS.basisMonoidAlgebra_apply, huv]
  · set x : MonoidAlgebra R (PresentedMonoid rels) := single g 1
    have hrepr := B.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    have hcoeff := congr_arg
      (fun p : MonoidAlgebra R (PresentedMonoid rels) ↦ p.coeff g) hrepr
    rw [coeff_sum, FunLike.coe_sum, Finset.sum_apply] at hcoeff
    classical
    have hx_g : x.coeff g = 1 := by simp [x]
    rw [hx_g] at hcoeff
    by_contra! hnone
    have hzero : (∑ u ∈ (B.repr x).support, (B.repr x u • B u).coeff g) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [show B u = single (PresentedMonoid.mk rels u.val) 1 from
          hGS.basisMonoidAlgebra_apply hord hspan u, smul_single', mul_one]
        simp [hnone u]
    rw [hzero] at hcoeff; exact one_ne_zero hcoeff.symm

/-- Canonical equivalence `shirshovIrreducibles S ≃ PresentedMonoid rels` induced by a
Gröbner–Shirshov basis `S` of `presentedMonoidRelSet R rels` over a nontrivial commutative ring. -/
def IsGrobnerShirshovBasis.equivPresentedMonoid [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels)) :
    shirshovIrreducibles S ≃ PresentedMonoid rels :=
  Equiv.ofBijective (fun u ↦ PresentedMonoid.mk rels u.val)
    (hGS.bijective_presentedMonoidMk hord hspan)

@[simp, grind =] lemma IsGrobnerShirshovBasis.equivPresentedMonoid_apply [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels))
    (u : shirshovIrreducibles S) :
    hGS.equivPresentedMonoid hord hspan u = PresentedMonoid.mk rels u.val := by
  simp [IsGrobnerShirshovBasis.equivPresentedMonoid]

@[simp] lemma IsGrobnerShirshovBasis.presentedMonoidMk_equivPresentedMonoid_symm [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels))
    (g : PresentedMonoid rels) :
    PresentedMonoid.mk rels ((hGS.equivPresentedMonoid hord hspan).symm g).val = g := by
  rw [← hGS.equivPresentedMonoid_apply hord hspan]
  exact (hGS.equivPresentedMonoid hord hspan).apply_symm_apply g

@[simp] lemma IsGrobnerShirshovBasis.equivPresentedMonoid_symm_mk [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels))
    (u : shirshovIrreducibles S) :
    (hGS.equivPresentedMonoid hord hspan).symm (PresentedMonoid.mk rels u.val) = u := by
  rw [← hGS.equivPresentedMonoid_apply hord hspan]
  exact (hGS.equivPresentedMonoid hord hspan).symm_apply_apply u

/-- Every element `g : PresentedMonoid rels` has a unique canonical representative word in
`shirshovIrreducibles S`. -/
theorem IsGrobnerShirshovBasis.existsUnique_shirshovIrreducibles_mk [Nontrivial R]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} (hGS : IsGrobnerShirshovBasis S)
    (hord : FreeMonoid.IsMonomialOrder X) {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hspan : TwoSidedIdeal.span S = TwoSidedIdeal.span (presentedMonoidRelSet R rels))
    (g : PresentedMonoid rels) :
    ∃! u : FreeMonoid X, u ∈ shirshovIrreducibles S ∧ PresentedMonoid.mk rels u = g := by
  let e := hGS.equivPresentedMonoid hord hspan
  refine ⟨(e.symm g).val,
    ⟨(e.symm g).property, hGS.presentedMonoidMk_equivPresentedMonoid_symm hord hspan g⟩,
    fun u ⟨hu, h⟩ ↦ ?_⟩
  subst h; exact congr_arg Subtype.val (hGS.equivPresentedMonoid_symm_mk hord hspan ⟨u, hu⟩).symm

end NormalForm
end PresentedMonoid

section Witnesses

open scoped FreeMonoid.DegLex

/-- Positive witness: `∅` is a Gröbner–Shirshov basis over any commutative ring and linear order. -/
@[simp] theorem isGrobnerShirshovBasis_empty {R X : Type*} [CommRing R]
    [LinearOrder (FreeMonoid X)] :
    IsGrobnerShirshovBasis (∅ : Set (MonoidAlgebra R (FreeMonoid X))) :=
  ⟨isMonicSet_empty, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

@[simp] lemma shirshovIrreducibles_empty {R X : Type*} [CommRing R] [LinearOrder (FreeMonoid X)] :
    shirshovIrreducibles (∅ : Set (MonoidAlgebra R (FreeMonoid X))) = Set.univ := by ext; simp

/-- Defining relation $y x = x y$ presenting the 2-generator free commutative monoid on `Bool`. -/
def commSwapRel (u v : FreeMonoid Bool) : Prop :=
  u = FreeMonoid.of true * FreeMonoid.of false ∧ v = FreeMonoid.of false * FreeMonoid.of true

lemma commSwapRel_def (u v : FreeMonoid Bool) :
    commSwapRel u v = (u = FreeMonoid.of true * FreeMonoid.of false ∧
      v = FreeMonoid.of false * FreeMonoid.of true) := by rfl

/-- Positive non-empty witness: over any nontrivial commutative ring `R`,
`presentedMonoidRelSet R commSwapRel = {y x - x y}` is a Gröbner–Shirshov basis under
`FreeMonoid.DegLex Bool`. -/
theorem isGrobnerShirshovBasis_commSwapRelSet (R : Type*) [CommRing R] [Nontrivial R] :
    IsGrobnerShirshovBasis (presentedMonoidRelSet R commSwapRel) := by
  set yx : FreeMonoid Bool := FreeMonoid.of true * FreeMonoid.of false
  set xy : FreeMonoid Bool := FreeMonoid.of false * FreeMonoid.of true
  have hlt : xy < yx :=
    FreeMonoid.DegLex.freeMonoid_lt_iff.mpr (Or.inr ⟨rfl, List.Lex.rel Bool.false_lt_true⟩)
  have hp_singleton : presentedMonoidRelSet R commSwapRel = {single yx 1 - single xy 1} := by
    ext p; simp [commSwapRel, yx, xy]
  rw [hp_singleton, isGrobnerShirshovBasis_iff]
  refine ⟨fun s hs ↦ (Set.mem_singleton_iff.mp hs) ▸ isMonicPoly_single_sub_of_lt hlt,
    fun f hfS hf g hgS hg w a b hw₁ hw₂ hlen ↦ ?_,
    fun f hfS hf g hgS hg w a b hw₁ hw₂ ↦ ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp hfS; obtain rfl := Set.mem_singleton_iff.mp hgS
    rw [leadingWord_single_sub_single_of_lt hlt hf] at hw₁ hw₂ hlen
    have hyx_len : yx.toList.length = 2 := rfl
    have ha_lt : a.toList.length < 2 := by
      have h₂ := congr_arg (fun u : FreeMonoid Bool ↦ u.toList.length) hw₂
      simp only [FreeMonoid.toList_mul, List.length_append, hyx_len] at h₂ hlen; omega
    match ha_eq : a.toList with
    | [] =>
      obtain rfl : a = 1 := FreeMonoid.ext ha_eq
      obtain rfl : b = 1 := mul_left_cancel (a := yx) (by simpa using hw₁.symm.trans hw₂)
      simp [IsTrivialMod, intersectionComp_def, ← one_def]
    | [c] =>
      have h12 := congr_arg FreeMonoid.toList (hw₂.symm.trans hw₁)
      simp only [FreeMonoid.toList_mul, ha_eq, yx, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq] at h12
      exact False.elim (Bool.false_ne_true h12.2.1.symm)
    | _ :: _ :: _ => rw [ha_eq] at ha_lt; simp at ha_lt
  · obtain rfl := Set.mem_singleton_iff.mp hfS; obtain rfl := Set.mem_singleton_iff.mp hgS
    rw [leadingWord_single_sub_single_of_lt hlt hf] at hw₁ hw₂
    have hlen := congr_arg (fun u : FreeMonoid Bool ↦ u.toList.length) (hw₁.symm.trans hw₂)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    simp [IsTrivialMod, inclusionComp_def, ← one_def]

/-- Two-element monic polynomial set $\{x^3,\; x^2 - 1\}$ on `FreeMonoid Unit`, used as a negative
benchmark for `MonoidAlgebra.IsGrobnerShirshovBasis`. -/
def nonShirshovSet (R : Type*) [CommRing R] : Set (MonoidAlgebra R (FreeMonoid Unit)) :=
  {single (FreeMonoid.of () ^ 3) 1, single (FreeMonoid.of () ^ 2) 1 - 1}

lemma nonShirshovSet_def (R : Type*) [CommRing R] : nonShirshovSet R =
    {single (FreeMonoid.of () ^ 3) 1, single (FreeMonoid.of () ^ 2) 1 - 1} := by rfl

/-- Over any nontrivial commutative ring `R`, `nonShirshovSet R = {x^3, x^2 - 1}` is monic under
`FreeMonoid.DegLex Unit`. -/
theorem isMonicSet_nonShirshovSet (R : Type*) [CommRing R] [Nontrivial R] :
    IsMonicSet (nonShirshovSet R) := by
  rintro s (rfl | rfl)
  · exact isMonicPoly_single_one _
  · rw [one_def]; exact isMonicPoly_single_sub_of_lt
      (FreeMonoid.DegLex.freeMonoid_lt_iff.mpr (Or.inl (by decide)))

/-- Negative witness: over any nontrivial commutative ring `R`, `{x^3, x^2 - 1}` fails
`IsGrobnerShirshovBasis` under `FreeMonoid.DegLex Unit`. -/
theorem not_isGrobnerShirshovBasis_nonShirshovSet (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsGrobnerShirshovBasis (nonShirshovSet R) := by
  intro hGS
  have hlead := (isGrobnerShirshovBasis_iff_forall_leadingWord_mem_span
    (FreeMonoid.DegLex.isMonomialOrder Unit) (isMonicSet_nonShirshovSet R)).mp hGS
  set x : FreeMonoid Unit := FreeMonoid.of ()
  have hx_mem : single x (1 : R) ∈ TwoSidedIdeal.span (nonShirshovSet R) := by
    have h₁ : single (x ^ 3) (1 : R) ∈ TwoSidedIdeal.span (nonShirshovSet R) :=
      TwoSidedIdeal.subset_span (Or.inl rfl)
    have h₂ : single (x ^ 2) (1 : R) - 1 ∈ TwoSidedIdeal.span (nonShirshovSet R) :=
      TwoSidedIdeal.subset_span (Or.inr rfl)
    have hsub := TwoSidedIdeal.sub_mem _ h₁ (TwoSidedIdeal.mul_mem_left _ (single x 1) _ h₂)
    have hid : single (x ^ 3) (1 : R) - single x 1 * (single (x ^ 2) 1 - 1) = single x 1 := by
      have hx3 : single (x ^ 3) (1 : R) = single x 1 * single (x ^ 2) 1 := by
        rw [single_mul_single, one_mul, ← pow_succ']
      rw [hx3, mul_sub, mul_one]; abel
    rwa [hid] at hsub
  have hx_ne : single x (1 : R) ≠ 0 := single_ne_zero.mpr one_ne_zero
  obtain ⟨s, hsS, hs, a, b, hEq⟩ := hlead (single x 1) hx_mem hx_ne
  rw [leadingWord_single x hx_ne] at hEq
  have hlen := congr_arg (fun u : FreeMonoid Unit ↦ u.toList.length) hEq
  have hx1 : x.toList.length = 1 := rfl
  rcases hsS with rfl | rfl
  · rw [leadingWord_single _ hs] at hlen
    have h3 : (FreeMonoid.of () ^ 3).toList.length = 3 := rfl
    simp only [FreeMonoid.toList_mul, List.length_append, h3] at hlen; omega
  · have hlt : (1 : FreeMonoid Unit) < FreeMonoid.of () ^ 2 :=
      FreeMonoid.DegLex.freeMonoid_lt_iff.mpr (Or.inl (by decide))
    have hl : (single (FreeMonoid.of () ^ 2) (1 : R) - 1).leadingWord hs =
        FreeMonoid.of () ^ 2 := by
      simpa only [one_def] using leadingWord_single_sub_single_of_lt (R := R) hlt hs
    rw [hl] at hlen
    have h2 : (FreeMonoid.of () ^ 2).toList.length = 2 := rfl
    simp only [FreeMonoid.toList_mul, List.length_append, h2] at hlen; omega

end Witnesses
end MonoidAlgebra
end

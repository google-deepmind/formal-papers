/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import PaperLib.Order.MobiusInversion.Inversion

/-!
# Möbius Algebras and Orthogonal-Idempotent Decompositions of Lowly Finite Posets

Solomon's Möbius algebra $\mathrm{M\ddot{o}b}_R(P)$ and the Solomon–Greene orthogonal-idempotent
decomposition over `[CommRing R] [PartialOrder P] [LocallyFiniteOrderBot P]`, without requiring
`OrderBot P`, `OrderTop P`, `Fintype P`, or `[DecidableEq P]` in public types or signatures:
- **Lowly finite bridges**: `PaperLib.Order.locallyFiniteOrderOfBot`,
  `PaperLib.Order.commonLowerFinset`, `PaperLib.Order.moebius` (`PaperLib.Order.moebius_eq_mu`),
  subposet inheritance, and `[OrderTop]` finiteness.
- **Orthogonal-idempotent algebra (`PaperLib.Order.OrthogonalIdemAlgebra`)**: `alpha R a`
  (`alphaBasis`), `lowerSum R a`, multiplication, Möbius inversion, and `lowerSumBasis`.
- **Möbius algebra (`PaperLib.Order.MoebiusAlgebra`)**: `of R a` (`stdBasis`), `idem R a`,
  `of_eq_sum_Iic_idem`, `of_mul_of`, `solomonGreeneEquiv`, `idemBasis`,
  `restrictSubposet`, `embedSubposetLinear`, and `meetSemigroupEquiv`.

## Main definitions

- `PaperLib.Order.locallyFiniteOrderOfBot`, `PaperLib.Order.commonLowerFinset`,
  `PaperLib.Order.moebius`, `PaperLib.Order.OrthogonalIdemAlgebra`,
  `PaperLib.Order.OrthogonalIdemAlgebra.alpha`, `PaperLib.Order.OrthogonalIdemAlgebra.alphaBasis`,
  `PaperLib.Order.OrthogonalIdemAlgebra.lowerSum`,
  `PaperLib.Order.OrthogonalIdemAlgebra.lowerSumBasis`.
- `PaperLib.Order.MoebiusAlgebra`, `PaperLib.Order.MoebiusAlgebra.of`,
  `PaperLib.Order.MoebiusAlgebra.stdBasis`, `PaperLib.Order.MoebiusAlgebra.idem`,
  `PaperLib.Order.MoebiusAlgebra.solomonGreeneEquiv`,
  `PaperLib.Order.MoebiusAlgebra.idemBasis`,
  `PaperLib.Order.MoebiusAlgebra.restrictSubposet`,
  `PaperLib.Order.MoebiusAlgebra.embedSubposetLinear`,
  `PaperLib.Order.MeetSemigroupAlgebra`,
  `PaperLib.Order.MoebiusAlgebra.meetSemigroupEquiv`.

## Main results

- `PaperLib.Order.finite_of_locallyFiniteOrderBot_of_orderTop`,
  `PaperLib.Order.moebius_eq_mu`, `PaperLib.Order.moebius_orderIso`,
  `PaperLib.Order.moebius_inversion_Iic_iff`.
- `PaperLib.Order.OrthogonalIdemAlgebra.lowerSum_mul_lowerSum`,
  `PaperLib.Order.OrthogonalIdemAlgebra.alpha_eq_sum_Iic_lowerSum`.
- `PaperLib.Order.MoebiusAlgebra.of_eq_sum_Iic_idem`,
  `PaperLib.Order.MoebiusAlgebra.of_mul_of`,
  `PaperLib.Order.MoebiusAlgebra.idem_mul_self`,
  `PaperLib.Order.MoebiusAlgebra.idem_mul_of_ne`,
  `PaperLib.Order.MoebiusAlgebra.restrictSubposet_embedSubposetLinear`,
  `PaperLib.Order.MoebiusAlgebra.restrictSubposet_embedSubposetLinear_of_subset`,
  `PaperLib.Order.MoebiusAlgebra.of_mul_of_eq_inf`.

## References

- L. Solomon, *The Burnside algebra of a finite group*, J. Combinatorial Theory **2** (1967),
  no. 4, 603–615, doi:10.1016/S0021-9800(67)80064-4.
- C. Greene, *On the Möbius algebra of a partially ordered set*, Adv. Math. **10** (1973),
  no. 2, 177–187, doi:10.1016/0001-8708(73)90106-0.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1* (2012), 2nd ed., Cambridge Studies in
  Advanced Mathematics **49**, Cambridge University Press, ISBN 978-1-107-60262-5,
  doi:10.1017/CBO9781139058520.
* Hery Randriamaro, *A Survey of the Valuation Algebra motivated by a Fundamental Application to
  Dissection Theory*, arXiv:2101.06671 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

/-! ### 1. Lowly finite posets, common lower cones, and classical Möbius coefficients -/

/-- Every preorder with finite principal lower sets (`LocallyFiniteOrderBot P`) induces a
`LocallyFiniteOrder P` because `[a, b] ⊆ Set.Iic b`. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderOfBot (P : Type*) [Preorder P] [LocallyFiniteOrderBot P] :
    LocallyFiniteOrder P :=
  LocallyFiniteOrder.ofFiniteIcc fun _ b ↦ (Set.finite_Iic b).subset Set.Icc_subset_Iic_self

/-- Any preorder with finite principal lower sets and a greatest element is finite. -/
theorem finite_of_locallyFiniteOrderBot_of_orderTop {P : Type*} [Preorder P]
    [LocallyFiniteOrderBot P] [OrderTop P] : Finite P :=
  Set.finite_univ_iff.1 ((Set.finite_Iic (⊤ : P)).subset fun _ _ ↦ Set.mem_Iic.2 le_top)

/-- Canonical order isomorphism `{y : M | (y : P) ∈ N} ≃o N` for nested subsets `N ⊆ M` of `P`. -/
def subposetInterOrderIso {P : Type*} [Preorder P] {M N : Set P} (hNM : N ⊆ M) :
    {y : M | (y : P) ∈ N} ≃o N :=
  ⟨⟨fun y ↦ ⟨(y.val : P), y.property⟩, fun z ↦ ⟨⟨(z : P), hNM z.property⟩, z.property⟩, fun _ ↦
      rfl, fun _ ↦ rfl⟩,
    Iff.rfl⟩

@[simp, grind =]
theorem coe_subposetInterOrderIso_apply {P : Type*} [Preorder P] {M N : Set P}
    (hNM : N ⊆ M) (y : {y : M | (y : P) ∈ N}) :
    ((subposetInterOrderIso hNM y : N) : P) = (y.val : P) := by
  rfl

section CommonLower

variable {P : Type*} [Preorder P] [LocallyFiniteOrderBot P]

/-- Finset $\{c \in P \mid c \le a \wedge c \le b\}$ of common lower bounds in a lowly finite
preorder, defined without `[DecidableLE P]` or `[DecidableEq P]` binders. -/
noncomputable def commonLowerFinset (a b : P) : Finset P := by
  classical exact {c ∈ Finset.Iic a | c ≤ b}

@[simp, grind =]
theorem mem_commonLowerFinset {a b c : P} :
    c ∈ commonLowerFinset a b ↔ c ≤ a ∧ c ≤ b := by
  classical simp [commonLowerFinset]

/-- Express `commonLowerFinset a b` as a decidable filter over `Finset.Iic a`. -/
theorem commonLowerFinset_eq_filter [DecidableLE P] (a b : P) :
    commonLowerFinset a b = ({c ≤ a | c ≤ b} : Finset P) := by
  ext c; simp

/-- Express `commonLowerFinset a b` as the intersection of `Finset.Iic a` and `Finset.Iic b`. -/
theorem commonLowerFinset_eq_inter [DecidableEq P] (a b : P) :
    commonLowerFinset a b = Finset.Iic a ∩ Finset.Iic b := by
  ext c; simp

end CommonLower

@[simp, grind =]
theorem commonLowerFinset_eq_Iic_inf {P : Type*} [SemilatticeInf P]
    [LocallyFiniteOrderBot P] (a b : P) : commonLowerFinset a b = Finset.Iic (a ⊓ b) := by
  ext c; simp [le_inf_iff]

private theorem map_orderIso_Iic {P Q : Type*} [Preorder P] [LocallyFiniteOrderBot P]
    [Preorder Q] [LocallyFiniteOrderBot Q] (e : P ≃o Q) (a : P) :
    (Finset.Iic a).map e.toEquiv.toEmbedding = Finset.Iic (e a) := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, Finset.mem_Iic]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_rel_iff.2 hx,
    fun hy ↦ ⟨e.symm y, e.map_rel_iff.1 (by simpa using hy), e.apply_symm_apply y⟩⟩

private theorem map_orderIso_commonLowerFinset {P Q : Type*} [Preorder P] [LocallyFiniteOrderBot P]
    [Preorder Q] [LocallyFiniteOrderBot Q] (e : P ≃o Q) (a b : P) :
    (commonLowerFinset a b).map e.toEquiv.toEmbedding = commonLowerFinset (e a) (e b) := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, mem_commonLowerFinset]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨e.map_rel_iff.2 hx.1, e.map_rel_iff.2 hx.2⟩,
    fun hy ↦ ⟨e.symm y, ⟨e.map_rel_iff.1 (by simpa using hy.1),
      e.map_rel_iff.1 (by simpa using hy.2)⟩, e.apply_symm_apply y⟩⟩

section MoebiusBridge

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrderBot P]

/-- Classical Möbius coefficient $\mu_P(a, b) \in R$ on a lowly finite partial order `P`, avoiding
`[LocallyFiniteOrder P]` and `[DecidableEq P]` in public signatures. -/
noncomputable def moebius (R : Type*) [AddCommGroup R] [One R] (a b : P) : R :=
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
  let _ : DecidableEq P := Classical.decEq P
  IncidenceAlgebra.mu R a b

/-- Bridge connecting `PaperLib.Order.moebius R` to `IncidenceAlgebra.mu R` via
`Subsingleton.elim`. -/
@[simp, grind =]
theorem moebius_eq_mu (R : Type*) [AddCommGroup R] [One R]
    [LocallyFiniteOrder P] [DecidableEq P] (a b : P) :
    moebius R a b = IncidenceAlgebra.mu R a b := by
  unfold moebius
  rw [Subsingleton.elim (locallyFiniteOrderOfBot P) ‹LocallyFiniteOrder P›,
    Subsingleton.elim (Classical.decEq P) ‹DecidableEq P›]

@[simp, grind =]
theorem moebius_self (R : Type*) [AddCommGroup R] [One R] (a : P) :
    moebius R a a = 1 := by
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
  classical
  simp

/-- Vanishing of `moebius R a b` when `¬ a ≤ b`. -/
theorem moebius_eq_zero_of_not_le (R : Type*) [AddCommGroup R] [One R] {a b : P} (h : ¬ a ≤ b) :
    moebius R a b = 0 := by
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
  classical
  rw [moebius_eq_mu]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le h _

/-- Ring homomorphisms push forward `PaperLib.Order.moebius`. -/
theorem map_moebius {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (a b : P) :
    φ (moebius R a b) = moebius S a b := by
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
  classical
  simp [IncidenceAlgebra.map_mu]

@[simp, norm_cast]
theorem intCast_moebius {R : Type*} [Ring R] (a b : P) :
    (moebius ℤ a b : R) = moebius R a b :=
  map_moebius (Int.castRingHom R) a b

/-- Order isomorphisms preserve `PaperLib.Order.moebius`. -/
theorem moebius_orderIso (R : Type*) [AddCommGroup R] [One R] {Q : Type*}
    [PartialOrder Q] [LocallyFiniteOrderBot Q] (e : P ≃o Q) (a b : P) :
    moebius R (e a) (e b) = moebius R a b := by
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
  let _ : LocallyFiniteOrder Q := locallyFiniteOrderOfBot Q
  classical
  simp only [moebius_eq_mu]
  induction hn : (Finset.Icc a b).card using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    obtain rfl | hab := eq_or_ne a b
    · simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab,
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (e.injective.ne hab)]
      have hmap : (Finset.Ico a b).map e.toEquiv.toEmbedding = Finset.Ico (e a) (e b) := by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, Finset.mem_Ico]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨e.map_rel_iff.2 hx.1, e.lt_iff_lt.2 hx.2⟩,
          fun hy ↦ ⟨e.symm y, ⟨e.map_rel_iff.1 (by simpa using hy.1),
            e.lt_iff_lt.1 (by simpa using hy.2)⟩, e.apply_symm_apply y⟩⟩
      rw [← hmap, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hax, hxb⟩ := Finset.mem_Ico.1 hx
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hax.trans hxb.le) le_rfl hxb)) x rfl

/-- Decidability-free lower-cone Möbius inversion over any `R`-module `M`. -/
theorem moebius_inversion_Iic_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {f g : P → M} : (∀ a : P, g a = ∑ b ∈ Finset.Iic a, f b) ↔
      (∀ a : P, f a = ∑ b ∈ Finset.Iic a, moebius R b a • g b) := by
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
  classical
  have hsmul : ∀ b a : P, moebius R b a • g b = IncidenceAlgebra.mu ℤ b a • g b := fun b a ↦ by
    rw [← intCast_moebius, moebius_eq_mu, Int.cast_smul_eq_zsmul]
  simp_rw [hsmul]
  exact IncidenceAlgebra.moebius_inversion_bot_iff

end MoebiusBridge

/-! ### 2. Pointwise orthogonal-idempotent algebra (`PaperLib.Order.OrthogonalIdemAlgebra`) -/

/-- Pointwise orthogonal-idempotent algebra $A_P = \bigoplus_{a \in P} R \alpha_a$ on `P →₀ R`. -/
@[ext]
structure OrthogonalIdemAlgebra (R : Type*) (P : Type*) [Zero R] where
  /-- Underlying finitely supported coordinate function `P →₀ R`. -/
  toFinsupp : P →₀ R

namespace OrthogonalIdemAlgebra

section RingAndBasis

variable {R P : Type*} [CommRing R]

/-- Canonical bijection `OrthogonalIdemAlgebra R P ≃ (P →₀ R)`. -/
@[expose]
def equivFinsupp : OrthogonalIdemAlgebra R P ≃ (P →₀ R) :=
  ⟨toFinsupp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instAddCommGroup : AddCommGroup (OrthogonalIdemAlgebra R P) :=
  equivFinsupp.addCommGroup

/-- Inhabited instance on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instInhabited : Inhabited (OrthogonalIdemAlgebra R P) :=
  ⟨0⟩

/-- `R`-module structure on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instModule : Module R (OrthogonalIdemAlgebra R P) :=
  equivFinsupp.addEquiv.module R

@[simp, grind =]
theorem toFinsupp_zero : (0 : OrthogonalIdemAlgebra R P).toFinsupp = 0 := by
  rfl

@[simp, grind =]
theorem toFinsupp_add (x y : OrthogonalIdemAlgebra R P) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by
  rfl

@[simp, grind =]
theorem toFinsupp_neg (x : OrthogonalIdemAlgebra R P) :
    (-x).toFinsupp = -x.toFinsupp := by
  rfl

@[simp, grind =]
theorem toFinsupp_sub (x y : OrthogonalIdemAlgebra R P) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by
  rfl

@[simp, grind =]
theorem toFinsupp_smul (r : R) (x : OrthogonalIdemAlgebra R P) :
    (r • x).toFinsupp = r • x.toFinsupp := by
  rfl

/-- Canonical `R`-linear equivalence `OrthogonalIdemAlgebra R P ≃ₗ[R] (P →₀ R)`. -/
noncomputable def linearEquivFinsupp : OrthogonalIdemAlgebra R P ≃ₗ[R] (P →₀ R) :=
  { equivFinsupp.addEquiv with map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem linearEquivFinsupp_apply (x : OrthogonalIdemAlgebra R P) :
    linearEquivFinsupp x = x.toFinsupp := by
  rfl

@[simp, grind =]
theorem linearEquivFinsupp_symm_apply (f : P →₀ R) :
    (linearEquivFinsupp.symm f : OrthogonalIdemAlgebra R P).toFinsupp = f := by
  rfl

@[simp, grind =]
theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → OrthogonalIdemAlgebra R P) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum (linearEquivFinsupp (R := R) (P := P)) f s

/-- Pointwise evaluation of `toFinsupp` on a finite sum in `OrthogonalIdemAlgebra R P`. -/
theorem toFinsupp_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → OrthogonalIdemAlgebra R P) (a : P) :
    (∑ i ∈ s, f i).toFinsupp a = ∑ i ∈ s, (f i).toFinsupp a := by
  rw [toFinsupp_sum]
  exact map_sum (FunLike.evalLinearMap R (P →₀ R) a) (fun i ↦ (f i).toFinsupp) s

/-- Coordinatewise multiplication on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instMul : Mul (OrthogonalIdemAlgebra R P) :=
  ⟨fun x y ↦ ⟨Finsupp.zipWith (· * ·) (mul_zero 0) x.toFinsupp y.toFinsupp⟩⟩

@[simp, grind =]
theorem toFinsupp_mul_apply (x y : OrthogonalIdemAlgebra R P) (a : P) :
    (x * y).toFinsupp a = x.toFinsupp a * y.toFinsupp a :=
  Finsupp.zipWith_apply (hf := mul_zero 0)

/-- Non-unital commutative ring structure on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing (OrthogonalIdemAlgebra R P) where
  toAddCommGroup := instAddCommGroup
  left_distrib _ _ _ := by ext a; simp [mul_add]
  right_distrib _ _ _ := by ext a; simp [add_mul]
  zero_mul _ := by ext a; simp
  mul_zero _ := by ext a; simp
  mul_assoc _ _ _ := by ext a; simp [mul_assoc]
  mul_comm _ _ := by ext a; simp [mul_comm]

/-- Left scalar associativity on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower R (OrthogonalIdemAlgebra R P) (OrthogonalIdemAlgebra R P) :=
  ⟨fun _ _ _ ↦ by ext a; simp [mul_assoc]⟩

/-- Right scalar commutativity on `OrthogonalIdemAlgebra R P`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass R (OrthogonalIdemAlgebra R P) (OrthogonalIdemAlgebra R P) :=
  ⟨fun _ _ _ ↦ by ext a; simp [mul_left_comm]⟩

/-- Multiplicative identity on `OrthogonalIdemAlgebra R P` when `P` is finite. -/
noncomputable instance instOne [Finite P] : One (OrthogonalIdemAlgebra R P) :=
  ⟨⟨Finsupp.equivFunOnFinite.symm 1⟩⟩

@[simp, grind =]
theorem toFinsupp_one_apply [Finite P] (a : P) :
    (1 : OrthogonalIdemAlgebra R P).toFinsupp a = 1 := by
  rfl

/-- Unital commutative ring structure on `OrthogonalIdemAlgebra R P` when `P` is finite. -/
noncomputable instance instCommRing [Finite P] : CommRing (OrthogonalIdemAlgebra R P) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  one := 1
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul _ := by ext a; simp
  mul_one _ := by ext a; simp

/-- Unital `R`-algebra structure on `OrthogonalIdemAlgebra R P` when `P` is finite. -/
noncomputable instance instAlgebra [Finite P] : Algebra R (OrthogonalIdemAlgebra R P) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

@[simp, grind =]
theorem algebraMap_apply_toFinsupp [Finite P] (r : R) (a : P) :
    (algebraMap R (OrthogonalIdemAlgebra R P) r).toFinsupp a = r := by
  simp [Algebra.algebraMap_eq_smul_one]

variable (R) in
/-- Standard orthogonal idempotent $\alpha_a \in A_P$, supported at `a` with value `1`. -/
noncomputable def alpha (a : P) : OrthogonalIdemAlgebra R P :=
  ⟨Finsupp.single a 1⟩

@[simp, grind =]
theorem toFinsupp_alpha (a : P) : (alpha R a).toFinsupp = Finsupp.single a 1 := by
  rfl

/-- Each generator $\alpha_a$ is idempotent: $\alpha_a \cdot \alpha_a = \alpha_a$. -/
@[simp, grind =]
theorem alpha_mul_self (a : P) : alpha R a * alpha R a = alpha R a := by
  classical
  ext b; by_cases h : a = b <;> simp [h]

/-- Distinct generators $\alpha_a, \alpha_b$ ($a \ne b$) are orthogonal: $\alpha_a \alpha_b = 0$. -/
theorem alpha_mul_of_ne {a b : P} (hab : a ≠ b) : alpha R a * alpha R b = 0 := by
  classical
  ext c
  rw [toFinsupp_mul_apply, toFinsupp_zero, FunLike.coe_zero, Pi.zero_apply,
    toFinsupp_alpha, toFinsupp_alpha]
  by_cases hac : a = c
  · subst hac; rw [Finsupp.single_eq_of_ne hab, mul_zero]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hac), zero_mul]

/-- On a `Fintype P`, `1 : OrthogonalIdemAlgebra R P` is the sum of all $\alpha_a$. -/
theorem one_eq_sum_alpha [Fintype P] : (1 : OrthogonalIdemAlgebra R P) = ∑ a : P, alpha R a := by
  classical
  ext b; rw [toFinsupp_one_apply, toFinsupp_sum_apply]; simp [Finsupp.single_apply]

/-- Standard `R`-basis $(\alpha_a)_{a \in P}$ of `OrthogonalIdemAlgebra R P`. -/
noncomputable def alphaBasis : Module.Basis P R (OrthogonalIdemAlgebra R P) :=
  Module.Basis.ofRepr linearEquivFinsupp

@[simp, grind =]
theorem alphaBasis_apply (a : P) :
    (alphaBasis : Module.Basis P R (OrthogonalIdemAlgebra R P)) a = alpha R a := by
  ext b; simp [alphaBasis]

@[simp, grind =]
theorem alphaBasis_repr_apply (x : OrthogonalIdemAlgebra R P) :
    alphaBasis.repr x = x.toFinsupp := by
  rfl

variable (R) in
/-- Coordinate restriction of `OrthogonalIdemAlgebra R P` onto `M : Set P`. -/
noncomputable def restrictSubposet (M : Set P) :
    OrthogonalIdemAlgebra R P →ₙₐ[R] OrthogonalIdemAlgebra R M where
  toFun x := ⟨Finsupp.comapDomain Subtype.val x.toFinsupp Subtype.val_injective.injOn⟩
  map_smul' _ _ := by ext y; simp
  map_zero' := by ext y; simp
  map_add' _ _ := by ext y; simp
  map_mul' _ _ := by ext y; simp

@[simp, grind =]
theorem toFinsupp_restrictSubposet_apply (M : Set P)
    (x : OrthogonalIdemAlgebra R P) (y : M) :
    (restrictSubposet R M x).toFinsupp y = x.toFinsupp (y : P) := by
  simp [restrictSubposet]

@[simp, grind =]
theorem restrictSubposet_alpha_of_mem {M : Set P} {a : P} (ha : a ∈ M) :
    restrictSubposet R M (alpha R a) = alpha R (⟨a, ha⟩ : M) := by
  classical
  ext y; simp [Finsupp.single_apply, Subtype.ext_iff]

@[simp, grind =]
theorem restrictSubposet_alpha_of_notMem {M : Set P} {a : P} (ha : a ∉ M) :
    restrictSubposet R M (alpha R a) = 0 := by
  ext y; have hne : a ≠ (y : P) :=
      fun h ↦ ha (h ▸ y.property); simp [Finsupp.single_eq_of_ne hne.symm]

section Poset

variable [PartialOrder P] [LocallyFiniteOrderBot P]

variable (R) in
/-- Lower-cone sum element $a' = \sum_{b \in \mathrm{Iic}\, a} \alpha_b \in A_P$. -/
noncomputable def lowerSum (a : P) : OrthogonalIdemAlgebra R P :=
  ∑ b ∈ Finset.Iic a, alpha R b

/-- Defining sum expansion of `OrthogonalIdemAlgebra.lowerSum`. -/
theorem lowerSum_def (a : P) : lowerSum R a = ∑ b ∈ Finset.Iic a, alpha R b := by
  rfl

@[simp, grind =]
theorem toFinsupp_lowerSum_of_le {a c : P} (h : c ≤ a) :
    (lowerSum R a).toFinsupp c = 1 := by
  classical
  rw [lowerSum_def, toFinsupp_sum_apply]; simp [Finsupp.single_apply, h]

@[simp, grind =]
theorem toFinsupp_lowerSum_of_not_le {a c : P} (h : ¬ c ≤ a) :
    (lowerSum R a).toFinsupp c = 0 := by
  classical
  rw [lowerSum_def, toFinsupp_sum_apply]; simp [Finsupp.single_apply, h]

@[simp, grind =]
theorem restrictSubposet_lowerSum_coe (M : Set P) [LocallyFiniteOrderBot M] (b : M) :
    restrictSubposet R M (lowerSum R (b : P)) = lowerSum R b := by
  ext y
  by_cases hyb : y ≤ b
  · have hyb' : (y : P) ≤ (b : P) := hyb; simp [hyb, hyb']
  · have hyb' : ¬ (y : P) ≤ (b : P) := hyb; simp [hyb, hyb']

@[simp, grind =]
theorem lowerSum_top [Finite P] [OrderTop P] :
    lowerSum R (⊤ : P) = (1 : OrthogonalIdemAlgebra R P) := by
  ext c; simp

/-- **Multiplication law for lower sums**: $a' \cdot b' = \sum_{c \le a,\, c \le b} \alpha_c$. -/
theorem lowerSum_mul_lowerSum (a b : P) :
    lowerSum R a * lowerSum R b = ∑ c ∈ commonLowerFinset a b, alpha R c := by
  classical
  ext d; rw [toFinsupp_mul_apply, toFinsupp_sum_apply]
  by_cases hda : d ≤ a <;> by_cases hdb : d ≤ b <;> simp [hda, hdb, Finsupp.single_apply]

/-- **Möbius inversion in `OrthogonalIdemAlgebra R P`**:
$\alpha_a = \sum_{b \le a} \mu_P(b, a)\, b'$. -/
theorem alpha_eq_sum_Iic_lowerSum (a : P) :
    alpha R a = ∑ b ∈ Finset.Iic a, moebius R b a • lowerSum R b :=
  (moebius_inversion_Iic_iff (R := R) (f := alpha R) (g := lowerSum R)).1
    (fun x ↦ lowerSum_def (R := R) x) a

/-- The `R`-linear automorphism of `OrthogonalIdemAlgebra R P` sending $\alpha_a \mapsto a'$. -/
noncomputable def lowerSumLinearEquiv :
    OrthogonalIdemAlgebra R P ≃ₗ[R] OrthogonalIdemAlgebra R P :=
  LinearEquiv.ofLinearMap (alphaBasis.constr R (lowerSum R))
    (alphaBasis.constr R fun a ↦ ∑ b ∈ Finset.Iic a, moebius R b a • alpha R b)
    (alphaBasis.ext fun a ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_sum]
      simp_rw [map_smul, ← alphaBasis_apply (R := R), Module.Basis.constr_basis, alphaBasis_apply]
      exact (alpha_eq_sum_Iic_lowerSum a).symm)
    (alphaBasis.ext fun a ↦ by
      let _ : LocallyFiniteOrder P := locallyFiniteOrderOfBot P
      classical
      rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, lowerSum_def,
        map_sum]
      simp_rw [← alphaBasis_apply (R := R), Module.Basis.constr_basis, alphaBasis_apply]
      rw [Finset.sum_comm' (t' := Finset.Iic a) (s' := fun c ↦ Finset.Icc c a) fun b c ↦ by
        simp only [Finset.mem_Iic, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩]
      simp_rw [← Finset.sum_smul, moebius_eq_mu, IncidenceAlgebra.sum_Icc_mu_right]; simp)

@[simp, grind =]
theorem lowerSumLinearEquiv_alpha (a : P) :
    lowerSumLinearEquiv (alpha R a) = lowerSum R a := by
  simp [lowerSumLinearEquiv, ← alphaBasis_apply]

/-- **Lower-sum basis theorem**: $(a')_{a \in P}$ forms an `R`-basis of
`OrthogonalIdemAlgebra R P`. -/
noncomputable def lowerSumBasis : Module.Basis P R (OrthogonalIdemAlgebra R P) :=
  alphaBasis.map lowerSumLinearEquiv

@[simp, grind =]
theorem lowerSumBasis_apply (a : P) :
    (lowerSumBasis : Module.Basis P R (OrthogonalIdemAlgebra R P)) a = lowerSum R a := by
  rw [lowerSumBasis, Module.Basis.map_apply, alphaBasis_apply, lowerSumLinearEquiv_alpha]

end Poset

end RingAndBasis

end OrthogonalIdemAlgebra

/-! ### 3. Solomon's Möbius algebra (`PaperLib.Order.MoebiusAlgebra`) and Solomon–Greene map -/

/-- Solomon's Möbius algebra $\mathrm{M\ddot{o}b}_R(P)$ on `P →₀ R` with distributive multiplication
$a \cdot b = \sum_{c \le a,\, c \le b} u_P(c)$. -/
@[ext]
structure MoebiusAlgebra (R : Type*) (P : Type*) [Zero R] where
  /-- Underlying finitely supported formal linear combination `P →₀ R`. -/
  toFinsupp : P →₀ R

namespace MoebiusAlgebra

section ModuleStructure

variable {R P : Type*} [CommRing R]

/-- Canonical bijection `MoebiusAlgebra R P ≃ (P →₀ R)`. -/
@[expose]
def equivFinsupp : MoebiusAlgebra R P ≃ (P →₀ R) :=
  ⟨toFinsupp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `MoebiusAlgebra R P`. -/
noncomputable instance instAddCommGroup : AddCommGroup (MoebiusAlgebra R P) :=
  equivFinsupp.addCommGroup

/-- Inhabited instance on `MoebiusAlgebra R P`. -/
noncomputable instance instInhabited : Inhabited (MoebiusAlgebra R P) :=
  ⟨0⟩

/-- `R`-module structure on `MoebiusAlgebra R P`. -/
noncomputable instance instModule : Module R (MoebiusAlgebra R P) :=
  equivFinsupp.addEquiv.module R

@[simp, grind =]
theorem toFinsupp_zero : (0 : MoebiusAlgebra R P).toFinsupp = 0 := by
  rfl

@[simp, grind =]
theorem toFinsupp_add (x y : MoebiusAlgebra R P) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by
  rfl

@[simp, grind =]
theorem toFinsupp_neg (x : MoebiusAlgebra R P) :
    (-x).toFinsupp = -x.toFinsupp := by
  rfl

@[simp, grind =]
theorem toFinsupp_sub (x y : MoebiusAlgebra R P) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by
  rfl

@[simp, grind =]
theorem toFinsupp_smul (r : R) (x : MoebiusAlgebra R P) :
    (r • x).toFinsupp = r • x.toFinsupp := by
  rfl

/-- Canonical `R`-linear equivalence `MoebiusAlgebra R P ≃ₗ[R] (P →₀ R)`. -/
noncomputable def linearEquivFinsupp : MoebiusAlgebra R P ≃ₗ[R] (P →₀ R) :=
  { equivFinsupp.addEquiv with map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem linearEquivFinsupp_apply (x : MoebiusAlgebra R P) :
    linearEquivFinsupp x = x.toFinsupp := by
  rfl

@[simp, grind =]
theorem linearEquivFinsupp_symm_apply (f : P →₀ R) :
    (linearEquivFinsupp.symm f : MoebiusAlgebra R P).toFinsupp = f := by
  rfl

@[simp, grind =]
theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → MoebiusAlgebra R P) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum (linearEquivFinsupp (R := R) (P := P)) f s

/-- Pointwise evaluation of `toFinsupp` on a finite sum in `MoebiusAlgebra R P`. -/
theorem toFinsupp_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → MoebiusAlgebra R P) (a : P) :
    (∑ i ∈ s, f i).toFinsupp a = ∑ i ∈ s, (f i).toFinsupp a := by
  rw [toFinsupp_sum]
  exact map_sum (FunLike.evalLinearMap R (P →₀ R) a) (fun i ↦ (f i).toFinsupp) s

variable (R) in
/-- Standard basis generator `of R a` ($\in \mathrm{M\ddot{o}b}_R(P)$) corresponding to `a : P`. -/
noncomputable def of (a : P) : MoebiusAlgebra R P :=
  ⟨Finsupp.single a 1⟩

@[simp, grind =]
theorem toFinsupp_of (a : P) : (of R a).toFinsupp = Finsupp.single a 1 := by
  rfl

/-- Standard `R`-basis $(\mathrm{of}\ R\ a)_{a \in P}$ of `MoebiusAlgebra R P`. -/
noncomputable def stdBasis : Module.Basis P R (MoebiusAlgebra R P) :=
  Module.Basis.ofRepr linearEquivFinsupp

@[simp, grind =]
theorem stdBasis_apply (a : P) :
    (stdBasis : Module.Basis P R (MoebiusAlgebra R P)) a = of R a := by
  ext b; simp [stdBasis]

@[simp, grind =]
theorem stdBasis_repr_apply (x : MoebiusAlgebra R P) :
    stdBasis.repr x = x.toFinsupp := by
  rfl

variable (R) in
/-- Canonical `R`-linear coefficient inclusion `MoebiusAlgebra R M →ₗ[R] MoebiusAlgebra R P`. -/
noncomputable def embedSubposetLinear (M : Set P) : MoebiusAlgebra R M →ₗ[R] MoebiusAlgebra R P :=
  stdBasis.constr R fun x : M ↦ of R (x : P)

@[simp, grind =]
theorem embedSubposetLinear_of (M : Set P) (x : M) :
    embedSubposetLinear R M (of R x) = of R (x : P) := by
  simp [embedSubposetLinear, ← stdBasis_apply]

/-- Multiplicative identity `1 = of R ⊤` on `MoebiusAlgebra R P` when `[OrderTop P]`. -/
noncomputable instance instOne [LE P] [OrderTop P] : One (MoebiusAlgebra R P) :=
  ⟨of R ⊤⟩

/-- Defining identity `1 = of R ⊤` in `MoebiusAlgebra R P` when `[OrderTop P]`. -/
theorem one_def [LE P] [OrderTop P] : (1 : MoebiusAlgebra R P) = of R ⊤ := by
  rfl

end ModuleStructure

section PosetAlgebra

variable {R P : Type*} [CommRing R] [PartialOrder P] [LocallyFiniteOrderBot P]

variable (R) in
/-- Fundamental idempotent element $u_P(a) = \sum_{c \in \mathrm{Iic}\, a} \mu_P(c, a)\, c$. -/
noncomputable def idem (a : P) : MoebiusAlgebra R P :=
  ∑ c ∈ Finset.Iic a, moebius R c a • of R c

/-- Defining Möbius expansion of `MoebiusAlgebra.idem`. -/
theorem idem_def (a : P) : idem R a = ∑ c ∈ Finset.Iic a, moebius R c a • of R c := by
  rfl

@[simp, grind =]
theorem toFinsupp_idem_of_le {a c : P} (h : c ≤ a) :
    (idem R a).toFinsupp c = moebius R c a := by
  classical
  rw [idem_def, toFinsupp_sum_apply]; simp [Finsupp.single_apply, h]

@[simp, grind =]
theorem toFinsupp_idem_of_not_le {a c : P} (h : ¬ c ≤ a) :
    (idem R a).toFinsupp c = 0 := by
  classical
  rw [idem_def, toFinsupp_sum_apply]; simp [Finsupp.single_apply, h]

/-- **Möbius inversion in `MoebiusAlgebra R P`**: `of R a = ∑ c ∈ Finset.Iic a, idem R c`. -/
theorem of_eq_sum_Iic_idem (a : P) : of R a = ∑ c ∈ Finset.Iic a, idem R c :=
  (moebius_inversion_Iic_iff (R := R) (f := idem R) (g := of R)).2
    (fun x ↦ idem_def (R := R) x) a

/-- `R`-bilinear multiplication map on `MoebiusAlgebra R P`. -/
noncomputable def mulBilin :
    MoebiusAlgebra R P →ₗ[R] MoebiusAlgebra R P →ₗ[R] MoebiusAlgebra R P :=
  stdBasis.constr R fun a ↦ stdBasis.constr R fun b ↦ ∑ c ∈ commonLowerFinset a b, idem R c

/-- Distributive multiplication on `MoebiusAlgebra R P`. -/
noncomputable instance instMul : Mul (MoebiusAlgebra R P) :=
  ⟨fun x y ↦ mulBilin x y⟩

@[simp, grind =]
theorem of_mul_of (a b : P) :
    of R a * of R b = ∑ c ∈ commonLowerFinset a b, idem R c := by
  change mulBilin (of R a) (of R b) = _
  simp [mulBilin, ← stdBasis_apply]

/-- Express `of R a * of R b` as a sum over `{c ≤ a | c ≤ b}` when `[DecidableLE P]`. -/
theorem of_mul_of_eq_sum_filter [DecidableLE P] (a b : P) :
    of R a * of R b = ∑ c ∈ ({c ≤ a | c ≤ b} : Finset P), idem R c := by
  rw [of_mul_of, commonLowerFinset_eq_filter]

/-- Extend multiplicativity on generators `of R a * of R b` to all `x y : MoebiusAlgebra R P`. -/
theorem map_mul_of_basis {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (f : MoebiusAlgebra R P →ₗ[R] B)
    (h : ∀ a b : P, f (of R a * of R b) = f (of R a) * f (of R b))
    (x y : MoebiusAlgebra R P) : f (x * y) = f x * f y := by
  let mB : B →ₗ[R] B →ₗ[R] B :=
    LinearMap.mk₂ R (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm
  have hright : ∀ (a : P) (z : MoebiusAlgebra R P), f (of R a * z) = f (of R a) * f z := fun a ↦ by
    have hl : f.comp (mulBilin (of R a)) = (mB (f (of R a))).comp f :=
      stdBasis.ext fun b ↦ by
        change f (of R a * of R b) = f (of R a) * f (of R b)
        exact h a b
    exact fun z ↦ LinearMap.congr_fun hl z
  have hleft : f.comp (mulBilin.flip y) = (mB.flip (f y)).comp f :=
    stdBasis.ext fun a ↦ by
      change f (of R a * y) = f (of R a) * f y
      exact hright a y
  exact LinearMap.congr_fun hleft x

/-- `R`-linear Solomon–Greene equivalence sending `of R a ↦ OrthogonalIdemAlgebra.lowerSum R a`.
-/
noncomputable def solomonGreeneLinearEquiv : MoebiusAlgebra R P ≃ₗ[R] OrthogonalIdemAlgebra R P :=
  stdBasis.equiv OrthogonalIdemAlgebra.lowerSumBasis (Equiv.refl P)

@[simp, grind =]
theorem solomonGreeneLinearEquiv_of (a : P) :
    solomonGreeneLinearEquiv (of R a) = OrthogonalIdemAlgebra.lowerSum R a := by
  simp [solomonGreeneLinearEquiv, ← stdBasis_apply]

@[simp, grind =]
theorem solomonGreeneLinearEquiv_idem (a : P) :
    solomonGreeneLinearEquiv (idem R a) = OrthogonalIdemAlgebra.alpha R a := by
  rw [idem_def, map_sum]
  simp_rw [map_smul, solomonGreeneLinearEquiv_of]
  exact (OrthogonalIdemAlgebra.alpha_eq_sum_Iic_lowerSum a).symm

/-- Multiplicativity of `solomonGreeneLinearEquiv`. -/
theorem solomonGreeneLinearEquiv_mul (x y : MoebiusAlgebra R P) :
    solomonGreeneLinearEquiv (x * y) =
      solomonGreeneLinearEquiv x * solomonGreeneLinearEquiv y :=
  map_mul_of_basis solomonGreeneLinearEquiv.toLinearMap (fun a b ↦ by
    simp only [LinearEquiv.coe_toLinearMap, of_mul_of, map_sum, solomonGreeneLinearEquiv_idem,
      solomonGreeneLinearEquiv_of, OrthogonalIdemAlgebra.lowerSum_mul_lowerSum]) x y

/-- Non-unital commutative ring structure on `MoebiusAlgebra R P`. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing (MoebiusAlgebra R P) where
  toAddCommGroup := instAddCommGroup
  left_distrib x y z := map_add (mulBilin x) y z
  right_distrib x y z := by change mulBilin (x + y) z = mulBilin x z + mulBilin y z; simp
  zero_mul x := by change mulBilin 0 x = 0; simp
  mul_zero x := map_zero (mulBilin x)
  mul_assoc _ _ _ := solomonGreeneLinearEquiv.injective (by
    simp [solomonGreeneLinearEquiv_mul, mul_assoc])
  mul_comm _ _ := solomonGreeneLinearEquiv.injective (by
    simp [solomonGreeneLinearEquiv_mul, mul_comm])

/-- Left scalar associativity on `MoebiusAlgebra R P`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower R (MoebiusAlgebra R P) (MoebiusAlgebra R P) :=
  ⟨fun r x y ↦ by change mulBilin (r • x) y = r • mulBilin x y; simp⟩

/-- Right scalar commutativity on `MoebiusAlgebra R P`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass R (MoebiusAlgebra R P) (MoebiusAlgebra R P) :=
  ⟨fun r x y ↦ (map_smul (mulBilin x) r y).symm⟩

/-- **Solomon–Greene theorem**: `of R a ↦ lowerSum R a` (`idem R a ↦ alpha R a`) is an `R`-algebra
isomorphism `MoebiusAlgebra R P ≃ₐ[R] OrthogonalIdemAlgebra R P`. -/
noncomputable def solomonGreeneEquiv : MoebiusAlgebra R P ≃ₐ[R] OrthogonalIdemAlgebra R P :=
  AlgEquiv.ofLinearEquiv solomonGreeneLinearEquiv solomonGreeneLinearEquiv_mul

@[simp, grind =]
theorem solomonGreeneEquiv_of (a : P) :
    solomonGreeneEquiv (of R a) = OrthogonalIdemAlgebra.lowerSum R a :=
  solomonGreeneLinearEquiv_of a

@[simp, grind =]
theorem solomonGreeneEquiv_idem (a : P) :
    solomonGreeneEquiv (idem R a) = OrthogonalIdemAlgebra.alpha R a :=
  solomonGreeneLinearEquiv_idem a

@[simp, grind =]
theorem solomonGreeneEquiv_symm_lowerSum (a : P) :
    solomonGreeneEquiv.symm (OrthogonalIdemAlgebra.lowerSum R a) = of R a :=
  solomonGreeneEquiv.injective (by simp)

@[simp, grind =]
theorem solomonGreeneEquiv_symm_alpha (a : P) :
    solomonGreeneEquiv.symm (OrthogonalIdemAlgebra.alpha R a) = idem R a :=
  solomonGreeneEquiv.injective (by simp)

/-- **Orthogonal-idempotent basis corollary**: $(u_P(a))_{a \in P}$ (`idem R a`) forms an
`R`-module basis of `MoebiusAlgebra R P`. -/
noncomputable def idemBasis : Module.Basis P R (MoebiusAlgebra R P) :=
  OrthogonalIdemAlgebra.alphaBasis.map solomonGreeneEquiv.symm.toLinearEquiv

@[simp, grind =]
theorem idemBasis_apply (a : P) :
    (idemBasis : Module.Basis P R (MoebiusAlgebra R P)) a = idem R a := by
  simp [idemBasis]

@[simp, grind =]
theorem idemBasis_repr_apply (x : MoebiusAlgebra R P) :
    idemBasis.repr x = (solomonGreeneEquiv x).toFinsupp := by
  ext a; simp [idemBasis, Module.Basis.map_repr]

/-- Every fundamental element `idem R a` ($u_P(a)$) is idempotent in `MoebiusAlgebra R P`. -/
@[simp, grind =]
theorem idem_mul_self (a : P) : idem R a * idem R a = idem R a :=
  solomonGreeneEquiv.injective (by simp)

/-- Distinct fundamental elements `idem R a` and `idem R b` ($a \ne b$) are orthogonal. -/
theorem idem_mul_of_ne {a b : P} (hab : a ≠ b) : idem R a * idem R b = 0 :=
  solomonGreeneEquiv.injective (by simp [OrthogonalIdemAlgebra.alpha_mul_of_ne hab])

end PosetAlgebra

section OrderTopUnital

variable {R P : Type*} [CommRing R] [PartialOrder P] [LocallyFiniteOrderBot P] [OrderTop P]

/-- In `MoebiusAlgebra R P` with `[OrderTop P]`, `1` decomposes as the sum of all `idem R c`. -/
theorem one_eq_sum_Iic_idem :
    (1 : MoebiusAlgebra R P) = ∑ c ∈ Finset.Iic (⊤ : P), idem R c :=
  of_eq_sum_Iic_idem (⊤ : P)

/-- Unital commutative ring structure on `MoebiusAlgebra R P` when `[OrderTop P]`. -/
noncomputable instance instCommRing : CommRing (MoebiusAlgebra R P) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  one := 1
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul _ := by
    let _ : Finite P := finite_of_locallyFiniteOrderBot_of_orderTop
    exact solomonGreeneEquiv.injective (by simp [one_def])
  mul_one _ := by
    let _ : Finite P := finite_of_locallyFiniteOrderBot_of_orderTop
    exact solomonGreeneEquiv.injective (by simp [one_def])

/-- Unital `R`-algebra structure on `MoebiusAlgebra R P` when `[OrderTop P]`. -/
noncomputable instance instAlgebra : Algebra R (MoebiusAlgebra R P) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

end OrderTopUnital

/-! ### 4. Subposet restriction, order isomorphisms, and nested subposet functoriality -/

/-- `R`-linear equivalence `MoebiusAlgebra R P ≃ₗ[R] MoebiusAlgebra R Q` induced by `e : P ≃o Q`. -/
noncomputable def mapOrderIsoLinearEquiv (R : Type*) [CommRing R] {P Q : Type*}
    [LE P] [LE Q] (e : P ≃o Q) : MoebiusAlgebra R P ≃ₗ[R] MoebiusAlgebra R Q :=
  stdBasis.equiv stdBasis e.toEquiv

@[simp, grind =]
theorem mapOrderIsoLinearEquiv_of {R P Q : Type*} [CommRing R] [LE P] [LE Q]
    (e : P ≃o Q) (a : P) : mapOrderIsoLinearEquiv R e (of R a) = of R (e a) := by
  simp [mapOrderIsoLinearEquiv, ← stdBasis_apply]

section OrderIsoPoset

variable {R P Q : Type*} [CommRing R] [PartialOrder P] [LocallyFiniteOrderBot P]
  [PartialOrder Q] [LocallyFiniteOrderBot Q]

@[simp, grind =]
theorem mapOrderIsoLinearEquiv_idem (e : P ≃o Q) (a : P) :
    mapOrderIsoLinearEquiv R e (idem R a) = idem R (e a) := by
  rw [idem_def, idem_def, map_sum, ← map_orderIso_Iic e a, Finset.sum_map]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, map_smul, mapOrderIsoLinearEquiv_of]
  rw [moebius_orderIso R e d a]

/-- Multiplicativity of `mapOrderIsoLinearEquiv`. -/
theorem mapOrderIsoLinearEquiv_mul (e : P ≃o Q) (x y : MoebiusAlgebra R P) :
    mapOrderIsoLinearEquiv R e (x * y) =
      mapOrderIsoLinearEquiv R e x * mapOrderIsoLinearEquiv R e y :=
  map_mul_of_basis (mapOrderIsoLinearEquiv R e).toLinearMap (fun a b ↦ by
    simp only [LinearEquiv.coe_toLinearMap, mapOrderIsoLinearEquiv_of, of_mul_of, map_sum,
      ← map_orderIso_commonLowerFinset e a b, Finset.sum_map, Equiv.coe_toEmbedding,
      OrderIso.coe_toEquiv, mapOrderIsoLinearEquiv_idem]) x y

variable (R) in
/-- `R`-algebra isomorphism `MoebiusAlgebra R P ≃ₐ[R] MoebiusAlgebra R Q` induced by an order
isomorphism `e : P ≃o Q`. -/
noncomputable def mapOrderIso (e : P ≃o Q) : MoebiusAlgebra R P ≃ₐ[R] MoebiusAlgebra R Q :=
  AlgEquiv.ofLinearEquiv (mapOrderIsoLinearEquiv R e) (mapOrderIsoLinearEquiv_mul e)

@[simp, grind =]
theorem mapOrderIso_of (e : P ≃o Q) (a : P) :
    mapOrderIso R e (of R a) = of R (e a) :=
  mapOrderIsoLinearEquiv_of e a

@[simp, grind =]
theorem mapOrderIso_idem (e : P ≃o Q) (a : P) :
    mapOrderIso R e (idem R a) = idem R (e a) :=
  mapOrderIsoLinearEquiv_idem e a

end OrderIsoPoset

section SubposetLemmas

variable {R P : Type*} [CommRing R] [PartialOrder P] [LocallyFiniteOrderBot P]

variable (R) in
/-- **Subposet restriction homomorphism**: maps `idem R a` to `idem R ⟨a, ha⟩` if `ha : a ∈ M` and
`0` otherwise as a `NonUnitalAlgHom`. -/
noncomputable def restrictSubposet (M : Set P) [LocallyFiniteOrderBot M] :
    MoebiusAlgebra R P →ₙₐ[R] MoebiusAlgebra R M where
  toFun x := solomonGreeneEquiv.symm (OrthogonalIdemAlgebra.restrictSubposet R M
    (solomonGreeneEquiv x))
  map_smul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp

@[simp, grind =]
theorem solomonGreeneEquiv_restrictSubposet (M : Set P) [LocallyFiniteOrderBot M]
    (x : MoebiusAlgebra R P) :
    solomonGreeneEquiv (restrictSubposet R M x) =
      OrthogonalIdemAlgebra.restrictSubposet R M (solomonGreeneEquiv x) := by
  simp [restrictSubposet]

@[simp, grind =]
theorem restrictSubposet_idem_of_mem {M : Set P} [LocallyFiniteOrderBot M] {a : P}
    (ha : a ∈ M) : restrictSubposet R M (idem R a) = idem R (⟨a, ha⟩ : M) := by
  simp [restrictSubposet, ha]

@[simp, grind =]
theorem restrictSubposet_idem_of_notMem {M : Set P} [LocallyFiniteOrderBot M] {a : P}
    (ha : a ∉ M) : restrictSubposet R M (idem R a) = 0 := by
  simp [restrictSubposet, ha]

@[simp, grind =]
theorem restrictSubposet_of_coe (M : Set P) [LocallyFiniteOrderBot M] (b : M) :
    restrictSubposet R M (of R (b : P)) = of R b := by
  simp [restrictSubposet]

/-- `restrictSubposet R M` is a left inverse to `embedSubposetLinear R M`. -/
@[simp, grind =]
theorem restrictSubposet_embedSubposetLinear (M : Set P) [LocallyFiniteOrderBot M]
    (x : MoebiusAlgebra R M) : restrictSubposet R M (embedSubposetLinear R M x) = x := by
  let jLin : MoebiusAlgebra R P →ₗ[R] MoebiusAlgebra R M := ↑(restrictSubposet R M)
  have hlin : jLin.comp (embedSubposetLinear R M) = LinearMap.id :=
    stdBasis.ext fun b ↦ by simp [jLin]
  exact LinearMap.congr_fun hlin x

/-- Injectivity of `MoebiusAlgebra.embedSubposetLinear`. -/
theorem embedSubposetLinear_injective (M : Set P) :
    Function.Injective (embedSubposetLinear R M) := by
  classical
  let _ : LocallyFiniteOrderBot M := Subtype.instLocallyFiniteOrderBot (· ∈ M)
  exact Function.LeftInverse.injective (restrictSubposet_embedSubposetLinear (R := R) M)

/-- Tower functoriality of `restrictSubposet` for nested subsets `N ⊆ M` of `P`. -/
theorem restrictSubposet_of_subset {M N : Set P} [LocallyFiniteOrderBot M] [LocallyFiniteOrderBot N]
    [LocallyFiniteOrderBot {y : M | (y : P) ∈ N}] (hNM : N ⊆ M) (x : MoebiusAlgebra R P) :
    restrictSubposet R N x = mapOrderIso R (subposetInterOrderIso hNM)
      (restrictSubposet R {y : M | (y : P) ∈ N} (restrictSubposet R M x)) := by
  let lhs : MoebiusAlgebra R P →ₗ[R] MoebiusAlgebra R N := ↑(restrictSubposet R N)
  let j₁ : MoebiusAlgebra R P →ₗ[R] MoebiusAlgebra R M := ↑(restrictSubposet R M)
  let j₂ : MoebiusAlgebra R M →ₗ[R] MoebiusAlgebra R {y : M | (y : P) ∈ N} :=
    ↑(restrictSubposet R {y : M | (y : P) ∈ N})
  have hlin : lhs = (mapOrderIso R (subposetInterOrderIso hNM)).toLinearEquiv.toLinearMap.comp
      (j₂.comp j₁) := idemBasis.ext fun a ↦ by
    simp only [lhs, j₁, j₂, LinearMap.comp_apply, LinearMap.coe_ofClass,
      LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply, idemBasis_apply]
    by_cases haN : a ∈ N
    · have haM : a ∈ M := hNM haN
      have haNM : (⟨a, haM⟩ : M) ∈ {y : M | (y : P) ∈ N} := haN
      rw [restrictSubposet_idem_of_mem haN, restrictSubposet_idem_of_mem haM,
        restrictSubposet_idem_of_mem haNM, mapOrderIso_idem]
      rfl
    · rw [restrictSubposet_idem_of_notMem haN]
      by_cases haM : a ∈ M
      · have haNM : (⟨a, haM⟩ : M) ∉ {y : M | (y : P) ∈ N} := haN
        rw [restrictSubposet_idem_of_mem haM, restrictSubposet_idem_of_notMem haNM, map_zero]
      · rw [restrictSubposet_idem_of_notMem haM, map_zero, map_zero]
  exact LinearMap.congr_fun hlin x

/-- **Nested subposet restriction of `embedSubposetLinear`**: when `N ⊆ M`, restricting
`embedSubposetLinear R M x` to `N` commutes with restricting `x : MoebiusAlgebra R M` to
`{y : M | (y : P) ∈ N} ≃o N`. -/
theorem restrictSubposet_embedSubposetLinear_of_subset {M N : Set P} [LocallyFiniteOrderBot M]
    [LocallyFiniteOrderBot N] [LocallyFiniteOrderBot {y : M | (y : P) ∈ N}] (hNM : N ⊆ M)
    (x : MoebiusAlgebra R M) : restrictSubposet R N (embedSubposetLinear R M x) =
      mapOrderIso R (subposetInterOrderIso hNM) (restrictSubposet R {y : M | (y : P) ∈ N} x) := by
  rw [restrictSubposet_of_subset hNM, restrictSubposet_embedSubposetLinear]

@[simp, grind =]
theorem restrictSubposet_embedSubposetLinear_idem_of_mem {M N : Set P} [LocallyFiniteOrderBot M]
    [LocallyFiniteOrderBot N] (hNM : N ⊆ M) {a : M} (ha : (a : P) ∈ N) :
    restrictSubposet R N (embedSubposetLinear R M (idem R a)) = idem R (⟨(a : P), ha⟩ : N) := by
  classical
  let _ : LocallyFiniteOrderBot {y : M | (y : P) ∈ N} :=
    Subtype.instLocallyFiniteOrderBot (fun y : M ↦ (y : P) ∈ N)
  have ha' : a ∈ {y : M | (y : P) ∈ N} := ha
  rw [restrictSubposet_embedSubposetLinear_of_subset hNM, restrictSubposet_idem_of_mem ha',
    mapOrderIso_idem]
  rfl

/-- **Vanishing of non-`N` subposet idempotents under `restrictSubposet R N`**: when `N ⊆ M` and
`a : M` satisfies `(a : P) ∉ N`, `restrictSubposet R N (embedSubposetLinear R M (idem R a)) = 0`.
-/
@[simp, grind =]
theorem restrictSubposet_embedSubposetLinear_idem_of_notMem {M N : Set P} [LocallyFiniteOrderBot M]
    [LocallyFiniteOrderBot N] (hNM : N ⊆ M) {a : M} (ha : (a : P) ∉ N) :
    restrictSubposet R N (embedSubposetLinear R M (idem R a)) = 0 := by
  classical
  let _ : LocallyFiniteOrderBot {y : M | (y : P) ∈ N} :=
    Subtype.instLocallyFiniteOrderBot (fun y : M ↦ (y : P) ∈ N)
  have ha' : a ∉ {y : M | (y : P) ∈ N} := ha
  rw [restrictSubposet_embedSubposetLinear_of_subset hNM, restrictSubposet_idem_of_notMem ha',
    map_zero]

end SubposetLemmas

end MoebiusAlgebra

/-! ### 5. Meet-semigroup algebra (`PaperLib.Order.MeetSemigroupAlgebra`) and meet isomorphism -/

/-- Type wrapper equipping a meet-semilattice `P` with multiplication `a * b = a ⊓ b`. -/
@[ext]
structure InfSemigroup (P : Type*) where
  /-- Underlying element of `P`. -/
  val : P

namespace InfSemigroup

/-- Canonical equivalence `InfSemigroup P ≃ P`. -/
@[expose]
def equiv (P : Type*) : InfSemigroup P ≃ P :=
  ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Commutative semigroup structure on `InfSemigroup P` given by `(a * b).val = a.val ⊓ b.val`. -/
instance instCommSemigroup {P : Type*} [SemilatticeInf P] : CommSemigroup (InfSemigroup P) where
  mul a b := ⟨a.val ⊓ b.val⟩
  mul_assoc a b c := InfSemigroup.ext (inf_assoc a.val b.val c.val)
  mul_comm a b := InfSemigroup.ext (inf_comm a.val b.val)

/-- Commutative monoid structure on `InfSemigroup P` with `1 = ⟨⊤⟩` when `[OrderTop P]`. -/
instance instCommMonoid {P : Type*} [SemilatticeInf P] [OrderTop P] :
    CommMonoid (InfSemigroup P) where
  one := ⟨⊤⟩
  one_mul a := InfSemigroup.ext (top_inf_eq a.val)
  mul_one a := InfSemigroup.ext (inf_top_eq a.val)

end InfSemigroup

/-- Explicit meet-convolution semigroup algebra $(R P, \wedge) = R[\mathrm{InfSemigroup}\, P]$. -/
abbrev MeetSemigroupAlgebra (R P : Type*) [Semiring R] :=
  MonoidAlgebra R (InfSemigroup P)

namespace MeetSemigroupAlgebra

/-- Standard generator `of R a` in `MeetSemigroupAlgebra R P`. -/
noncomputable def of (R : Type*) [Semiring R] {P : Type*} (a : P) : MeetSemigroupAlgebra R P :=
  MonoidAlgebra.single ⟨a⟩ 1

@[simp, grind =]
theorem of_mul_of {R P : Type*} [Semiring R] [SemilatticeInf P] (a b : P) :
    of R a * of R b = of R (a ⊓ b) := by
  simp [of, MonoidAlgebra.single_mul_single]; rfl

/-- Canonical `R`-linear equivalence `MeetSemigroupAlgebra R P ≃ₗ[R] (P →₀ R)`. -/
noncomputable def linearEquivFinsupp {R P : Type*} [Semiring R] :
    MeetSemigroupAlgebra R P ≃ₗ[R] (P →₀ R) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (Finsupp.domLCongr (InfSemigroup.equiv P))

@[simp, grind =]
theorem linearEquivFinsupp_of {R P : Type*} [Semiring R] (a : P) :
    linearEquivFinsupp (of R a) = Finsupp.single a 1 := by
  simp [linearEquivFinsupp, of, InfSemigroup.equiv]

end MeetSemigroupAlgebra

namespace MoebiusAlgebra

section MeetSemilattice

variable {R P : Type*} [CommRing R] [SemilatticeInf P] [LocallyFiniteOrderBot P]

/-- **Meet-semilattice multiplication law**: `of R a * of R b = of R (a ⊓ b)`. -/
theorem of_mul_of_eq_inf (a b : P) : of R a * of R b = of R (a ⊓ b) := by
  rw [of_mul_of, commonLowerFinset_eq_Iic_inf, ← of_eq_sum_Iic_idem]

/-- Underlying `R`-linear equivalence `MoebiusAlgebra R P ≃ₗ[R] MeetSemigroupAlgebra R P`. -/
noncomputable def meetSemigroupLinearEquiv : MoebiusAlgebra R P ≃ₗ[R] MeetSemigroupAlgebra R P :=
  linearEquivFinsupp.trans MeetSemigroupAlgebra.linearEquivFinsupp.symm

@[simp, grind =]
theorem meetSemigroupLinearEquiv_of (a : P) :
    meetSemigroupLinearEquiv (of R a) = MeetSemigroupAlgebra.of R a :=
  MeetSemigroupAlgebra.linearEquivFinsupp.injective (by simp [meetSemigroupLinearEquiv])

/-- Multiplicativity of `meetSemigroupLinearEquiv`. -/
theorem meetSemigroupLinearEquiv_mul (x y : MoebiusAlgebra R P) :
    meetSemigroupLinearEquiv (x * y) =
      meetSemigroupLinearEquiv x * meetSemigroupLinearEquiv y :=
  map_mul_of_basis meetSemigroupLinearEquiv.toLinearMap (fun a b ↦ by
    simp only [LinearEquiv.coe_toLinearMap, of_mul_of_eq_inf, meetSemigroupLinearEquiv_of,
      MeetSemigroupAlgebra.of_mul_of]) x y

/-- **Meet-semigroup algebra isomorphism**:
`MoebiusAlgebra R P ≃ₐ[R] MeetSemigroupAlgebra R P`. -/
noncomputable def meetSemigroupEquiv : MoebiusAlgebra R P ≃ₐ[R] MeetSemigroupAlgebra R P :=
  AlgEquiv.ofLinearEquiv meetSemigroupLinearEquiv meetSemigroupLinearEquiv_mul

@[simp, grind =]
theorem meetSemigroupEquiv_of (a : P) :
    meetSemigroupEquiv (of R a) = MeetSemigroupAlgebra.of R a :=
  meetSemigroupLinearEquiv_of a

@[simp, grind =]
theorem linearEquivFinsupp_meetSemigroupEquiv (x : MoebiusAlgebra R P) :
    MeetSemigroupAlgebra.linearEquivFinsupp (meetSemigroupEquiv x) = x.toFinsupp := by
  simp [meetSemigroupEquiv, meetSemigroupLinearEquiv]

end MeetSemilattice

/-! ### 6. Concrete non-vacuity and subposet witnesses on `Fin 2 × Fin 2` over `ℤ` -/

section Benchmark

private theorem fin2_prod_idem_and_subposet_witness :
    idem ℤ ((1, 1) : Fin 2 × Fin 2) = of ℤ (1, 1) - of ℤ (1, 0) - of ℤ (0, 1) + of ℤ (0, 0) ∧
      of ℤ ((1, 0) : Fin 2 × Fin 2) * of ℤ (0, 1) = of ℤ (0, 0) ∧
      (¬ ∃ b : {x : Fin 2 × Fin 2 | x ≠ (0, 0)}, ∀ x, b ≤ x) ∧
      of ℤ (⟨(1, 0), by decide⟩ : {x : Fin 2 × Fin 2 | x ≠ (0, 0)}) *
          of ℤ ⟨(0, 1), by decide⟩ = 0 := by
  refine ⟨?_, by rw [of_mul_of_eq_inf]; rfl, ?_, ?_⟩
  · refine EquivLike.injective solomonGreeneEquiv ?_
    rw [map_add, map_sub, map_sub, solomonGreeneEquiv_idem,
      solomonGreeneEquiv_of, solomonGreeneEquiv_of, solomonGreeneEquiv_of, solomonGreeneEquiv_of]
    ext ⟨i, j⟩
    simp only [OrthogonalIdemAlgebra.toFinsupp_add, OrthogonalIdemAlgebra.toFinsupp_sub,
      add_apply, sub_apply]
    fin_cases i <;> fin_cases j <;> simp [Prod.le_def]
  · rintro ⟨⟨b, hb⟩, hbot⟩
    have h1 : b ≤ (1, 0) := hbot ⟨(1, 0), by decide⟩
    have h2 : b ≤ (0, 1) := hbot ⟨(0, 1), by decide⟩
    exact hb (Prod.ext (Fin.ext (Nat.eq_zero_of_le_zero h2.1))
      (Fin.ext (Nat.eq_zero_of_le_zero h1.2)))
  · rw [of_mul_of]
    have hempty : commonLowerFinset (⟨(1, 0), by decide⟩ : {x : Fin 2 × Fin 2 | x ≠ (0, 0)})
        ⟨(0, 1), by decide⟩ = ∅ := by
      ext ⟨c, hc⟩
      simp only [mem_commonLowerFinset, Finset.notMem_empty, iff_false, not_and]
      exact fun h1 h2 ↦ hc (Prod.ext (Fin.ext (Nat.eq_zero_of_le_zero h2.1))
        (Fin.ext (Nat.eq_zero_of_le_zero h1.2)))
    rw [hempty, Finset.sum_empty]

end Benchmark

end MoebiusAlgebra

end PaperLib.Order

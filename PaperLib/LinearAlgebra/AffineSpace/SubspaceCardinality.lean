module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Direction Equivalences, Cardinality of Affine Subspaces, and Constant-Sum Hyperplanes

This module constructs the canonical basepoint translation equivalence between a nonempty affine
subspace and its direction submodule, deduces set-theoretic finiteness and cardinal-power
cardinality formulas over division rings, and develops the coordinate-elimination bijection and
dimension theory for constant-sum level sets and constant-sum affine hyperplanes in finitely
indexed coordinate spaces, bridging the zero-sum direction submodule to
`TauCeti.singleParityCheckCode`.

## Main declarations
- `AffineSubspace.directionEquiv`: canonical translation bijection `s.direction ≃ s` determined by a
  basepoint `p ∈ s`.
- `AffineSubspace.finite_iff_finite_direction`,
  `AffineSubspace.lift_cardinalMk_eq_lift_cardinalMk_direction`,
  `AffineSubspace.cardinalMk_eq_cardinalMk_direction`,
  `AffineSubspace.natCard_eq_natCard_direction`, `AffineSubspace.card_eq_card_direction`:
  finiteness and set-theoretic (`Cardinal.mk`) as well as finite (`Nat.card`, `Fintype.card`)
  cardinality transfer between a nonempty affine subspace and its direction submodule.
- `AffineSubspace.lift_cardinalMk_eq_pow_finrank_direction`,
  `AffineSubspace.exists_lift_cardinalMk_eq_pow`,
  `AffineSubspace.cardinalMk_eq_pow_finrank_direction`,
  `AffineSubspace.exists_cardinalMk_eq_pow`, `AffineSubspace.natCard_eq_pow_finrank_direction`,
  `AffineSubspace.exists_natCard_eq_pow`, `AffineSubspace.card_eq_pow_finrank_direction`,
  `AffineSubspace.fintypeCard_eq_pow_finrank_direction`: set-theoretic
  (`Cardinal.mk s = Cardinal.mk K ^ Module.finrank K s.direction`) and finite (`Nat.card`,
  `Fintype.card`) power cardinality formulas over division rings.
- `sumEqEquivCompl`, `Submodule.zeroSum`, `Submodule.zeroSum_self_eq_singleParityCheckCode`,
  `Submodule.zeroSumLinearEquivCompl`: coordinate-elimination bijection
  `{f : I → A // ∑ i : I, f i = a} ≃ ({i : I // i ≠ i₀} → A)` over any additive commutative group,
  zero-sum submodule `Submodule.zeroSum R M I` over any semiring $R$ and additive commutative monoid
  $M$ (bridged at $M = R$ to `TauCeti.singleParityCheckCode R I`), and $R$-linear isomorphism
  `Submodule.zeroSum R M I ≃ₗ[R] ({i : I // i ≠ i₀} → M)` over any semiring $R$ and additive
  commutative group $M$, together with `lift_cardinalMk_sum_eq_pow_card_sub_one`,
  `cardinalMk_sum_eq_pow_card_sub_one`, `natCard_sum_eq_pow_card_sub_one`,
  `card_sum_eq_pow_card_sub_one`, and `fintypeCard_sum_eq_pow_card_sub_one`.
- `AffineSubspace.sumEq`: constant-sum affine hyperplane `{f : I → R | ∑ i : I, f i = a}` in
  `I → R`, with `AffineSubspace.mem_direction_sumEq_iff`,
  `AffineSubspace.direction_sumEq_eq_zeroSum`,
  `AffineSubspace.direction_sumEq_eq_singleParityCheckCode`,
  `AffineSubspace.directionSumEqLinearEquivCompl`, `AffineSubspace.finrank_direction_sumEq`,
  `AffineSubspace.lift_cardinalMk_sumEq`, `AffineSubspace.cardinalMk_sumEq`,
  `AffineSubspace.natCard_sumEq`, `AffineSubspace.card_sumEq`, and
  `AffineSubspace.fintypeCard_sumEq`.
- `AffineSubspace.cardinalMk_sumEq_zmod_three`, `AffineSubspace.natCard_sumEq_zmod_three`,
  `AffineSubspace.finrank_direction_sumEq_zmod_three`,
  `AffineSubspace.instNontrivialSumEqZModThree`, `AffineSubspace.nontrivial_sumEq_zmod_three`,
  `AffineSubspace.zero_notMem_sumEq_zmod_three_one`: concrete realization and non-vacuity /
  non-tautology witnesses on `AffineSubspace.sumEq (ZMod 3) (Fin 3) 1`.

## References

* Xiang-dong Hou, *Some Algebraic Questions about the Reed-Muller Code*, arXiv:2209.00169 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

section DirectionEquivalence

namespace AffineSubspace

section ArbitraryUniverses

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- For an affine subspace $s$ of an affine space $P$ over a left $k$-module $V$ and a basepoint
$p \in s$, `AffineSubspace.directionEquiv s hp` is the canonical translation bijection from the
direction submodule `s.direction` onto `s` sending $v$ to $v +ᵥ p$, with inverse sending $q \in s$
to $q -ᵥ p$. -/
def directionEquiv (s : AffineSubspace k P) {p : P} (hp : p ∈ s) : s.direction ≃ s where
  toFun v := ⟨(v : V) +ᵥ p, vadd_mem_of_mem_direction v.property hp⟩
  invFun q := ⟨(q : P) -ᵥ p, vsub_mem_direction q.property hp⟩
  left_inv v := Subtype.ext (vadd_vsub (v : V) p)
  right_inv q := Subtype.ext (vsub_vadd (q : P) p)

/-- Definitional unfolding of `AffineSubspace.directionEquiv` as basepoint translation
$v \mapsto v +ᵥ p$ with inverse $q \mapsto q -ᵥ p$. -/
lemma directionEquiv_def (s : AffineSubspace k P) {p : P} (hp : p ∈ s) :
    s.directionEquiv hp =
      { toFun := fun v ↦ ⟨(v : V) +ᵥ p, vadd_mem_of_mem_direction v.property hp⟩
        invFun := fun q ↦ ⟨(q : P) -ᵥ p, vsub_mem_direction q.property hp⟩
        left_inv := fun v ↦ Subtype.ext (vadd_vsub (v : V) p)
        right_inv := fun q ↦ Subtype.ext (vsub_vadd (q : P) p) } :=
  rfl

/-- Evaluating `AffineSubspace.directionEquiv` at $v \in s.\mathrm{direction}$ in the ambient space
$P$ yields $v +ᵥ p$. -/
@[simp, grind =]
lemma coe_directionEquiv_apply (s : AffineSubspace k P) {p : P} (hp : p ∈ s)
    (v : s.direction) : ((s.directionEquiv hp v : s) : P) = (v : V) +ᵥ p :=
  rfl

/-- Evaluating the inverse of `AffineSubspace.directionEquiv` at $q \in s$ in the ambient module
$V$ yields $q -ᵥ p$. -/
@[simp, grind =]
lemma coe_directionEquiv_symm_apply (s : AffineSubspace k P) {p : P} (hp : p ∈ s)
    (q : s) : ((s.directionEquiv hp).symm q : V) = (q : P) -ᵥ p :=
  rfl

/-- Evaluating `AffineSubspace.directionEquiv` at the zero vector of `s.direction` recovers the
basepoint $\langle p, hp\rangle \in s$. -/
@[simp, grind =]
lemma directionEquiv_zero (s : AffineSubspace k P) {p : P} (hp : p ∈ s) :
    s.directionEquiv hp 0 = ⟨p, hp⟩ := by
  ext
  simp

/-- Evaluating the inverse of `AffineSubspace.directionEquiv` at the basepoint
$\langle p, hp\rangle$ yields $0 \in s.\mathrm{direction}$. -/
@[simp, grind =]
lemma directionEquiv_symm_self (s : AffineSubspace k P) {p : P} (hp : p ∈ s) :
    (s.directionEquiv hp).symm ⟨p, hp⟩ = 0 := by
  ext
  simp

/-- A nonempty affine subspace $s$ is finite if and only if its direction submodule `s.direction` is
finite. -/
theorem finite_iff_finite_direction {s : AffineSubspace k P} (hs : (s : Set P).Nonempty) :
    Finite s ↔ Finite s.direction := by
  obtain ⟨p, hp⟩ := hs
  exact (s.directionEquiv hp).symm.finite_iff

/-- If the direction submodule `s.direction` of an affine subspace $s$ is finite, then $s$ is
finite (whether $s$ is empty or nonempty). -/
theorem finite_of_finite_direction (s : AffineSubspace k P) [Finite s.direction] : Finite s := by
  rcases s.eq_bot_or_nonempty with rfl | hs
  · infer_instance
  · exact (finite_iff_finite_direction hs).mpr inferInstance

/-- If a nonempty affine subspace $s$ is finite, then its direction submodule `s.direction` is
finite. -/
theorem finite_direction_of_finite {s : AffineSubspace k P} (hs : (s : Set P).Nonempty)
    [Finite s] : Finite s.direction :=
  (finite_iff_finite_direction hs).mp inferInstance

/-- For any nonempty affine subspace $s$, `Nat.card s` equals `Nat.card s.direction` (both clamping
to $0$ when $s$ is infinite). -/
theorem natCard_eq_natCard_direction {s : AffineSubspace k P} (hs : (s : Set P).Nonempty) :
    Nat.card s = Nat.card s.direction := by
  obtain ⟨p, hp⟩ := hs
  exact Nat.card_congr (s.directionEquiv hp).symm

/-- For any nonempty finite affine subspace $s$, `Fintype.card s` equals
`Fintype.card s.direction`. -/
theorem card_eq_card_direction {s : AffineSubspace k P} (hs : (s : Set P).Nonempty)
    [Fintype s] [Fintype s.direction] : Fintype.card s = Fintype.card s.direction := by
  obtain ⟨p, hp⟩ := hs
  exact Fintype.card_congr (s.directionEquiv hp).symm

end ArbitraryUniverses

/-- For any nonempty affine subspace $s$ of an affine space $P$ modeled on a left $k$-module $V$,
the universe-lifted set-theoretic cardinality `Cardinal.mk s` equals the universe-lifted
set-theoretic cardinality `Cardinal.mk s.direction` of its direction submodule. -/
theorem lift_cardinalMk_eq_lift_cardinalMk_direction {k : Type*} {V : Type u} {P : Type v}
    [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] {s : AffineSubspace k P}
    (hs : (s : Set P).Nonempty) :
    Cardinal.lift.{u, v} (Cardinal.mk s) =
      Cardinal.lift.{v, u} (Cardinal.mk s.direction) := by
  obtain ⟨p, hp⟩ := hs
  exact Cardinal.mk_congr_lift (s.directionEquiv hp).symm

/-- For any nonempty affine subspace $s$ of an affine space $P$ modeled on a left $k$-module $V$ in
the same universe, the set-theoretic cardinality `Cardinal.mk s` equals
`Cardinal.mk s.direction`. -/
theorem cardinalMk_eq_cardinalMk_direction {k : Type*} {V P : Type u}
    [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] {s : AffineSubspace k P}
    (hs : (s : Set P).Nonempty) :
    Cardinal.mk s = Cardinal.mk s.direction := by
  obtain ⟨p, hp⟩ := hs
  exact Cardinal.mk_congr (s.directionEquiv hp).symm

end AffineSubspace

end DirectionEquivalence

section DivisionRingCardinality

namespace AffineSubspace

/-- Let $K$ be a division ring, let $V$ be a left $K$-vector space, let $P$ be an affine space over
$V$, and let $s \subseteq P$ be a nonempty affine subspace over $K$ whose direction submodule
`s.direction` is finitely generated over $K$. Then the universe-lifted set-theoretic cardinality
`Cardinal.mk s` equals the universe-lifted cardinal power
`Cardinal.mk K ^ Module.finrank K s.direction`. -/
theorem lift_cardinalMk_eq_pow_finrank_direction {K : Type u} {V : Type v} {P : Type w}
    [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P] {s : AffineSubspace K P}
    (hs : (s : Set P).Nonempty) [Module.Finite K s.direction] :
    Cardinal.lift.{u, w} (Cardinal.mk s) =
      Cardinal.lift.{w, u} (Cardinal.mk K ^ Module.finrank K s.direction) := by
  obtain ⟨p, hp⟩ := hs
  let b := IsNoetherian.finsetBasis K s.direction
  have hcard : Fintype.card (IsNoetherian.finsetBasisIndex K s.direction) =
      Module.finrank K s.direction := (Module.finrank_eq_card_basis b).symm
  have heq : Nonempty (s ≃ (Fin (Module.finrank K s.direction) → K)) :=
    ⟨(s.directionEquiv hp).symm.trans <| b.equivFun.toEquiv.trans <|
      Equiv.arrowCongr (Fintype.equivFinOfCardEq hcard) (Equiv.refl K)⟩
  rw [Cardinal.lift_mk_eq'.mpr heq, Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_fin,
    Cardinal.lift_natCast, Cardinal.power_natCast]

/-- Over any division ring $K$, the universe-lifted set-theoretic cardinality `Cardinal.mk s` of a
nonempty affine subspace $s$ with finitely generated direction `s.direction` is a natural power of
`Cardinal.mk K`. -/
theorem exists_lift_cardinalMk_eq_pow {K : Type u} {V : Type v} {P : Type w}
    [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P] {s : AffineSubspace K P}
    (hs : (s : Set P).Nonempty) [Module.Finite K s.direction] :
    ∃ d : ℕ, Cardinal.lift.{u, w} (Cardinal.mk s) = Cardinal.lift.{w, u} (Cardinal.mk K ^ d) :=
  ⟨Module.finrank K s.direction, lift_cardinalMk_eq_pow_finrank_direction hs⟩

/-- Let $K$ be a division ring, let $V$ be a left $K$-vector space, let $P$ be an affine space over
$V$ in the same universe as $K$, and let $s \subseteq P$ be a nonempty affine subspace over $K$
whose direction submodule `s.direction` is finitely generated over $K$. Then the set-theoretic
cardinality `Cardinal.mk s` equals `Cardinal.mk K ^ Module.finrank K s.direction`. -/
theorem cardinalMk_eq_pow_finrank_direction {K : Type u} {V : Type*} {P : Type u}
    [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P] {s : AffineSubspace K P}
    (hs : (s : Set P).Nonempty) [Module.Finite K s.direction] :
    Cardinal.mk s = Cardinal.mk K ^ Module.finrank K s.direction := by
  simpa using lift_cardinalMk_eq_pow_finrank_direction hs

/-- Over any division ring $K$, for any nonempty affine subspace $s$ of an affine space $P$ in the
same universe as $K$ with finitely generated direction `s.direction`, the set-theoretic cardinality
`Cardinal.mk s` is a natural power of `Cardinal.mk K`. -/
theorem exists_cardinalMk_eq_pow {K : Type u} {V : Type*} {P : Type u}
    [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P] {s : AffineSubspace K P}
    (hs : (s : Set P).Nonempty) [Module.Finite K s.direction] :
    ∃ d : ℕ, Cardinal.mk s = Cardinal.mk K ^ d :=
  ⟨Module.finrank K s.direction, cardinalMk_eq_pow_finrank_direction hs⟩

section ArbitraryUniverses

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- Let $K$ be a division ring, let $V$ be a left $K$-vector space, let $P$ be an affine space over
$V$, and let $s \subseteq P$ be a nonempty affine subspace over $K$ whose direction submodule
`s.direction` is finitely generated over $K$. Then
`Nat.card s = Nat.card K ^ Module.finrank K s.direction`. -/
theorem natCard_eq_pow_finrank_direction {s : AffineSubspace K P} (hs : (s : Set P).Nonempty)
    [Module.Finite K s.direction] :
    Nat.card s = Nat.card K ^ Module.finrank K s.direction := by
  rw [natCard_eq_natCard_direction hs, Module.natCard_eq_pow_finrank (K := K)]

/-- Over any division ring $K$, `Nat.card s` for a nonempty affine subspace $s$ with finitely
generated direction `s.direction` is a natural power of `Nat.card K`. -/
theorem exists_natCard_eq_pow {s : AffineSubspace K P} (hs : (s : Set P).Nonempty)
    [Module.Finite K s.direction] :
    ∃ d : ℕ, Nat.card s = Nat.card K ^ d :=
  ⟨Module.finrank K s.direction, natCard_eq_pow_finrank_direction hs⟩

/-- Over a finite division ring $K$, if the direction submodule `s.direction` of an affine subspace
$s$ is finitely generated over $K$, then `s.direction` is a finite type. -/
theorem finite_direction_of_moduleFinite [Finite K] (s : AffineSubspace K P)
    [Module.Finite K s.direction] : Finite s.direction :=
  Module.finite_of_finite K

/-- Over a finite division ring $K$, if the direction submodule `s.direction` of an affine subspace
$s$ is finitely generated over $K$, then $s$ is a finite type. -/
theorem finite_of_moduleFinite [Finite K] (s : AffineSubspace K P)
    [Module.Finite K s.direction] : Finite s := by
  have : Finite s.direction := finite_direction_of_moduleFinite s
  exact finite_of_finite_direction s

/-- Over a finite division ring $K$ equipped with `[Fintype K]`, `Nat.card s` for a nonempty affine
subspace $s$ with finitely generated direction equals
`Fintype.card K ^ Module.finrank K s.direction`. -/
theorem card_eq_pow_finrank_direction [Fintype K] {s : AffineSubspace K P}
    (hs : (s : Set P).Nonempty) [Module.Finite K s.direction] :
    Nat.card s = Fintype.card K ^ Module.finrank K s.direction := by
  rw [natCard_eq_pow_finrank_direction hs, Nat.card_eq_fintype_card]

/-- Over a finite division ring $K$ equipped with `[Fintype K]`, for any nonempty finite affine
subspace $s$ with finitely generated direction,
`Fintype.card s = Fintype.card K ^ Module.finrank K s.direction`. -/
theorem fintypeCard_eq_pow_finrank_direction [Fintype K] {s : AffineSubspace K P}
    (hs : (s : Set P).Nonempty) [Fintype s] [Module.Finite K s.direction] :
    Fintype.card s = Fintype.card K ^ Module.finrank K s.direction := by
  rw [← Nat.card_eq_fintype_card, card_eq_pow_finrank_direction hs]

end ArbitraryUniverses

end AffineSubspace

end DivisionRingCardinality

section CoordinateSumLevelSet

section ArbitraryUniverses

variable {A I : Type*} [AddCommGroup A] [Fintype I]

/-- For an additive commutative group $A$, a finite index type $I$ with decidable equality, a
distinguished index $i_0 \in I$, and an element $a \in A$, the tuple sending $i_0$ to
$a - \sum_{j \ne i_0} g(j)$ and $i \ne i_0$ to $g(i)$ has total coordinate sum $a$. -/
lemma sum_dite_eq_self [DecidableEq I] (i₀ : I) (a : A) (g : {i : I // i ≠ i₀} → A) :
    (∑ i : I, if h : i = i₀ then a - ∑ j : {i : I // i ≠ i₀}, g j else g ⟨i, h⟩) = a := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  simp only [↓reduceDIte]
  have hsum :
      (∑ j : {i : I // i ≠ i₀},
        (if h : j.val = i₀ then a - ∑ k : {i : I // i ≠ i₀}, g k else g ⟨j.val, h⟩)) =
        ∑ j : {i : I // i ≠ i₀}, g j :=
    Fintype.sum_congr _ _ fun j ↦ by simp [j.property]
  rw [hsum, sub_add_cancel]

/-- For an additive commutative group $A$, a finite index type $I$ with decidable equality, a
distinguished index $i_0 \in I$, and an element $a \in A$, `sumEqEquivCompl i₀ a` is the
coordinate-elimination bijection from `{f : I → A // ∑ i : I, f i = a}` onto
`{i : I // i ≠ i₀} → A` given by restricting $f$ away from $i_0$, with inverse reconstructing the
$i_0$-coordinate as $a - \sum_{j \ne i_0} g(j)$. -/
def sumEqEquivCompl [DecidableEq I] (i₀ : I) (a : A) :
    {f : I → A // ∑ i : I, f i = a} ≃ ({i : I // i ≠ i₀} → A) where
  toFun f j := f.val j.val
  invFun g :=
    ⟨fun i ↦ if h : i = i₀ then a - ∑ j : {i : I // i ≠ i₀}, g j else g ⟨i, h⟩,
      sum_dite_eq_self i₀ a g⟩
  left_inv f := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceDIte, sub_eq_iff_eq_add]
      exact f.property.symm.trans (Fintype.sum_eq_add_sum_subtype_ne f.val i)
    · simp [hi]
  right_inv g := by
    ext j
    simp [j.property]

/-- Definitional unfolding of `sumEqEquivCompl` via coordinate restriction away from $i_0$ and
reconstruction of the $i_0$-coordinate as $a - \sum_{j \ne i_0} g(j)$. -/
lemma sumEqEquivCompl_def [DecidableEq I] (i₀ : I) (a : A) :
    sumEqEquivCompl i₀ a =
      { toFun := fun f j ↦ f.val j.val
        invFun := fun g ↦
          ⟨fun i ↦ if h : i = i₀ then a - ∑ j : {i : I // i ≠ i₀}, g j else g ⟨i, h⟩,
            sum_dite_eq_self i₀ a g⟩
        left_inv := (sumEqEquivCompl i₀ a).left_inv
        right_inv := (sumEqEquivCompl i₀ a).right_inv } :=
  rfl

/-- Applying `sumEqEquivCompl` restricts a constant-sum tuple $f$ to coordinates $j \ne i_0$. -/
@[simp, grind =]
lemma sumEqEquivCompl_apply [DecidableEq I] (i₀ : I) (a : A)
    (f : {f : I → A // ∑ i : I, f i = a}) (j : {i : I // i ≠ i₀}) :
    sumEqEquivCompl i₀ a f j = f.val j.val :=
  rfl

/-- Evaluating the inverse of `sumEqEquivCompl` at $g$ and coordinate $i \in I$ gives
$a - \sum_{j \ne i_0} g(j)$ when $i = i_0$ and $g(i)$ otherwise. -/
lemma coe_sumEqEquivCompl_symm_apply [DecidableEq I] (i₀ : I) (a : A)
    (g : {i : I // i ≠ i₀} → A) (i : I) :
    ((sumEqEquivCompl i₀ a).symm g : I → A) i =
      if h : i = i₀ then a - ∑ j : {i : I // i ≠ i₀}, g j else g ⟨i, h⟩ :=
  rfl

/-- At the distinguished coordinate $i_0$, the inverse of `sumEqEquivCompl` evaluates to
$a - \sum_{j \ne i_0} g(j)$. -/
@[simp, grind =]
lemma sumEqEquivCompl_symm_apply_self [DecidableEq I] (i₀ : I) (a : A)
    (g : {i : I // i ≠ i₀} → A) :
    ((sumEqEquivCompl i₀ a).symm g : I → A) i₀ = a - ∑ j : {i : I // i ≠ i₀}, g j := by
  simp [coe_sumEqEquivCompl_symm_apply]

/-- At any coordinate $i \ne i_0$, the inverse of `sumEqEquivCompl` evaluates to $g(i)$. -/
@[simp, grind =]
lemma sumEqEquivCompl_symm_apply_of_ne [DecidableEq I] (i₀ : I) (a : A)
    (g : {i : I // i ≠ i₀} → A) {i : I} (hi : i ≠ i₀) :
    ((sumEqEquivCompl i₀ a).symm g : I → A) i = g ⟨i, hi⟩ := by
  simp [coe_sumEqEquivCompl_symm_apply, hi]

/-- For any nonempty finite index type $I$ and any $a \in A$, the constant-sum level set
`{f : I → A // ∑ i : I, f i = a}` is nonempty. -/
theorem nonempty_subtype_sum_eq (hI : Nonempty I) (a : A) :
    Nonempty {f : I → A // ∑ i : I, f i = a} := by
  classical
  obtain ⟨i₀⟩ := hI
  exact ⟨(sumEqEquivCompl i₀ a).symm 0⟩

/-- For any additive commutative group $A$, any nonempty finite index type $I$, and any $a \in A$,
`Nat.card {f : I → A // ∑ i : I, f i = a}` equals `Nat.card A ^ (Fintype.card I - 1)`. -/
theorem natCard_sum_eq_pow_card_sub_one (hI : Nonempty I) (a : A) :
    Nat.card {f : I → A // ∑ i : I, f i = a} = Nat.card A ^ (Fintype.card I - 1) := by
  classical
  obtain ⟨i₀⟩ := hI
  rw [Nat.card_congr (sumEqEquivCompl i₀ a), Nat.card_fun,
    Nat.card_eq_fintype_card (α := {i : I // i ≠ i₀}),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Over a finite additive commutative group $A$ and a finite index type $I$, the constant-sum
subtype `{f : I → A // ∑ i : I, f i = a}` is finite. -/
theorem finite_subtype_sum_eq [Finite A] (a : A) :
    Finite {f : I → A // ∑ i : I, f i = a} :=
  Subtype.finite

/-- Over a finite additive commutative group $A$ equipped with `[Fintype A]` and a nonempty finite
index type $I$,
`Nat.card {f : I → A // ∑ i : I, f i = a} = Fintype.card A ^ (Fintype.card I - 1)`. -/
theorem card_sum_eq_pow_card_sub_one [Fintype A] (hI : Nonempty I) (a : A) :
    Nat.card {f : I → A // ∑ i : I, f i = a} = Fintype.card A ^ (Fintype.card I - 1) := by
  rw [natCard_sum_eq_pow_card_sub_one hI a, Nat.card_eq_fintype_card]

/-- Over a finite additive commutative group $A$ equipped with `[Fintype A]` and a nonempty finite
index type $I$, for any finite instance on `{f : I → A // ∑ i : I, f i = a}`, its `Fintype.card`
equals `Fintype.card A ^ (Fintype.card I - 1)`. -/
theorem fintypeCard_sum_eq_pow_card_sub_one [Fintype A] (hI : Nonempty I) (a : A)
    [Fintype {f : I → A // ∑ i : I, f i = a}] :
    Fintype.card {f : I → A // ∑ i : I, f i = a} = Fintype.card A ^ (Fintype.card I - 1) := by
  rw [← Nat.card_eq_fintype_card, card_sum_eq_pow_card_sub_one hI a]

end ArbitraryUniverses

/-- For any additive commutative group $A$, any nonempty finite index type $I$, and any $a \in A$,
the set-theoretic cardinality `Cardinal.mk {f : I → A // ∑ i : I, f i = a}` equals the
universe-lifted cardinal power `Cardinal.lift (Cardinal.mk A ^ (Fintype.card I - 1))`. -/
theorem lift_cardinalMk_sum_eq_pow_card_sub_one {A : Type u} {I : Type v}
    [AddCommGroup A] [Fintype I] (hI : Nonempty I) (a : A) :
    Cardinal.mk {f : I → A // ∑ i : I, f i = a} =
      Cardinal.lift.{v, u} (Cardinal.mk A ^ (Fintype.card I - 1)) := by
  classical
  obtain ⟨i₀⟩ := hI
  rw [Cardinal.mk_congr (sumEqEquivCompl i₀ a), Cardinal.mk_arrow,
    Cardinal.mk_fintype {i : I // i ≠ i₀}, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Cardinal.lift_natCast, ← Cardinal.lift_natCast.{v, u}, ← Cardinal.lift_power,
    Cardinal.power_natCast]

/-- For any additive commutative group $A$ and any nonempty finite index type $I$ in the same
universe, and any $a \in A$, the set-theoretic cardinality
`Cardinal.mk {f : I → A // ∑ i : I, f i = a}` equals `Cardinal.mk A ^ (Fintype.card I - 1)`. -/
theorem cardinalMk_sum_eq_pow_card_sub_one {A I : Type u}
    [AddCommGroup A] [Fintype I] (hI : Nonempty I) (a : A) :
    Cardinal.mk {f : I → A // ∑ i : I, f i = a} =
      Cardinal.mk A ^ (Fintype.card I - 1) := by
  simpa using lift_cardinalMk_sum_eq_pow_card_sub_one hI a

end CoordinateSumLevelSet

section ZeroSumSubmodule

namespace Submodule

section GeneralModule

variable {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Fintype I]

variable (R M I) in
/-- For a semiring $R$, an additive commutative monoid $M$ equipped with a left $R$-module
structure, and a finite index type $I$, `Submodule.zeroSum R M I` is the zero-sum submodule of
`I → M` consisting of all tuples $v : I \to M$ satisfying $\sum_{i \in I} v(i) = 0$. -/
def zeroSum : Submodule R (I → M) where
  carrier := {v : I → M | ∑ i : I, v i = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    have h₁ : ∑ i : I, v₁ i = 0 := hv₁
    have h₂ : ∑ i : I, v₂ i = 0 := hv₂
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    have h : ∑ i : I, v i = 0 := hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, ← Finset.smul_sum, h, smul_zero]

variable (R M I) in
/-- Definitional unfolding of the carrier set of `Submodule.zeroSum`. -/
lemma zeroSum_def : (zeroSum R M I).carrier = {v : I → M | ∑ i : I, v i = 0} :=
  rfl

/-- Coercing `Submodule.zeroSum R M I` to a set yields the zero-sum locus
$\{v : I \to M \mid \sum_{i \in I} v(i) = 0\}$. -/
@[simp, grind =]
lemma coe_zeroSum : (zeroSum R M I : Set (I → M)) = {v : I → M | ∑ i : I, v i = 0} :=
  rfl

/-- A tuple $v : I \to M$ belongs to `Submodule.zeroSum R M I` if and only if
$\sum_{i \in I} v(i) = 0$. -/
@[simp, grind =]
lemma mem_zeroSum_iff {v : I → M} : v ∈ zeroSum R M I ↔ ∑ i : I, v i = 0 :=
  Iff.rfl

end GeneralModule

section SelfCodeBridge

variable {R I : Type*} [Semiring R] [Fintype I]

/-- When the target module is the base semiring $R$ itself, the zero-sum submodule
`Submodule.zeroSum R R I` coincides with the single-parity-check linear code
`TauCeti.singleParityCheckCode R I`. -/
theorem zeroSum_self_eq_singleParityCheckCode :
    zeroSum R R I = TauCeti.singleParityCheckCode R I := by
  ext v
  rw [mem_zeroSum_iff, TauCeti.mem_singleParityCheckCode]

end SelfCodeBridge

end Submodule

end ZeroSumSubmodule

section ZeroSumModuleEquiv

namespace Submodule

variable {R M I : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Fintype I]

variable (R M) in
/-- For a semiring $R$, an additive commutative group $M$ equipped with a left $R$-module
structure, a finite index type $I$ with decidable equality, and a distinguished index $i_0 \in I$,
`Submodule.zeroSumLinearEquivCompl R M i₀` is the $R$-linear isomorphism from
`Submodule.zeroSum R M I` onto `{i : I // i ≠ i₀} → M` given by restricting away from $i_0$, with
inverse reconstructing the $i_0$-coordinate as $-\sum_{j \ne i_0} g(j)$. -/
def zeroSumLinearEquivCompl [DecidableEq I] (i₀ : I) :
    zeroSum R M I ≃ₗ[R] ({i : I // i ≠ i₀} → M) where
  toFun v j := v.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨(sumEqEquivCompl i₀ (0 : M)).symm g, ((sumEqEquivCompl i₀ (0 : M)).symm g).property⟩
  left_inv v := by
    ext i
    exact congr_fun (congr_arg Subtype.val ((sumEqEquivCompl i₀ (0 : M)).left_inv ⟨v.val,
      v.property⟩)) i
  right_inv g := (sumEqEquivCompl i₀ (0 : M)).right_inv g

/-- Definitional unfolding of `Submodule.zeroSumLinearEquivCompl` via restriction away from
$i_0$ and inverse reconstruction via `sumEqEquivCompl`. -/
lemma zeroSumLinearEquivCompl_def [DecidableEq I] (i₀ : I) :
    (zeroSumLinearEquivCompl R M i₀).toEquiv =
      { toFun := fun v j ↦ v.val j.val
        invFun := fun g ↦
          ⟨(sumEqEquivCompl i₀ (0 : M)).symm g, ((sumEqEquivCompl i₀ (0 : M)).symm g).property⟩
        left_inv := (zeroSumLinearEquivCompl R M i₀).left_inv
        right_inv := (zeroSumLinearEquivCompl R M i₀).right_inv } :=
  rfl

/-- Applying `Submodule.zeroSumLinearEquivCompl` evaluates a zero-sum tuple at $j \ne i_0$. -/
@[simp, grind =]
lemma zeroSumLinearEquivCompl_apply [DecidableEq I] (i₀ : I)
    (v : zeroSum R M I) (j : {i : I // i ≠ i₀}) :
    zeroSumLinearEquivCompl R M i₀ v j = v.val j.val :=
  rfl

/-- Coercing the inverse of `Submodule.zeroSumLinearEquivCompl` to $I \to M$ agrees with the
inverse of `sumEqEquivCompl` at sum $0$. -/
lemma coe_zeroSumLinearEquivCompl_symm_apply [DecidableEq I] (i₀ : I)
    (g : {i : I // i ≠ i₀} → M) :
    ((zeroSumLinearEquivCompl R M i₀).symm g : I → M) =
      (sumEqEquivCompl i₀ (0 : M)).symm g :=
  rfl

/-- At the distinguished coordinate $i_0$, the inverse of `Submodule.zeroSumLinearEquivCompl`
evaluates to $-\sum_{j \ne i_0} g(j)$. -/
@[simp, grind =]
lemma zeroSumLinearEquivCompl_symm_apply_self [DecidableEq I] (i₀ : I)
    (g : {i : I // i ≠ i₀} → M) :
    ((zeroSumLinearEquivCompl R M i₀).symm g : I → M) i₀ =
      -∑ j : {i : I // i ≠ i₀}, g j := by
  simp [coe_zeroSumLinearEquivCompl_symm_apply]

/-- At any coordinate $i \ne i_0$, the inverse of `Submodule.zeroSumLinearEquivCompl` evaluates to
$g(i)$. -/
@[simp, grind =]
lemma zeroSumLinearEquivCompl_symm_apply_of_ne [DecidableEq I] (i₀ : I)
    (g : {i : I // i ≠ i₀} → M) {i : I} (hi : i ≠ i₀) :
    ((zeroSumLinearEquivCompl R M i₀).symm g : I → M) i = g ⟨i, hi⟩ := by
  simp [coe_zeroSumLinearEquivCompl_symm_apply, hi]

end Submodule

end ZeroSumModuleEquiv

section ConstantSumAffineSubspace

namespace AffineSubspace

section ArbitraryUniverses

variable {R I : Type*} [Ring R] [Fintype I]

variable (R I) in
/-- For a ring $R$, a finite index type $I$, and an element $a \in R$, `AffineSubspace.sumEq R I a`
is the constant-sum affine hyperplane in the left $R$-module `I → R` consisting of all tuples
$f : I \to R$ whose coordinate sum $\sum_{i \in I} f(i)$ equals $a$. -/
def sumEq (a : R) : AffineSubspace R (I → R) where
  carrier := {f : I → R | ∑ i : I, f i = a}
  smul_vsub_vadd_mem' c f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    have h₁ : ∑ i : I, f₁ i = a := hf₁
    have h₂ : ∑ i : I, f₂ i = a := hf₂
    have h₃ : ∑ i : I, f₃ i = a := hf₃
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, h₁, h₂, h₃, sub_self, mul_zero, zero_add]

variable (R I) in
/-- Definitional unfolding of the carrier set of `AffineSubspace.sumEq`. -/
lemma sumEq_def (a : R) : (sumEq R I a).carrier = {f : I → R | ∑ i : I, f i = a} :=
  rfl

/-- Coercing `AffineSubspace.sumEq R I a` to a set yields $\{f : I \to R \mid \sum_i f(i) = a\}$. -/
@[simp, grind =]
lemma coe_sumEq (a : R) : (sumEq R I a : Set (I → R)) = {f : I → R | ∑ i : I, f i = a} :=
  rfl

/-- A tuple $f : I \to R$ belongs to `AffineSubspace.sumEq R I a` if and only if
$\sum_{i \in I} f(i) = a$. -/
@[simp, grind =]
lemma mem_sumEq_iff {a : R} {f : I → R} : f ∈ sumEq R I a ↔ ∑ i : I, f i = a :=
  Iff.rfl

/-- For any index $i_0 \in I$ and element $a \in R$, the single-coordinate tuple `Pi.single i₀ a`
lies in `AffineSubspace.sumEq R I a`. -/
lemma piSingle_mem_sumEq [DecidableEq I] (i₀ : I) (a : R) :
    Pi.single i₀ a ∈ sumEq R I a := by
  simp

/-- Whenever the finite index type $I$ is nonempty, the constant-sum affine subspace
`AffineSubspace.sumEq R I a` is nonempty. -/
theorem sumEq_nonempty (hI : Nonempty I) (a : R) : (sumEq R I a : Set (I → R)).Nonempty := by
  classical
  obtain ⟨i₀⟩ := hI
  exact ⟨Pi.single i₀ a, piSingle_mem_sumEq i₀ a⟩

/-- When $I$ is nonempty, a vector $v : I \to R$ lies in the direction submodule of
`AffineSubspace.sumEq R I a` if and only if $\sum_{i \in I} v(i) = 0$. -/
@[simp, grind =]
theorem mem_direction_sumEq_iff (hI : Nonempty I) {a : R} {v : I → R} :
    v ∈ (sumEq R I a).direction ↔ ∑ i : I, v i = 0 := by
  classical
  obtain ⟨i₀⟩ := hI
  have hp : Pi.single i₀ a ∈ sumEq R I a := piSingle_mem_sumEq i₀ a
  rw [← vadd_mem_iff_mem_direction v hp, vadd_eq_add, mem_sumEq_iff]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
  exact add_eq_right

/-- When $I$ is nonempty, the direction submodule of `AffineSubspace.sumEq R I a` coincides with
the zero-sum submodule `Submodule.zeroSum R R I`, independently of $a$. -/
theorem direction_sumEq_eq_zeroSum (hI : Nonempty I) (a : R) :
    (sumEq R I a).direction = Submodule.zeroSum R R I := by
  ext v
  exact mem_direction_sumEq_iff hI

/-- When $I$ is nonempty, the direction submodule of `AffineSubspace.sumEq R I a` coincides with
the single-parity-check linear code `TauCeti.singleParityCheckCode R I`, independently of $a$. -/
theorem direction_sumEq_eq_singleParityCheckCode (hI : Nonempty I) (a : R) :
    (sumEq R I a).direction = TauCeti.singleParityCheckCode R I :=
  (direction_sumEq_eq_zeroSum hI a).trans Submodule.zeroSum_self_eq_singleParityCheckCode

/-- For a ring $R$, a finite index type $I$ with decidable equality, a distinguished index
$i_0 \in I$, and $a \in R$, `AffineSubspace.directionSumEqLinearEquivCompl i₀ a` is the canonical
$R$-linear isomorphism from `(sumEq R I a).direction` onto `{i : I // i ≠ i₀} → R` obtained by
composing `AffineSubspace.direction_sumEq_eq_zeroSum` with
`Submodule.zeroSumLinearEquivCompl R R i₀`. -/
def directionSumEqLinearEquivCompl [DecidableEq I] (i₀ : I) (a : R) :
    (sumEq R I a).direction ≃ₗ[R] ({i : I // i ≠ i₀} → R) :=
  (LinearEquiv.ofEq _ _ (direction_sumEq_eq_zeroSum ⟨i₀⟩ a)).trans
    (Submodule.zeroSumLinearEquivCompl R R i₀)

/-- Definitional unfolding of `AffineSubspace.directionSumEqLinearEquivCompl` as the composition of
`LinearEquiv.ofEq` with `Submodule.zeroSumLinearEquivCompl`. -/
lemma directionSumEqLinearEquivCompl_def [DecidableEq I] (i₀ : I) (a : R) :
    directionSumEqLinearEquivCompl i₀ a =
      (LinearEquiv.ofEq _ _ (direction_sumEq_eq_zeroSum ⟨i₀⟩ a)).trans
        (Submodule.zeroSumLinearEquivCompl R R i₀) :=
  rfl

/-- Applying `AffineSubspace.directionSumEqLinearEquivCompl` evaluates a direction vector at
$j \ne i_0$. -/
@[simp, grind =]
lemma directionSumEqLinearEquivCompl_apply [DecidableEq I] (i₀ : I) (a : R)
    (v : (sumEq R I a).direction) (j : {i : I // i ≠ i₀}) :
    directionSumEqLinearEquivCompl i₀ a v j = v.val j.val :=
  rfl

/-- Coercing the inverse of `AffineSubspace.directionSumEqLinearEquivCompl` to $I \to R$ agrees
with the inverse of `Submodule.zeroSumLinearEquivCompl`. -/
lemma coe_directionSumEqLinearEquivCompl_symm_apply [DecidableEq I] (i₀ : I) (a : R)
    (g : {i : I // i ≠ i₀} → R) :
    ((directionSumEqLinearEquivCompl i₀ a).symm g : I → R) =
      ((Submodule.zeroSumLinearEquivCompl R R i₀).symm g : I → R) :=
  rfl

/-- At the distinguished coordinate $i_0$, the inverse of
`AffineSubspace.directionSumEqLinearEquivCompl` evaluates to $-\sum_{j \ne i_0} g(j)$. -/
@[simp, grind =]
lemma directionSumEqLinearEquivCompl_symm_apply_self [DecidableEq I] (i₀ : I) (a : R)
    (g : {i : I // i ≠ i₀} → R) :
    ((directionSumEqLinearEquivCompl i₀ a).symm g : I → R) i₀ =
      -∑ j : {i : I // i ≠ i₀}, g j := by
  simp [coe_directionSumEqLinearEquivCompl_symm_apply]

/-- At any coordinate $i \ne i_0$, the inverse of
`AffineSubspace.directionSumEqLinearEquivCompl` evaluates to $g(i)$. -/
@[simp, grind =]
lemma directionSumEqLinearEquivCompl_symm_apply_of_ne [DecidableEq I] (i₀ : I) (a : R)
    (g : {i : I // i ≠ i₀} → R) {i : I} (hi : i ≠ i₀) :
    ((directionSumEqLinearEquivCompl i₀ a).symm g : I → R) i = g ⟨i, hi⟩ := by
  simp [coe_directionSumEqLinearEquivCompl_symm_apply, hi]

/-- Over any ring $R$ and any nonempty finite index type $I$,
`Nat.card (AffineSubspace.sumEq R I a)` equals `Nat.card R ^ (Fintype.card I - 1)`. -/
theorem natCard_sumEq (hI : Nonempty I) (a : R) :
    Nat.card (sumEq R I a) = Nat.card R ^ (Fintype.card I - 1) :=
  natCard_sum_eq_pow_card_sub_one hI a

/-- Over a finite ring $R$ and a finite index type $I$, `AffineSubspace.sumEq R I a` is finite. -/
theorem finite_sumEq [Finite R] (a : R) : Finite (sumEq R I a) :=
  finite_subtype_sum_eq a

/-- Over a finite ring $R$ equipped with `[Fintype R]` and a nonempty finite index type $I$,
`Nat.card (AffineSubspace.sumEq R I a) = Fintype.card R ^ (Fintype.card I - 1)`. -/
theorem card_sumEq [Fintype R] (hI : Nonempty I) (a : R) :
    Nat.card (sumEq R I a) = Fintype.card R ^ (Fintype.card I - 1) :=
  card_sum_eq_pow_card_sub_one hI a

/-- Over a finite ring $R$ equipped with `[Fintype R]` and a nonempty finite index type $I$, for any
finite instance on `AffineSubspace.sumEq R I a`, its `Fintype.card` equals
`Fintype.card R ^ (Fintype.card I - 1)`. -/
theorem fintypeCard_sumEq [Fintype R] (hI : Nonempty I) (a : R)
    [Fintype (sumEq R I a)] :
    Fintype.card (sumEq R I a) = Fintype.card R ^ (Fintype.card I - 1) := by
  rw [← Nat.card_eq_fintype_card, card_sumEq hI a]

/-- Over any ring $R$ and finite index type $I$, the direction submodule of
`AffineSubspace.sumEq R I a` is finitely generated over $R$ whenever $I$ is nonempty. -/
theorem finite_direction_sumEq (hI : Nonempty I) (a : R) :
    Module.Finite R (sumEq R I a).direction := by
  classical
  obtain ⟨i₀⟩ := hI
  exact Module.Finite.equiv (directionSumEqLinearEquivCompl i₀ a).symm

end ArbitraryUniverses

/-- Over any ring $R$ and any nonempty finite index type $I$, the set-theoretic cardinality
`Cardinal.mk (AffineSubspace.sumEq R I a)` of the constant-sum affine hyperplane equals the
universe-lifted cardinal power `Cardinal.lift (Cardinal.mk R ^ (Fintype.card I - 1))`. -/
theorem lift_cardinalMk_sumEq {R : Type u} {I : Type v} [Ring R] [Fintype I]
    (hI : Nonempty I) (a : R) :
    Cardinal.mk (sumEq R I a) =
      Cardinal.lift.{v, u} (Cardinal.mk R ^ (Fintype.card I - 1)) :=
  lift_cardinalMk_sum_eq_pow_card_sub_one hI a

/-- Over any ring $R$ and any nonempty finite index type $I$ in the same universe, the
set-theoretic cardinality `Cardinal.mk (AffineSubspace.sumEq R I a)` of the constant-sum affine
hyperplane equals `Cardinal.mk R ^ (Fintype.card I - 1)`. -/
theorem cardinalMk_sumEq {R I : Type u} [Ring R] [Fintype I]
    (hI : Nonempty I) (a : R) :
    Cardinal.mk (sumEq R I a) = Cardinal.mk R ^ (Fintype.card I - 1) :=
  cardinalMk_sum_eq_pow_card_sub_one hI a

end AffineSubspace

end ConstantSumAffineSubspace

section ConstantSumDivisionRing

namespace AffineSubspace

variable {K I : Type*} [DivisionRing K] [Fintype I]

/-- Over a division ring $K$ and a nonempty finite index type $I$, the direction submodule of the
constant-sum affine hyperplane `AffineSubspace.sumEq K I a` has finite rank `Fintype.card I - 1`. -/
theorem finrank_direction_sumEq (hI : Nonempty I) (a : K) :
    Module.finrank K (sumEq K I a).direction = Fintype.card I - 1 := by
  classical
  obtain ⟨i₀⟩ := hI
  rw [LinearEquiv.finrank_eq (directionSumEqLinearEquivCompl i₀ a),
    Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end AffineSubspace

end ConstantSumDivisionRing

section ConcreteWitnesses

namespace AffineSubspace

/-- The unit-sum affine hyperplane `AffineSubspace.sumEq (ZMod 3) (Fin 3) 1` in `(ZMod 3)³` has
set-theoretic cardinality `Cardinal.mk` equal to $9$. -/
theorem cardinalMk_sumEq_zmod_three :
    Cardinal.mk (sumEq (ZMod 3) (Fin 3) 1) = 9 := by
  rw [cardinalMk_sumEq ⟨0⟩ 1, Cardinal.mk_fintype, ZMod.card, Fintype.card_fin, ← Nat.cast_pow]
  rfl

/-- The unit-sum affine hyperplane `AffineSubspace.sumEq (ZMod 3) (Fin 3) 1` in `(ZMod 3)³` has
`Nat.card` equal to $9$. -/
theorem natCard_sumEq_zmod_three :
    Nat.card (sumEq (ZMod 3) (Fin 3) 1) = 9 := by
  rw [natCard_sumEq ⟨0⟩ 1, Nat.card_zmod, Fintype.card_fin]
  rfl

/-- The direction submodule of `AffineSubspace.sumEq (ZMod 3) (Fin 3) 1` in `(ZMod 3)³` has rank
$2$ over `ZMod 3`. -/
theorem finrank_direction_sumEq_zmod_three :
    Module.finrank (ZMod 3) (sumEq (ZMod 3) (Fin 3) 1).direction = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [finrank_direction_sumEq ⟨0⟩ 1, Fintype.card_fin]

/-- The unit-sum affine hyperplane `AffineSubspace.sumEq (ZMod 3) (Fin 3) 1` in `(ZMod 3)³` is
nontrivial (contains at least two distinct points). -/
instance instNontrivialSumEqZModThree :
    Nontrivial (sumEq (ZMod 3) (Fin 3) 1) := by
  refine ⟨⟨Pi.single 0 1, piSingle_mem_sumEq 0 1⟩, ⟨Pi.single 1 1, piSingle_mem_sumEq 1 1⟩, ?_⟩
  intro h
  have h0 := congr_fun (congr_arg Subtype.val h) 0
  simp at h0

/-- The unit-sum affine hyperplane `AffineSubspace.sumEq (ZMod 3) (Fin 3) 1` in `(ZMod 3)³` is
nontrivial. -/
theorem nontrivial_sumEq_zmod_three :
    Nontrivial (sumEq (ZMod 3) (Fin 3) 1) :=
  inferInstance

/-- The zero tuple in `(ZMod 3)³` does not belong to the unit-sum affine hyperplane
`AffineSubspace.sumEq (ZMod 3) (Fin 3) 1`, certifying that `sumEq (ZMod 3) (Fin 3) 1` is a proper
affine subspace of `Fin 3 → ZMod 3`. -/
theorem zero_notMem_sumEq_zmod_three_one :
    (0 : Fin 3 → ZMod 3) ∉ sumEq (ZMod 3) (Fin 3) 1 := by
  simp

end AffineSubspace

end ConcreteWitnesses

module

public import PaperLib.RingTheory.OreLocalization.DenominatorSet
public import PaperLib.RingTheory.OreLocalization.NormalElement
public import PaperLib.RingTheory.TwoSidedIdeal.Mul

/-!
# Ideal Extensions, Quotient Reductions, and Duality for Noncommutative Ore Localizations

Building on `PaperLib.RingTheory.OreLocalization.DenominatorSet`,
`PaperLib.RingTheory.OreLocalization.NormalElement`, and
`PaperLib.RingTheory.TwoSidedIdeal.Mul`, this module develops:

1. **Left, Right, and Two-Sided Ore Sets (`IsLeftOreSet`, `IsRightOreSet`, `IsTwoSidedOreSet`)**:
   Multiplicative submonoids excluding $0$ that satisfy the left, right, or two-sided Ore condition,
   normal-element Ore sets (`isTwoSidedOreSet_of_forall_isNormalElement`), and regularity and
   disjointness characterizations for `leftAssocIdeal`.
2. **Quotient Reductions and Opposite Localization Duality**:
   Preservation of `IsLeftOreSet` in quotients modulo disjoint two-sided ideals, reduction of any
   left denominator set $S$ modulo `leftAssocIdeal` to a regular left denominator set with canonical
   ring isomorphism $R[S^{-1}] \simeq+* (R / \mathrm{ass}_l(S))[\bar{S}^{-1}]$
   (`IsLeftDenominatorSet.quotientEquiv`), and canonical left–right equivalence
   $R[S^{-1}] \simeq+* (R^{\mathrm{op}}[(S^{\mathrm{op}})^{-1}])^{\mathrm{op}}$ for two-sided
   denominator sets (`IsDenominatorSet.leftRightEquiv`).
3. **Left and Two-Sided Ideal Extension and Quotient Isomorphisms**:
   Extension of left ideals (`OreLocalization.mapLeftIdeal`) and two-sided ideals
   (`OreLocalization.mapTwoSidedIdeal`) to $R[S^{-1}]$, contraction identities, finite intersection
   distributivity, product compatibility, the $R[S^{-1}]$-linear module quotient isomorphism
   $(R[S^{-1}] \mathbin{/\!/} S^{-1} L) \simeq_{R[S^{-1}]} (R \mathbin{/\!/} L)[S^{-1}]$
   (`OreLocalization.quotientMapLeftIdealLinearEquiv`), and the ring quotient isomorphism
   $(R[S^{-1}] \mathbin{/\!/} S^{-1} I) \simeq+* (R \mathbin{/\!/} I)[\bar{S}^{-1}]$
   (`OreLocalization.quotientMapTwoSidedIdealEquiv`), together with concrete witnesses on
   $\mathbb{Z}/6\mathbb{Z}$ and $M_2(\mathbb{Z})$.

## Main declarations

- `OreLocalization.IsLeftOreSet`, `OreLocalization.IsRightOreSet`,
  `OreLocalization.IsTwoSidedOreSet`, `OreLocalization.isTwoSidedOreSet_of_forall_isNormalElement`,
  `OreLocalization.leftAssocIdeal_ne_top`, `OreLocalization.disjoint_leftAssocIdeal`,
  `OreLocalization.IsLeftDenominatorSet.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid`,
  `OreLocalization.isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre`.
- `OreLocalization.IsLeftOreSet.map_quotient`,
  `OreLocalization.IsLeftDenominatorSet.map_quotient_leftAssocIdeal_isRegularSubmonoid`,
  `OreLocalization.IsLeftDenominatorSet.map_quotient_leftAssocIdeal_isLeftDenominatorSet`,
  `OreLocalization.IsLeftDenominatorSet.quotientEquiv`,
  `OreLocalization.IsDenominatorSet.leftRightEquiv`.
- `OreLocalization.mapLeftIdeal`, `OreLocalization.mem_mapLeftIdeal_iff`,
  `OreLocalization.mapLeftIdeal_comap`, `OreLocalization.mem_comap_mapLeftIdeal_iff`,
  `OreLocalization.mapLeftIdeal_eq_top_iff_not_disjoint`, `OreLocalization.mapLeftIdeal_biInf`,
  `OreLocalization.mapLeftIdeal_isTwoSided_iff`.
- `OreLocalization.mapTwoSidedIdeal`, `OreLocalization.mem_mapTwoSidedIdeal_iff`,
  `OreLocalization.mapTwoSidedIdeal_comap`, `OreLocalization.mapTwoSidedIdeal_mul`.
- `OreLocalization.quotientMapLeftIdealLinearEquiv`,
  `OreLocalization.quotientMapTwoSidedIdealEquiv`.
- `OreLocalization.isDenominatorSet_powers_two_zmod6`,
  `OreLocalization.leftAssocIdeal_powers_two_zmod6_eq_span_three`,
  `OreLocalization.mapLeftIdeal_span_two_matrix_int_isTwoSided_ne_top`.

## References

* Volodymur Bavula, *The minimal primes of localizations of rings*, arXiv:2312.17299 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors

namespace OreLocalization

section OreSetsAndTorsionCompanions

variable {R : Type*} [Ring R]

/-- Existential membership characterization of `leftTorsionSet` over elements of `S`. -/
theorem mem_leftTorsionSet_iff_exists_mem {S : Submonoid R} {r : R} :
    r ∈ leftTorsionSet S ↔ ∃ s ∈ S, s * r = 0 :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s.val, s.property, hs⟩, fun ⟨s, hs, hsr⟩ ↦ ⟨⟨s, hs⟩, hsr⟩⟩

/-- Existential membership characterization of `rightTorsionSet` over elements of `S`. -/
theorem mem_rightTorsionSet_iff_exists_mem {S : Submonoid R} {r : R} :
    r ∈ rightTorsionSet S ↔ ∃ s ∈ S, r * s = 0 :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s.val, s.property, hs⟩, fun ⟨s, hs, hrs⟩ ↦ ⟨⟨s, hs⟩, hrs⟩⟩

/-- A fraction $r /_{\mathrm{o}} 1 \in R[S^{-1}]$ vanishes if and only if
$r \in \mathrm{leftTorsionSet}(S)$. -/
theorem oreDiv_one_eq_zero_iff {S : Submonoid R} [OreSet S] {r : R} :
    (r /ₒ (1 : S) : R[S⁻¹]) = 0 ↔ r ∈ leftTorsionSet S :=
  oreDiv_eq_zero_iff_mem_leftTorsionSet

/-- A multiplicative submonoid $S \subseteq R$ is a *left Ore set* (`S ∈ Ore_l(R)`) if $0 \notin S$
and $S$ satisfies the left Ore condition. -/
def IsLeftOreSet (S : Submonoid R) : Prop :=
  IsMultiplicativeSet S ∧ SatisfiesLeftOre S

/-- Definitional unfolding of `OreLocalization.IsLeftOreSet`. -/
lemma isLeftOreSet_def (S : Submonoid R) :
    IsLeftOreSet S = (IsMultiplicativeSet S ∧ SatisfiesLeftOre S) := by
  unfold IsLeftOreSet; rfl

/-- Characterization of `OreLocalization.IsLeftOreSet`. -/
@[grind =]
lemma isLeftOreSet_iff {S : Submonoid R} :
    IsLeftOreSet S ↔ IsMultiplicativeSet S ∧ SatisfiesLeftOre S := by
  unfold IsLeftOreSet; rfl

namespace IsLeftOreSet

variable {S : Submonoid R}

/-- Projection from `IsLeftOreSet S` to `IsMultiplicativeSet S`. -/
lemma isMultiplicativeSet (hS : IsLeftOreSet S) : IsMultiplicativeSet S := hS.1

/-- Zero does not belong to any left Ore set. -/
lemma zero_notMem (hS : IsLeftOreSet S) : (0 : R) ∉ S := hS.1

/-- Any ring admitting a left Ore set is nontrivial. -/
lemma nontrivial (hS : IsLeftOreSet S) : Nontrivial R :=
  nontrivial_of_isMultiplicativeSet hS.1

/-- Projection from `IsLeftOreSet S` to `SatisfiesLeftOre S`. -/
lemma satisfiesLeftOre (hS : IsLeftOreSet S) : SatisfiesLeftOre S := hS.2

end IsLeftOreSet

/-- A multiplicative submonoid $S \subseteq R$ is a *right Ore set* (`S ∈ Ore_r(R)`) if
$0 \notin S$ and $S$ satisfies the right Ore condition. -/
def IsRightOreSet (S : Submonoid R) : Prop :=
  IsMultiplicativeSet S ∧ SatisfiesRightOre S

/-- Definitional unfolding of `OreLocalization.IsRightOreSet`. -/
lemma isRightOreSet_def (S : Submonoid R) :
    IsRightOreSet S = (IsMultiplicativeSet S ∧ SatisfiesRightOre S) := by
  unfold IsRightOreSet; rfl

/-- Characterization of `OreLocalization.IsRightOreSet`. -/
@[grind =]
lemma isRightOreSet_iff {S : Submonoid R} :
    IsRightOreSet S ↔ IsMultiplicativeSet S ∧ SatisfiesRightOre S := by
  unfold IsRightOreSet; rfl

namespace IsRightOreSet

variable {S : Submonoid R}

/-- Projection from `IsRightOreSet S` to `IsMultiplicativeSet S`. -/
lemma isMultiplicativeSet (hS : IsRightOreSet S) : IsMultiplicativeSet S := hS.1

/-- Zero does not belong to any right Ore set. -/
lemma zero_notMem (hS : IsRightOreSet S) : (0 : R) ∉ S := hS.1

/-- Any ring admitting a right Ore set is nontrivial. -/
lemma nontrivial (hS : IsRightOreSet S) : Nontrivial R :=
  nontrivial_of_isMultiplicativeSet hS.1

/-- Projection from `IsRightOreSet S` to `SatisfiesRightOre S`. -/
lemma satisfiesRightOre (hS : IsRightOreSet S) : SatisfiesRightOre S := hS.2

end IsRightOreSet

/-- Opposite-ring duality between right Ore sets of $R$ and left Ore sets of $R^{\mathrm{op}}$. -/
theorem isRightOreSet_iff_isLeftOreSet_mulOpposite {S : Submonoid R} :
    IsRightOreSet S ↔ IsLeftOreSet S.op := by
  rw [isRightOreSet_iff, isLeftOreSet_iff, isMultiplicativeSet_op_iff,
    satisfiesRightOre_iff_satisfiesLeftOre_op]

/-- A multiplicative submonoid $S \subseteq R$ is a *two-sided Ore set* (`S ∈ Ore(R)`) if it is
both a left Ore set and a right Ore set. -/
def IsTwoSidedOreSet (S : Submonoid R) : Prop :=
  IsLeftOreSet S ∧ IsRightOreSet S

/-- Definitional unfolding of `OreLocalization.IsTwoSidedOreSet`. -/
lemma isTwoSidedOreSet_def (S : Submonoid R) :
    IsTwoSidedOreSet S = (IsLeftOreSet S ∧ IsRightOreSet S) := by
  unfold IsTwoSidedOreSet; rfl

/-- Characterization of `OreLocalization.IsTwoSidedOreSet`. -/
@[grind =]
lemma isTwoSidedOreSet_iff {S : Submonoid R} :
    IsTwoSidedOreSet S ↔ IsLeftOreSet S ∧ IsRightOreSet S := by
  unfold IsTwoSidedOreSet; rfl

namespace IsTwoSidedOreSet

variable {S : Submonoid R}

/-- Projection from `IsTwoSidedOreSet S` to `IsLeftOreSet S`. -/
lemma isLeftOreSet (hS : IsTwoSidedOreSet S) : IsLeftOreSet S := hS.1

/-- Projection from `IsTwoSidedOreSet S` to `IsRightOreSet S`. -/
lemma isRightOreSet (hS : IsTwoSidedOreSet S) : IsRightOreSet S := hS.2

/-- Opposite-ring invariance: if $S$ is a two-sided Ore set in $R$, then $S^{\mathrm{op}}$ is a
two-sided Ore set in $R^{\mathrm{op}}$. -/
lemma op (hS : IsTwoSidedOreSet S) : IsTwoSidedOreSet S.op := by
  refine ⟨isRightOreSet_iff_isLeftOreSet_mulOpposite.mp hS.2, hS.1.1,
    satisfiesRightOre_iff.mpr fun a s ↦ ?_⟩
  obtain ⟨a', s', heq⟩ := (satisfiesLeftOre_iff.mp hS.1.2) a.unop ⟨s.val.unop, s.property⟩
  exact ⟨MulOpposite.op a', ⟨MulOpposite.op s'.val, s'.property⟩,
    MulOpposite.unop_injective (by simpa using heq)⟩

end IsTwoSidedOreSet

/-- Every submonoid $S \subseteq R$ with $0 \notin S$ consisting of normal elements is a two-sided
Ore set (with denominator $s$ itself in both Ore conditions). -/
theorem isTwoSidedOreSet_of_forall_isNormalElement {S : Submonoid R} (h0 : (0 : R) ∉ S)
    (hnorm : ∀ s ∈ S, Ring.IsNormalElement s) : IsTwoSidedOreSet S := by
  refine ⟨⟨h0, satisfiesLeftOre_iff.mpr fun a s ↦ ?_⟩,
    ⟨h0, satisfiesRightOre_iff.mpr fun a s ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := (hnorm s.val s.property).1 a
    exact ⟨b, s, hb⟩
  · obtain ⟨c, hc⟩ := (hnorm s.val s.property).2 a
    exact ⟨c, s, hc⟩

/-- Every left denominator set is a left Ore set. -/
lemma IsLeftDenominatorSet.isLeftOreSet {S : Submonoid R} (hS : IsLeftDenominatorSet S) :
    IsLeftOreSet S :=
  ⟨hS.1, hS.2.1⟩

/-- Every right denominator set is a right Ore set. -/
lemma IsRightDenominatorSet.isRightOreSet {S : Submonoid R} (hS : IsRightDenominatorSet S) :
    IsRightOreSet S :=
  ⟨hS.1, hS.2.1⟩

/-- Every two-sided denominator set is a two-sided Ore set. -/
lemma IsDenominatorSet.isTwoSidedOreSet {S : Submonoid R} (hS : IsDenominatorSet S) :
    IsTwoSidedOreSet S :=
  ⟨hS.1.isLeftOreSet, hS.2.isRightOreSet⟩

/-- Right zero-cancellation for a left denominator set: if $s \in S$ and $r s = 0$, there exists
$t \in S$ with $t r = 0$. -/
theorem IsLeftDenominatorSet.right_cancel_zero {S : Submonoid R} (hS : IsLeftDenominatorSet S)
    {r s : R} (hs : s ∈ S) (hrs : r * s = 0) : ∃ t ∈ S, t * r = 0 := by
  obtain ⟨t, htr⟩ := hS.rightTorsionSet_subset ⟨⟨s, hs⟩, hrs⟩
  exact ⟨t.val, t.property, htr⟩

/-- For any left Ore set $S \subseteq R$, `leftAssocIdeal` is disjoint from $S$. -/
theorem disjoint_leftAssocIdeal {S : Submonoid R} (hS : IsLeftOreSet S) :
    Disjoint (leftAssocIdeal hS.satisfiesLeftOre : Set R) (S : Set R) := by
  refine Set.disjoint_left.mpr fun s hsI hsS ↦ ?_
  obtain ⟨t, hts⟩ := (mem_leftAssocIdeal_iff hS.satisfiesLeftOre).mp hsI
  have hmem : (t : R) * s ∈ S := S.mul_mem t.property hsS
  rw [hts] at hmem
  exact hS.zero_notMem hmem

/-- For any left Ore set $S \subseteq R$, `leftAssocIdeal` is a proper two-sided ideal. -/
theorem leftAssocIdeal_ne_top {S : Submonoid R} (hS : IsLeftOreSet S) :
    leftAssocIdeal hS.satisfiesLeftOre ≠ ⊤ := fun htop ↦
  Set.disjoint_left.mp (disjoint_leftAssocIdeal hS)
    (htop ▸ TwoSidedIdeal.mem_top R) S.one_mem

/-- For a left denominator set $S \subseteq R$, `leftAssocIdeal` is $\bot$ if and only if $S$ is a
regular submonoid ($S \le R^0$). -/
theorem IsLeftDenominatorSet.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) :
    leftAssocIdeal hS.satisfiesLeftOre = ⊥ ↔ IsRegularSubmonoid S := by
  let _ : OreSet S := hS.oreSet
  rw [isRegularSubmonoid_iff]
  refine ⟨fun hbot ↦ le_nonZeroDivisors_of_leftTorsionSet_eq_zero ?_, fun hreg ↦ ?_⟩
  · ext r
    rw [← mem_leftAssocIdeal_iff hS.satisfiesLeftOre, hbot, TwoSidedIdeal.mem_bot,
      Set.mem_singleton_iff]
  · ext r
    rw [mem_leftAssocIdeal_iff, TwoSidedIdeal.mem_bot, mem_leftTorsionSet_iff]
    exact ⟨fun ⟨s, hsr⟩ ↦ (mem_nonZeroDivisors_iff.mp (hreg s.property)).1 r hsr,
      fun hr ↦ ⟨1, by simp [hr]⟩⟩

/-- Over a nontrivial ring $R$, any regular submonoid satisfying the left Ore condition is a left
denominator set. -/
theorem isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre [Nontrivial R]
    {S : Submonoid R} (hreg : IsRegularSubmonoid S) (hore : SatisfiesLeftOre S) :
    IsLeftDenominatorSet S := by
  refine ⟨fun h0 ↦ one_ne_zero ((mem_nonZeroDivisors_iff.mp (hreg h0)).1 1 (zero_mul 1)), hore,
    fun r ⟨s, hrs⟩ ↦ ⟨1, ?_⟩⟩
  rw [OneMemClass.coe_one, one_mul]
  exact (mem_nonZeroDivisors_iff.mp (hreg s.property)).2 r hrs

end OreSetsAndTorsionCompanions

section QuotientReductionsAndDuality

variable {R : Type*} [Ring R]

private def quotientLiftRingHom {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) : A ⧸ I →+* B :=
  let L := TwoSidedIdeal.Quotient.lift I f.toNonUnitalRingHom hf
  { toFun := L
    map_one' := by
      rw [← TwoSidedIdeal.Quotient.mk_one I]
      exact (TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf 1).trans f.map_one
    map_mul' := L.map_mul
    map_zero' := L.map_zero
    map_add' := L.map_add }

private lemma quotientLiftRingHom_mkRingHom {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    quotientLiftRingHom I f hf (TwoSidedIdeal.Quotient.mkRingHom I a) = f a := by
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf a

private lemma quotientLiftRingHom_mk {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    quotientLiftRingHom I f hf (TwoSidedIdeal.Quotient.mk I a) = f a :=
  TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf a

/-- If $S$ is a left Ore set of $R$ disjoint from a two-sided ideal $b$, then its image in $R / b$
is a left Ore set of $R / b$. -/
theorem IsLeftOreSet.map_quotient {S : Submonoid R} (hS : IsLeftOreSet S) {b : TwoSidedIdeal R}
    (hdisj : Disjoint (b : Set R) (S : Set R)) :
    IsLeftOreSet (S.map (TwoSidedIdeal.Quotient.mkRingHom b)) := by
  refine ⟨?_, satisfiesLeftOre_iff.mpr fun q sbar ↦ ?_⟩
  · intro h0
    rcases Submonoid.mem_map.mp h0 with ⟨s, hs, hs0⟩
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hs0
    exact Set.disjoint_left.mp hdisj hs0 hs
  · rcases Submonoid.mem_map.mp sbar.property with ⟨s, hs, hseq⟩
    obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective b q
    obtain ⟨r', s', heq⟩ := (satisfiesLeftOre_iff.mp hS.satisfiesLeftOre) r ⟨s, hs⟩
    refine ⟨TwoSidedIdeal.Quotient.mk b r',
      ⟨TwoSidedIdeal.Quotient.mkRingHom b s'.val, Submonoid.mem_map_of_mem _ s'.property⟩, ?_⟩
    change TwoSidedIdeal.Quotient.mkRingHom b s'.val * TwoSidedIdeal.Quotient.mk b r =
      TwoSidedIdeal.Quotient.mk b r' * sbar.val
    rw [← hseq, TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul, heq]

/-- For any left denominator set $S \subseteq R$, the image $\bar{S}$ of $S$ modulo
`leftAssocIdeal` is a regular submonoid of $R / \mathrm{ass}_l(S)$. -/
theorem IsLeftDenominatorSet.map_quotient_leftAssocIdeal_isRegularSubmonoid {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) :
    IsRegularSubmonoid
      (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre))) := by
  let a := leftAssocIdeal hS.satisfiesLeftOre
  rw [isRegularSubmonoid_iff]
  intro x hx
  rcases Submonoid.mem_map.mp hx with ⟨s, hs, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun q hsq ↦ ?_, fun q hqs ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_leftAssocIdeal_iff] at hsq
    obtain ⟨t, htsr⟩ := hsq
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_leftAssocIdeal_iff]
    exact ⟨t * ⟨s, hs⟩, by rw [Submonoid.coe_mul, mul_assoc]; exact htsr⟩
  · obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_leftAssocIdeal_iff] at hqs
    obtain ⟨t, htrs⟩ := hqs
    rw [← mul_assoc] at htrs
    obtain ⟨u, hu, hutr⟩ := hS.right_cancel_zero hs htrs
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_leftAssocIdeal_iff]
    exact ⟨⟨u, hu⟩ * t, by rw [Submonoid.coe_mul, mul_assoc]; exact hutr⟩

/-- For any left denominator set $S \subseteq R$, the image $\bar{S}$ of $S$ modulo
`leftAssocIdeal` is a left denominator set of $R / \mathrm{ass}_l(S)$. -/
theorem IsLeftDenominatorSet.map_quotient_leftAssocIdeal_isLeftDenominatorSet {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) :
    IsLeftDenominatorSet
      (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre))) := by
  have hOre : IsLeftOreSet
      (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre))) :=
    hS.isLeftOreSet.map_quotient (disjoint_leftAssocIdeal hS.isLeftOreSet)
  have _ : Nontrivial (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) := hOre.nontrivial
  exact isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre
    hS.map_quotient_leftAssocIdeal_isRegularSubmonoid hOre.satisfiesLeftOre

private noncomputable def oreLiftOfUnits {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.val)) : A[S⁻¹] →+* B :=
  universalHom f
    { toFun := fun s ↦ (hf s).unit
      map_one' := Units.ext (by rw [Units.val_one, (hf 1).unit_spec, OneMemClass.coe_one, map_one])
      map_mul' := fun s₁ s₂ ↦ Units.ext (by
        rw [Units.val_mul, (hf (s₁ * s₂)).unit_spec, (hf s₁).unit_spec, (hf s₂).unit_spec,
          Submonoid.coe_mul, map_mul]) }
    fun s ↦ (hf s).unit_spec.symm

private lemma oreLiftOfUnits_numeratorRingHom {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.val)) (a : A) :
    oreLiftOfUnits f hf (numeratorRingHom (S := S) a) = f a :=
  universalHom_commutes _ _ _

private lemma oreLiftOfUnits_oreDiv {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.val)) (a : A) (s : S) :
    oreLiftOfUnits f hf (a /ₒ s) = ↑(hf s).unit⁻¹ * f a :=
  rfl

private lemma oreRingHom_ext {A B : Type*} [Ring A] [Ring B] {S : Submonoid A} [OreSet S]
    {φ ψ : A[S⁻¹] →+* B}
    (h : ∀ a : A, φ (numeratorRingHom (S := S) a) = ψ (numeratorRingHom (S := S) a)) : φ = ψ := by
  ext x
  refine OreLocalization.ind (fun r s ↦ ?_) x
  have hu : IsUnit (φ (numeratorRingHom (S := S) (s : A))) := (numeratorUnit s).isUnit.map φ
  refine hu.mul_left_cancel ?_
  have hcancel : (numeratorRingHom (S := S) (s : A)) * (r /ₒ s) = numeratorRingHom (S := S) r := by
    rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
  calc φ (numeratorRingHom (S := S) (s : A)) * φ (r /ₒ s)
      = φ (numeratorRingHom (S := S) r) := by rw [← map_mul, hcancel]
    _ = ψ (numeratorRingHom (S := S) r) := h r
    _ = ψ (numeratorRingHom (S := S) (s : A)) * ψ (r /ₒ s) := by rw [← map_mul, hcancel]
    _ = φ (numeratorRingHom (S := S) (s : A)) * ψ (r /ₒ s) := by rw [h s]

/-- Canonical ring isomorphism $R[S^{-1}] \simeq+* (R / \mathrm{ass}_l(S))[\bar{S}^{-1}]$ for any
left denominator set $S \subseteq R$. -/
noncomputable def IsLeftDenominatorSet.quotientEquiv {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) :
    @OreLocalization R _ S hS.oreSet R _ ≃+*
      @OreLocalization (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)))
        hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
        (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _ :=
  let _ : OreSet S := hS.oreSet
  let a := leftAssocIdeal hS.satisfiesLeftOre
  let π := TwoSidedIdeal.Quotient.mkRingHom a
  let Sbar := S.map π
  let _ : OreSet Sbar := hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
  have hunitS : ∀ s : S, IsUnit (((numeratorRingHom (S := Sbar)).comp π) s.val) := fun s ↦ by
    rw [RingHom.comp_apply]
    exact (numeratorUnit (S := Sbar) ⟨π s.val, Submonoid.mem_map_of_mem π s.property⟩).isUnit
  let toFun : R[S⁻¹] →+* (R ⧸ a)[Sbar⁻¹] :=
    oreLiftOfUnits ((numeratorRingHom (S := Sbar)).comp π) hunitS
  let f₀ : R ⧸ a →+* R[S⁻¹] :=
    quotientLiftRingHom a (numeratorRingHom (S := S)) fun r hr ↦
      numeratorRingHom_eq_zero_iff.mpr ((mem_leftAssocIdeal_iff _).mp hr)
  have hunitSbar : ∀ sbar : Sbar, IsUnit (f₀ sbar.val) := fun sbar ↦ by
    rcases Submonoid.mem_map.mp sbar.property with ⟨s, hs, hseq⟩
    rw [← hseq, quotientLiftRingHom_mkRingHom]
    exact (numeratorUnit (S := S) ⟨s, hs⟩).isUnit
  let invFun : (R ⧸ a)[Sbar⁻¹] →+* R[S⁻¹] := oreLiftOfUnits f₀ hunitSbar
  { toFun := toFun
    invFun := invFun
    left_inv := DFunLike.congr_fun <| oreRingHom_ext
      (φ := invFun.comp toFun) (ψ := RingHom.id _) fun r ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun, f₀]
        rw [oreLiftOfUnits_numeratorRingHom, RingHom.comp_apply,
          oreLiftOfUnits_numeratorRingHom, quotientLiftRingHom_mkRingHom]
    right_inv := DFunLike.congr_fun <| oreRingHom_ext
      (φ := toFun.comp invFun) (ψ := RingHom.id _) fun q ↦ by
        obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
        rw [← TwoSidedIdeal.Quotient.coe_mkRingHom a]
        change (toFun.comp invFun) (numeratorRingHom (S := Sbar) (π r)) =
          numeratorRingHom (S := Sbar) (π r)
        dsimp only [RingHom.comp_apply, toFun, invFun, f₀]
        rw [oreLiftOfUnits_numeratorRingHom, quotientLiftRingHom_mkRingHom,
          oreLiftOfUnits_numeratorRingHom, RingHom.comp_apply]
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- `IsLeftDenominatorSet.quotientEquiv` intertwines `numeratorRingHom` with the quotient projection
modulo `leftAssocIdeal`. -/
@[grind =]
theorem IsLeftDenominatorSet.quotientEquiv_numeratorRingHom {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) (r : R) :
    hS.quotientEquiv (@OreLocalization.numeratorRingHom R _ S hS.oreSet r) =
      @OreLocalization.numeratorRingHom (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)))
        hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
        (TwoSidedIdeal.Quotient.mk (leftAssocIdeal hS.satisfiesLeftOre) r) := by
  let _ : OreSet S := hS.oreSet
  let a := leftAssocIdeal hS.satisfiesLeftOre
  let π := TwoSidedIdeal.Quotient.mkRingHom a
  let Sbar := S.map π
  let _ : OreSet Sbar := hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
  unfold IsLeftDenominatorSet.quotientEquiv
  dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [oreLiftOfUnits_numeratorRingHom, RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]

/-- Canonical ring isomorphism $R[S^{-1}] \simeq+*
(R^{\mathrm{op}}[(S^{\mathrm{op}})^{-1}])^{\mathrm{op}}$ between the left and right Ore
localizations at any two-sided denominator set $S \subseteq R$. -/
noncomputable def IsDenominatorSet.leftRightEquiv {S : Submonoid R} (hS : IsDenominatorSet S) :
    @OreLocalization R _ S hS.1.oreSet R _ ≃+*
      (@OreLocalization Rᵐᵒᵖ _ S.op
        (isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite.mp hS.2).oreSet
        Rᵐᵒᵖ _)ᵐᵒᵖ := by
  let _ : OreSet S := hS.1.oreSet
  let _ : OreSet S.op :=
    (isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite.mp hS.2).oreSet
  let numR : R →+* (Rᵐᵒᵖ[S.op⁻¹])ᵐᵒᵖ :=
    { toFun := fun r ↦ MulOpposite.op (numeratorRingHom (S := S.op) (MulOpposite.op r))
      map_one' := by rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
      map_mul' := fun x y ↦ by
        rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
      map_add' := fun x y ↦ by
        rw [MulOpposite.op_add, map_add, MulOpposite.op_add] }
  have hunitR : ∀ s : S, IsUnit (numR s.val) := fun s ↦
    (numeratorUnit (S := S.op) ⟨MulOpposite.op s.val, s.property⟩).isUnit.op
  let toFun : R[S⁻¹] →+* (Rᵐᵒᵖ[S.op⁻¹])ᵐᵒᵖ := oreLiftOfUnits numR hunitR
  let numL_op : Rᵐᵒᵖ →+* (R[S⁻¹])ᵐᵒᵖ := (numeratorRingHom (S := S)).op
  have hunitL_op : ∀ s : S.op, IsUnit (numL_op s.val) := fun s ↦ by
    change IsUnit (MulOpposite.op (numeratorRingHom (S := S) s.val.unop))
    exact (numeratorUnit (S := S) ⟨s.val.unop, s.property⟩).isUnit.op
  let invOp : Rᵐᵒᵖ[S.op⁻¹] →+* (R[S⁻¹])ᵐᵒᵖ := oreLiftOfUnits numL_op hunitL_op
  let invFun : (Rᵐᵒᵖ[S.op⁻¹])ᵐᵒᵖ →+* R[S⁻¹] :=
    { toFun := fun q ↦ (invOp q.unop).unop
      map_one' := by rw [MulOpposite.unop_one, map_one, MulOpposite.unop_one]
      map_mul' := fun x y ↦ by
        change (invOp (y.unop * x.unop)).unop = (invOp x.unop).unop * (invOp y.unop).unop
        rw [map_mul, MulOpposite.unop_mul]
      map_zero' := by rw [MulOpposite.unop_zero, map_zero, MulOpposite.unop_zero]
      map_add' := fun x y ↦ by
        change (invOp (x.unop + y.unop)).unop = (invOp x.unop).unop + (invOp y.unop).unop
        rw [map_add, MulOpposite.unop_add] }
  have hleft : invFun.comp toFun = RingHom.id R[S⁻¹] :=
    oreRingHom_ext fun r ↦ by
      dsimp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun]
      rw [oreLiftOfUnits_numeratorRingHom]
      change (invOp (numeratorRingHom (S := S.op) (MulOpposite.op r))).unop =
        numeratorRingHom (S := S) r
      rw [oreLiftOfUnits_numeratorRingHom]
      rfl
  have hright : ∀ q : (Rᵐᵒᵖ[S.op⁻¹])ᵐᵒᵖ, toFun (invFun q) = q := by
    let φ : Rᵐᵒᵖ[S.op⁻¹] →+* Rᵐᵒᵖ[S.op⁻¹] :=
      { toFun := fun u ↦ (toFun (invFun (MulOpposite.op u))).unop
        map_one' := by rw [MulOpposite.op_one, map_one, map_one, MulOpposite.unop_one]
        map_mul' := fun x y ↦ by
          change (toFun (invFun (MulOpposite.op y * MulOpposite.op x))).unop = _
          rw [map_mul, map_mul, MulOpposite.unop_mul]
        map_zero' := by rw [MulOpposite.op_zero, map_zero, map_zero, MulOpposite.unop_zero]
        map_add' := fun x y ↦ by
          change (toFun (invFun (MulOpposite.op x + MulOpposite.op y))).unop = _
          rw [map_add, map_add, MulOpposite.unop_add] }
    have hφ : φ = RingHom.id _ := oreRingHom_ext fun r ↦ by
      dsimp only [φ, RingHom.id_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        invFun, toFun]
      change (toFun ((invOp (numeratorRingHom (S := S.op) r)).unop)).unop =
        numeratorRingHom (S := S.op) r
      rw [oreLiftOfUnits_numeratorRingHom]
      change (toFun (numeratorRingHom (S := S) r.unop)).unop = numeratorRingHom (S := S.op) r
      rw [oreLiftOfUnits_numeratorRingHom]
      change numeratorRingHom (S := S.op) (MulOpposite.op r.unop) = numeratorRingHom (S := S.op) r
      rw [MulOpposite.op_unop]
    intro q
    exact MulOpposite.unop_injective (by simpa [φ] using DFunLike.congr_fun hφ q.unop)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := DFunLike.congr_fun hleft
      right_inv := hright
      map_mul' := toFun.map_mul
      map_add' := toFun.map_add }

end QuotientReductionsAndDuality

section IdealExtensions

variable {R : Type*} [Ring R]

/-- Left ideal extension $S^{-1} L = \{a /_{\mathrm{o}} s \mid a \in L,\; s \in S\}$ of a left ideal
`L : Ideal R` in the left Ore localization `R[S⁻¹]`. -/
def mapLeftIdeal (S : Submonoid R) [OreSet S] (L : Ideal R) : Ideal R[S⁻¹] where
  carrier := {w : R[S⁻¹] | ∃ (a : R) (s : S), a ∈ L ∧ w = a /ₒ s}
  add_mem' := by
    rintro _ _ ⟨a₁, s₁, ha₁, rfl⟩ ⟨a₂, s₂, ha₂, rfl⟩
    exact ⟨oreDenom (s₁ : R) s₂ * a₁ + oreNum (s₁ : R) s₂ * a₂, oreDenom (s₁ : R) s₂ * s₁,
      L.add_mem (L.mul_mem_left _ ha₁) (L.mul_mem_left _ ha₂), oreDiv_add_oreDiv⟩
  zero_mem' := ⟨0, 1, L.zero_mem, (zero_oreDiv' 1).symm⟩
  smul_mem' c := by
    intro x
    refine OreLocalization.ind (fun r₁ s₁ ↦ ?_) c
    rintro ⟨a₂, s₂, ha₂, rfl⟩
    exact ⟨oreNum r₁ s₂ * a₂, oreDenom r₁ s₂ * s₁, L.mul_mem_left _ ha₂, oreDiv_mul_oreDiv⟩

/-- Fraction membership characterization of `OreLocalization.mapLeftIdeal`. -/
@[simp, grind =]
theorem mem_mapLeftIdeal_iff (S : Submonoid R) [OreSet S] {L : Ideal R} {w : R[S⁻¹]} :
    w ∈ mapLeftIdeal S L ↔ ∃ (a : R) (s : S), a ∈ L ∧ w = a /ₒ s :=
  Iff.rfl

/-- Every fraction $a /_{\mathrm{o}} s$ with $a \in L$ belongs to `mapLeftIdeal S L`. -/
theorem oreDiv_mem_mapLeftIdeal {S : Submonoid R} [OreSet S] {L : Ideal R} {a : R}
    (ha : a ∈ L) (s : S) : (a /ₒ s : R[S⁻¹]) ∈ mapLeftIdeal S L :=
  ⟨a, s, ha, rfl⟩

/-- For $a \in L$, `numeratorRingHom a` belongs to `mapLeftIdeal S L`. -/
theorem numeratorRingHom_mem_mapLeftIdeal {S : Submonoid R} [OreSet S] {L : Ideal R} {a : R}
    (ha : a ∈ L) : numeratorRingHom (S := S) a ∈ mapLeftIdeal S L :=
  ⟨a, 1, ha, rfl⟩

/-- Monotonicity of `mapLeftIdeal` with respect to inclusion of left ideals. -/
theorem mapLeftIdeal_mono (S : Submonoid R) [OreSet S] {L₁ L₂ : Ideal R} (h : L₁ ≤ L₂) :
    mapLeftIdeal S L₁ ≤ mapLeftIdeal S L₂ :=
  fun _ ⟨a, s, ha, hw⟩ ↦ ⟨a, s, h ha, hw⟩

/-- Membership in the preimage `(mapLeftIdeal S L).comap numeratorRingHom` is equivalent to
left $S$-saturation $\exists s \in S,\; s r \in L$. -/
theorem mem_comap_mapLeftIdeal_iff (S : Submonoid R) [OreSet S] (L : Ideal R) {r : R} :
    r ∈ (mapLeftIdeal S L).comap (numeratorRingHom (S := S)) ↔ ∃ s ∈ S, s * r ∈ L := by
  rw [Ideal.mem_comap, mem_mapLeftIdeal_iff]
  refine ⟨fun ⟨a, s, ha, heq⟩ ↦ ?_, fun ⟨s, hs, hsr⟩ ↦ ?_⟩
  · have hzero : numeratorRingHom (S := S) ((s : R) * r - a) = 0 := by
      rw [map_sub, map_mul, heq, numeratorRingHom_apply, OreLocalization.mul_cancel,
        numeratorRingHom_apply, sub_self]
    obtain ⟨t, ht⟩ := numeratorRingHom_eq_zero_iff.mp hzero
    rw [mul_sub, sub_eq_zero, ← mul_assoc] at ht
    exact ⟨(t * s : S).val, (t * s).property, ht.symm ▸ L.mul_mem_left (t : R) ha⟩
  · refine ⟨s * r, ⟨s, hs⟩, hsr, ?_⟩
    refine (numeratorUnit (S := S) ⟨s, hs⟩).isUnit.mul_left_cancel ?_
    change numeratorRingHom (S := S) s * numeratorRingHom (S := S) r =
      numeratorRingHom (S := S) s * ((s * r) /ₒ ⟨s, hs⟩)
    rw [← map_mul, numeratorRingHom_apply (r := s * r), numeratorRingHom_apply (r := s)]
    exact (OreLocalization.mul_cancel (r := s * r) (s := ⟨s, hs⟩) (t := 1)).symm

/-- Extending the contraction of any left ideal $J$ of $R[S^{-1}]$ recovers $J$. -/
@[simp]
theorem mapLeftIdeal_comap (S : Submonoid R) [OreSet S] (J : Ideal R[S⁻¹]) :
    mapLeftIdeal S (J.comap (numeratorRingHom (S := S))) = J := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, s, ha, rfl⟩
    have h1 : (a /ₒ s : R[S⁻¹]) = ((1 : R) /ₒ s) * numeratorRingHom (S := S) a := by
      rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
    rw [h1]
    exact J.mul_mem_left _ ha
  · intro w hw
    refine OreLocalization.ind (fun r s h ↦ ?_) w hw
    have hr : numeratorRingHom (S := S) r ∈ J := by
      have hc : (numeratorRingHom (S := S) (s : R)) * (r /ₒ s) = numeratorRingHom (S := S) r := by
        rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
      rw [← hc]
      exact J.mul_mem_left _ h
    exact ⟨r, s, hr, rfl⟩

/-- Extending the zero left ideal produces $\bot$. -/
@[simp]
theorem mapLeftIdeal_bot (S : Submonoid R) [OreSet S] :
    mapLeftIdeal S (⊥ : Ideal R) = ⊥ := by
  refine le_bot_iff.mp ?_
  rintro _ ⟨a, s, ha, rfl⟩
  rw [(Submodule.mem_bot R).mp ha, zero_oreDiv']
  exact Submodule.zero_mem ⊥

/-- Extending the top left ideal produces $\top$. -/
@[simp]
theorem mapLeftIdeal_top (S : Submonoid R) [OreSet S] :
    mapLeftIdeal S (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.mpr fun w _ ↦ OreLocalization.ind (fun r s ↦ ⟨r, s, Submodule.mem_top, rfl⟩) w

/-- The extended left ideal $S^{-1} L$ equals $\top$ if and only if $L$ meets $S$. -/
theorem mapLeftIdeal_eq_top_iff_not_disjoint (S : Submonoid R) [OreSet S] (L : Ideal R) :
    mapLeftIdeal S L = ⊤ ↔ ¬ Disjoint (L : Set R) (S : Set R) := by
  rw [Ideal.eq_top_iff_one, Set.not_disjoint_iff]
  refine ⟨fun h1 ↦ ?_, fun ⟨s, hsL, hsS⟩ ↦ ?_⟩
  · have hcomap : (1 : R) ∈ (mapLeftIdeal S L).comap (numeratorRingHom (S := S)) := by
      rw [Ideal.mem_comap, map_one]; exact h1
    obtain ⟨s, hsS, hs1⟩ := (mem_comap_mapLeftIdeal_iff S L).mp hcomap
    rw [mul_one] at hs1
    exact ⟨s, hs1, hsS⟩
  · have hdiv : (s /ₒ ⟨s, hsS⟩ : R[S⁻¹]) = 1 := OreLocalization.div_eq_one' hsS
    rw [← hdiv]
    exact oreDiv_mem_mapLeftIdeal hsL ⟨s, hsS⟩

/-- Binary intersection compatibility for `mapLeftIdeal`. -/
theorem mapLeftIdeal_inf (S : Submonoid R) [OreSet S] (L₁ L₂ : Ideal R) :
    mapLeftIdeal S (L₁ ⊓ L₂) = mapLeftIdeal S L₁ ⊓ mapLeftIdeal S L₂ := by
  refine le_antisymm (le_inf (mapLeftIdeal_mono S inf_le_left) (mapLeftIdeal_mono S inf_le_right))
    fun w ⟨⟨a₁, s₁, ha₁, hw₁⟩, ⟨a₂, s₂, ha₂, hw₂⟩⟩ ↦ ?_
  have hore : SatisfiesLeftOre S :=
    (nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset.mp ⟨inferInstance⟩).1
  obtain ⟨r', s', heq⟩ := (satisfiesLeftOre_iff.mp hore) (s₁ : R) s₂
  have h1 : numeratorRingHom (S := S) ((s' : R) * (s₁ : R)) * w =
      numeratorRingHom (S := S) ((s' : R) * a₁) := by
    rw [hw₁, map_mul, mul_assoc, numeratorRingHom_apply (r := (s₁ : R)),
      OreLocalization.mul_cancel, ← numeratorRingHom_apply, ← map_mul]
  have h2 : numeratorRingHom (S := S) ((s' : R) * (s₁ : R)) * w =
      numeratorRingHom (S := S) (r' * a₂) := by
    rw [heq, hw₂, map_mul, mul_assoc, numeratorRingHom_apply (r := (s₂ : R)),
      OreLocalization.mul_cancel, ← numeratorRingHom_apply, ← map_mul]
  have hdiff : numeratorRingHom (S := S) ((s' : R) * a₁ - r' * a₂) = 0 := by
    rw [map_sub, ← h1, ← h2, sub_self]
  obtain ⟨t, ht⟩ := numeratorRingHom_eq_zero_iff.mp hdiff
  rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc] at ht
  let b : R := ((t : R) * (s' : R)) * a₁
  have hb₁ : b ∈ L₁ := L₁.mul_mem_left _ ha₁
  have hb₂ : b ∈ L₂ := by dsimp [b]; rw [ht]; exact L₂.mul_mem_left _ ha₂
  let u : S := t * s' * s₁
  refine ⟨b, u, ⟨hb₁, hb₂⟩, ?_⟩
  refine (numeratorUnit (S := S) u).isUnit.mul_left_cancel ?_
  have hu_cancel : numeratorRingHom (S := S) (u : R) * (b /ₒ u) = numeratorRingHom (S := S) b := by
    rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
  change numeratorRingHom (S := S) ((t : R) * (s' : R) * (s₁ : R)) * w =
    numeratorRingHom (S := S) (u : R) * (b /ₒ u)
  rw [hu_cancel, mul_assoc, map_mul, mul_assoc, h1, ← map_mul, ← mul_assoc]

private lemma biInf_insert_eq {ι α : Type*} [CompleteLattice α] [DecidableEq ι]
    (a : ι) (s : Finset ι) (f : ι → α) :
    (⨅ i ∈ insert a s, f i) = f a ⊓ ⨅ i ∈ s, f i :=
  le_antisymm
    (le_inf (iInf₂_le a (Finset.mem_insert_self a s))
      (le_iInf₂ fun i hi ↦ iInf₂_le i (Finset.mem_insert_of_mem hi)))
    (le_iInf₂ fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact inf_le_left
      · exact inf_le_right.trans (iInf₂_le i hi'))

/-- Finite nonempty intersection distributivity for `mapLeftIdeal`. -/
theorem mapLeftIdeal_biInf (S : Submonoid R) [OreSet S] {ι : Type*}
    (F : Finset ι) (hF : F.Nonempty) (L : ι → Ideal R) :
    mapLeftIdeal S (⨅ i ∈ F, L i) = ⨅ i ∈ F, mapLeftIdeal S (L i) := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s has hne ih =>
    rw [Finset.cons_eq_insert, biInf_insert_eq, biInf_insert_eq, mapLeftIdeal_inf, ih]

/-- Generator right-multiplication criterion for `mapLeftIdeal S b.asIdeal` to be two-sided when
`b : TwoSidedIdeal R`. -/
theorem mapLeftIdeal_isTwoSided_iff (S : Submonoid R) [OreSet S] (b : TwoSidedIdeal R) :
    (mapLeftIdeal S b.asIdeal).IsTwoSided ↔
      ∀ x ∈ b, ∀ s : S, (x /ₒ (1 : S)) * ((1 : R) /ₒ s) ∈ mapLeftIdeal S b.asIdeal := by
  refine ⟨fun h x hx s ↦ h.mul_mem_of_left ((1 : R) /ₒ s) (numeratorRingHom_mem_mapLeftIdeal hx),
    fun h ↦ ⟨fun {u} v hu ↦ ?_⟩⟩
  rcases (mem_mapLeftIdeal_iff S).mp hu with ⟨a, s₁, ha, rfl⟩
  refine OreLocalization.ind (fun r s₂ ↦ ?_) v
  obtain ⟨x, t, hx, hxt⟩ := (mem_mapLeftIdeal_iff S).mp (h a (TwoSidedIdeal.mem_asIdeal.mp ha) s₂)
  have h1 : (a /ₒ s₁ : R[S⁻¹]) = ((1 : R) /ₒ s₁) * (a /ₒ (1 : S)) := by
    rw [OreLocalization.one_div_mul, one_mul]
  have h2 : (r /ₒ s₂ : R[S⁻¹]) = ((1 : R) /ₒ s₂) * (r /ₒ (1 : S)) := by
    rw [OreLocalization.one_div_mul, one_mul]
  have hprod : (a /ₒ s₁ : R[S⁻¹]) * (r /ₒ s₂) =
      ((1 : R) /ₒ s₁) * (((x * r) /ₒ t) : R[S⁻¹]) := by
    calc (a /ₒ s₁ : R[S⁻¹]) * (r /ₒ s₂)
        = ((1 : R) /ₒ s₁) * (((a /ₒ (1 : S)) * ((1 : R) /ₒ s₂)) * (r /ₒ (1 : S))) := by
          rw [h1, h2, mul_assoc, mul_assoc]
      _ = ((1 : R) /ₒ s₁) * ((x /ₒ t) * (r /ₒ (1 : S))) := by rw [hxt]
      _ = ((1 : R) /ₒ s₁) * ((x * r) /ₒ t) := by rw [mul_div_one]
  rw [hprod]
  exact (mapLeftIdeal S b.asIdeal).mul_mem_left _
    (oreDiv_mem_mapLeftIdeal (TwoSidedIdeal.mem_asIdeal.mpr (b.mul_mem_right x r hx)) t)

/-- Bundled two-sided extended ideal $S^{-1} I \subseteq R[S^{-1}]$ when `mapLeftIdeal S I.asIdeal`
is two-sided. -/
def mapTwoSidedIdeal (S : Submonoid R) [OreSet S] (I : TwoSidedIdeal R)
    (h : (mapLeftIdeal S I.asIdeal).IsTwoSided) : TwoSidedIdeal R[S⁻¹] :=
  @Ideal.toTwoSided R[S⁻¹] _ (mapLeftIdeal S I.asIdeal) h

/-- Underlying `Ideal R[S⁻¹]` of `mapTwoSidedIdeal S I h`. -/
@[simp]
theorem asIdeal_mapTwoSidedIdeal (S : Submonoid R) [OreSet S] (I : TwoSidedIdeal R)
    (h : (mapLeftIdeal S I.asIdeal).IsTwoSided) :
    (mapTwoSidedIdeal S I h).asIdeal = mapLeftIdeal S I.asIdeal :=
  @Ideal.asIdeal_toTwoSided R[S⁻¹] _ (mapLeftIdeal S I.asIdeal) h

/-- Fraction membership characterization of `OreLocalization.mapTwoSidedIdeal`. -/
@[simp, grind =]
theorem mem_mapTwoSidedIdeal_iff (S : Submonoid R) [OreSet S] (I : TwoSidedIdeal R)
    (h : (mapLeftIdeal S I.asIdeal).IsTwoSided) {w : R[S⁻¹]} :
    w ∈ mapTwoSidedIdeal S I h ↔ ∃ (a : R) (s : S), a ∈ I ∧ w = a /ₒ s := by
  rw [← TwoSidedIdeal.mem_asIdeal, asIdeal_mapTwoSidedIdeal, mem_mapLeftIdeal_iff]
  simp_rw [TwoSidedIdeal.mem_asIdeal]

/-- Monotonicity of `mapTwoSidedIdeal` with respect to ideal inclusion. -/
theorem mapTwoSidedIdeal_mono (S : Submonoid R) [OreSet S] {I J : TwoSidedIdeal R} (hIJ : I ≤ J)
    (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided) (hJ : (mapLeftIdeal S J.asIdeal).IsTwoSided) :
    mapTwoSidedIdeal S I hI ≤ mapTwoSidedIdeal S J hJ := by
  intro w hw
  rcases (mem_mapTwoSidedIdeal_iff S I hI).mp hw with ⟨a, s, ha, rfl⟩
  exact (mem_mapTwoSidedIdeal_iff S J hJ).mpr ⟨a, s, hIJ ha, rfl⟩

private lemma asIdeal_comap_eq (S : Submonoid R) [OreSet S] (J : TwoSidedIdeal R[S⁻¹]) :
    (J.comap (numeratorRingHom (S := S))).asIdeal =
      J.asIdeal.comap (numeratorRingHom (S := S)) := by
  ext r
  rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, Ideal.mem_comap,
    TwoSidedIdeal.mem_asIdeal]

/-- For any two-sided ideal $J$ of $R[S^{-1}]$, extending its contraction yields $J.asIdeal$, which
is two-sided. -/
theorem mapTwoSidedIdeal_comap_isTwoSided (S : Submonoid R) [OreSet S]
    (J : TwoSidedIdeal R[S⁻¹]) :
    (mapLeftIdeal S (J.comap (numeratorRingHom (S := S))).asIdeal).IsTwoSided := by
  rw [asIdeal_comap_eq, mapLeftIdeal_comap]
  exact inferInstance

/-- Extending the contraction of any two-sided ideal $J$ of $R[S^{-1}]$ recovers $J$. -/
@[simp]
theorem mapTwoSidedIdeal_comap (S : Submonoid R) [OreSet S] (J : TwoSidedIdeal R[S⁻¹]) :
    mapTwoSidedIdeal S (J.comap (numeratorRingHom (S := S)))
      (mapTwoSidedIdeal_comap_isTwoSided S J) = J := by
  apply TwoSidedIdeal.asIdeal_injective
  rw [asIdeal_mapTwoSidedIdeal, asIdeal_comap_eq, mapLeftIdeal_comap]

private lemma mapLeftIdeal_mul_eq_asIdeal_mul (S : Submonoid R) [OreSet S] (I J : TwoSidedIdeal R)
    (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided) (hJ : (mapLeftIdeal S J.asIdeal).IsTwoSided) :
    mapLeftIdeal S (I * J).asIdeal =
      (mapTwoSidedIdeal S I hI * mapTwoSidedIdeal S J hJ).asIdeal := by
  let K := mapTwoSidedIdeal S I hI * mapTwoSidedIdeal S J hJ
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, s, hc, rfl⟩
    have hc_mem : numeratorRingHom (S := S) c ∈ K := by
      have hIJ_le : I * J ≤ K.comap (numeratorRingHom (S := S)) :=
        TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ by
          rw [TwoSidedIdeal.mem_comap, map_mul]
          exact TwoSidedIdeal.mul_mem_mul
            ((mem_mapTwoSidedIdeal_iff S I hI).mpr ⟨a, 1, ha, rfl⟩)
            ((mem_mapTwoSidedIdeal_iff S J hJ).mpr ⟨b, 1, hb, rfl⟩)
      exact (TwoSidedIdeal.mem_comap (numeratorRingHom (S := S))).mp
        (hIJ_le (TwoSidedIdeal.mem_asIdeal.mp hc))
    have hdiv : (c /ₒ s : R[S⁻¹]) = ((1 : R) /ₒ s) * numeratorRingHom (S := S) c := by
      rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
    rw [hdiv, TwoSidedIdeal.mem_asIdeal]
    exact K.mul_mem_left _ _ hc_mem
  · rw [TwoSidedIdeal.asIdeal_mul, asIdeal_mapTwoSidedIdeal, asIdeal_mapTwoSidedIdeal]
    refine Submodule.mul_le.mpr fun u hu v hv ↦ ?_
    rcases (mem_mapLeftIdeal_iff S).mp hv with ⟨b, t, hb, rfl⟩
    have hut : u * ((1 : R) /ₒ t) ∈ mapLeftIdeal S I.asIdeal := hI.mul_mem_of_left _ hu
    rcases (mem_mapLeftIdeal_iff S).mp hut with ⟨a, s, ha, heq⟩
    have hbt : (b /ₒ t : R[S⁻¹]) = ((1 : R) /ₒ t) * (b /ₒ (1 : S)) := by
      rw [OreLocalization.one_div_mul, one_mul]
    have hprod : u * (b /ₒ t) = (a * b) /ₒ s := by
      calc u * (b /ₒ t)
          = (u * ((1 : R) /ₒ t)) * (b /ₒ (1 : S)) := by rw [hbt, mul_assoc]
        _ = (a /ₒ s) * (b /ₒ (1 : S)) := by rw [heq]
        _ = (a * b) /ₒ s := mul_div_one
    rw [hprod]
    exact oreDiv_mem_mapLeftIdeal (TwoSidedIdeal.mem_asIdeal.mpr
      (TwoSidedIdeal.mul_mem_mul (TwoSidedIdeal.mem_asIdeal.mp ha)
        (TwoSidedIdeal.mem_asIdeal.mp hb))) s

/-- Product preservation of two-sidedness under `mapLeftIdeal`. -/
theorem mapTwoSidedIdeal_mul_isTwoSided (S : Submonoid R) [OreSet S] (I J : TwoSidedIdeal R)
    (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided) (hJ : (mapLeftIdeal S J.asIdeal).IsTwoSided) :
    (mapLeftIdeal S (I * J).asIdeal).IsTwoSided := by
  rw [mapLeftIdeal_mul_eq_asIdeal_mul S I J hI hJ]
  exact inferInstance

/-- Multiplicativity of `mapTwoSidedIdeal` on two-sided ideals with two-sided extensions. -/
theorem mapTwoSidedIdeal_mul (S : Submonoid R) [OreSet S] (I J : TwoSidedIdeal R)
    (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided) (hJ : (mapLeftIdeal S J.asIdeal).IsTwoSided) :
    mapTwoSidedIdeal S I hI * mapTwoSidedIdeal S J hJ =
      mapTwoSidedIdeal S (I * J) (mapTwoSidedIdeal_mul_isTwoSided S I J hI hJ) := by
  apply TwoSidedIdeal.asIdeal_injective
  rw [asIdeal_mapTwoSidedIdeal, mapLeftIdeal_mul_eq_asIdeal_mul S I J hI hJ]

end IdealExtensions

section QuotientCommutation

variable {R : Type*} [Ring R]

/-- Canonical $R[S^{-1}]$-linear module isomorphism
$(R[S^{-1}] \mathbin{/\!/} S^{-1} L) \simeq_{R[S^{-1}]} (R \mathbin{/\!/} L)[S^{-1}]$ for any left
ideal `L : Ideal R`. -/
noncomputable def quotientMapLeftIdealLinearEquiv (S : Submonoid R) [OreSet S] (L : Ideal R) :
    (R[S⁻¹] ⧸ mapLeftIdeal S L) ≃ₗ[R[S⁻¹]] (R ⧸ L)[S⁻¹] :=
  let e1 : (R ⧸ L)[S⁻¹] := (Submodule.Quotient.mk (1 : R) : R ⧸ L) /ₒ (1 : S)
  let f₀ : R[S⁻¹] →ₗ[R[S⁻¹]] (R ⧸ L)[S⁻¹] :=
    { toFun := fun w ↦ w • e1
      map_add' := fun x y ↦ add_smul x y e1
      map_smul' := fun c x ↦ mul_smul c x e1 }
  have hf₀_oreDiv : ∀ (r : R) (s : S),
      f₀ (r /ₒ s) = (Submodule.Quotient.mk r : R ⧸ L) /ₒ s := fun r s ↦ by
    change (r /ₒ s) • ((Submodule.Quotient.mk (1 : R) : R ⧸ L) /ₒ (1 : S)) = _
    rw [oreDiv_smul_char r (Submodule.Quotient.mk (1 : R) : R ⧸ L) s 1 r 1 (by simp)]
    simp [← Submodule.Quotient.mk_smul]
  have hker : mapLeftIdeal S L ≤ LinearMap.ker f₀ := by
    rintro _ ⟨a, s, ha, rfl⟩
    rw [LinearMap.mem_ker, hf₀_oreDiv, (Submodule.Quotient.mk_eq_zero L).mpr ha, zero_oreDiv]
  let toFun : (R[S⁻¹] ⧸ mapLeftIdeal S L) →ₗ[R[S⁻¹]] (R ⧸ L)[S⁻¹] :=
    (mapLeftIdeal S L).liftQ f₀ hker
  let numAdd : R →+ (R[S⁻¹] ⧸ mapLeftIdeal S L) :=
    AddMonoidHom.mk' (fun r ↦ Submodule.Quotient.mk (r /ₒ (1 : S))) fun x y ↦ by
      rw [← Submodule.Quotient.mk_add, add_oreDiv]
  let liftQ0 : (R ⧸ L) →+ (R[S⁻¹] ⧸ mapLeftIdeal S L) :=
    QuotientAddGroup.lift L.toAddSubgroup numAdd fun a ha ↦
      (Submodule.Quotient.mk_eq_zero _).mpr (oreDiv_mem_mapLeftIdeal ha 1)
  let invFun : (R ⧸ L)[S⁻¹] → (R[S⁻¹] ⧸ mapLeftIdeal S L) :=
    liftExpand (fun (q : R ⧸ L) (s : S) ↦ ((1 : R) /ₒ s : R[S⁻¹]) • liftQ0 q)
      (fun q t s ht ↦ by
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L q
        rw [← Submodule.Quotient.mk_smul L, smul_eq_mul]
        change ((1 : R) /ₒ s : R[S⁻¹]) • Submodule.Quotient.mk (r /ₒ (1 : S)) =
          ((1 : R) /ₒ ⟨t * s, ht⟩ : R[S⁻¹]) • Submodule.Quotient.mk ((t * r) /ₒ (1 : S))
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
          OreLocalization.one_div_mul, OreLocalization.one_div_mul, one_mul, one_mul]
        exact congr_arg Submodule.Quotient.mk (OreLocalization.expand r s t ht))
  { toFun := toFun
    invFun := invFun
    left_inv := fun z ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine OreLocalization.ind (fun r s ↦ ?_) w
      change invFun (f₀ (r /ₒ s)) = Submodule.Quotient.mk (r /ₒ s)
      rw [hf₀_oreDiv]
      change ((1 : R) /ₒ s : R[S⁻¹]) • Submodule.Quotient.mk (r /ₒ (1 : S)) = _
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, OreLocalization.one_div_mul, one_mul]
    right_inv := OreLocalization.ind fun q s ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L q
      change toFun (((1 : R) /ₒ s : R[S⁻¹]) • Submodule.Quotient.mk (r /ₒ (1 : S))) = _
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, OreLocalization.one_div_mul, one_mul]
      exact hf₀_oreDiv r s
    map_add' := toFun.map_add'
    map_smul' := toFun.map_smul' }

/-- Evaluating `quotientMapLeftIdealLinearEquiv` on the class of $r /_{\mathrm{o}} s$. -/
@[simp, grind =]
theorem quotientMapLeftIdealLinearEquiv_mk_oreDiv (S : Submonoid R) [OreSet S] (L : Ideal R)
    (r : R) (s : S) :
    quotientMapLeftIdealLinearEquiv S L (Submodule.Quotient.mk (r /ₒ s)) =
      (Submodule.Quotient.mk r : R ⧸ L) /ₒ s := by
  change (r /ₒ s : R[S⁻¹]) • ((Submodule.Quotient.mk (1 : R) : R ⧸ L) /ₒ (1 : S)) = _
  rw [oreDiv_smul_char r (Submodule.Quotient.mk (1 : R) : R ⧸ L) s 1 r 1 (by simp)]
  simp [← Submodule.Quotient.mk_smul]

/-- Canonical ring isomorphism
$(R[S^{-1}] \mathbin{/\!/} S^{-1} I) \simeq+* (R \mathbin{/\!/} I)[\bar{S}^{-1}]$ whenever
`mapLeftIdeal S I.asIdeal` is two-sided and the image $\bar{S}$ of $S$ in $R \mathbin{/\!/} I$ is a
left denominator set. -/
noncomputable def quotientMapTwoSidedIdealEquiv {S : Submonoid R} [OreSet S]
    (I : TwoSidedIdeal R) (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided)
    (hDen : IsLeftDenominatorSet (S.map (TwoSidedIdeal.Quotient.mkRingHom I))) :
    (R[S⁻¹] ⧸ mapTwoSidedIdeal S I hI) ≃+*
      @OreLocalization (R ⧸ I) _ (S.map (TwoSidedIdeal.Quotient.mkRingHom I)) hDen.oreSet
        (R ⧸ I) _ :=
  let π := TwoSidedIdeal.Quotient.mkRingHom I
  let Sbar := S.map π
  let _ : OreSet Sbar := hDen.oreSet
  let J := mapTwoSidedIdeal S I hI
  have hunitS : ∀ s : S, IsUnit (((numeratorRingHom (S := Sbar)).comp π) s.val) := fun s ↦ by
    rw [RingHom.comp_apply]
    exact (numeratorUnit (S := Sbar) ⟨π s.val, Submonoid.mem_map_of_mem π s.property⟩).isUnit
  let φ₀ : R[S⁻¹] →+* (R ⧸ I)[Sbar⁻¹] :=
    oreLiftOfUnits ((numeratorRingHom (S := Sbar)).comp π) hunitS
  have hφ₀_ker : ∀ w ∈ J, φ₀ w = 0 := by
    intro w hw
    rcases (mem_mapTwoSidedIdeal_iff S I hI).mp hw with ⟨a, s, ha, rfl⟩
    have hπa : ((numeratorRingHom (S := Sbar)).comp π) a = 0 := by
      rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    dsimp only [φ₀]
    rw [oreLiftOfUnits_oreDiv, hπa, mul_zero]
  let toFun : (R[S⁻¹] ⧸ J) →+* (R ⧸ I)[Sbar⁻¹] := quotientLiftRingHom J φ₀ hφ₀_ker
  let πJ := TwoSidedIdeal.Quotient.mkRingHom J
  let ψ₀_raw : R →+* (R[S⁻¹] ⧸ J) := πJ.comp (numeratorRingHom (S := S))
  have hψ₀_ker : ∀ a ∈ I, ψ₀_raw a = 0 := fun a ha ↦ by
    dsimp only [ψ₀_raw, RingHom.comp_apply, πJ]
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact (mem_mapTwoSidedIdeal_iff S I hI).mpr ⟨a, 1, ha, rfl⟩
  let ψ₀ : R ⧸ I →+* (R[S⁻¹] ⧸ J) := quotientLiftRingHom I ψ₀_raw hψ₀_ker
  have hunitSbar : ∀ sbar : Sbar, IsUnit (ψ₀ sbar.val) := fun sbar ↦ by
    rcases Submonoid.mem_map.mp sbar.property with ⟨s, hs, hseq⟩
    rw [← hseq]
    dsimp only [ψ₀, ψ₀_raw]
    rw [quotientLiftRingHom_mkRingHom, RingHom.comp_apply]
    exact (numeratorUnit (S := S) ⟨s, hs⟩).isUnit.map πJ
  let invFun : (R ⧸ I)[Sbar⁻¹] →+* (R[S⁻¹] ⧸ J) := oreLiftOfUnits ψ₀ hunitSbar
  have hleft : ∀ z : R[S⁻¹] ⧸ J, invFun (toFun z) = z := fun z ↦ by
    obtain ⟨w, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J z
    rw [← TwoSidedIdeal.Quotient.coe_mkRingHom J]
    have hcomp : invFun.comp φ₀ = πJ := oreRingHom_ext fun r ↦ by
      dsimp only [RingHom.comp_apply, φ₀, invFun, ψ₀, ψ₀_raw, πJ]
      rw [oreLiftOfUnits_numeratorRingHom, RingHom.comp_apply,
        oreLiftOfUnits_numeratorRingHom, quotientLiftRingHom_mkRingHom, RingHom.comp_apply]
    change invFun (toFun (πJ w)) = πJ w
    dsimp only [toFun]
    rw [quotientLiftRingHom_mkRingHom]
    exact DFunLike.congr_fun hcomp w
  have hright : ∀ u : (R ⧸ I)[Sbar⁻¹], toFun (invFun u) = u :=
    DFunLike.congr_fun <| oreRingHom_ext (φ := toFun.comp invFun) (ψ := RingHom.id _) fun q ↦ by
      obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
      rw [← TwoSidedIdeal.Quotient.coe_mkRingHom I]
      change toFun (invFun (numeratorRingHom (S := Sbar) (π r))) =
        numeratorRingHom (S := Sbar) (π r)
      dsimp only [invFun, toFun, ψ₀, ψ₀_raw, φ₀]
      rw [oreLiftOfUnits_numeratorRingHom, quotientLiftRingHom_mkRingHom, RingHom.comp_apply,
        quotientLiftRingHom_mkRingHom, oreLiftOfUnits_numeratorRingHom, RingHom.comp_apply]
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- `quotientMapTwoSidedIdealEquiv` sends the quotient class of `numeratorRingHom r` to
`numeratorRingHom (TwoSidedIdeal.Quotient.mk I r)`. -/
@[grind =]
theorem quotientMapTwoSidedIdealEquiv_mk_numeratorRingHom {S : Submonoid R} [OreSet S]
    (I : TwoSidedIdeal R) (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided)
    (hDen : IsLeftDenominatorSet (S.map (TwoSidedIdeal.Quotient.mkRingHom I))) (r : R) :
    quotientMapTwoSidedIdealEquiv I hI hDen
        (TwoSidedIdeal.Quotient.mk (mapTwoSidedIdeal S I hI) (numeratorRingHom (S := S) r)) =
      @OreLocalization.numeratorRingHom (R ⧸ I) _ (S.map (TwoSidedIdeal.Quotient.mkRingHom I))
        hDen.oreSet (TwoSidedIdeal.Quotient.mk I r) := by
  let π := TwoSidedIdeal.Quotient.mkRingHom I
  let Sbar := S.map π
  let _ : OreSet Sbar := hDen.oreSet
  unfold quotientMapTwoSidedIdealEquiv
  dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [quotientLiftRingHom_mk, oreLiftOfUnits_numeratorRingHom, RingHom.comp_apply,
    TwoSidedIdeal.Quotient.coe_mkRingHom]

/-- Evaluating the inverse of `quotientMapTwoSidedIdealEquiv` on the fraction
$(\mathrm{mk}\,r) /_{\mathrm{o}} (\mathrm{mk}\,s)$ recovers the quotient class of
$r /_{\mathrm{o}} s$. -/
@[simp, grind =]
theorem quotientMapTwoSidedIdealEquiv_symm_oreDiv {S : Submonoid R} [OreSet S]
    (I : TwoSidedIdeal R) (hI : (mapLeftIdeal S I.asIdeal).IsTwoSided)
    (hDen : IsLeftDenominatorSet (S.map (TwoSidedIdeal.Quotient.mkRingHom I)))
    (r : R) (s : S) :
    (quotientMapTwoSidedIdealEquiv I hI hDen).symm
        (@OreLocalization.oreDiv (R ⧸ I) _ (S.map (TwoSidedIdeal.Quotient.mkRingHom I))
          hDen.oreSet (R ⧸ I) _ (TwoSidedIdeal.Quotient.mk I r)
          ⟨TwoSidedIdeal.Quotient.mk I s.val,
            Submonoid.mem_map.mpr ⟨s.val, s.property,
              congr_fun (TwoSidedIdeal.Quotient.coe_mkRingHom I) s.val⟩⟩) =
      TwoSidedIdeal.Quotient.mk (mapTwoSidedIdeal S I hI) (r /ₒ s) := by
  let Sbar := S.map (TwoSidedIdeal.Quotient.mkRingHom I)
  let _ : OreSet Sbar := hDen.oreSet
  apply (quotientMapTwoSidedIdealEquiv I hI hDen).injective
  rw [RingEquiv.apply_symm_apply]
  let sbar : Sbar := ⟨TwoSidedIdeal.Quotient.mk I s.val,
    Submonoid.mem_map.mpr ⟨s.val, s.property, congr_fun
        (TwoSidedIdeal.Quotient.coe_mkRingHom I) s.val⟩⟩
  refine (numeratorUnit (S := Sbar) sbar).isUnit.mul_left_cancel ?_
  change numeratorRingHom (S := Sbar) (sbar : R ⧸ I) *
      ((TwoSidedIdeal.Quotient.mk I r) /ₒ sbar) =
    numeratorRingHom (S := Sbar) (sbar : R ⧸ I) *
      quotientMapTwoSidedIdealEquiv I hI hDen
        (TwoSidedIdeal.Quotient.mk (mapTwoSidedIdeal S I hI) (r /ₒ s))
  have h1 : numeratorRingHom (S := Sbar) (sbar : R ⧸ I) =
      quotientMapTwoSidedIdealEquiv I hI hDen
        (TwoSidedIdeal.Quotient.mk (mapTwoSidedIdeal S I hI) (numeratorRingHom (S := S) s.val)) :=
    (quotientMapTwoSidedIdealEquiv_mk_numeratorRingHom I hI hDen s.val).symm
  have hcancel_R : numeratorRingHom (S := S) s.val * (r /ₒ s) = numeratorRingHom (S := S) r := by
    rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
  have hcancel_Q : numeratorRingHom (S := Sbar) (sbar : R ⧸ I) *
      ((TwoSidedIdeal.Quotient.mk I r) /ₒ sbar) =
      numeratorRingHom (S := Sbar) (TwoSidedIdeal.Quotient.mk I r) := by
    rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
  rw [hcancel_Q, h1, ← map_mul (quotientMapTwoSidedIdealEquiv I hI hDen), ← map_mul, hcancel_R,
    quotientMapTwoSidedIdealEquiv_mk_numeratorRingHom]

end QuotientCommutation

section ConcreteWitnesses

/-- In $\mathbb{Z}/6\mathbb{Z}$, the submonoid of powers of $2$ is a two-sided denominator set. -/
theorem isDenominatorSet_powers_two_zmod6 :
    IsDenominatorSet (Submonoid.powers (2 : ZMod 6)) := by
  have hpow : ∀ n : ℕ, (2 : ZMod 6) ^ n = 1 ∨ (2 : ZMod 6) ^ n = 2 ∨ (2 : ZMod 6) ^ n = 4 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h1 | h2 | h4
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h4]; decide
  have h0 : (0 : ZMod 6) ∉ Submonoid.powers (2 : ZMod 6) := by
    rintro ⟨n, hn⟩
    change (2 : ZMod 6) ^ n = 0 at hn
    rcases hpow n with h1 | h2 | h4
    · rw [h1] at hn; exact absurd hn (by decide)
    · rw [h2] at hn; exact absurd hn (by decide)
    · rw [h4] at hn; exact absurd hn (by decide)
  have hl : IsLeftDenominatorSet (Submonoid.powers (2 : ZMod 6)) :=
    ⟨h0, fun a s ↦ ⟨a, s, mul_comm _ _⟩, fun _ ⟨s, hrs⟩ ↦ ⟨s, by rwa [mul_comm]⟩⟩
  exact ⟨hl, h0, fun a s ↦ ⟨a, s, mul_comm _ _⟩, fun _ ⟨s, hsr⟩ ↦ ⟨s, by rwa [mul_comm]⟩⟩

/-- In $\mathbb{Z}/6\mathbb{Z}$, the left associated torsion ideal of
$\{2^n \mid n \in \mathbb{N}\}$ is `TwoSidedIdeal.span {3}`. -/
theorem leftAssocIdeal_powers_two_zmod6_eq_span_three :
    leftAssocIdeal isDenominatorSet_powers_two_zmod6.isLeftDenominatorSet.satisfiesLeftOre =
      TwoSidedIdeal.span {(3 : ZMod 6)} := by
  have hpow : ∀ n : ℕ, (2 : ZMod 6) ^ n = 1 ∨ (2 : ZMod 6) ^ n = 2 ∨ (2 : ZMod 6) ^ n = 4 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h1 | h2 | h4
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h4]; decide
  refine le_antisymm (fun x hx ↦ ?_)
    (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · obtain ⟨⟨s, hs⟩, hsx⟩ := (mem_leftAssocIdeal_iff _).mp hx
    change s * x = 0 at hsx
    rcases hs with ⟨n, hn⟩
    change (2 : ZMod 6) ^ n = s at hn
    subst hn
    have hx3 : x = 0 ∨ x = 3 := by
      rcases hpow n with h1 | h2 | h4
      · rw [h1, one_mul] at hsx; exact Or.inl hsx
      · rw [h2] at hsx; clear hx; revert x hsx; decide
      · rw [h4] at hsx; clear hx; revert x hsx; decide
    rcases hx3 with rfl | rfl
    · exact TwoSidedIdeal.zero_mem _
    · exact TwoSidedIdeal.subset_span rfl
  · rw [SetLike.mem_coe, mem_leftAssocIdeal_iff]
    exact ⟨⟨2, Submonoid.mem_powers 2⟩, by decide⟩

/-- Noncommutative ideal-extension witness: in $M_2(\mathbb{Z})$ localized at the central powers of
$3 \cdot I_2$, the extension of the prime two-sided ideal generated by $2 \cdot I_2$ is a proper
two-sided ideal. -/
theorem mapLeftIdeal_span_two_matrix_int_isTwoSided_ne_top :
    let z3 : Matrix (Fin 2) (Fin 2) ℤ := 3 • 1
    let S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ) := Submonoid.powers z3
    ∃ hOre : OreSet S,
      (@mapLeftIdeal _ _ S hOre
        (TwoSidedIdeal.span {(2 • 1 : Matrix (Fin 2) (Fin 2) ℤ)}).asIdeal).IsTwoSided ∧
      @mapLeftIdeal _ _ S hOre
        (TwoSidedIdeal.span {(2 • 1 : Matrix (Fin 2) (Fin 2) ℤ)}).asIdeal ≠ ⊤ := by
  intro z3 S
  have hz3_comm : ∀ A : Matrix (Fin 2) (Fin 2) ℤ, z3 * A = A * z3 := fun A ↦ by
    dsimp [z3]; rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hz3_pow : ∀ n : ℕ, z3 ^ n = (3 ^ n : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      change ((3 ^ k : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) *
        ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) = _
      rw [smul_mul_smul_comm, one_mul, pow_succ, mul_smul]
  have hS_comm : ∀ s ∈ S, ∀ A : Matrix (Fin 2) (Fin 2) ℤ, s * A = A * s := by
    intro s hs A
    rcases hs with ⟨n, hn⟩
    change z3 ^ n = s at hn
    subst hn
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hz3_comm, ← mul_assoc, ih, mul_assoc]
  have hreg : IsRegularSubmonoid S := by
    rw [isRegularSubmonoid_iff]
    intro s hs
    rcases hs with ⟨n, hn⟩
    change z3 ^ n = s at hn
    subst hn
    rw [mem_nonZeroDivisors_iff]
    have h3ne : (3 ^ n : ℤ) ≠ 0 := pow_ne_zero n (by decide)
    refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · ext i j
      have hij := congr_fun₂ hX i j
      rw [hz3_pow n, smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.zero_apply,
        zsmul_eq_mul] at hij
      exact (mul_eq_zero.mp hij).resolve_left h3ne
    · ext i j
      have hij := congr_fun₂ hX i j
      rw [hz3_pow n, mul_smul_comm, mul_one, Matrix.smul_apply, Matrix.zero_apply,
        zsmul_eq_mul] at hij
      exact (mul_eq_zero.mp hij).resolve_left h3ne
  have hore : SatisfiesLeftOre S :=
      satisfiesLeftOre_iff.mpr fun A s ↦ ⟨A, s, hS_comm s.val s.property A⟩
  let _ : OreSet S := oreSetOfRegularAndLeftOre hreg hore
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [mapLeftIdeal_isTwoSided_iff]
    intro x hx s
    have hcomm_inv : (x /ₒ (1 : S)) * ((1 : Matrix (Fin 2) (Fin 2) ℤ) /ₒ s) = x /ₒ s := by
      refine (numeratorUnit (S := S) s).isUnit.mul_left_cancel ?_
      have hxs : (s : Matrix (Fin 2) (Fin 2) ℤ) * x = x * (s : Matrix (Fin 2) (Fin 2) ℤ) :=
        hS_comm s.val s.property x
      change numeratorRingHom (S := S) (s : Matrix (Fin 2) (Fin 2) ℤ) *
          ((x /ₒ (1 : S)) * ((1 : Matrix (Fin 2) (Fin 2) ℤ) /ₒ s)) =
        numeratorRingHom (S := S) (s : Matrix (Fin 2) (Fin 2) ℤ) * (x /ₒ s)
      calc numeratorRingHom (S := S) (s : Matrix (Fin 2) (Fin 2) ℤ) *
              ((x /ₒ (1 : S)) * ((1 : Matrix (Fin 2) (Fin 2) ℤ) /ₒ s))
          = (numeratorRingHom (S := S) (s : Matrix (Fin 2) (Fin 2) ℤ) *
              numeratorRingHom (S := S) x) * ((1 : Matrix (Fin 2) (Fin 2) ℤ) /ₒ s) := by
            rw [mul_assoc, ← numeratorRingHom_apply (r := x)]
        _ = (numeratorRingHom (S := S) x *
              numeratorRingHom (S := S) (s : Matrix (Fin 2) (Fin 2) ℤ)) *
              ((1 : Matrix (Fin 2) (Fin 2) ℤ) /ₒ s) := by
            rw [← map_mul, hxs, map_mul]
        _ = numeratorRingHom (S := S) x := by
            rw [mul_assoc, numeratorRingHom_apply (r := (s : Matrix (Fin 2) (Fin 2) ℤ)),
              OreLocalization.mul_cancel, ← OreLocalization.one_def, mul_one]
        _ = numeratorRingHom (S := S) (s : Matrix (Fin 2) (Fin 2) ℤ) * (x /ₒ s) := by
            rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
    rw [hcomm_inv]
    exact oreDiv_mem_mapLeftIdeal (TwoSidedIdeal.mem_asIdeal.mpr hx) s
  · rw [Ne, mapLeftIdeal_eq_top_iff_not_disjoint, not_not, Set.disjoint_left]
    intro s hsx hsS
    rcases hsS with ⟨n, hn⟩
    change z3 ^ n = s at hn
    subst hn
    have hx' : z3 ^ n ∈ TwoSidedIdeal.span {(2 • 1 : Matrix (Fin 2) (Fin 2) ℤ)} :=
      TwoSidedIdeal.mem_asIdeal.mp hsx
    rw [TwoSidedIdeal.mem_span_two_smul_one_matrix_iff] at hx'
    obtain ⟨k, hk⟩ := hx' 0 0
    rw [hz3_pow n, Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one] at hk
    change ((3 : ℤ) ^ n) = 2 * k at hk
    have hmod := congr_arg (· % 2) hk
    have h3mod : ∀ m : ℕ, ((3 : ℤ) ^ m) % 2 = 1 := fun m ↦ by
      induction m with
      | zero => decide
      | succ m' ihm => rw [pow_succ, Int.mul_emod, ihm]; decide
    rw [h3mod n] at hmod
    omega

end ConcreteWitnesses

end OreLocalization

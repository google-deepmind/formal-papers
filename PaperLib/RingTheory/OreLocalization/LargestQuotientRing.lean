module

public import PaperLib.RingTheory.OreLocalization.Basic
public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.OreLocalization.IdealExtension
public import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Largest Regular Ore Submonoids, Largest Quotient Rings, and Associated Denominator Sets

Every associative unital ring $R$ admits a unique largest regular left Ore submonoid $S_l(R)$,
largest regular right Ore submonoid $S_r(R)$, and largest regular two-sided Ore submonoid
$S_{l,r}(R)$, together with the corresponding largest left, right, and two-sided quotient rings
$Q_l(R) := R[S_l(R)^{-1}]$, $Q_r(R) := (R^{\mathrm{op}}[S_l(R^{\mathrm{op}})^{-1}])^{\mathrm{op}}$,
and $Q(R) := R[S_{l,r}(R)^{-1}]$ (V. V. Bavula, *The largest left quotient ring of a ring*, Comm.
Algebra 44 (2016), 3219–3261).

This module establishes:
- Regularity, left/right Ore closure, opposite-ring duality, and greatest-element characterizations
  of $S_l(R)$, $S_r(R)$, and $S_{l,r}(R)$, alongside canonical embeddings into $Q_l(R)$, $Q_r(R)$,
  and $Q(R)$ and left–right equivalence for $Q(R)$.
- Characterization of the largest regular left Ore submonoid and unit group of $Q_l(R)$
  ($S_l(Q_l(R)) = Q_l(R)^\times$, $Q_l(R)^\times \cap R = S_l(R)$, explicit fraction presentation
  $t /_{\mathrm{o}} s$ for $s, t \in S_l(R)$, and generation of $Q_l(R)^\times$ by $S_l(R)$),
  yielding canonical idempotence $Q_l(Q_l(R)) \simeq+* Q_l(R)$.
- The five-way equivalence linking semisimplicity of $Q_l(R)$, semisimplicity of the classical left
  quotient ring $R[(R^0)^{-1}]$, left orders in semisimple rings, semiprime left Goldie rings
  (A. W. Goldie, *Semi-prime rings with maximum condition*, Proc. London Math. Soc. (3) 10 (1960),
  201–220), and the regular-element characterization of essential left ideals, together with
  $S_l(R) = R^0$ and $Q_l(R) \simeq+* \mathrm{GoldieQuotient}(R)$.
- For any left associator two-sided ideal $I = \mathrm{ass}_l(S) \subsetneq R$, the largest
  $I$-associated left denominator set $S_{l,I}(R) := \pi_I^{-1}(S_l(R / I))$, recovery
  $\mathrm{ass}_l(S_{l,I}(R)) = I$, greatest-element universality, and the canonical quotient ring
  isomorphism $R[S_{l,I}(R)^{-1}] \simeq+* Q_l(R / I)$, illustrated on $\mathbb{Z}$,
  $M_2(\mathbb{Z})$, and $\mathbb{Z} / 6\mathbb{Z}$.

## Main declarations

- `OreLocalization.largestLeftOreSubmonoid`, `OreLocalization.largestRightOreSubmonoid`,
  `OreLocalization.largestTwoSidedOreSubmonoid`,
  `OreLocalization.isGreatest_largestLeftOreSubmonoid`,
  `OreLocalization.isGreatest_largestRightOreSubmonoid`,
  `OreLocalization.isGreatest_largestTwoSidedOreSubmonoid`.
- `OreLocalization.LargestLeftQuotientRing`, `OreLocalization.largestLeftQuotientRingHom`,
  `OreLocalization.LargestRightQuotientRing`, `OreLocalization.largestRightQuotientRingHom`,
  `OreLocalization.LargestTwoSidedQuotientRing`, `OreLocalization.largestTwoSidedQuotientRingHom`,
  `OreLocalization.largestTwoSidedQuotientRingLeftRightEquiv`.
- `OreLocalization.largestLeftOreSubmonoid_largestLeftQuotientRing`,
  `OreLocalization.isUnit_largestLeftQuotientRingHom_iff`,
  `OreLocalization.isUnit_largestLeftQuotientRing_iff`,
  `OreLocalization.subgroupClosure_range_unitMonoidHom_largestLeftQuotientRing`,
  `OreLocalization.largestLeftQuotientRingIdempotentEquiv`.
- `OreLocalization.largestLeftOreSubmonoid_eq_nonZeroDivisors_of_isSemisimpleRing`,
  `OreLocalization.isSemisimpleRing_largestLeftQuotientRing_tfae`,
  `OreLocalization.largestLeftQuotientRingEquivGoldieQuotient`.
- `OreLocalization.IsLeftAssIdeal`, `OreLocalization.largestAssocLeftOreSubmonoid`,
  `OreLocalization.IsLeftAssIdeal.isGreatest_largestAssocLeftOreSubmonoid`,
  `OreLocalization.LargestAssocLeftQuotientRing`,
  `OreLocalization.largestAssocLeftQuotientRingEquiv`.

## References

* Volodymur Bavula, *The minimal primes of localizations of rings*, arXiv:2312.17299 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OreLocalization

open scoped nonZeroDivisors

private lemma sSup_eq_closure_sUnion {M : Type*} [Monoid M] (C : Set (Submonoid M)) :
    sSup C = Submonoid.closure (⋃ S ∈ C, (S : Set M)) :=
  le_antisymm
    (sSup_le fun S hS ↦ le_trans (le_of_eq (Submonoid.closure_eq S).symm)
      (Submonoid.closure_mono (Set.subset_biUnion_of_mem hS)))
    (Submonoid.closure_le.mpr (Set.iUnion₂_subset fun _ hS ↦ le_sSup hS))

section LargestOreSubmonoids

variable (R : Type*) [Ring R]

/-- The largest regular left Ore submonoid $S_l(R)$ of a ring $R$, defined as the supremum of all
regular multiplicative submonoids satisfying the left Ore condition. -/
def largestLeftOreSubmonoid : Submonoid R :=
  sSup {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesLeftOre S}

/-- Definitional unfolding of `OreLocalization.largestLeftOreSubmonoid`. -/
lemma largestLeftOreSubmonoid_def :
    largestLeftOreSubmonoid R =
      sSup {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesLeftOre S} :=
  rfl

/-- The largest regular right Ore submonoid $S_r(R)$ of a ring $R$, defined as the supremum of all
regular multiplicative submonoids satisfying the right Ore condition. -/
def largestRightOreSubmonoid : Submonoid R :=
  sSup {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesRightOre S}

/-- Definitional unfolding of `OreLocalization.largestRightOreSubmonoid`. -/
lemma largestRightOreSubmonoid_def :
    largestRightOreSubmonoid R =
      sSup {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesRightOre S} :=
  rfl

/-- The largest regular two-sided Ore submonoid $S_{l,r}(R)$ of a ring $R$, defined as the supremum
of all regular multiplicative submonoids satisfying both the left and right Ore conditions. -/
def largestTwoSidedOreSubmonoid : Submonoid R :=
  sSup {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesLeftOre S ∧ SatisfiesRightOre S}

/-- Definitional unfolding of `OreLocalization.largestTwoSidedOreSubmonoid`. -/
lemma largestTwoSidedOreSubmonoid_def :
    largestTwoSidedOreSubmonoid R =
      sSup {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesLeftOre S ∧ SatisfiesRightOre S} :=
  rfl

variable {R}

/-- Every regular left Ore submonoid of $R$ is contained in `largestLeftOreSubmonoid R`. -/
theorem le_largestLeftOreSubmonoid_of_isRegular_and_leftOre {S : Submonoid R}
    (hreg : IsRegularSubmonoid S) (hore : SatisfiesLeftOre S) :
    S ≤ largestLeftOreSubmonoid R :=
  le_sSup ⟨hreg, hore⟩

/-- Every regular left denominator set of $R$ is contained in `largestLeftOreSubmonoid R`. -/
theorem le_largestLeftOreSubmonoid {S : Submonoid R} (hden : IsLeftDenominatorSet S)
    (hreg : IsRegularSubmonoid S) :
    S ≤ largestLeftOreSubmonoid R :=
  le_largestLeftOreSubmonoid_of_isRegular_and_leftOre hreg hden.isLeftOreSet.satisfiesLeftOre

/-- `largestLeftOreSubmonoid R` is a regular submonoid of $R$ ($S_l(R) \le R^0$). -/
theorem largestLeftOreSubmonoid_isRegularSubmonoid :
    IsRegularSubmonoid (largestLeftOreSubmonoid R) :=
  isRegularSubmonoid_iff.mpr (sSup_le fun _ hS ↦ isRegularSubmonoid_iff.mp hS.1)

/-- `largestLeftOreSubmonoid R` satisfies the left Ore condition in $R$. -/
theorem largestLeftOreSubmonoid_satisfiesLeftOre :
    SatisfiesLeftOre (largestLeftOreSubmonoid R) := by
  rw [satisfiesLeftOre_iff]
  intro r₀ s
  rcases s with ⟨s, hs⟩
  have hmem : s ∈ Submonoid.closure
      (⋃ S ∈ {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesLeftOre S}, (S : Set R)) := by
    rwa [← sSup_eq_closure_sUnion, ← largestLeftOreSubmonoid_def]
  revert r₀
  refine Submonoid.closure_induction
    (motive := fun x _ ↦ ∀ r : R, ∃ (r' : R) (s' : largestLeftOreSubmonoid R),
      (s' : R) * r = r' * x)
    ?_ ?_ ?_ hmem
  · intro x hx r
    rcases Set.mem_iUnion₂.mp hx with ⟨S, hS, hxS⟩
    obtain ⟨r', s', heq⟩ := (satisfiesLeftOre_iff.mp hS.2) r ⟨x, hxS⟩
    exact ⟨r', ⟨s'.val, le_sSup hS s'.property⟩, heq⟩
  · intro r
    exact ⟨r, 1, by simp⟩
  · intro s₁ s₂ _ _ ih₁ ih₂ r
    obtain ⟨r₁, t₁, h₁⟩ := ih₂ r
    obtain ⟨r₂, t₂, h₂⟩ := ih₁ r₁
    refine ⟨r₂, t₂ * t₁, ?_⟩
    calc ((t₂ * t₁ : largestLeftOreSubmonoid R) : R) * r
        = (t₂ : R) * ((t₁ : R) * r) := by rw [Submonoid.coe_mul, mul_assoc]
      _ = (t₂ : R) * (r₁ * s₂) := by rw [h₁]
      _ = ((t₂ : R) * r₁) * s₂ := (mul_assoc _ _ _).symm
      _ = (r₂ * s₁) * s₂ := by rw [h₂]
      _ = r₂ * (s₁ * s₂) := mul_assoc _ _ _

/-- Canonical `OreLocalization.OreSet` instance on `largestLeftOreSubmonoid R`. -/
noncomputable instance instOreSetLargestLeftOreSubmonoid :
    OreSet (largestLeftOreSubmonoid R) :=
  oreSetOfRegularAndLeftOre
    largestLeftOreSubmonoid_isRegularSubmonoid
    largestLeftOreSubmonoid_satisfiesLeftOre

/-- The group of units `IsUnit.submonoid R` is contained in `largestLeftOreSubmonoid R`. -/
theorem isUnitSubmonoid_le_largestLeftOreSubmonoid :
    IsUnit.submonoid R ≤ largestLeftOreSubmonoid R := by
  refine le_largestLeftOreSubmonoid_of_isRegular_and_leftOre ?_ ?_
  · rw [isRegularSubmonoid_iff]
    intro u hu
    exact ((IsUnit.mem_submonoid_iff u).mp hu).mem_nonZeroDivisors
  · rw [satisfiesLeftOre_iff]
    intro a s
    obtain ⟨u, hu⟩ := (IsUnit.mem_submonoid_iff s.val).mp s.property
    refine ⟨a * ↑u⁻¹, 1, ?_⟩
    simp [← hu, mul_assoc]

/-- Under `MulOpposite.op`, `largestRightOreSubmonoid R` maps to
`largestLeftOreSubmonoid Rᵐᵒᵖ`. -/
@[simp]
theorem largestRightOreSubmonoid_op :
    (largestRightOreSubmonoid R).op = largestLeftOreSubmonoid Rᵐᵒᵖ := by
  rw [largestRightOreSubmonoid_def, largestLeftOreSubmonoid_def, Submonoid.op_sSup]
  congr 1
  ext T
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, isRegularSubmonoid_iff,
    satisfiesRightOre_iff, satisfiesLeftOre_iff]
  constructor
  · rintro ⟨hreg, hore⟩
    refine ⟨fun x hx ↦ ?_, fun a s ↦ ?_⟩
    · rw [← MulOpposite.op_unop x, mem_nonZeroDivisors_mulOpposite_iff]
      exact hreg (Submonoid.mem_unop.mpr (by simp [hx]))
    · obtain ⟨a', s', heq⟩ := hore a.unop ⟨s.val.unop, Submonoid.mem_unop.mpr (by simp)⟩
      exact ⟨MulOpposite.op a', ⟨MulOpposite.op s'.val, Submonoid.mem_unop.mp s'.property⟩,
        MulOpposite.unop_injective (by simpa using heq)⟩
  · rintro ⟨hreg, hore⟩
    refine ⟨fun x hx ↦ ?_, fun a s ↦ ?_⟩
    · rw [← mem_nonZeroDivisors_mulOpposite_iff]
      exact hreg (Submonoid.mem_unop.mp hx)
    · obtain ⟨a', s', heq⟩ := hore (MulOpposite.op a)
        ⟨MulOpposite.op s.val, Submonoid.mem_unop.mp s.property⟩
      exact ⟨a'.unop, ⟨s'.val.unop, Submonoid.mem_unop.mpr (by simp)⟩,
        by simpa using congr_arg MulOpposite.unop heq⟩

/-- Every regular right Ore submonoid of $R$ is contained in `largestRightOreSubmonoid R`. -/
theorem le_largestRightOreSubmonoid_of_isRegular_and_rightOre {S : Submonoid R}
    (hreg : IsRegularSubmonoid S) (hore : SatisfiesRightOre S) :
    S ≤ largestRightOreSubmonoid R :=
  le_sSup ⟨hreg, hore⟩

/-- `largestRightOreSubmonoid R` is a regular submonoid of $R$ ($S_r(R) \le R^0$). -/
theorem largestRightOreSubmonoid_isRegularSubmonoid :
    IsRegularSubmonoid (largestRightOreSubmonoid R) :=
  isRegularSubmonoid_iff.mpr (sSup_le fun _ hS ↦ isRegularSubmonoid_iff.mp hS.1)

/-- `largestRightOreSubmonoid R` satisfies the right Ore condition in $R$. -/
theorem largestRightOreSubmonoid_satisfiesRightOre :
    SatisfiesRightOre (largestRightOreSubmonoid R) := by
  rw [satisfiesRightOre_iff]
  intro a s
  have hs_op : MulOpposite.op s.val ∈ largestLeftOreSubmonoid Rᵐᵒᵖ := by
    rw [← largestRightOreSubmonoid_op]
    exact s.property
  obtain ⟨a', s', heq⟩ := (satisfiesLeftOre_iff.mp largestLeftOreSubmonoid_satisfiesLeftOre)
    (MulOpposite.op a) ⟨MulOpposite.op s.val, hs_op⟩
  have hs'_mem : s'.val.unop ∈ largestRightOreSubmonoid R := by
    rw [← Submonoid.mem_op, largestRightOreSubmonoid_op]
    exact s'.property
  exact ⟨a'.unop, ⟨s'.val.unop, hs'_mem⟩, by simpa using congr_arg MulOpposite.unop heq⟩

/-- Every regular two-sided Ore submonoid of $R$ is contained in
`largestTwoSidedOreSubmonoid R`. -/
theorem le_largestTwoSidedOreSubmonoid_of_isRegular_and_twoSidedOre {S : Submonoid R}
    (hreg : IsRegularSubmonoid S) (hl : SatisfiesLeftOre S) (hr : SatisfiesRightOre S) :
    S ≤ largestTwoSidedOreSubmonoid R :=
  le_sSup ⟨hreg, hl, hr⟩

/-- `largestTwoSidedOreSubmonoid R` is contained in both `largestLeftOreSubmonoid R` and
`largestRightOreSubmonoid R`. -/
theorem largestTwoSidedOreSubmonoid_le_inf :
    largestTwoSidedOreSubmonoid R ≤ largestLeftOreSubmonoid R ⊓ largestRightOreSubmonoid R :=
  le_inf (sSup_le fun _ hS ↦ le_sSup ⟨hS.1, hS.2.1⟩)
    (sSup_le fun _ hS ↦ le_sSup ⟨hS.1, hS.2.2⟩)

/-- `largestTwoSidedOreSubmonoid R` is a regular submonoid of $R$ ($S_{l,r}(R) \le R^0$). -/
theorem largestTwoSidedOreSubmonoid_isRegularSubmonoid :
    IsRegularSubmonoid (largestTwoSidedOreSubmonoid R) :=
  isRegularSubmonoid_iff.mpr (sSup_le fun _ hS ↦ isRegularSubmonoid_iff.mp hS.1)

/-- `largestTwoSidedOreSubmonoid R` satisfies the left Ore condition in $R$. -/
theorem largestTwoSidedOreSubmonoid_satisfiesLeftOre :
    SatisfiesLeftOre (largestTwoSidedOreSubmonoid R) := by
  rw [satisfiesLeftOre_iff]
  intro r₀ s
  rcases s with ⟨s, hs⟩
  have hmem : s ∈ Submonoid.closure
      (⋃ S ∈ {S : Submonoid R | IsRegularSubmonoid S ∧ SatisfiesLeftOre S ∧ SatisfiesRightOre S},
        (S : Set R)) := by
    rwa [← sSup_eq_closure_sUnion, ← largestTwoSidedOreSubmonoid_def]
  revert r₀
  refine Submonoid.closure_induction
    (motive := fun x _ ↦ ∀ r : R, ∃ (r' : R) (s' : largestTwoSidedOreSubmonoid R),
      (s' : R) * r = r' * x)
    ?_ (fun r ↦ ⟨r, 1, by simp⟩) ?_ hmem
  · intro x hx r
    rcases Set.mem_iUnion₂.mp hx with ⟨S, hS, hxS⟩
    obtain ⟨r', s', heq⟩ := (satisfiesLeftOre_iff.mp hS.2.1) r ⟨x, hxS⟩
    exact ⟨r', ⟨s'.val, le_sSup hS s'.property⟩, heq⟩
  · intro s₁ s₂ _ _ ih₁ ih₂ r
    obtain ⟨r₁, t₁, h₁⟩ := ih₂ r
    obtain ⟨r₂, t₂, h₂⟩ := ih₁ r₁
    refine ⟨r₂, t₂ * t₁, ?_⟩
    calc ((t₂ * t₁ : largestTwoSidedOreSubmonoid R) : R) * r
        = (t₂ : R) * ((t₁ : R) * r) := by rw [Submonoid.coe_mul, mul_assoc]
      _ = (t₂ : R) * (r₁ * s₂) := by rw [h₁]
      _ = ((t₂ : R) * r₁) * s₂ := (mul_assoc _ _ _).symm
      _ = (r₂ * s₁) * s₂ := by rw [h₂]
      _ = r₂ * (s₁ * s₂) := mul_assoc _ _ _

/-- Under `MulOpposite.op`, `largestTwoSidedOreSubmonoid R` maps to
`largestTwoSidedOreSubmonoid Rᵐᵒᵖ`. -/
@[simp]
theorem largestTwoSidedOreSubmonoid_op :
    (largestTwoSidedOreSubmonoid R).op = largestTwoSidedOreSubmonoid Rᵐᵒᵖ := by
  rw [largestTwoSidedOreSubmonoid_def, largestTwoSidedOreSubmonoid_def, Submonoid.op_sSup]
  congr 1
  ext T
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, isRegularSubmonoid_iff,
    satisfiesRightOre_iff, satisfiesLeftOre_iff]
  constructor
  · rintro ⟨hreg, hl, hr⟩
    refine ⟨fun x hx ↦ ?_, fun a s ↦ ?_, fun a s ↦ ?_⟩
    · rw [← MulOpposite.op_unop x, mem_nonZeroDivisors_mulOpposite_iff]
      exact hreg (Submonoid.mem_unop.mpr (by simp [hx]))
    · obtain ⟨a', s', heq⟩ := hr a.unop ⟨s.val.unop, Submonoid.mem_unop.mpr (by simp)⟩
      exact ⟨MulOpposite.op a', ⟨MulOpposite.op s'.val, Submonoid.mem_unop.mp s'.property⟩,
        MulOpposite.unop_injective (by simpa using heq)⟩
    · obtain ⟨a', s', heq⟩ := hl a.unop ⟨s.val.unop, Submonoid.mem_unop.mpr (by simp)⟩
      exact ⟨MulOpposite.op a', ⟨MulOpposite.op s'.val, Submonoid.mem_unop.mp s'.property⟩,
        MulOpposite.unop_injective (by simpa using heq)⟩
  · rintro ⟨hreg, hl, hr⟩
    refine ⟨fun x hx ↦ ?_, fun a s ↦ ?_, fun a s ↦ ?_⟩
    · rw [← mem_nonZeroDivisors_mulOpposite_iff]
      exact hreg (Submonoid.mem_unop.mp hx)
    · obtain ⟨a', s', heq⟩ := hr (MulOpposite.op a)
        ⟨MulOpposite.op s.val, Submonoid.mem_unop.mp s.property⟩
      exact ⟨a'.unop, ⟨s'.val.unop, Submonoid.mem_unop.mpr (by simp)⟩,
        by simpa using congr_arg MulOpposite.unop heq⟩
    · obtain ⟨a', s', heq⟩ := hl (MulOpposite.op a)
        ⟨MulOpposite.op s.val, Submonoid.mem_unop.mp s.property⟩
      exact ⟨a'.unop, ⟨s'.val.unop, Submonoid.mem_unop.mpr (by simp)⟩,
        by simpa using congr_arg MulOpposite.unop heq⟩

/-- `largestTwoSidedOreSubmonoid R` satisfies the right Ore condition in $R$. -/
theorem largestTwoSidedOreSubmonoid_satisfiesRightOre :
    SatisfiesRightOre (largestTwoSidedOreSubmonoid R) := by
  rw [satisfiesRightOre_iff]
  intro a s
  have hs_op : MulOpposite.op s.val ∈ largestTwoSidedOreSubmonoid Rᵐᵒᵖ := by
    rw [← largestTwoSidedOreSubmonoid_op]
    exact s.property
  obtain ⟨a', s', heq⟩ := (satisfiesLeftOre_iff.mp largestTwoSidedOreSubmonoid_satisfiesLeftOre)
    (MulOpposite.op a) ⟨MulOpposite.op s.val, hs_op⟩
  have hs'_mem : s'.val.unop ∈ largestTwoSidedOreSubmonoid R := by
    rw [← Submonoid.mem_op, largestTwoSidedOreSubmonoid_op]
    exact s'.property
  exact ⟨a'.unop, ⟨s'.val.unop, hs'_mem⟩, by simpa using congr_arg MulOpposite.unop heq⟩

/-- Canonical `OreLocalization.OreSet` instance on `largestTwoSidedOreSubmonoid R`. -/
noncomputable instance instOreSetLargestTwoSidedOreSubmonoid :
    OreSet (largestTwoSidedOreSubmonoid R) :=
  oreSetOfRegularAndLeftOre
    largestTwoSidedOreSubmonoid_isRegularSubmonoid
    largestTwoSidedOreSubmonoid_satisfiesLeftOre

section Nontrivial

variable [Nontrivial R]

/-- Over a nontrivial ring $R$, `largestLeftOreSubmonoid R` is a left denominator set. -/
theorem isLeftDenominatorSet_largestLeftOreSubmonoid :
    IsLeftDenominatorSet (largestLeftOreSubmonoid R) :=
  isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre
    largestLeftOreSubmonoid_isRegularSubmonoid
    largestLeftOreSubmonoid_satisfiesLeftOre

/-- Over a nontrivial ring $R$, the left associator ideal of `largestLeftOreSubmonoid R` is
$\bot$. -/
@[simp]
theorem leftAssocIdeal_largestLeftOreSubmonoid :
    leftAssocIdeal (isLeftDenominatorSet_largestLeftOreSubmonoid (R := R)).satisfiesLeftOre = ⊥ :=
  (isLeftDenominatorSet_largestLeftOreSubmonoid
    (R := R)).leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mpr
    largestLeftOreSubmonoid_isRegularSubmonoid

/-- Over a nontrivial ring $R$, `largestLeftOreSubmonoid R` is the greatest element of the family
of regular left denominator sets of $R$. -/
theorem isGreatest_largestLeftOreSubmonoid :
    IsGreatest {S : Submonoid R | IsLeftDenominatorSet S ∧ IsRegularSubmonoid S}
      (largestLeftOreSubmonoid R) :=
  ⟨⟨isLeftDenominatorSet_largestLeftOreSubmonoid, largestLeftOreSubmonoid_isRegularSubmonoid⟩,
    fun _ hS ↦ le_largestLeftOreSubmonoid hS.1 hS.2⟩

/-- Over a nontrivial ring $R$, `largestRightOreSubmonoid R` is a right denominator set. -/
theorem isRightDenominatorSet_largestRightOreSubmonoid :
    IsRightDenominatorSet (largestRightOreSubmonoid R) := by
  rw [isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite, largestRightOreSubmonoid_op]
  exact isLeftDenominatorSet_largestLeftOreSubmonoid

/-- Over a nontrivial ring $R$, `largestRightOreSubmonoid R` is the greatest element of the family
of regular right denominator sets of $R$. -/
theorem isGreatest_largestRightOreSubmonoid :
    IsGreatest {S : Submonoid R | IsRightDenominatorSet S ∧ IsRegularSubmonoid S}
      (largestRightOreSubmonoid R) :=
  ⟨⟨isRightDenominatorSet_largestRightOreSubmonoid, largestRightOreSubmonoid_isRegularSubmonoid⟩,
    fun _ hS ↦ le_largestRightOreSubmonoid_of_isRegular_and_rightOre
      hS.2 hS.1.isRightOreSet.satisfiesRightOre⟩

/-- Over a nontrivial ring $R$, `largestTwoSidedOreSubmonoid R` is a two-sided denominator set. -/
theorem isDenominatorSet_largestTwoSidedOreSubmonoid :
    IsDenominatorSet (largestTwoSidedOreSubmonoid R) := by
  refine ⟨isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre
      largestTwoSidedOreSubmonoid_isRegularSubmonoid
      largestTwoSidedOreSubmonoid_satisfiesLeftOre, ?_⟩
  rw [isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite, largestTwoSidedOreSubmonoid_op]
  exact isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre
    largestTwoSidedOreSubmonoid_isRegularSubmonoid
    largestTwoSidedOreSubmonoid_satisfiesLeftOre

/-- Over a nontrivial ring $R$, `largestTwoSidedOreSubmonoid R` is the greatest element of the
family of regular two-sided denominator sets of $R$. -/
theorem isGreatest_largestTwoSidedOreSubmonoid :
    IsGreatest {S : Submonoid R | IsDenominatorSet S ∧ IsRegularSubmonoid S}
      (largestTwoSidedOreSubmonoid R) :=
  ⟨⟨isDenominatorSet_largestTwoSidedOreSubmonoid,
    largestTwoSidedOreSubmonoid_isRegularSubmonoid⟩,
    fun _ hS ↦ le_largestTwoSidedOreSubmonoid_of_isRegular_and_twoSidedOre
      hS.2 hS.1.1.satisfiesLeftOre hS.1.2.isRightOreSet.satisfiesRightOre⟩

end Nontrivial

end LargestOreSubmonoids

section LargestQuotientRings

variable (R : Type*) [Ring R]

/-- The largest left quotient ring $Q_l(R) := R[S_l(R)^{-1}]$ of a ring $R$, obtained by left Ore
localization at `largestLeftOreSubmonoid R`. -/
abbrev LargestLeftQuotientRing : Type _ :=
  R[(largestLeftOreSubmonoid R)⁻¹]

/-- The largest right quotient ring
$Q_r(R) := (R^{\mathrm{op}}[S_l(R^{\mathrm{op}})^{-1}])^{\mathrm{op}}$ of a ring $R$. -/
abbrev LargestRightQuotientRing : Type _ :=
  (Rᵐᵒᵖ[(largestLeftOreSubmonoid Rᵐᵒᵖ)⁻¹])ᵐᵒᵖ

/-- The largest two-sided quotient ring $Q(R) := R[S_{l,r}(R)^{-1}]$ of a ring $R$, obtained by
Ore localization at `largestTwoSidedOreSubmonoid R`. -/
abbrev LargestTwoSidedQuotientRing : Type _ :=
  R[(largestTwoSidedOreSubmonoid R)⁻¹]

variable {R}

/-- Canonical ring homomorphism $R \to+* Q_l(R)$ into `LargestLeftQuotientRing R`. -/
noncomputable def largestLeftQuotientRingHom :
    R →+* LargestLeftQuotientRing R :=
  numeratorRingHom (S := largestLeftOreSubmonoid R)

/-- Definitional unfolding of `OreLocalization.largestLeftQuotientRingHom`. -/
lemma largestLeftQuotientRingHom_def :
    largestLeftQuotientRingHom (R := R) = numeratorRingHom (S := largestLeftOreSubmonoid R) :=
  rfl

/-- Evaluating `largestLeftQuotientRingHom` at $r \in R$ yields the fraction
$r /_{\mathrm{o}} 1$. -/
lemma largestLeftQuotientRingHom_apply (r : R) :
    largestLeftQuotientRingHom r = (r /ₒ (1 : largestLeftOreSubmonoid R)) :=
  rfl

/-- `largestLeftQuotientRingHom` is a left Ore localization of $R$ at
`largestLeftOreSubmonoid R`. -/
theorem isLeftOreLocalization_largestLeftQuotientRingHom :
    IsLeftOreLocalization (largestLeftOreSubmonoid R) (largestLeftQuotientRingHom (R := R)) :=
  isLeftOreLocalization_numeratorRingHom
    largestLeftOreSubmonoid_isRegularSubmonoid.le_nonZeroDivisorsLeft

/-- The canonical ring homomorphism $R \to+* Q_l(R)$ is injective. -/
theorem largestLeftQuotientRingHom_injective :
    Function.Injective (largestLeftQuotientRingHom (R := R)) :=
  isLeftOreLocalization_largestLeftQuotientRingHom.injective

/-- If $R$ is nontrivial, `LargestLeftQuotientRing R` is nontrivial. -/
instance instNontrivialLargestLeftQuotientRing [Nontrivial R] :
    Nontrivial (LargestLeftQuotientRing R) :=
  largestLeftQuotientRingHom_injective.nontrivial

/-- Canonical ring homomorphism $R \to+* Q_r(R)$ into `LargestRightQuotientRing R`. -/
noncomputable def largestRightQuotientRingHom :
    R →+* LargestRightQuotientRing R where
  toFun r := MulOpposite.op (numeratorRingHom (S := largestLeftOreSubmonoid Rᵐᵒᵖ)
    (MulOpposite.op r))
  map_one' := by rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
  map_mul' _ _ := by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
  map_add' _ _ := by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]

/-- Definitional evaluation of `largestRightQuotientRingHom` at $r \in R$. -/
lemma largestRightQuotientRingHom_apply (r : R) :
    largestRightQuotientRingHom r =
      MulOpposite.op (numeratorRingHom (S := largestLeftOreSubmonoid Rᵐᵒᵖ) (MulOpposite.op r)) :=
  rfl

/-- `largestRightQuotientRingHom` is a right Ore localization of $R$ at
`largestRightOreSubmonoid R`. -/
theorem isRightOreLocalization_largestRightQuotientRingHom :
    IsRightOreLocalization (largestRightOreSubmonoid R) (largestRightQuotientRingHom (R := R)) := by
  have hh := isLeftOreLocalization_largestLeftQuotientRingHom (R := Rᵐᵒᵖ)
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_, fun q ↦ ?_⟩
  · exact MulOpposite.op_injective (hh.injective (MulOpposite.op_injective hab))
  · have hs_op : MulOpposite.op s.val ∈ largestLeftOreSubmonoid Rᵐᵒᵖ := by
      rw [← largestRightOreSubmonoid_op]; exact s.property
    obtain ⟨u, hu⟩ := hh.isUnit ⟨MulOpposite.op s.val, hs_op⟩
    refine ⟨⟨MulOpposite.op (u : LargestLeftQuotientRing Rᵐᵒᵖ),
        MulOpposite.op (↑u⁻¹ : LargestLeftQuotientRing Rᵐᵒᵖ),
        MulOpposite.unop_injective (by simp [← MulOpposite.op_mul]),
        MulOpposite.unop_injective (by simp [← MulOpposite.op_mul])⟩, ?_⟩
    exact MulOpposite.unop_injective
      (by simpa [largestRightQuotientRingHom_apply, largestLeftQuotientRingHom_def] using hu)
  · obtain ⟨a, s, heq⟩ := hh.exists_mul_eq q.unop
    have hs : s.val.unop ∈ largestRightOreSubmonoid R := by
      rw [← Submonoid.mem_op, largestRightOreSubmonoid_op]; exact s.property
    refine ⟨a.unop, ⟨s.val.unop, hs⟩, MulOpposite.unop_injective ?_⟩
    simpa [largestRightQuotientRingHom_apply, largestLeftQuotientRingHom_def] using heq

/-- The canonical ring homomorphism $R \to+* Q_r(R)$ is injective. -/
theorem largestRightQuotientRingHom_injective :
    Function.Injective (largestRightQuotientRingHom (R := R)) :=
  isRightOreLocalization_largestRightQuotientRingHom.injective

/-- Canonical ring homomorphism $R \to+* Q(R)$ into `LargestTwoSidedQuotientRing R`. -/
noncomputable def largestTwoSidedQuotientRingHom :
    R →+* LargestTwoSidedQuotientRing R :=
  numeratorRingHom (S := largestTwoSidedOreSubmonoid R)

/-- Definitional unfolding of `OreLocalization.largestTwoSidedQuotientRingHom`. -/
lemma largestTwoSidedQuotientRingHom_def :
    largestTwoSidedQuotientRingHom (R := R) =
      numeratorRingHom (S := largestTwoSidedOreSubmonoid R) :=
  rfl

/-- `largestTwoSidedQuotientRingHom` is simultaneously a left and right Ore localization of $R$ at
`largestTwoSidedOreSubmonoid R`. -/
theorem isLeftAndRightOreLocalization_largestTwoSidedQuotientRingHom :
    IsLeftOreLocalization (largestTwoSidedOreSubmonoid R)
        (largestTwoSidedQuotientRingHom (R := R)) ∧
      IsRightOreLocalization (largestTwoSidedOreSubmonoid R)
        (largestTwoSidedQuotientRingHom (R := R)) := by
  have hl : IsLeftOreLocalization (largestTwoSidedOreSubmonoid R)
      (largestTwoSidedQuotientRingHom (R := R)) :=
    isLeftOreLocalization_numeratorRingHom
      largestTwoSidedOreSubmonoid_isRegularSubmonoid.le_nonZeroDivisorsLeft
  exact ⟨hl, hl.isRightOreLocalization largestTwoSidedOreSubmonoid_satisfiesRightOre⟩

/-- The canonical ring homomorphism $R \to+* Q(R)$ is injective. -/
theorem largestTwoSidedQuotientRingHom_injective :
    Function.Injective (largestTwoSidedQuotientRingHom (R := R)) :=
  isLeftAndRightOreLocalization_largestTwoSidedQuotientRingHom.1.injective

/-- Over a nontrivial ring $R$, the left and right Ore localizations at
`largestTwoSidedOreSubmonoid R` are canonically isomorphic via
`IsDenominatorSet.leftRightEquiv`. -/
noncomputable def largestTwoSidedQuotientRingLeftRightEquiv [Nontrivial R] :
    LargestTwoSidedQuotientRing R ≃+*
      (@OreLocalization Rᵐᵒᵖ _ (largestTwoSidedOreSubmonoid R).op
        (isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite.mp
          (isDenominatorSet_largestTwoSidedOreSubmonoid (R := R)).2).oreSet Rᵐᵒᵖ _)ᵐᵒᵖ := by
  let hden := isDenominatorSet_largestTwoSidedOreSubmonoid (R := R)
  have hh2 : IsLeftOreLocalization (largestTwoSidedOreSubmonoid R)
      (@OreLocalization.numeratorRingHom R _ (largestTwoSidedOreSubmonoid R) hden.1.oreSet) := by
    let _ := hden.1.oreSet
    exact isLeftOreLocalization_numeratorRingHom
      largestTwoSidedOreSubmonoid_isRegularSubmonoid.le_nonZeroDivisorsLeft
  exact hh2.ringEquiv.trans hden.leftRightEquiv

end LargestQuotientRings

section BavulaUnitsAndIdempotence

variable {R : Type*} [Ring R]

private lemma mul_oreDiv_cancel_largestLeft (a : R) (s : largestLeftOreSubmonoid R) :
    largestLeftQuotientRingHom (s : R) * (a /ₒ s : LargestLeftQuotientRing R) =
      largestLeftQuotientRingHom a := by
  rw [largestLeftQuotientRingHom_def]
  exact OreLocalization.mul_cancel

/-- **Bavula's Theorem on Units of $Q_l(R)$.** For any ring $R$, the largest regular left Ore
submonoid of $Q_l(R)$ equals the group of units
`IsUnit.submonoid (LargestLeftQuotientRing R)`. -/
@[simp]
theorem largestLeftOreSubmonoid_largestLeftQuotientRing :
    largestLeftOreSubmonoid (LargestLeftQuotientRing R) =
      IsUnit.submonoid (LargestLeftQuotientRing R) := by
  refine le_antisymm ?_ isUnitSubmonoid_le_largestLeftOreSubmonoid
  let σ := largestLeftQuotientRingHom (R := R)
  let hh := isLeftOreLocalization_largestLeftQuotientRingHom (R := R)
  let T := largestLeftOreSubmonoid (LargestLeftQuotientRing R)
  let U : Submonoid R := T.comap σ.toMonoidHom
  have hU_reg : IsRegularSubmonoid U := by
    rw [isRegularSubmonoid_iff]
    intro u hu
    have hσu : σ u ∈ (LargestLeftQuotientRing R)⁰ :=
      largestLeftOreSubmonoid_isRegularSubmonoid hu
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hux ↦ hh.injective ?_, fun x hxu ↦ hh.injective ?_⟩
    · rw [map_zero]
      exact (mem_nonZeroDivisors_iff.mp hσu).1 (σ x) (by rw [← map_mul, hux, map_zero])
    · rw [map_zero]
      exact (mem_nonZeroDivisors_iff.mp hσu).2 (σ x) (by rw [← map_mul, hxu, map_zero])
  have hU_ore : SatisfiesLeftOre U := by
    rw [satisfiesLeftOre_iff]
    intro r u
    have huT : σ u.val ∈ T := u.property
    obtain ⟨q', t', hqt⟩ := (satisfiesLeftOre_iff.mp largestLeftOreSubmonoid_satisfiesLeftOre)
      (σ r) ⟨σ u.val, huT⟩
    obtain ⟨s, c, hc⟩ := hh.exists_common_left_denom ![t'.val, q']
    have hc0 : σ s * t'.val = σ (c 0) := hc 0
    have hc1 : σ s * q' = σ (c 1) := hc 1
    have hc0_mem : c 0 ∈ U := by
      change σ (c 0) ∈ T
      rw [← hc0]
      exact T.mul_mem (isUnitSubmonoid_le_largestLeftOreSubmonoid
        ((IsUnit.mem_submonoid_iff _).mpr (hh.isUnit s))) t'.property
    refine ⟨c 1, ⟨c 0, hc0_mem⟩, hh.injective ?_⟩
    calc σ (c 0 * r) = (σ s * t'.val) * σ r := by rw [map_mul, ← hc0]
      _ = σ s * (t'.val * σ r) := mul_assoc _ _ _
      _ = σ s * (q' * σ u.val) := by rw [hqt]
      _ = (σ s * q') * σ u.val := (mul_assoc _ _ _).symm
      _ = σ (c 1 * u.val) := by rw [hc1, map_mul]
  have hU_le : U ≤ largestLeftOreSubmonoid R :=
    le_largestLeftOreSubmonoid_of_isRegular_and_leftOre hU_reg hU_ore
  intro q hq
  rw [IsUnit.mem_submonoid_iff]
  obtain ⟨a, s, hsq⟩ := hh.exists_mul_eq q
  have haU : a ∈ U := by
    change σ a ∈ T
    rw [← hsq]
    exact T.mul_mem (isUnitSubmonoid_le_largestLeftOreSubmonoid
      ((IsUnit.mem_submonoid_iff _).mpr (hh.isUnit s))) hq
  obtain ⟨ua, hua⟩ := hh.isUnit ⟨a, hU_le haU⟩
  obtain ⟨us, hus⟩ := hh.isUnit s
  have hq_eq : q = ↑(us⁻¹ * ua) := us.isUnit.mul_left_cancel (by
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, hus, hsq, hua])
  rw [hq_eq]
  exact (us⁻¹ * ua).isUnit

/-- An element $r \in R$ maps to a unit in $Q_l(R)$ if and only if $r \in S_l(R)$. -/
@[simp]
theorem isUnit_largestLeftQuotientRingHom_iff {r : R} :
    IsUnit (largestLeftQuotientRingHom r) ↔ r ∈ largestLeftOreSubmonoid R := by
  refine ⟨fun hu ↦ ?_, fun hr ↦
    isLeftOreLocalization_largestLeftQuotientRingHom.isUnit ⟨r, hr⟩⟩
  let σ := largestLeftQuotientRingHom (R := R)
  let hh := isLeftOreLocalization_largestLeftQuotientRingHom (R := R)
  let V : Submonoid R := (IsUnit.submonoid (LargestLeftQuotientRing R)).comap σ.toMonoidHom
  have hV_reg : IsRegularSubmonoid V := by
    rw [isRegularSubmonoid_iff]
    intro v hv
    have hv_u : IsUnit (σ v) := (IsUnit.mem_submonoid_iff _).mp hv
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hvx ↦ hh.injective (by
        rw [map_zero]; exact hv_u.mul_right_eq_zero.mp (by rw [← map_mul, hvx, map_zero])),
      fun x hxv ↦ hh.injective (by
        rw [map_zero]; exact hv_u.mul_left_eq_zero.mp (by rw [← map_mul, hxv, map_zero]))⟩
  have hV_ore : SatisfiesLeftOre V := by
    rw [satisfiesLeftOre_iff]
    intro a v
    obtain ⟨uv, huv⟩ := (IsUnit.mem_submonoid_iff _).mp v.property
    obtain ⟨a', s', hmul⟩ := hh.exists_mul_eq (σ a * ↑uv⁻¹)
    refine ⟨a', ⟨s'.val, (IsUnit.mem_submonoid_iff _).mpr (hh.isUnit s')⟩, hh.injective ?_⟩
    have hv_eq : (uv : LargestLeftQuotientRing R) = σ v.val := huv
    have h1 := congr_arg (· * (uv : LargestLeftQuotientRing R)) hmul
    rw [mul_assoc (σ s'.val), mul_assoc (σ a), Units.inv_mul, mul_one, hv_eq,
      ← map_mul, ← map_mul] at h1
    exact h1
  exact le_largestLeftOreSubmonoid_of_isRegular_and_leftOre hV_reg hV_ore
    ((IsUnit.mem_submonoid_iff _).mpr hu)

/-- Contraction of `IsUnit.submonoid (LargestLeftQuotientRing R)` along
`largestLeftQuotientRingHom` recovers `largestLeftOreSubmonoid R`. -/
@[simp]
theorem comap_isUnitSubmonoid_largestLeftQuotientRingHom :
    (IsUnit.submonoid (LargestLeftQuotientRing R)).comap
      (largestLeftQuotientRingHom (R := R) : R →* LargestLeftQuotientRing R) =
      largestLeftOreSubmonoid R := by
  ext r
  simp [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]

/-- Contraction of `largestLeftOreSubmonoid (LargestLeftQuotientRing R)` along
`largestLeftQuotientRingHom` recovers `largestLeftOreSubmonoid R`. -/
theorem comap_largestLeftOreSubmonoid_largestLeftQuotientRingHom :
    (largestLeftOreSubmonoid (LargestLeftQuotientRing R)).comap
      (largestLeftQuotientRingHom (R := R) : R →* LargestLeftQuotientRing R) =
      largestLeftOreSubmonoid R := by
  rw [largestLeftOreSubmonoid_largestLeftQuotientRing,
    comap_isUnitSubmonoid_largestLeftQuotientRingHom]

/-- **Bavula's Characterization of Units of $Q_l(R)$.** An element $q \in Q_l(R)$ is a unit if and
only if $q = t /_{\mathrm{o}} s$ for some $s, t \in S_l(R)$. -/
theorem isUnit_largestLeftQuotientRing_iff {q : LargestLeftQuotientRing R} :
    IsUnit q ↔ ∃ s t : largestLeftOreSubmonoid R, q = (t : R) /ₒ s := by
  let hh := isLeftOreLocalization_largestLeftQuotientRingHom (R := R)
  constructor
  · intro hq
    induction q using OreLocalization.ind with | _ a s =>
    have hmul := mul_oreDiv_cancel_largestLeft a s
    have ha : a ∈ largestLeftOreSubmonoid R := by
      rw [← isUnit_largestLeftQuotientRingHom_iff, ← hmul]
      exact (hh.isUnit s).mul hq
    exact ⟨s, ⟨a, ha⟩, rfl⟩
  · rintro ⟨s, t, rfl⟩
    have hmul := mul_oreDiv_cancel_largestLeft (t : R) s
    obtain ⟨us, hus⟩ := hh.isUnit s
    obtain ⟨ut, hut⟩ := hh.isUnit t
    have heq : ((t : R) /ₒ s : LargestLeftQuotientRing R) = ↑(us⁻¹ * ut) :=
      us.isUnit.mul_left_cancel (by
        rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, hus, hmul, hut])
    rw [heq]
    exact (us⁻¹ * ut).isUnit

/-- The unit group `(LargestLeftQuotientRing R)ˣ` is generated as a subgroup by the canonical unit
images of `largestLeftOreSubmonoid R`. -/
theorem subgroupClosure_range_unitMonoidHom_largestLeftQuotientRing :
    Subgroup.closure
      (Set.range (isLeftOreLocalization_largestLeftQuotientRingHom (R := R)).unitMonoidHom) =
      ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨s, t, hst⟩ := isUnit_largestLeftQuotientRing_iff.mp u.isUnit
  let hh := isLeftOreLocalization_largestLeftQuotientRingHom (R := R)
  have hmul : hh.unitMonoidHom s * u = hh.unitMonoidHom t := by
    ext
    rw [Units.val_mul, hh.coe_unitMonoidHom, hh.coe_unitMonoidHom, hst]
    exact mul_oreDiv_cancel_largestLeft (t : R) s
  have hu_eq : u = (hh.unitMonoidHom s)⁻¹ * hh.unitMonoidHom t :=
    eq_inv_mul_of_mul_eq hmul
  rw [hu_eq]
  exact Subgroup.mul_mem _
    (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨s, rfl⟩))
    (Subgroup.subset_closure ⟨t, rfl⟩)

/-- **Bavula's Idempotence Theorem for $Q_l(R)$.** Iterating the largest left quotient ring
construction is canonically isomorphic to $Q_l(R)$ itself:
$Q_l(Q_l(R)) \simeq+* Q_l(R)$. -/
noncomputable def largestLeftQuotientRingIdempotentEquiv :
    LargestLeftQuotientRing (LargestLeftQuotientRing R) ≃+* LargestLeftQuotientRing R := by
  have hid : IsLeftOreLocalization
      (largestLeftOreSubmonoid (LargestLeftQuotientRing R))
      (RingHom.id (LargestLeftQuotientRing R)) := by
    refine ⟨Function.injective_id, fun s ↦ ?_, fun q ↦ ⟨q, 1, by simp⟩⟩
    have hs : s.val ∈ IsUnit.submonoid (LargestLeftQuotientRing R) := by
      rw [← largestLeftOreSubmonoid_largestLeftQuotientRing]
      exact s.property
    exact (IsUnit.mem_submonoid_iff _).mp hs
  exact hid.ringEquiv

/-- Evaluating `largestLeftQuotientRingIdempotentEquiv` on the canonical image of
$q \in Q_l(R)$ recovers $q$. -/
@[simp]
theorem largestLeftQuotientRingIdempotentEquiv_hom (q : LargestLeftQuotientRing R) :
    largestLeftQuotientRingIdempotentEquiv (largestLeftQuotientRingHom q) = q := by
  change (IsLeftOreLocalization.ringEquiv _) (numeratorRingHom q) = RingHom.id _ q
  exact IsLeftOreLocalization.ringEquiv_numeratorRingHom _ q

/-- Evaluating `largestLeftQuotientRingIdempotentEquiv.symm` at $q \in Q_l(R)$ yields
`largestLeftQuotientRingHom q`. -/
@[simp]
theorem largestLeftQuotientRingIdempotentEquiv_symm_apply (q : LargestLeftQuotientRing R) :
    largestLeftQuotientRingIdempotentEquiv.symm q = largestLeftQuotientRingHom q :=
  largestLeftQuotientRingIdempotentEquiv.injective (by simp)

end BavulaUnitsAndIdempotence

section BavulaSemisimplicityAndGoldie

universe u

variable {R : Type u} [Ring R]

/-- If `LargestLeftQuotientRing R` is semisimple, then `largestLeftOreSubmonoid R` equals the full
submonoid $R^0$ of regular elements of $R$. -/
theorem largestLeftOreSubmonoid_eq_nonZeroDivisors_of_isSemisimpleRing
    (hss : IsSemisimpleRing (LargestLeftQuotientRing R)) :
    largestLeftOreSubmonoid R = R⁰ := by
  refine le_antisymm (isRegularSubmonoid_iff.mp largestLeftOreSubmonoid_isRegularSubmonoid) ?_
  have _ : IsSemisimpleRing (LargestLeftQuotientRing R) := hss
  have _ : IsArtinianRing (LargestLeftQuotientRing R) := inferInstance
  let σ := largestLeftQuotientRingHom (R := R)
  let hh := isLeftOreLocalization_largestLeftQuotientRingHom (R := R)
  intro c hc
  rw [← isUnit_largestLeftQuotientRingHom_iff]
  refine IsArtinianRing.isUnit_iff_isRightRegular.mpr fun q₁ q₂ hq ↦ ?_
  dsimp only at hq
  have hdiff : (q₁ - q₂) * σ c = 0 := by rw [sub_mul, hq, sub_self]
  obtain ⟨a, s, hs⟩ := hh.exists_mul_eq (q₁ - q₂)
  have h0 : σ (a * c) = 0 := by
    rw [map_mul, ← hs, mul_assoc, hdiff, mul_zero]
  have hac : a * c = 0 := hh.injective (h0.trans (map_zero σ).symm)
  have ha0 : a = 0 := (mem_nonZeroDivisors_iff.mp hc).2 a hac
  have hq0 : q₁ - q₂ = 0 :=
    (hh.isUnit s).mul_right_eq_zero.mp (by rw [hs, ha0, map_zero])
  exact sub_eq_zero.mp hq0

private lemma satisfiesLeftOre_and_semisimple_of_essential_iff
    (hess : ∀ L : Ideal R, TauCeti.IsEssential L ↔ ∃ c ∈ L, c ∈ R⁰) :
    SatisfiesLeftOre R⁰ ∧ ∃ _ : OreSet R⁰, @IsSemisimpleRing R[R⁰⁻¹] _ := by
  have hore : SatisfiesLeftOre R⁰ := by
    rw [satisfiesLeftOre_iff]
    intro a s
    have hspan : TauCeti.IsEssential (Ideal.span {(s : R)}) :=
      (hess (Ideal.span {(s : R)})).mpr ⟨s.val, Ideal.mem_span_singleton_self s.val, s.property⟩
    obtain ⟨c, hc_mem, hc0⟩ :=
      (hess (Submodule.comap (LinearMap.mulRight R a) (Ideal.span {(s : R)}))).mp
        (hspan.comap (LinearMap.mulRight R a))
    rcases Submodule.mem_span_singleton.mp hc_mem with ⟨a', ha'⟩
    exact ⟨a', ⟨c, hc0⟩, by simpa [smul_eq_mul] using ha'.symm⟩
  let hOre : OreSet R⁰ := oreSetOfRegularAndLeftOre (isRegularSubmonoid_iff.mpr le_rfl) hore
  refine ⟨hore, hOre, ?_⟩
  let _ : OreSet R⁰ := hOre
  have hess_top : ∀ E : Submodule (GoldieQuotient R) (GoldieQuotient R),
      TauCeti.IsEssential E → E = ⊤ := fun E hE ↦ by
    let I := GoldieQuotient.comapLeftIdeal E
    have hI : TauCeti.IsEssential I := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      intro r hr0
      obtain ⟨q, hqE, hqr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hE)
        (numeratorRingHom r) (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hr0)
      induction q using OreLocalization.ind with | _ a s =>
      have hsa : (numeratorRingHom (s : R) : GoldieQuotient R) •
          ((a /ₒ s : GoldieQuotient R) • (numeratorRingHom r : GoldieQuotient R)) =
          (numeratorRingHom (a * r) : GoldieQuotient R) := by
        simp only [smul_eq_mul, ← mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv, map_mul]
      have harE : a • r ∈ I := by
        rw [smul_eq_mul, GoldieQuotient.mem_comapLeftIdeal_iff, ← hsa]
        exact E.smul_mem _ hqE
      refine ⟨a, harE, fun h0 ↦ hqr0 ?_⟩
      have hu : IsUnit (numeratorRingHom (s : R) : GoldieQuotient R) :=
        GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit s
      rw [smul_eq_mul] at h0
      rw [h0, map_zero] at hsa
      exact hu.mul_right_eq_zero.mp hsa
    obtain ⟨c, hcI, hc0⟩ := (hess I).mp hI
    rw [GoldieQuotient.mem_comapLeftIdeal_iff] at hcI
    have h1 : (1 : GoldieQuotient R) ∈ E :=
      (Units.inv_mul (numeratorUnit ⟨c, hc0⟩)) ▸ E.smul_mem _ hcI
    exact top_unique fun q _ ↦ by simpa using E.smul_mem q h1
  refine (isSemisimpleModule_iff _ _).mpr ⟨fun L ↦ ?_⟩
  obtain ⟨K, hbot, hLK⟩ := Submodule.exists_inf_eq_bot_and_isEssential_sup L
  exact ⟨K, disjoint_iff.mpr hbot, codisjoint_iff.mpr (hess_top _ hLK)⟩

variable (R) in
/-- **Bavula's Semisimplicity Theorem and Goldie's Theorem.** For any associative ring $R$, the
following five conditions are equivalent (`List.TFAE`):
1. The largest left quotient ring `LargestLeftQuotientRing R` is semisimple;
2. $R^0$ satisfies the left Ore condition and the classical left quotient ring $R[(R^0)^{-1}]$ is
   semisimple;
3. $R$ is a left order in a semisimple ring (there exists a left Ore localization $h : R \to Q$ at
   $R^0$ with $Q$ semisimple);
4. $R$ is a semiprime left Goldie ring (`IsSemiprimeRing R ∧ IsLeftGoldieRing R`);
5. A left ideal $L$ of $R$ is essential (`TauCeti.IsEssential L`) if and only if $L$ contains a
   regular element $c \in R^0$. -/
theorem isSemisimpleRing_largestLeftQuotientRing_tfae :
    List.TFAE
      [IsSemisimpleRing (LargestLeftQuotientRing R),
       SatisfiesLeftOre R⁰ ∧ ∃ _ : OreSet R⁰, @IsSemisimpleRing R[R⁰⁻¹] _,
       ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
         IsLeftOreLocalization R⁰ h ∧ IsSemisimpleRing Q,
       IsSemiprimeRing R ∧ IsLeftGoldieRing R,
       ∀ L : Ideal R, TauCeti.IsEssential L ↔ ∃ c ∈ L, c ∈ R⁰] := by
  tfae_have 1 → 3 := fun h1 ↦ by
    have heq := largestLeftOreSubmonoid_eq_nonZeroDivisors_of_isSemisimpleRing h1
    refine ⟨LargestLeftQuotientRing R, inferInstance, largestLeftQuotientRingHom, ?_, h1⟩
    rw [← heq]
    exact isLeftOreLocalization_largestLeftQuotientRingHom
  tfae_have 3 → 4 := fun ⟨Q, _, h, hh, _⟩ ↦
    isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization hh
  tfae_have 4 → 5 := fun ⟨hsp, hG⟩ L ↦
    hsp.isEssential_iff_exists_mem_nonZeroDivisors hG
  tfae_have 5 → 2 := satisfiesLeftOre_and_semisimple_of_essential_iff
  tfae_have 2 → 1 := fun ⟨hore, hOre, hss⟩ ↦ by
    let _ : OreSet R⁰ := hOre
    have _ : IsSemisimpleRing R[R⁰⁻¹] := hss
    have heq : largestLeftOreSubmonoid R = R⁰ :=
      le_antisymm
        (isRegularSubmonoid_iff.mp largestLeftOreSubmonoid_isRegularSubmonoid)
        (le_largestLeftOreSubmonoid_of_isRegular_and_leftOre
          (isRegularSubmonoid_iff.mpr le_rfl) hore)
    have hh1 : IsLeftOreLocalization R⁰ (largestLeftQuotientRingHom (R := R)) := by
      rw [← heq]
      exact isLeftOreLocalization_largestLeftQuotientRingHom
    exact hh1.ringEquiv.isSemisimpleRing
  tfae_finish

/-- When $R^0$ carries `[OreSet R⁰]`, `largestLeftOreSubmonoid R = R⁰` unconditionally. -/
theorem largestLeftOreSubmonoid_eq_nonZeroDivisors [OreSet R⁰] :
    largestLeftOreSubmonoid R = R⁰ :=
  le_antisymm
    (isRegularSubmonoid_iff.mp largestLeftOreSubmonoid_isRegularSubmonoid)
    (le_largestLeftOreSubmonoid_of_isRegular_and_leftOre (isRegularSubmonoid_iff.mpr le_rfl)
      (satisfiesLeftOre_iff.mpr fun r s ↦ ⟨oreNum r s, oreDenom r s, ore_eq r s⟩))

/-- Canonical ring isomorphism `LargestLeftQuotientRing R ≃+* GoldieQuotient R` whenever $R^0$
carries `[OreSet R⁰]`. -/
noncomputable def largestLeftQuotientRingEquivGoldieQuotient [OreSet R⁰] :
    LargestLeftQuotientRing R ≃+* GoldieQuotient R := by
  have hh : IsLeftOreLocalization (largestLeftOreSubmonoid R)
      (numeratorRingHom : R →+* GoldieQuotient R) := by
    rw [largestLeftOreSubmonoid_eq_nonZeroDivisors]
    exact GoldieQuotient.isLeftOreLocalization_numeratorRingHom
  exact hh.ringEquiv

/-- Evaluating `largestLeftQuotientRingEquivGoldieQuotient` on `largestLeftQuotientRingHom r`
recovers `numeratorRingHom r` in `GoldieQuotient R`. -/
@[simp]
theorem largestLeftQuotientRingEquivGoldieQuotient_hom [OreSet R⁰] (r : R) :
    largestLeftQuotientRingEquivGoldieQuotient (largestLeftQuotientRingHom r) =
      (numeratorRingHom r : GoldieQuotient R) :=
  IsLeftOreLocalization.ringEquiv_numeratorRingHom _ r

/-- Over any semiprime left Goldie ring $R$, `largestLeftOreSubmonoid R = R⁰`. -/
theorem largestLeftOreSubmonoid_eq_nonZeroDivisors_of_semiprime_leftGoldie
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    largestLeftOreSubmonoid R = R⁰ := by
  let _ : OreSet R⁰ := hsp.oreSetLeftGoldie hG
  exact largestLeftOreSubmonoid_eq_nonZeroDivisors

/-- Over any semiprime left Goldie ring $R$, `LargestLeftQuotientRing R` is semisimple. -/
theorem isSemisimpleRing_largestLeftQuotientRing_of_semiprime_leftGoldie
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    IsSemisimpleRing (LargestLeftQuotientRing R) :=
  ((isSemisimpleRing_largestLeftQuotientRing_tfae R).out 4 1).mp (And.intro hsp hG)

end BavulaSemisimplicityAndGoldie

section AssociatedLargestDenominatorSet

variable (R : Type*) [Ring R]

/-- A two-sided ideal $I$ of $R$ is a *left associator ideal* (`IsLeftAssIdeal R I`) if $I$ arises
as `leftAssocIdeal hS.satisfiesLeftOre` for some left denominator set $S \subseteq R$. -/
def IsLeftAssIdeal (I : TwoSidedIdeal R) : Prop :=
  ∃ S : Submonoid R, ∃ hS : IsLeftDenominatorSet S, leftAssocIdeal hS.satisfiesLeftOre = I

/-- Definitional unfolding of `OreLocalization.IsLeftAssIdeal`. -/
lemma isLeftAssIdeal_def (I : TwoSidedIdeal R) :
    IsLeftAssIdeal R I =
      (∃ S : Submonoid R, ∃ hS : IsLeftDenominatorSet S,
        leftAssocIdeal hS.satisfiesLeftOre = I) :=
  rfl

variable {R}

/-- Characterization of `OreLocalization.IsLeftAssIdeal`. -/
@[grind =]
lemma isLeftAssIdeal_iff {I : TwoSidedIdeal R} :
    IsLeftAssIdeal R I ↔
      ∃ S : Submonoid R, ∃ hS : IsLeftDenominatorSet S,
        leftAssocIdeal hS.satisfiesLeftOre = I :=
  Iff.rfl

/-- Every left associator ideal $I$ of $R$ is a proper two-sided ideal ($I \ne \top$). -/
theorem IsLeftAssIdeal.ne_top {I : TwoSidedIdeal R} (hI : IsLeftAssIdeal R I) : I ≠ ⊤ := by
  rcases hI with ⟨_, hS, rfl⟩
  exact leftAssocIdeal_ne_top hS.isLeftOreSet

/-- For any left associator ideal $I$ of $R$, the quotient ring $R \mathbin{/\!/} I$ is
nontrivial. -/
theorem IsLeftAssIdeal.nontrivial_quotient {I : TwoSidedIdeal R} (hI : IsLeftAssIdeal R I) :
    Nontrivial (R ⧸ I) :=
  ⟨⟨1, 0, fun h10 ↦ hI.ne_top <| eq_top_iff.mpr fun r _ ↦ by
    have h0 : TwoSidedIdeal.Quotient.mk I r = 0 := by
      rw [← mul_one r, map_mul, TwoSidedIdeal.Quotient.mk_one, h10, mul_zero]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0⟩⟩

/-- In any nontrivial ring $R$, the zero two-sided ideal $\bot$ is a left associator ideal. -/
theorem isLeftAssIdeal_bot [Nontrivial R] : IsLeftAssIdeal R ⊥ :=
  ⟨largestLeftOreSubmonoid R, isLeftDenominatorSet_largestLeftOreSubmonoid,
    leftAssocIdeal_largestLeftOreSubmonoid⟩

/-- The largest left denominator set $S_{l,I}(R)$ associated to a two-sided ideal $I \subseteq R$,
defined as the preimage of `largestLeftOreSubmonoid (R ⧸ I)` under the quotient ring homomorphism
$R \to+* R \mathbin{/\!/} I$. -/
def largestAssocLeftOreSubmonoid (I : TwoSidedIdeal R) : Submonoid R :=
  (largestLeftOreSubmonoid (R ⧸ I)).comap (TwoSidedIdeal.Quotient.mkRingHom I)

/-- Definitional unfolding of `OreLocalization.largestAssocLeftOreSubmonoid`. -/
lemma largestAssocLeftOreSubmonoid_def (I : TwoSidedIdeal R) :
    largestAssocLeftOreSubmonoid I =
      (largestLeftOreSubmonoid (R ⧸ I)).comap (TwoSidedIdeal.Quotient.mkRingHom I) :=
  rfl

/-- Membership characterization for `largestAssocLeftOreSubmonoid I`. -/
@[simp, grind =]
theorem mem_largestAssocLeftOreSubmonoid_iff {I : TwoSidedIdeal R} {r : R} :
    r ∈ largestAssocLeftOreSubmonoid I ↔
      TwoSidedIdeal.Quotient.mk I r ∈ largestLeftOreSubmonoid (R ⧸ I) := by
  rw [largestAssocLeftOreSubmonoid_def, Submonoid.mem_comap,
    TwoSidedIdeal.Quotient.coe_mkRingHom]

/-- Surjectivity of `TwoSidedIdeal.Quotient.mkRingHom I` identifies the image of
`largestAssocLeftOreSubmonoid I` with `largestLeftOreSubmonoid (R ⧸ I)`. -/
@[simp]
theorem map_largestAssocLeftOreSubmonoid (I : TwoSidedIdeal R) :
    (largestAssocLeftOreSubmonoid I).map (TwoSidedIdeal.Quotient.mkRingHom I) =
      largestLeftOreSubmonoid (R ⧸ I) := by
  ext q
  simp only [Submonoid.mem_map, mem_largestAssocLeftOreSubmonoid_iff,
    TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact ⟨fun ⟨_, hr, heq⟩ ↦ heq ▸ hr, fun hq ↦
    let ⟨r, hr⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    ⟨r, hr ▸ hq, hr⟩⟩

/-- Every left denominator set $S \subseteq R$ with `leftAssocIdeal hS.satisfiesLeftOre = I` is
contained in `largestAssocLeftOreSubmonoid I`. -/
theorem le_largestAssocLeftOreSubmonoid {I : TwoSidedIdeal R} {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) (hI : leftAssocIdeal hS.satisfiesLeftOre = I) :
    S ≤ largestAssocLeftOreSubmonoid I := by
  subst hI
  intro s hs
  rw [mem_largestAssocLeftOreSubmonoid_iff]
  have hmem : TwoSidedIdeal.Quotient.mk (leftAssocIdeal hS.satisfiesLeftOre) s ∈
      S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)) :=
    Submonoid.mem_map.mpr ⟨s, hs, congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom _) s⟩
  exact le_largestLeftOreSubmonoid
    hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet
    hS.map_quotient_leftAssocIdeal_isRegularSubmonoid hmem

/-- **Bavula's Lemma on $S_{l,\mathfrak{a}}(R)$ (Denominator Set Property).** If $I$ is a left
associator ideal of $R$, then `largestAssocLeftOreSubmonoid I` is a left denominator set of $R$. -/
theorem IsLeftAssIdeal.isLeftDenominatorSet_largestAssocLeftOreSubmonoid
    {I : TwoSidedIdeal R} (hI : IsLeftAssIdeal R I) :
    IsLeftDenominatorSet (largestAssocLeftOreSubmonoid I) := by
  have _ : Nontrivial (R ⧸ I) := hI.nontrivial_quotient
  obtain ⟨S₀, hS₀, hI_eq⟩ := hI
  have h0_notMem : (0 : R) ∉ largestAssocLeftOreSubmonoid I := by
    rw [mem_largestAssocLeftOreSubmonoid_iff, map_zero]
    exact (isLeftDenominatorSet_largestLeftOreSubmonoid (R := R ⧸ I)).zero_notMem
  have hle : S₀ ≤ largestAssocLeftOreSubmonoid I := le_largestAssocLeftOreSubmonoid hS₀ hI_eq
  have hI_mem : ∀ x : R, x ∈ I → ∃ u ∈ S₀, u * x = 0 := fun x hx ↦ by
    have hx' : x ∈ leftAssocIdeal hS₀.satisfiesLeftOre := hI_eq ▸ hx
    rwa [mem_leftAssocIdeal_iff, mem_leftTorsionSet_iff_exists_mem] at hx'
  have hore : SatisfiesLeftOre (largestAssocLeftOreSubmonoid I) := by
    rw [satisfiesLeftOre_iff]
    intro r s
    have hs_mem : TwoSidedIdeal.Quotient.mk I s.val ∈ largestLeftOreSubmonoid (R ⧸ I) :=
      mem_largestAssocLeftOreSubmonoid_iff.mp s.property
    obtain ⟨q', t', hqt⟩ :=
      (satisfiesLeftOre_iff.mp (largestLeftOreSubmonoid_satisfiesLeftOre (R := R ⧸ I)))
        (TwoSidedIdeal.Quotient.mk I r) ⟨TwoSidedIdeal.Quotient.mk I s.val, hs_mem⟩
    obtain ⟨r₁, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q'
    obtain ⟨t₁, ht₁_eq⟩ := TwoSidedIdeal.Quotient.mk_surjective I t'.val
    have ht₁_mem : t₁ ∈ largestAssocLeftOreSubmonoid I := by
      rw [mem_largestAssocLeftOreSubmonoid_iff, ht₁_eq]
      exact t'.property
    have hdiff_I : t₁ * r - r₁ * s.val ∈ I := by
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, ht₁_eq]
      exact sub_eq_zero.mpr hqt
    obtain ⟨u, huS₀, hu0⟩ := hI_mem _ hdiff_I
    refine ⟨u * r₁, ⟨u * t₁, (largestAssocLeftOreSubmonoid I).mul_mem (hle huS₀) ht₁_mem⟩, ?_⟩
    have hsub0 : u * t₁ * r - u * r₁ * s.val = 0 := by
      calc u * t₁ * r - u * r₁ * s.val = u * (t₁ * r - r₁ * s.val) := by
            rw [mul_sub, mul_assoc, mul_assoc]
        _ = 0 := hu0
    exact sub_eq_zero.mp hsub0
  refine ⟨h0_notMem, hore, fun r ⟨⟨s, hs⟩, hrs⟩ ↦ ?_⟩
  have hs_mem : TwoSidedIdeal.Quotient.mk I s ∈ largestLeftOreSubmonoid (R ⧸ I) :=
    mem_largestAssocLeftOreSubmonoid_iff.mp hs
  have hmk0 : TwoSidedIdeal.Quotient.mk I r * TwoSidedIdeal.Quotient.mk I s = 0 := by
    rw [← map_mul, hrs, map_zero]
  have hrI : r ∈ I := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
    ((mem_nonZeroDivisors_iff.mp (largestLeftOreSubmonoid_isRegularSubmonoid hs_mem)).2 _ hmk0)
  obtain ⟨u, huS₀, hur⟩ := hI_mem r hrI
  exact ⟨⟨u, hle huS₀⟩, hur⟩

/-- **Bavula's Lemma on $S_{l,\mathfrak{a}}(R)$ (Associator Ideal Recovery).** If $I$ is a left
associator ideal of $R$, then the left associator ideal of `largestAssocLeftOreSubmonoid I` is
precisely $I$. -/
@[simp]
theorem IsLeftAssIdeal.leftAssocIdeal_largestAssocLeftOreSubmonoid
    {I : TwoSidedIdeal R} (hI : IsLeftAssIdeal R I) :
    leftAssocIdeal hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid.satisfiesLeftOre = I := by
  refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rcases mem_leftTorsionSet_iff_exists_mem.mp ((mem_leftAssocIdeal_iff _).mp hr) with
      ⟨s, hs, hsr⟩
    have hs_mem : TwoSidedIdeal.Quotient.mk I s ∈ largestLeftOreSubmonoid (R ⧸ I) :=
      mem_largestAssocLeftOreSubmonoid_iff.mp hs
    have hmk0 : TwoSidedIdeal.Quotient.mk I s * TwoSidedIdeal.Quotient.mk I r = 0 := by
      rw [← map_mul, hsr, map_zero]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
      ((mem_nonZeroDivisors_iff.mp (largestLeftOreSubmonoid_isRegularSubmonoid hs_mem)).1 _ hmk0)
  · obtain ⟨S₀, hS₀, hI_eq⟩ := hI
    have hle := le_largestAssocLeftOreSubmonoid hS₀ hI_eq
    have hr' : r ∈ leftAssocIdeal hS₀.satisfiesLeftOre := hI_eq ▸ hr
    rcases mem_leftTorsionSet_iff_exists_mem.mp ((mem_leftAssocIdeal_iff _).mp hr') with
      ⟨s, hs, hsr⟩
    exact (mem_leftAssocIdeal_iff _).mpr
      (mem_leftTorsionSet_iff_exists_mem.mpr ⟨s, hle hs, hsr⟩)

/-- **Bavula's Lemma on $S_{l,\mathfrak{a}}(R)$ (Greatest Element Property).** If $I$ is a left
associator ideal of $R$, then `largestAssocLeftOreSubmonoid I` is the greatest element of the
family of left denominator sets of $R$ with left associator ideal $I$. -/
theorem IsLeftAssIdeal.isGreatest_largestAssocLeftOreSubmonoid
    {I : TwoSidedIdeal R} (hI : IsLeftAssIdeal R I) :
    IsGreatest
      {S : Submonoid R | ∃ hS : IsLeftDenominatorSet S, leftAssocIdeal hS.satisfiesLeftOre = I}
      (largestAssocLeftOreSubmonoid I) :=
  ⟨⟨hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid,
    hI.leftAssocIdeal_largestAssocLeftOreSubmonoid⟩,
    fun _ ⟨hS, hS_eq⟩ ↦ le_largestAssocLeftOreSubmonoid hS hS_eq⟩

/-- The quotient ring $R[S_{l,I}(R)^{-1}]$ of $R$ at `largestAssocLeftOreSubmonoid I` for a left
associator ideal $I$ of $R$. -/
abbrev LargestAssocLeftQuotientRing (I : TwoSidedIdeal R)
    (hI : IsLeftAssIdeal R I) : Type _ :=
  @OreLocalization R _ (largestAssocLeftOreSubmonoid I)
    hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid.oreSet R _

private lemma isLeftOreLocalization_comp_quotEquiv {I : TwoSidedIdeal R}
    (hI : IsLeftAssIdeal R I) :
    IsLeftOreLocalization
      ((largestAssocLeftOreSubmonoid I).map
        (TwoSidedIdeal.Quotient.mkRingHom
          (leftAssocIdeal hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid.satisfiesLeftOre)))
      ((largestLeftQuotientRingHom (R := R ⧸ I)).comp
        (TwoSidedIdeal.quotEquivOfEq
          hI.leftAssocIdeal_largestAssocLeftOreSubmonoid).toRingHom) := by
  let hden := hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid
  let I₀ := leftAssocIdeal hden.satisfiesLeftOre
  have hI₀ : I₀ = I := hI.leftAssocIdeal_largestAssocLeftOreSubmonoid
  let e_quot : R ⧸ I₀ ≃+* R ⧸ I := TwoSidedIdeal.quotEquivOfEq hI₀
  let Sbar := (largestAssocLeftOreSubmonoid I).map (TwoSidedIdeal.Quotient.mkRingHom I₀)
  have hhQ := isLeftOreLocalization_largestLeftQuotientRingHom (R := R ⧸ I)
  have hmap_S : ∀ x : R ⧸ I₀, x ∈ Sbar ↔ e_quot x ∈ largestLeftOreSubmonoid (R ⧸ I) := by
    intro x
    obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I₀ x
    simp only [e_quot, TwoSidedIdeal.quotEquivOfEq_mk, ← mem_largestAssocLeftOreSubmonoid_iff]
    refine ⟨fun hx ↦ ?_,
      fun hr ↦ Submonoid.mem_map.mpr ⟨r, hr, congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom I₀) r⟩⟩
    rcases Submonoid.mem_map.mp hx with ⟨s, hs, hs_eq⟩
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom] at hs_eq
    have hsub : r - s ∈ I := hI₀ ▸ TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, hs_eq, sub_self])
    have hmk_eq : TwoSidedIdeal.Quotient.mk I r = TwoSidedIdeal.Quotient.mk I s := by
      rw [← sub_eq_zero, ← map_sub, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact hsub
    rw [mem_largestAssocLeftOreSubmonoid_iff, hmk_eq]
    exact mem_largestAssocLeftOreSubmonoid_iff.mp hs
  exact isLeftOreLocalization_iff.mpr ⟨hhQ.injective.comp e_quot.injective,
    fun s ↦ hhQ.isUnit ⟨e_quot s.val, (hmap_S s.val).mp s.property⟩,
    fun q ↦ by
      obtain ⟨b, t, hbt⟩ := hhQ.exists_mul_eq q
      refine ⟨e_quot.symm b, ⟨e_quot.symm t.val,
        (hmap_S _).mpr (by rw [e_quot.apply_symm_apply]; exact t.property)⟩, ?_⟩
      change largestLeftQuotientRingHom (e_quot (e_quot.symm t.val)) * q =
        largestLeftQuotientRingHom (e_quot (e_quot.symm b))
      rwa [e_quot.apply_symm_apply, e_quot.apply_symm_apply]⟩

/-- **Bavula's Quotient Ring Isomorphism for $S_{l,\mathfrak{a}}(R)$.** For any left associator
ideal $I$ of $R$, `LargestAssocLeftQuotientRing I hI` is canonically ring-isomorphic to
`LargestLeftQuotientRing (R ⧸ I)`:
$R[S_{l,I}(R)^{-1}] \simeq+* Q_l(R / I)$. -/
@[no_expose]
noncomputable def largestAssocLeftQuotientRingEquiv {I : TwoSidedIdeal R}
    (hI : IsLeftAssIdeal R I) :
    LargestAssocLeftQuotientRing I hI ≃+* LargestLeftQuotientRing (R ⧸ I) :=
  let hden := hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid
  let _ : OreSet ((largestAssocLeftOreSubmonoid I).map
      (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hden.satisfiesLeftOre))) :=
    hden.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
  hden.quotientEquiv.trans (isLeftOreLocalization_comp_quotEquiv hI).ringEquiv

/-- Evaluating `largestAssocLeftQuotientRingEquiv` on the canonical numerator image of $r \in R$
sends $r$ to `largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk I r)`. -/
theorem largestAssocLeftQuotientRingEquiv_hom {I : TwoSidedIdeal R}
    (hI : IsLeftAssIdeal R I) (r : R) :
    largestAssocLeftQuotientRingEquiv hI
        (@OreLocalization.numeratorRingHom R _ (largestAssocLeftOreSubmonoid I)
          hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid.oreSet r) =
      largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk I r) := by
  let hden := hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid
  let _ : OreSet ((largestAssocLeftOreSubmonoid I).map
      (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hden.satisfiesLeftOre))) :=
    hden.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
  dsimp only [largestAssocLeftQuotientRingEquiv, RingEquiv.trans_apply]
  rw [hden.quotientEquiv_numeratorRingHom r,
    (isLeftOreLocalization_comp_quotEquiv hI).ringEquiv_numeratorRingHom]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    TwoSidedIdeal.quotEquivOfEq_mk]

/-- Evaluating `largestAssocLeftQuotientRingEquiv` at $r /_{\mathrm{o}} 1$ yields
`largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk I r)`. -/
@[simp]
theorem largestAssocLeftQuotientRingEquiv_oreDiv_one {I : TwoSidedIdeal R}
    (hI : IsLeftAssIdeal R I) (r : R) :
    largestAssocLeftQuotientRingEquiv hI
        (@OreLocalization.oreDiv R _ (largestAssocLeftOreSubmonoid I)
          hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid.oreSet R _ r 1) =
      largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk I r) :=
  largestAssocLeftQuotientRingEquiv_hom hI r

/-- Evaluating `(largestAssocLeftQuotientRingEquiv hI).symm` on
`largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk I r)` recovers $r /_{\mathrm{o}} 1$. -/
@[simp]
theorem largestAssocLeftQuotientRingEquiv_symm_hom {I : TwoSidedIdeal R}
    (hI : IsLeftAssIdeal R I) (r : R) :
    (largestAssocLeftQuotientRingEquiv hI).symm
        (largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk I r)) =
      @OreLocalization.oreDiv R _ (largestAssocLeftOreSubmonoid I)
        hI.isLeftDenominatorSet_largestAssocLeftOreSubmonoid.oreSet R _ r 1 :=
  (largestAssocLeftQuotientRingEquiv hI).injective (by simp)

end AssociatedLargestDenominatorSet

section ConcreteWitnesses

/-- For the ring of integers $\mathbb{Z}$, `largestLeftOreSubmonoid ℤ` equals $\mathbb{Z}^0$ and
`LargestLeftQuotientRing ℤ` is semisimple (a field). -/
theorem largestLeftOreSubmonoid_int_eq_and_semisimple :
    largestLeftOreSubmonoid ℤ = ℤ⁰ ∧ IsSemisimpleRing (LargestLeftQuotientRing ℤ) := by
  have hG : IsLeftGoldieRing ℤ := isGoldieRing_int.isLeftGoldieRing
  have hsp : IsSemiprimeRing ℤ := isSemiprimeRing_int
  exact ⟨largestLeftOreSubmonoid_eq_nonZeroDivisors_of_semiprime_leftGoldie hsp hG,
    isSemisimpleRing_largestLeftQuotientRing_of_semiprime_leftGoldie hsp hG⟩

/-- For the noncommutative matrix ring $M_2(\mathbb{Z})$, `largestLeftOreSubmonoid` equals
$(M_2(\mathbb{Z}))^0$ and `LargestLeftQuotientRing (Matrix (Fin 2) (Fin 2) ℤ)` is semisimple. -/
theorem largestLeftOreSubmonoid_matrix_int_eq_and_semisimple :
    largestLeftOreSubmonoid (Matrix (Fin 2) (Fin 2) ℤ) = (Matrix (Fin 2) (Fin 2) ℤ)⁰ ∧
      IsSemisimpleRing (LargestLeftQuotientRing (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hsp : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℤ) := isSemiprimeRing_matrix_int
  have _ : IsNoetherianRing (Matrix (Fin 2) (Fin 2) ℤ) :=
    IsNoetherianRing.of_finite ℤ (Matrix (Fin 2) (Fin 2) ℤ)
  have hG : IsLeftGoldieRing (Matrix (Fin 2) (Fin 2) ℤ) := isLeftGoldieRing_of_isNoetherianRing
  exact ⟨largestLeftOreSubmonoid_eq_nonZeroDivisors_of_semiprime_leftGoldie hsp hG,
    isSemisimpleRing_largestLeftQuotientRing_of_semiprime_leftGoldie hsp hG⟩

/-- In `ZMod 6`, the nonzero ideal `TwoSidedIdeal.span {3}` is a left associator ideal, and its
associated largest left denominator set strictly contains `Submonoid.powers 2` (for instance,
$5 \in S_{l,(3)}(\mathbb{Z}/6\mathbb{Z})$ whereas $5 \notin \{2^n \mid n \in \mathbb{N}\}$). -/
theorem isLeftAssIdeal_span_three_zmod6 :
    IsLeftAssIdeal (ZMod 6) (TwoSidedIdeal.span {(3 : ZMod 6)}) ∧
      (5 : ZMod 6) ∈ largestAssocLeftOreSubmonoid (TwoSidedIdeal.span {(3 : ZMod 6)}) ∧
      (5 : ZMod 6) ∉ Submonoid.powers (2 : ZMod 6) := by
  refine ⟨⟨Submonoid.powers (2 : ZMod 6), isDenominatorSet_powers_two_zmod6.isLeftDenominatorSet,
      leftAssocIdeal_powers_two_zmod6_eq_span_three⟩, ?_, ?_⟩
  · rw [mem_largestAssocLeftOreSubmonoid_iff]
    apply isUnitSubmonoid_le_largestLeftOreSubmonoid
    rw [IsUnit.mem_submonoid_iff]
    have hmul : TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {(3 : ZMod 6)}) 5 *
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {(3 : ZMod 6)}) 5 = 1 := by
      rw [← map_mul, ← TwoSidedIdeal.Quotient.mk_one, ← sub_eq_zero, ← map_sub,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      have h24 : (5 * 5 - 1 : ZMod 6) = 0 := by decide
      rw [h24]
      exact TwoSidedIdeal.zero_mem _
    exact ⟨⟨_, _, hmul, hmul⟩, rfl⟩
  · rintro ⟨n, hn⟩
    dsimp only at hn
    rcases n with _ | m
    · revert hn; decide
    · have h2 : ((2 * 2 ^ m : ℕ) : ZMod 6) = (5 : ZMod 6) := by
        simpa [pow_succ', Nat.cast_mul, Nat.cast_pow] using hn
      have hmod := congr_arg (fun x : ZMod 6 ↦ x.val % 2) h2
      have hval : ((2 * 2 ^ m : ℕ) : ZMod 6).val % 2 = 0 := by
        rw [ZMod.val_natCast]
        have hdvd : 2 ∣ (2 * 2 ^ m) % 6 :=
          Nat.dvd_mod_iff (by decide : 2 ∣ 6) |>.mpr (dvd_mul_right 2 (2 ^ m))
        exact Nat.mod_eq_zero_of_dvd hdvd
      have h5 : (5 : ZMod 6).val % 2 = 1 := by decide
      omega

end ConcreteWitnesses

end OreLocalization

module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder
public import PaperLib.GroupTheory.Order.PrimeComplement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# $T$-Solvable Groups and the Frobenius Criterion

This module develops two foundational (under standard Lean axioms) notions for finite groups and
their prime graph
complements:

1. **$T$-solvable and strictly $T$-solvable groups** (`Group.IsTSolvable`,
   `Group.IsStrictlyTSolvable`): groups admitting a composition series whose nonabelian step
   factors are all isomorphic to a fixed group $T$, with isomorphism invariance, Jordan–Hölder
   single-series characterization, closure under normal extensions, direct products, and semidirect
   products, and section monotonicity on prime spectra and prime graph complements.
2. **The Frobenius criterion** (`Group.SatisfiesFrobeniusCriterion`): groups that are cyclic,
   finite dihedral (`DihedralGroup n`, $n \ge 2$), or finite generalized quaternion
   (`QuaternionGroup n`, $n \ge 2$), together with isomorphism invariance and closure under
   subgroups (`Group.SatisfiesFrobeniusCriterion.subgroup`) and quotients
   (`Group.SatisfiesFrobeniusCriterion.of_surjective`).

Burnside's $p$-group classification (`PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup`),
$\mathrm{Aut}(A_n) \cong S_n$ for $n \ge 7$
(`PaperLib.GroupTheory.Order.TSolvable.AlternatingAut`), and the repaired Frobenius-criterion
obstruction in $\overline{\Gamma}(G)$ (`PaperLib.GroupTheory.Order.TSolvable`) build directly
on this module.

## Main declarations

- `Group.IsTSolvable`, `Group.isTSolvable_def`, `Group.isTSolvable_iff`,
  `Group.isTSolvable_iff_exists_compositionSeries`, `Group.IsStrictlyTSolvable`,
  `Group.isStrictlyTSolvable_def`, `Group.isStrictlyTSolvable_iff`, `MulEquiv.isTSolvable_iff`,
  `MulEquiv.isStrictlyTSolvable_iff`, `Group.IsTSolvable.of_isSolvable`,
  `Group.IsTSolvable.of_self`, `Group.IsStrictlyTSolvable.of_self`,
  `Group.isStrictlyTSolvable_iff_not_isSolvable_of_isTSolvable`,
  `Group.isTSolvable_iff_normal_and_quotient`, `Group.isStrictlyTSolvable_of_normal_or_quotient`,
  `Group.isTSolvable_prod_iff`, `Group.isStrictlyTSolvable_prod_iff`,
  `Group.isTSolvable_semidirectProduct_iff`,
  `Group.isStrictlyTSolvable_semidirectProduct_of_right`,
  `Group.IsStrictlyTSolvable.exists_section_mulEquiv`,
  `Group.IsStrictlyTSolvable.primeSpectrum_subset`,
  `Group.IsStrictlyTSolvable.primeGraphCompl_adj`.
- `Group.SatisfiesFrobeniusCriterion`, `Group.satisfiesFrobeniusCriterion_def`,
  `Group.satisfiesFrobeniusCriterion_iff`, `MulEquiv.satisfiesFrobeniusCriterion_iff`,
  `Group.satisfiesFrobeniusCriterion_of_isCyclic`,
  `Group.satisfiesFrobeniusCriterion_dihedralGroup`,
  `Group.satisfiesFrobeniusCriterion_quaternionGroup`,
  `Group.satisfiesFrobeniusCriterion_kleinFour`,
  `Group.SatisfiesFrobeniusCriterion.subgroup`, `Group.SatisfiesFrobeniusCriterion.of_surjective`.
- Concrete `[Nontrivial]` witnesses on `DihedralGroup 3`, `alternatingGroup (Fin 5)`,
  `Multiplicative (ZMod 2) × alternatingGroup (Fin 5)`, `DihedralGroup 2`, `QuaternionGroup 2`,
  and `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)`.
-/

@[expose] public section

open scoped IsMulCommutative

/-! ### 1. $T$-Solvable and Strictly $T$-Solvable Groups -/

namespace Group

section TSolvableDefs

variable (T G : Type*) [Group T] [Group G]

/-- A group $G$ is *$T$-solvable* if $G$ admits a composition series and every composition factor
of every composition series of $G$ is either abelian or isomorphic to $T$. -/
def IsTSolvable : Prop :=
  Group.HasCompositionSeries G ∧
    ∀ (s : CompositionSeries (Subgroup G)), Subgroup.IsCompositionSeries s →
      ∀ i : Fin s.length, IsMulCommutative (s.StepFactor i) ∨ Nonempty (s.StepFactor i ≃* T)

/-- Definitional expansion of `Group.IsTSolvable`. -/
theorem isTSolvable_def :
    IsTSolvable T G =
      (Group.HasCompositionSeries G ∧
        ∀ (s : CompositionSeries (Subgroup G)), Subgroup.IsCompositionSeries s →
          ∀ i : Fin s.length,
            IsMulCommutative (s.StepFactor i) ∨ Nonempty (s.StepFactor i ≃* T)) :=
  rfl

/-- Characterization unfolding `Group.IsTSolvable`. -/
@[grind =]
theorem isTSolvable_iff :
    IsTSolvable T G ↔
      Group.HasCompositionSeries G ∧
        ∀ (s : CompositionSeries (Subgroup G)), Subgroup.IsCompositionSeries s →
          ∀ i : Fin s.length,
            IsMulCommutative (s.StepFactor i) ∨ Nonempty (s.StepFactor i ≃* T) :=
  Iff.rfl

/-- A group $G$ is *strictly $T$-solvable* if it is $T$-solvable and $T$ occurs with strictly
positive composition multiplicity in $G$. -/
def IsStrictlyTSolvable : Prop :=
  IsTSolvable T G ∧ 0 < Group.compositionMultiplicity T G

/-- Definitional expansion of `Group.IsStrictlyTSolvable`. -/
theorem isStrictlyTSolvable_def :
    IsStrictlyTSolvable T G = (IsTSolvable T G ∧ 0 < Group.compositionMultiplicity T G) :=
  rfl

/-- Characterization unfolding `Group.IsStrictlyTSolvable`. -/
@[simp, grind =]
theorem isStrictlyTSolvable_iff :
    IsStrictlyTSolvable T G ↔ IsTSolvable T G ∧ 0 < Group.compositionMultiplicity T G :=
  Iff.rfl

end TSolvableDefs

section TSolvableAPI

variable {T T' G G' : Type*} [Group T] [Group T'] [Group G] [Group G']

private lemma isMulCommutative_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsMulCommutative A) : IsMulCommutative B :=
  .of_comm fun x y ↦ by
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, h.is_comm.comm a b, map_mul]

private lemma finite_semidirectProduct {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) : Finite (N ⋊[φ] H) :=
  Finite.of_equiv (N × H)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.left, x.right)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- By the Jordan–Hölder theorem, $G$ is $T$-solvable if and only if *some* composition series of
$G$ has every step factor abelian or isomorphic to $T$. -/
theorem isTSolvable_iff_exists_compositionSeries :
    IsTSolvable T G ↔
      ∃ (s : CompositionSeries (Subgroup G)), Subgroup.IsCompositionSeries s ∧
        ∀ i : Fin s.length, IsMulCommutative (s.StepFactor i) ∨ Nonempty (s.StepFactor i ≃* T) := by
  constructor
  · rintro ⟨⟨s, hs⟩, hall⟩
    exact ⟨s, hs, hall s hs⟩
  · rintro ⟨s₀, hs₀, hfac₀⟩
    refine ⟨⟨s₀, hs₀⟩, fun s hs i ↦ ?_⟩
    obtain ⟨_, ⟨σ, hσ⟩⟩ := CompositionSeries.subgroup_jordan_holder s s₀
      (hs.head_eq_bot.trans hs₀.head_eq_bot.symm) (hs.last_eq_top.trans hs₀.last_eq_top.symm)
    obtain ⟨e⟩ := hσ i
    rcases hfac₀ (σ i) with hcomm | hne
    · exact Or.inl (isMulCommutative_of_mulEquiv e.symm hcomm)
    · obtain ⟨f⟩ := hne
      exact Or.inr ⟨e.trans f⟩

/-- Transport of `Group.IsTSolvable` along a group isomorphism on the ambient group. -/
theorem IsTSolvable.of_mulEquiv (h : IsTSolvable T G) (e : G ≃* G') : IsTSolvable T G' := by
  rw [isTSolvable_iff_exists_compositionSeries] at h ⊢
  obtain ⟨s, hs, hfac⟩ := h
  refine ⟨s.mapSubgroupMulEquiv e, hs.mapSubgroupMulEquiv e, fun i ↦ ?_⟩
  let i₀ : Fin s.length := i
  have he : s.StepFactor i₀ ≃* (s.mapSubgroupMulEquiv e).StepFactor i :=
    s.mapSubgroupMulEquivStepFactor e i₀
  rcases hfac i₀ with hcomm | hne
  · exact Or.inl (isMulCommutative_of_mulEquiv he hcomm)
  · obtain ⟨f⟩ := hne
    exact Or.inr ⟨he.symm.trans f⟩

/-- Transport of `Group.IsTSolvable` along a group isomorphism on the target simple factor $T$. -/
theorem IsTSolvable.of_mulEquiv_left (h : IsTSolvable T G) (e : T ≃* T') : IsTSolvable T' G := by
  rw [isTSolvable_iff_exists_compositionSeries] at h ⊢
  obtain ⟨s, hs, hfac⟩ := h
  refine ⟨s, hs, fun i ↦ (hfac i).imp_right fun ⟨f⟩ ↦ ⟨f.trans e⟩⟩

/-- Every finite solvable group is $T$-solvable for any group $T$. -/
theorem IsTSolvable.of_isSolvable [Finite G] [Group.IsSolvable G] : IsTSolvable T G := by
  rw [isTSolvable_iff_exists_compositionSeries]
  obtain ⟨s, hs⟩ := Group.hasCompositionSeries_of_finite G
  exact ⟨s, hs, fun i ↦ Or.inl (s.isMulCommutative_stepFactor_of_isSolvable i)⟩

/-- Every simple group $T$ is $T$-solvable. -/
theorem IsTSolvable.of_self [IsSimpleGroup T] : IsTSolvable T T := by
  rw [isTSolvable_iff_exists_compositionSeries]
  obtain ⟨s, hs, hlen⟩ := Subgroup.exists_isCompositionSeries_length_eq_one_iff.mpr
    (inferInstance : IsSimpleGroup T)
  refine ⟨s, hs, fun i ↦ Or.inr ?_⟩
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi
  have hbot : s (⟨0, by omega⟩ : Fin s.length).castSucc = ⊥ :=
    (congrArg s (Fin.ext rfl)).trans hs.head_eq_bot
  have htop : s (⟨0, by omega⟩ : Fin s.length).succ = ⊤ :=
    (congrArg s (Fin.ext (by simp [hlen]))).trans hs.last_eq_top
  have := s.instNormalSubgroupOfStep ⟨0, by omega⟩
  have htop_norm : ((⊥ : Subgroup T).subgroupOf (⊤ : Subgroup T)).Normal := by
    rw [Subgroup.bot_subgroupOf]; infer_instance
  let e1 : s.StepFactor ⟨0, by omega⟩ ≃* (↥(⊤ : Subgroup T) ⧸ (⊥ : Subgroup T).subgroupOf ⊤) :=
    QuotientGroup.equivQuotientSubgroupOfOfEq hbot htop
  let e2 : (↥(⊤ : Subgroup T) ⧸ (⊥ : Subgroup T).subgroupOf ⊤) ≃* T :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  exact ⟨e1.trans e2⟩

/-- Every simple group $T$ is strictly $T$-solvable. -/
theorem IsStrictlyTSolvable.of_self [IsSimpleGroup T] : IsStrictlyTSolvable T T := by
  refine ⟨IsTSolvable.of_self, ?_⟩
  obtain ⟨s, hs, hlen⟩ := Subgroup.exists_isCompositionSeries_length_eq_one_iff.mpr
    (inferInstance : IsSimpleGroup T)
  rw [← s.factorMultiplicity_eq_compositionMultiplicity T hs,
    CompositionSeries.factorMultiplicity_def]
  have hne : Nonempty { i : Fin s.length // Nonempty (s.StepFactor i ≃* T) } := by
    let i0 : Fin s.length := ⟨0, by omega⟩
    have hbot : s i0.castSucc = ⊥ := (congrArg s (Fin.ext rfl)).trans hs.head_eq_bot
    have htop : s i0.succ = ⊤ :=
      (congrArg s (Fin.ext (by simp [i0, hlen]))).trans hs.last_eq_top
    have := s.instNormalSubgroupOfStep i0
    have htop_norm : ((⊥ : Subgroup T).subgroupOf (⊤ : Subgroup T)).Normal := by
      rw [Subgroup.bot_subgroupOf]; infer_instance
    let e1 : s.StepFactor i0 ≃* (↥(⊤ : Subgroup T) ⧸ (⊥ : Subgroup T).subgroupOf ⊤) :=
      QuotientGroup.equivQuotientSubgroupOfOfEq hbot htop
    let e2 : (↥(⊤ : Subgroup T) ⧸ (⊥ : Subgroup T).subgroupOf ⊤) ≃* T :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact ⟨⟨i0, ⟨e1.trans e2⟩⟩⟩
  exact Nat.card_pos

/-- For a nonabelian simple group $T$, a $T$-solvable group $G$ is strictly $T$-solvable if and
only if $G$ is not solvable. -/
theorem isStrictlyTSolvable_iff_not_isSolvable_of_isTSolvable [Group.IsNonabelianSimple T]
    (hG : IsTSolvable T G) :
    IsStrictlyTSolvable T G ↔ ¬ Group.IsSolvable G := by
  obtain ⟨s, hs, hfac⟩ := isTSolvable_iff_exists_compositionSeries.mp hG
  rw [isStrictlyTSolvable_iff, and_iff_right hG,
    ← s.factorMultiplicity_eq_compositionMultiplicity T hs,
    CompositionSeries.factorMultiplicity_def, Nat.card_pos_iff,
    hs.isSolvable_iff_forall_isMulCommutative_stepFactor]
  push Not
  constructor
  · rintro ⟨⟨i, ⟨e⟩⟩, _⟩
    exact ⟨i, fun hc ↦ Group.IsNonabelianSimple.not_isMulCommutative
      (isMulCommutative_of_mulEquiv e hc)⟩
  · rintro ⟨i, hni⟩
    exact ⟨⟨i, (hfac i).resolve_left hni⟩, inferInstance⟩

/-- Normal-extension characterization of $T$-solvability for finite groups: for
$N \trianglelefteq G$, $G$ is $T$-solvable iff both $N$ and $G / N$ are $T$-solvable. -/
theorem isTSolvable_iff_normal_and_quotient [Finite G] (N : Subgroup G) [N.Normal] :
    IsTSolvable T G ↔ IsTSolvable T N ∧ IsTSolvable T (G ⧸ N) := by
  obtain ⟨sN, hsN⟩ := Group.hasCompositionSeries_of_finite N
  obtain ⟨sQ, hsQ⟩ := Group.hasCompositionSeries_of_finite (G ⧸ N)
  let s := CompositionSeries.spliceNormal N sN hsN sQ hsQ
  have hs : Subgroup.IsCompositionSeries s :=
    Subgroup.isCompositionSeries_spliceNormal N sN hsN sQ hsQ
  have hlen : s.length = sN.length + sQ.length :=
    CompositionSeries.spliceNormal_length N sN hsN sQ hsQ
  constructor
  · intro hG
    refine ⟨?_, ?_⟩
    · rw [isTSolvable_iff_exists_compositionSeries]
      refine ⟨sN, hsN, fun i ↦ ?_⟩
      let k : Fin s.length := Fin.cast hlen.symm (Fin.castAdd sQ.length i)
      have ek : s.StepFactor k ≃* sN.StepFactor i :=
        CompositionSeries.spliceNormalStepFactorCastAdd N sN hsN sQ hsQ i
      rcases hG.2 s hs k with hcomm | hne
      · exact Or.inl (isMulCommutative_of_mulEquiv ek hcomm)
      · obtain ⟨f⟩ := hne
        exact Or.inr ⟨ek.symm.trans f⟩
    · rw [isTSolvable_iff_exists_compositionSeries]
      refine ⟨sQ, hsQ, fun j ↦ ?_⟩
      let k : Fin s.length := Fin.cast hlen.symm (Fin.natAdd sN.length j)
      have ek : s.StepFactor k ≃* sQ.StepFactor j :=
        CompositionSeries.spliceNormalStepFactorNatAdd N sN hsN sQ hsQ j
      rcases hG.2 s hs k with hcomm | hne
      · exact Or.inl (isMulCommutative_of_mulEquiv ek hcomm)
      · obtain ⟨f⟩ := hne
        exact Or.inr ⟨ek.symm.trans f⟩
  · rintro ⟨hN, hQ⟩
    rw [isTSolvable_iff_exists_compositionSeries]
    refine ⟨s, hs, fun k ↦ ?_⟩
    let k' : Fin (sN.length + sQ.length) := Fin.cast hlen k
    have hk_eq : k = Fin.cast hlen.symm k' := by ext; rfl
    rw [hk_eq]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k'
    · have ek := CompositionSeries.spliceNormalStepFactorCastAdd N sN hsN sQ hsQ i
      rcases hN.2 sN hsN i with hcomm | hne
      · exact Or.inl (isMulCommutative_of_mulEquiv ek.symm hcomm)
      · obtain ⟨f⟩ := hne
        exact Or.inr ⟨ek.trans f⟩
    · have ek := CompositionSeries.spliceNormalStepFactorNatAdd N sN hsN sQ hsQ j
      rcases hQ.2 sQ hsQ j with hcomm | hne
      · exact Or.inl (isMulCommutative_of_mulEquiv ek.symm hcomm)
      · obtain ⟨f⟩ := hne
        exact Or.inr ⟨ek.trans f⟩

/-- For a finite $T$-solvable group $G$ and $N \trianglelefteq G$, $G$ is strictly $T$-solvable if
and only if at least one of $N$ or $G / N$ is strictly $T$-solvable. -/
theorem isStrictlyTSolvable_of_normal_or_quotient [Finite G] (N : Subgroup G) [N.Normal]
    (hG : IsTSolvable T G) :
    IsStrictlyTSolvable T G ↔ IsStrictlyTSolvable T N ∨ IsStrictlyTSolvable T (G ⧸ N) := by
  obtain ⟨hN, hQ⟩ := (isTSolvable_iff_normal_and_quotient N).mp hG
  rw [isStrictlyTSolvable_iff, isStrictlyTSolvable_iff, isStrictlyTSolvable_iff,
    and_iff_right hG, and_iff_right hN, and_iff_right hQ,
    Group.compositionMultiplicity_eq_add_of_normal_of_finite T N]
  omega

/-- Direct-product characterization of $T$-solvability for finite groups. -/
theorem isTSolvable_prod_iff {H K : Type*} [Group H] [Group K] [Finite H] [Finite K] :
    IsTSolvable T (H × K) ↔ IsTSolvable T H ∧ IsTSolvable T K := by
  let N : Subgroup (H × K) := (MonoidHom.snd H K).ker
  have eN : N ≃* H :=
    { toFun := fun x ↦ x.val.1
      invFun := fun h ↦ ⟨(h, 1), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl hx.symm)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have eQ : (H × K) ⧸ N ≃* K :=
    QuotientGroup.quotientKerEquivOfRightInverse (MonoidHom.snd H K) (fun k ↦ (1, k)) fun _ ↦ rfl
  rw [isTSolvable_iff_normal_and_quotient N]
  exact and_congr
    ⟨fun h ↦ h.of_mulEquiv eN, fun h ↦ h.of_mulEquiv eN.symm⟩
    ⟨fun h ↦ h.of_mulEquiv eQ, fun h ↦ h.of_mulEquiv eQ.symm⟩

/-- Direct-product characterization of strict $T$-solvability for finite groups. -/
theorem isStrictlyTSolvable_prod_iff {H K : Type*} [Group H] [Group K] [Finite H] [Finite K] :
    IsStrictlyTSolvable T (H × K) ↔
      IsTSolvable T H ∧ IsTSolvable T K ∧
        (IsStrictlyTSolvable T H ∨ IsStrictlyTSolvable T K) := by
  let N : Subgroup (H × K) := (MonoidHom.snd H K).ker
  have eN : N ≃* H :=
    { toFun := fun x ↦ x.val.1
      invFun := fun h ↦ ⟨(h, 1), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl hx.symm)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have eQ : (H × K) ⧸ N ≃* K :=
    QuotientGroup.quotientKerEquivOfRightInverse (MonoidHom.snd H K) (fun k ↦ (1, k)) fun _ ↦ rfl
  constructor
  · intro h
    obtain ⟨hH, hK⟩ := isTSolvable_prod_iff.mp h.1
    refine ⟨hH, hK, ?_⟩
    rcases (isStrictlyTSolvable_of_normal_or_quotient N h.1).mp h with hNs | hQs
    · exact Or.inl ⟨hH, Group.compositionMultiplicity_congr_right T eN ▸ hNs.2⟩
    · exact Or.inr ⟨hK, Group.compositionMultiplicity_congr_right T eQ ▸ hQs.2⟩
  · rintro ⟨hH, hK, hS⟩
    have hP : IsTSolvable T (H × K) := isTSolvable_prod_iff.mpr ⟨hH, hK⟩
    rw [isStrictlyTSolvable_of_normal_or_quotient N hP]
    rcases hS with hHs | hKs
    · exact Or.inl ⟨hH.of_mulEquiv eN.symm,
        Group.compositionMultiplicity_congr_right T eN.symm ▸ hHs.2⟩
    · exact Or.inr ⟨hK.of_mulEquiv eQ.symm,
        Group.compositionMultiplicity_congr_right T eQ.symm ▸ hKs.2⟩

/-- Semidirect-product characterization of $T$-solvability for finite groups. -/
theorem isTSolvable_semidirectProduct_iff {N H : Type*} [Group N] [Group H]
    [Finite N] [Finite H] (φ : H →* MulAut N) :
    IsTSolvable T (N ⋊[φ] H) ↔ IsTSolvable T N ∧ IsTSolvable T H := by
  have : Finite (N ⋊[φ] H) := finite_semidirectProduct φ
  let K : Subgroup (N ⋊[φ] H) := (SemidirectProduct.rightHom (φ := φ)).ker
  have eK : K ≃* N :=
    { toFun := fun x ↦ x.val.left
      invFun := fun n ↦ ⟨SemidirectProduct.inl n, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (SemidirectProduct.ext rfl hx.symm)
      right_inv := fun _ ↦ rfl
      map_mul' := fun ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ↦ by
        change a₁ * φ b₁ a₂ = a₁ * a₂
        have hb₁ : b₁ = 1 := h₁
        rw [hb₁, map_one, MulAut.one_apply] }
  have eQ : (N ⋊[φ] H) ⧸ K ≃* H :=
    QuotientGroup.quotientKerEquivOfRightInverse SemidirectProduct.rightHom
      SemidirectProduct.inr (fun _ ↦ rfl)
  rw [isTSolvable_iff_normal_and_quotient K]
  exact and_congr
    ⟨fun h ↦ h.of_mulEquiv eK, fun h ↦ h.of_mulEquiv eK.symm⟩
    ⟨fun h ↦ h.of_mulEquiv eQ, fun h ↦ h.of_mulEquiv eQ.symm⟩

/-- If $N$ is finite $T$-solvable and $H$ is finite strictly $T$-solvable, then every semidirect
product $N \rtimes_\varphi H$ is strictly $T$-solvable. -/
theorem isStrictlyTSolvable_semidirectProduct_of_right {N H : Type*} [Group N] [Group H]
    [Finite N] [Finite H] (φ : H →* MulAut N)
    (hN : IsTSolvable T N) (hH : IsStrictlyTSolvable T H) :
    IsStrictlyTSolvable T (N ⋊[φ] H) := by
  have : Finite (N ⋊[φ] H) := finite_semidirectProduct φ
  let K : Subgroup (N ⋊[φ] H) := (SemidirectProduct.rightHom (φ := φ)).ker
  have eQ : (N ⋊[φ] H) ⧸ K ≃* H :=
    QuotientGroup.quotientKerEquivOfRightInverse SemidirectProduct.rightHom
      SemidirectProduct.inr (fun _ ↦ rfl)
  have hS : IsTSolvable T (N ⋊[φ] H) := (isTSolvable_semidirectProduct_iff φ).mpr ⟨hN, hH.1⟩
  rw [isStrictlyTSolvable_of_normal_or_quotient K hS]
  exact Or.inr ⟨hH.1.of_mulEquiv eQ.symm,
    Group.compositionMultiplicity_congr_right T eQ.symm ▸ hH.2⟩

/-- Every strictly $T$-solvable group $G$ realizes $T$ as a composition-series section
$K / H \simeq_* T$ with $H \trianglelefteq K \le G$. -/
theorem IsStrictlyTSolvable.exists_section_mulEquiv (hG : IsStrictlyTSolvable T G) :
    ∃ (K : Subgroup G) (H : Subgroup K) (_ : H.Normal), Nonempty (T ≃* K ⧸ H) := by
  obtain ⟨⟨s, hs⟩, _⟩ := hG.1
  have hpos := hG.2
  rw [← s.factorMultiplicity_eq_compositionMultiplicity T hs,
    CompositionSeries.factorMultiplicity_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨i, ⟨e⟩⟩, _⟩ := hpos
  exact ⟨s i.succ, (s i.castSucc).subgroupOf (s i.succ), s.instNormalSubgroupOfStep i, ⟨e.symm⟩⟩

/-- For a finite strictly $T$-solvable group $G$, $\pi(T) \subseteq \pi(G)$. -/
theorem IsStrictlyTSolvable.primeSpectrum_subset [Finite G] (hG : IsStrictlyTSolvable T G) :
    Monoid.primeSpectrum T ⊆ Monoid.primeSpectrum G := by
  obtain ⟨K, H, hH, ⟨e⟩⟩ := hG.exists_section_mulEquiv
  exact Group.primeSpectrum_section_subset K H e

/-- For a finite strictly $T$-solvable group $G$, edges of $\overline{\Gamma}(G)$ between primes
of $\pi(T)$ persist in $\overline{\Gamma}(T)$. -/
theorem IsStrictlyTSolvable.primeGraphCompl_adj [Finite G] (hG : IsStrictlyTSolvable T G)
    {u v : Monoid.primeSpectrum T}
    (hadj : (Monoid.primeGraphCompl G).Adj
      ⟨u.val, hG.primeSpectrum_subset u.property⟩ ⟨v.val, hG.primeSpectrum_subset v.property⟩) :
    (Monoid.primeGraphCompl T).Adj u v := by
  obtain ⟨K, H, hH, ⟨e⟩⟩ := hG.exists_section_mulEquiv
  exact Group.primeGraphCompl_adj_section K H e hadj

end TSolvableAPI

end Group

namespace MulEquiv

section TSolvableCongr

variable {T G G' : Type*} [Group T] [Group G] [Group G']

/-- Isomorphic groups are simultaneously $T$-solvable. -/
theorem isTSolvable_iff (e : G ≃* G') : Group.IsTSolvable T G ↔ Group.IsTSolvable T G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Isomorphic groups are simultaneously strictly $T$-solvable. -/
theorem isStrictlyTSolvable_iff (e : G ≃* G') :
    Group.IsStrictlyTSolvable T G ↔ Group.IsStrictlyTSolvable T G' := by
  rw [Group.isStrictlyTSolvable_iff, Group.isStrictlyTSolvable_iff, e.isTSolvable_iff,
    Group.compositionMultiplicity_congr_right T e]

end TSolvableCongr

end MulEquiv


/-! ### 2. The Frobenius Criterion, Subgroup/Quotient Closure, and Burnside's Theorem -/

namespace Group

section FrobeniusCriterionDefs

variable (P : Type*) [Group P]

/-- A group $P$ satisfies the *Frobenius criterion* if $P$ is cyclic, finite dihedral
(`DihedralGroup n`, $n \ge 2$), or finite generalized quaternion (`QuaternionGroup n`, $n \ge 2$).
-/
def SatisfiesFrobeniusCriterion : Prop :=
  IsCyclic P ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* DihedralGroup n)) ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* QuaternionGroup n))

/-- Definitional expansion of `Group.SatisfiesFrobeniusCriterion`. -/
theorem satisfiesFrobeniusCriterion_def :
    SatisfiesFrobeniusCriterion P =
      (IsCyclic P ∨
        (∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* DihedralGroup n)) ∨
        (∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* QuaternionGroup n))) :=
  rfl

/-- Characterization unfolding `Group.SatisfiesFrobeniusCriterion`. -/
@[simp, grind =]
theorem satisfiesFrobeniusCriterion_iff :
    SatisfiesFrobeniusCriterion P ↔
      IsCyclic P ∨
        (∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* DihedralGroup n)) ∨
        (∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* QuaternionGroup n)) :=
  Iff.rfl

end FrobeniusCriterionDefs

section FrobeniusCriterionAPI

variable {P Q : Type*} [Group P] [Group Q]

/-- Transport of `Group.SatisfiesFrobeniusCriterion` along a group isomorphism. -/
theorem SatisfiesFrobeniusCriterion.of_mulEquiv (h : SatisfiesFrobeniusCriterion P)
    (e : P ≃* Q) : SatisfiesFrobeniusCriterion Q := by
  rcases h with hcyc | ⟨n, hn, ⟨f⟩⟩ | ⟨n, hn, ⟨f⟩⟩
  · exact Or.inl (isCyclic_of_surjective e e.surjective)
  · exact Or.inr (Or.inl ⟨n, hn, ⟨e.symm.trans f⟩⟩)
  · exact Or.inr (Or.inr ⟨n, hn, ⟨e.symm.trans f⟩⟩)

/-- Every cyclic group satisfies the Frobenius criterion. -/
theorem satisfiesFrobeniusCriterion_of_isCyclic [IsCyclic P] : SatisfiesFrobeniusCriterion P :=
  Or.inl inferInstance

/-- Every finite dihedral group `DihedralGroup n` ($n \ge 2$) satisfies the Frobenius criterion. -/
theorem satisfiesFrobeniusCriterion_dihedralGroup {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesFrobeniusCriterion (DihedralGroup n) :=
  Or.inr (Or.inl ⟨n, hn, ⟨MulEquiv.refl _⟩⟩)

/-- Every finite generalized quaternion group `QuaternionGroup n` ($n \ge 2$) satisfies the
Frobenius criterion. -/
theorem satisfiesFrobeniusCriterion_quaternionGroup {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesFrobeniusCriterion (QuaternionGroup n) :=
  Or.inr (Or.inr ⟨n, hn, ⟨MulEquiv.refl _⟩⟩)

/-- Every Klein four-group satisfies the Frobenius criterion (via `DihedralGroup 2`). -/
theorem satisfiesFrobeniusCriterion_kleinFour [IsKleinFour P] : SatisfiesFrobeniusCriterion P := by
  have : IsKleinFour (DihedralGroup 2) :=
    ⟨by rw [DihedralGroup.nat_card], by
      refine dvd_antisymm ?_ ?_
      · exact Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
      · have hdvd := Monoid.order_dvd_exponent (DihedralGroup.sr (0 : ZMod 2))
        rwa [DihedralGroup.orderOf_sr] at hdvd⟩
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := P) (G₂ := DihedralGroup 2)
  exact Or.inr (Or.inl ⟨2, le_rfl, ⟨e⟩⟩)

private lemma satisfiesFrobeniusCriterion_subgroup_dihedral {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (DihedralGroup n)) : SatisfiesFrobeniusCriterion H := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hle : H ≤ TauCeti.dihedralRotations n
  · have : IsCyclic (H.subgroupOf (TauCeti.dihedralRotations n)) := inferInstance
    exact Or.inl (isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle)
      (Subgroup.subgroupOfEquivOfLe hle).surjective)
  · obtain ⟨hd, j, hj, hH⟩ := DihedralGroup.subgroup_closure_r_sr hn_pos hle
    set d := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
    · have hH_eq : H = Subgroup.zpowers (DihedralGroup.sr j) := by
        rw [hH, ← hd1, Nat.div_one, ZMod.natCast_self, ← DihedralGroup.one_def,
          Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
      rw [hH_eq]
      exact Or.inl inferInstance
    · have hne_d : d ≠ 0 := by omega
      let r₀ : DihedralGroup n := DihedralGroup.r ((n / d : ℕ) : ZMod n)
      let s₀ : DihedralGroup n := DihedralGroup.sr j
      have hr₀_mem : r₀ ∈ H := by
        rw [hH]; exact Subgroup.subset_closure (by simp [r₀])
      have hs₀_mem : s₀ ∈ H := hj
      let rH : H := ⟨r₀, hr₀_mem⟩
      let sH : H := ⟨s₀, hs₀_mem⟩
      let tH : H := sH * rH
      have hsH2 : sH * sH = 1 := Subtype.ext (DihedralGroup.sr_mul_self j)
      have htH2 : tH * tH = 1 := Subtype.ext (by
        change (DihedralGroup.sr j * DihedralGroup.r ((n / d : ℕ) : ZMod n)) *
          (DihedralGroup.sr j * DihedralGroup.r ((n / d : ℕ) : ZMod n)) = 1
        rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_self])
      have hsH1 : sH ≠ 1 := fun h ↦
        TauCeti.dihedralSr_ne_one j (congrArg Subtype.val h)
      have htH1 : tH ≠ 1 := fun h ↦ by
        have hval : DihedralGroup.sr (j + ((n / d : ℕ) : ZMod n)) = 1 := by
          simpa [tH, sH, rH, s₀, r₀, DihedralGroup.sr_mul_r] using congrArg Subtype.val h
        exact TauCeti.dihedralSr_ne_one _ hval
      have hst : sH * tH = rH := by
        rw [← mul_assoc, hsH2, one_mul]
      have hord_rH : orderOf rH = d := by
        rw [← Subgroup.orderOf_coe, show (rH : DihedralGroup n) = DihedralGroup.r 1 ^ (n / d) by
            change DihedralGroup.r ((n / d : ℕ) : ZMod n) = _
            rw [DihedralGroup.r_one_pow], orderOf_pow, DihedralGroup.orderOf_r_one,
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hn_pos.ne']
      have hord_st : orderOf (sH * tH) = d := by rw [hst, hord_rH]
      have hgen : Subgroup.closure ({sH, tH} : Set H) = ⊤ := by
        rw [eq_top_iff]
        intro ⟨g, hg⟩ _
        have hg' : g ∈ Subgroup.closure ({r₀, s₀} : Set (DihedralGroup n)) := hH ▸ hg
        refine Subgroup.closure_induction
          (p := fun x hx ↦ (⟨x, hH.symm ▸ hx⟩ : H) ∈ Subgroup.closure ({sH, tH} : Set H))
          (fun x hx ↦ ?_) (one_mem _)
          (fun x y hx hy ihx ihy ↦ mul_mem ihx ihy)
          (fun x hx ihx ↦ inv_mem ihx) hg'
        rcases hx with rfl | rfl
        · have : (⟨r₀, hr₀_mem⟩ : H) = sH * tH := Subtype.ext (congrArg Subtype.val hst.symm)
          rw [this]
          exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp [sH, s₀])
      obtain ⟨e⟩ := TauCeti.nonempty_dihedralGroup_mulEquiv (n := d)
        hsH2 htH2 hsH1 htH1 hord_st hgen
      exact Or.inr (Or.inl ⟨d, by omega, ⟨e.symm⟩⟩)

private lemma satisfiesFrobeniusCriterion_subgroup_quaternion {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (QuaternionGroup n)) : SatisfiesFrobeniusCriterion H := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hle : H ≤ TauCeti.quaternionRotations n
  · have : IsCyclic (H.subgroupOf (TauCeti.quaternionRotations n)) := inferInstance
    exact Or.inl (isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle)
      (Subgroup.subgroupOfEquivOfLe hle).surjective)
  · have hxa : ∃ j : ZMod (2 * n), QuaternionGroup.xa j ∈ H := by
      by_contra hno; push Not at hno
      refine hle fun g hg ↦ ?_
      rcases g with i | j
      · exact TauCeti.a_mem_quaternionRotations i
      · exact absurd hg (hno j)
    obtain ⟨j, hj⟩ := hxa
    let K : Subgroup (QuaternionGroup n) := H ⊓ TauCeti.quaternionRotations n
    have hK_le : K ≤ TauCeti.quaternionRotations n := inf_le_right
    have : IsCyclic (K.subgroupOf (TauCeti.quaternionRotations n)) := inferInstance
    have hKcyc : IsCyclic K := isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hK_le)
      (Subgroup.subgroupOfEquivOfLe hK_le).surjective
    have han_mem : QuaternionGroup.a (n : ZMod (2 * n)) ∈ K :=
      ⟨by rw [← QuaternionGroup.xa_sq j]; exact pow_mem hj 2,
        TauCeti.a_mem_quaternionRotations _⟩
    have h2_dvd : 2 ∣ Nat.card K := by
      have hord2 : orderOf (⟨QuaternionGroup.a n, han_mem⟩ : K) = 2 := by
        rw [← Subgroup.orderOf_coe, (QuaternionGroup.orderOf_eq_two_iff (by omega)).mpr rfl]
      rw [← hord2]; exact orderOf_dvd_natCard _
    obtain ⟨k, hk_card⟩ := h2_dvd
    have hk_pos : 0 < k := by
      have hKpos : 0 < Nat.card K := Nat.card_pos
      omega
    obtain ⟨c₀, hc₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hKcyc
    have hc₀_ord : orderOf c₀.val = 2 * k := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hc₀, Subgroup.card_top, hk_card]
    let cH : H := ⟨c₀.val, c₀.property.1⟩
    let xH : H := ⟨QuaternionGroup.xa j, hj⟩
    have hcH_ord : orderOf cH = 2 * k := by rw [← Subgroup.orderOf_coe, hc₀_ord]
    have hck_ord : orderOf (c₀.val ^ k) = 2 := by
      rw [orderOf_pow, hc₀_ord, Nat.gcd_eq_right (dvd_mul_left k 2),
        Nat.mul_div_cancel _ hk_pos]
    have hck_eq : c₀.val ^ k = QuaternionGroup.a n :=
      (QuaternionGroup.orderOf_eq_two_iff (by omega)).mp hck_ord
    have hxH_sq : xH ^ 2 = cH ^ k := Subtype.ext (by
      change (QuaternionGroup.xa j) ^ 2 = c₀.val ^ k
      rw [QuaternionGroup.xa_sq, hck_eq])
    have hxH_conj : xH * cH * xH⁻¹ = cH⁻¹ := Subtype.ext (by
      exact TauCeti.conj_eq_inv_of_notMem_quaternionRotations
        (TauCeti.xa_notMem_quaternionRotations j) c₀.property.2)
    have hxH_notMem : xH ∉ Subgroup.zpowers cH := by
      intro hmem
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hval : c₀.val ^ m = QuaternionGroup.xa j := congrArg Subtype.val hm
      have hrot : c₀.val ^ m ∈ TauCeti.quaternionRotations n :=
        (TauCeti.quaternionRotations n).zpow_mem c₀.property.2 m
      exact TauCeti.xa_notMem_quaternionRotations j (hval ▸ hrot)
    have hgen : Subgroup.closure ({cH, xH} : Set H) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hcH_mem : cH ∈ Subgroup.closure ({cH, xH} : Set H) :=
        Subgroup.subset_closure (by simp)
      have hxH_mem : xH ∈ Subgroup.closure ({cH, xH} : Set H) :=
        Subgroup.subset_closure (by simp)
      have hmemK : ∀ y : QuaternionGroup n, (hy : y ∈ K) →
          (⟨y, hy.1⟩ : H) ∈ Subgroup.closure ({cH, xH} : Set H) := by
        intro y hy
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hc₀.symm ▸ Subgroup.mem_top (⟨y, hy⟩ : K))
        have hval : cH ^ m = ⟨y, hy.1⟩ := by
          apply Subtype.ext
          change c₀.val ^ m = y
          exact congrArg Subtype.val hm
        exact hval ▸ zpow_mem hcH_mem m
      rcases hval : g.val with i | i
      · exact hmemK g.val ⟨g.property, hval ▸ TauCeti.a_mem_quaternionRotations i⟩
      · have hprod : xH⁻¹ * g ∈ Subgroup.closure ({cH, xH} : Set H) := by
          have hyK : (xH⁻¹ * g).val ∈ K := ⟨(xH⁻¹ * g).property, by
            change (QuaternionGroup.xa j)⁻¹ * g.val ∈ TauCeti.quaternionRotations n
            rw [hval, show (QuaternionGroup.xa j)⁻¹ =
                QuaternionGroup.xa ((n : ZMod (2 * n)) + j) from
              inv_eq_of_mul_eq_one_right (by
                rw [QuaternionGroup.xa_mul_xa,
                  show (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + j) - j =
                    ((2 * n : ℕ) : ZMod (2 * n)) by push_cast; ring,
                  ZMod.natCast_self, QuaternionGroup.a_zero]),
              QuaternionGroup.xa_mul_xa]
            exact TauCeti.a_mem_quaternionRotations _⟩
          exact hmemK _ hyK
        have hgeq : g = xH * (xH⁻¹ * g) := by group
        exact hgeq ▸ mul_mem hxH_mem hprod
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with rfl | hk2
    · have : IsCyclic (QuaternionGroup 1) := QuaternionGroup.isCyclic_iff.mpr rfl
      exact Or.inl (isCyclic_of_surjective
        (QuaternionGroup.liftMulEquiv hcH_ord hxH_sq hxH_conj hxH_notMem hgen)
        (QuaternionGroup.liftMulEquiv hcH_ord hxH_sq hxH_conj hxH_notMem hgen).surjective)
    · obtain ⟨e⟩ := QuaternionGroup.nonempty_liftMulEquiv hcH_ord hxH_sq hxH_conj hxH_notMem hgen
      exact Or.inr (Or.inr ⟨k, by omega, ⟨e.symm⟩⟩)

/-- Every subgroup of a group satisfying the Frobenius criterion satisfies the Frobenius criterion.
-/
theorem SatisfiesFrobeniusCriterion.subgroup (hP : SatisfiesFrobeniusCriterion P)
    (H : Subgroup P) : SatisfiesFrobeniusCriterion H := by
  rcases hP with hcyc | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
  · exact Or.inl inferInstance
  · exact (satisfiesFrobeniusCriterion_subgroup_dihedral hn (H.map e.toMonoidHom)).of_mulEquiv
      (H.equivMapOfInjective e.toMonoidHom e.injective).symm
  · exact (satisfiesFrobeniusCriterion_subgroup_quaternion hn (H.map e.toMonoidHom)).of_mulEquiv
      (H.equivMapOfInjective e.toMonoidHom e.injective).symm

private lemma satisfiesFrobeniusCriterion_quotient_dihedral {n : ℕ} (hn : 2 ≤ n)
    (N : Subgroup (DihedralGroup n)) [hN : N.Normal] :
    SatisfiesFrobeniusCriterion (DihedralGroup n ⧸ N) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hle : N ≤ TauCeti.dihedralRotations n
  · obtain ⟨hd, hN_eq⟩ := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn_pos hle
    set m := n / Nat.card N
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd hd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hd) Nat.card_pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    let φ : DihedralGroup n →* DihedralGroup m :=
      { toFun
          | DihedralGroup.r i => DihedralGroup.r (ZMod.castHom hm_dvd (ZMod m) i)
          | DihedralGroup.sr i => DihedralGroup.sr (ZMod.castHom hm_dvd (ZMod m) i)
        map_one' := by rw [DihedralGroup.one_def, DihedralGroup.one_def]; simp
        map_mul' := by rintro (i | i) (j | j) <;> simp [map_add, map_sub] }
    have hφ_surj : Function.Surjective φ := by
      rintro (i | i)
      · exact ⟨DihedralGroup.r (i.val : ZMod n), by
          change DihedralGroup.r (ZMod.castHom hm_dvd (ZMod m) (i.val : ZMod n)) = _
          rw [map_natCast, ZMod.natCast_zmod_val]⟩
      · exact ⟨DihedralGroup.sr (i.val : ZMod n), by
          change DihedralGroup.sr (ZMod.castHom hm_dvd (ZMod m) (i.val : ZMod n)) = _
          rw [map_natCast, ZMod.natCast_zmod_val]⟩
    have hker : φ.ker = N := by
      ext g
      rw [MonoidHom.mem_ker]
      rcases g with i | i
      · change DihedralGroup.r (ZMod.castHom hm_dvd (ZMod m) i) = DihedralGroup.r 0 ↔ _
        rw [DihedralGroup.r.injEq, hN_eq, Subgroup.mem_zpowers_iff]
        have hcast : ZMod.castHom hm_dvd (ZMod m) i = (i.val : ZMod m) := by
          rw [← map_natCast (ZMod.castHom hm_dvd (ZMod m)), ZMod.natCast_zmod_val]
        rw [hcast, ZMod.natCast_eq_zero_iff]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨(k : ℤ), ?_⟩
          rw [DihedralGroup.r_zpow, Int.cast_natCast, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
        · rintro ⟨k, hk⟩
          rw [DihedralGroup.r_zpow] at hk
          have h0 : ZMod.castHom hm_dvd (ZMod m) i = 0 := by
            rw [← DihedralGroup.r.inj hk, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
          rwa [hcast, ZMod.natCast_eq_zero_iff] at h0
      · exact iff_of_false (fun h ↦ by nomatch h) (fun h ↦
          TauCeti.sr_notMem_dihedralRotations i (hle h))
    let e : DihedralGroup n ⧸ N ≃* DihedralGroup m :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
    · have hcard2 : Nat.card (DihedralGroup m) = 2 := by rw [DihedralGroup.nat_card, ← hm1]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic (DihedralGroup m) := isCyclic_of_prime_card hcard2
      exact Or.inl (isCyclic_of_surjective e.symm e.symm.surjective)
    · exact Or.inr (Or.inl ⟨m, by omega, ⟨e⟩⟩)
  · have hsr : ∃ j : ZMod n, DihedralGroup.sr j ∈ N := by
      by_contra hno; push Not at hno
      exact hle fun g hg ↦ by
        rcases g with i | j; exacts [TauCeti.r_mem_dihedralRotations i, absurd hg (hno j)]
    obtain ⟨j, hj⟩ := hsr
    have hr2 : DihedralGroup.r 2 ∈ N := by
      have hmul : DihedralGroup.r 1 * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ *
          (DihedralGroup.sr j)⁻¹ = DihedralGroup.r 2 := by
        rw [DihedralGroup.inv_r, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]; congr 1; ring
      exact hmul ▸ mul_mem (hN.conj_mem _ hj _) (inv_mem hj)
    have hmem2 : ∀ k : ZMod n, DihedralGroup.r (2 * k) ∈ N := fun k ↦ by
      have hpow : (DihedralGroup.r (2 : ZMod n)) ^ (ZMod.cast k : ℤ) = DihedralGroup.r (2 * k) := by
        rw [DihedralGroup.r_zpow, ZMod.intCast_zmod_cast]
      exact hpow ▸ zpow_mem hr2 _
    have hexp2 : ∀ q : DihedralGroup n ⧸ N, q ^ 2 = 1 := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      rcases g with i | i
      · rw [sq, DihedralGroup.r_mul_r, ← two_mul]; exact hmem2 i
      · rw [sq, DihedralGroup.sr_mul_self]; exact one_mem N
    have hle4 : Nat.card (DihedralGroup n ⧸ N) ≤ 4 := by
      let aQ : DihedralGroup n ⧸ N := QuotientGroup.mk (DihedralGroup.r 1)
      let bQ : DihedralGroup n ⧸ N := QuotientGroup.mk (DihedralGroup.sr 0)
      let S : Set (DihedralGroup n ⧸ N) := {1, aQ, bQ, bQ * aQ}
      have hsub : (Set.univ : Set (DihedralGroup n ⧸ N)) ⊆ S := by
        intro q _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hpow_cases : ∀ k : ℤ, aQ ^ k = 1 ∨ aQ ^ k = aQ := fun k ↦ by
          rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · left; rw [← two_mul, zpow_mul, zpow_two, ← sq, hexp2, one_zpow]
          · right; rw [zpow_add, zpow_mul, zpow_two, ← sq, hexp2, one_zpow, one_mul, zpow_one]
        rcases g with i | i
        · have hq : QuotientGroup.mk (DihedralGroup.r i) = aQ ^ (ZMod.cast i : ℤ) := by
            rw [← QuotientGroup.mk_zpow, DihedralGroup.r_zpow, one_mul, ZMod.intCast_zmod_cast]
          rcases hpow_cases (ZMod.cast i) with h | h <;> simp [S, hq, h]
        · have hq : QuotientGroup.mk (DihedralGroup.sr i) = bQ * aQ ^ (ZMod.cast i : ℤ) := by
            rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul, DihedralGroup.r_zpow, one_mul,
              ZMod.intCast_zmod_cast, DihedralGroup.sr_mul_r, zero_add]
          rcases hpow_cases (ZMod.cast i) with h | h <;> simp [S, hq, h]
      have hcard_le : Nat.card (DihedralGroup n ⧸ N) ≤ S.ncard := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard hsub (by simp [S])
      have hS_le : S.ncard ≤ 4 := by
        have h1 := Set.ncard_insert_le (1 : DihedralGroup n ⧸ N) {aQ, bQ, bQ * aQ}
        have h2 := Set.ncard_insert_le aQ {bQ, bQ * aQ}
        have h3 := Set.ncard_insert_le bQ {bQ * aQ}
        simp only [Set.ncard_singleton] at h3
        change ({1, aQ, bQ, bQ * aQ} : Set _).ncard ≤ 4; omega
      omega
    have hnot3 : Nat.card (DihedralGroup n ⧸ N) ≠ 3 := fun h3 ↦ by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := DihedralGroup n ⧸ N) 3 (by rw [h3])
      have hdvd : 3 ∣ 2 := hq ▸ orderOf_dvd_of_pow_eq_one (hexp2 q)
      omega
    have hpos : 0 < Nat.card (DihedralGroup n ⧸ N) := Nat.card_pos
    have hcases : Nat.card (DihedralGroup n ⧸ N) = 1 ∨ Nat.card (DihedralGroup n ⧸ N) = 2 ∨
        Nat.card (DihedralGroup n ⧸ N) = 4 := by omega
    rcases hcases with h1 | h2 | h4
    · have : Subsingleton (DihedralGroup n ⧸ N) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact Or.inl inferInstance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact Or.inl (isCyclic_of_prime_card h2)
    · have : IsKleinFour (DihedralGroup n ⧸ N) :=
        ⟨h4, dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hexp2) (by
          have : Nontrivial (DihedralGroup n ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨q, hq1⟩ := exists_ne (1 : DihedralGroup n ⧸ N)
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hdvd := Monoid.order_dvd_exponent q
          rwa [orderOf_eq_prime_iff.mpr ⟨hexp2 q, hq1⟩] at hdvd)⟩
      exact satisfiesFrobeniusCriterion_kleinFour

private lemma quaternion_a_one_pow (n k : ℕ) :
    (QuaternionGroup.a 1 : QuaternionGroup n) ^ k = QuaternionGroup.a (k : ZMod (2 * n)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_succ]

private lemma satisfiesFrobeniusCriterion_quotient_quaternion {n : ℕ} (hn : 2 ≤ n)
    (N : Subgroup (QuaternionGroup n)) [N.Normal] :
    SatisfiesFrobeniusCriterion (QuaternionGroup n ⧸ N) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases h2 : 2 ∣ Nat.card N
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 h2
    have han_mem : QuaternionGroup.a (n : ZMod (2 * n)) ∈ N :=
      (QuaternionGroup.orderOf_eq_two_iff (by omega)).mp
          ((Subgroup.orderOf_coe x).trans hx) ▸ x.property
    have hker_le : (QuaternionGroup.toDihedralHom n).ker ≤ N := by
      rw [QuaternionGroup.ker_toDihedralHom, Subgroup.zpowers_le]; exact han_mem
    let M : Subgroup (DihedralGroup n) := N.map (QuaternionGroup.toDihedralHom n)
    have : M.Normal := Subgroup.Normal.map inferInstance _
      (QuaternionGroup.toDihedralHom_surjective n)
    let ψ := (QuotientGroup.mk' M).comp (QuaternionGroup.toDihedralHom n)
    have hψ_surj := (QuotientGroup.mk'_surjective M).comp
      (QuaternionGroup.toDihedralHom_surjective n)
    have hψ_ker : ψ.ker = N := by
      ext g
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_map, ψ, M]
      refine ⟨fun ⟨y, hyN, hy⟩ ↦ ?_, fun hgN ↦ ⟨g, hgN, rfl⟩⟩
      have hmul : y⁻¹ * g ∈ (QuaternionGroup.toDihedralHom n).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
      simpa [mul_assoc] using mul_mem hyN (hker_le hmul)
    let e := (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    exact (satisfiesFrobeniusCriterion_quotient_dihedral hn M).of_mulEquiv e.symm
  · have hle : N ≤ TauCeti.quaternionRotations n := by
      rintro (i | i) hg
      · exact TauCeti.a_mem_quaternionRotations i
      · exfalso
        have hsq : QuaternionGroup.a (n : ZMod (2 * n)) ∈ N := by
          rw [← QuaternionGroup.xa_sq i]; exact pow_mem hg 2
        have hord2 : orderOf (⟨QuaternionGroup.a n, hsq⟩ : N) = 2 := by
          rw [← Subgroup.orderOf_coe, (QuaternionGroup.orderOf_eq_two_iff (by omega)).mpr rfl]
        exact h2 (hord2 ▸ orderOf_dvd_natCard _)
    have hdvd_rot : Nat.card N ∣ 2 * n := by
      have hd := (N.subgroupOf (TauCeti.quaternionRotations n)).card_subgroup_dvd_card
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
        QuaternionGroup.card_quaternionRotations] at hd
    have hdvd_n : Nat.card N ∣ n :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm.dvd_of_dvd_mul_left hdvd_rot
    set m := n / Nat.card N
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd hdvd_n
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd_n) Nat.card_pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have h2m_dvd : 2 * m ∣ 2 * n := Nat.mul_dvd_mul_left 2 hm_dvd
    have hN_eq : N = Subgroup.zpowers (QuaternionGroup.a ((2 * m : ℕ) : ZMod (2 * n))) := by
      have ha1 : orderOf (QuaternionGroup.a 1 : QuaternionGroup n) = 2 * n := by
        have hzp : Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup n) =
            TauCeti.quaternionRotations n := by
          ext g
          rcases g with i | i
          · simp only [TauCeti.a_mem_quaternionRotations, iff_true, Subgroup.mem_zpowers_iff]
            refine ⟨(i.val : ℤ), ?_⟩
            rw [zpow_natCast, quaternion_a_one_pow, ZMod.natCast_zmod_val]
          · exact iff_of_false (fun h ↦ TauCeti.xa_notMem_quaternionRotations i
              (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 1) h))
              (TauCeti.xa_notMem_quaternionRotations i)
        rw [← Nat.card_zpowers, hzp, QuaternionGroup.card_quaternionRotations n]
      have hord_a : orderOf (QuaternionGroup.a ((2 * m : ℕ) : ZMod (2 * n))) = Nat.card N := by
        rw [← quaternion_a_one_pow, orderOf_pow, ha1, Nat.gcd_eq_right h2m_dvd,
          Nat.mul_div_mul_left _ _ (by decide : 0 < 2), Nat.div_div_self hdvd_n hn_pos.ne']
      let Z := Subgroup.zpowers (QuaternionGroup.a ((2 * m : ℕ) : ZMod (2 * n)))
      have hZ : Z ≤ TauCeti.quaternionRotations n :=
        Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)
      have hsubEq : N.subgroupOf (TauCeti.quaternionRotations n) =
          Z.subgroupOf (TauCeti.quaternionRotations n) :=
        IsCyclic.subgroup_eq_iff_card_eq.mpr (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ).toEquiv, Nat.card_zpowers, hord_a])
      calc N = (N.subgroupOf _).map _ := (Subgroup.map_subgroupOf_eq_of_le hle).symm
        _ = (Z.subgroupOf _).map _ := congrArg (Subgroup.map _) hsubEq
        _ = Z := Subgroup.map_subgroupOf_eq_of_le hZ
    have hmul_odd : (Nat.card N : ZMod (2 * m)) * (m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2)
      have h2m0 : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
        rw [show (2 : ZMod (2 * m)) * m = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; ring,
          ZMod.natCast_self]
      rw [hr]; push_cast; linear_combination r * h2m0
    let φ : QuaternionGroup n →* QuaternionGroup m :=
      { toFun
          | QuaternionGroup.a i => QuaternionGroup.a (ZMod.castHom h2m_dvd (ZMod (2 * m)) i)
          | QuaternionGroup.xa i => QuaternionGroup.xa (ZMod.castHom h2m_dvd (ZMod (2 * m)) i)
        map_one' := by rw [QuaternionGroup.one_def, QuaternionGroup.one_def]; simp
        map_mul' := by
          let π := ZMod.castHom h2m_dvd (ZMod (2 * m))
          have hπn : π (n : ZMod (2 * n)) = (m : ZMod (2 * m)) := by
            rw [map_natCast, show n = Nat.card N * m from (Nat.mul_div_cancel' hdvd_n).symm,
              Nat.cast_mul, hmul_odd]
          rintro (i | i) (j | j)
          · simp [map_add]
          · simp [map_sub]
          · simp [map_add]
          · simp only [QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq]
            change π ((n : ZMod (2 * n)) + j - i) = (m : ZMod (2 * m)) + π j - π i
            rw [map_sub, map_add, hπn] }
    have hφ_surj : Function.Surjective φ := by
      rintro (i | i)
      · exact ⟨QuaternionGroup.a (i.val : ZMod (2 * n)), by
          change QuaternionGroup.a (ZMod.castHom h2m_dvd (ZMod (2 * m)) (i.val : ZMod (2 * n))) = _
          rw [map_natCast, ZMod.natCast_zmod_val]⟩
      · exact ⟨QuaternionGroup.xa (i.val : ZMod (2 * n)), by
          change QuaternionGroup.xa (ZMod.castHom h2m_dvd (ZMod (2 * m)) (i.val : ZMod (2 * n))) = _
          rw [map_natCast, ZMod.natCast_zmod_val]⟩
    have hker : φ.ker = N := by
      have hcard_ker : Nat.card φ.ker = Nat.card N := by
        have hmul := φ.ker.card_mul_index
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
          QuaternionGroup.nat_card, QuaternionGroup.nat_card] at hmul
        have : Nat.card N * m = n := Nat.mul_div_cancel' hdvd_n
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * m) (by linarith)
      have hN_le : N ≤ φ.ker := by
        rw [hN_eq, Subgroup.zpowers_le, MonoidHom.mem_ker]
        change QuaternionGroup.a (ZMod.castHom h2m_dvd (ZMod (2 * m))
          ((2 * m : ℕ) : ZMod (2 * n))) = QuaternionGroup.a 0
        rw [map_natCast, ZMod.natCast_self]
      exact (Subgroup.eq_of_le_of_card_ge hN_le hcard_ker.le).symm
    let e := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
    · have : IsCyclic (QuaternionGroup m) := QuaternionGroup.isCyclic_iff.mpr hm1.symm
      exact Or.inl (isCyclic_of_surjective e.symm e.symm.surjective)
    · exact Or.inr (Or.inr ⟨m, by omega, ⟨e⟩⟩)

/-- Every homomorphic image (quotient) of a group satisfying the Frobenius criterion satisfies the
Frobenius criterion. -/
theorem SatisfiesFrobeniusCriterion.of_surjective (hP : SatisfiesFrobeniusCriterion P)
    (f : P →* Q) (hf : Function.Surjective f) : SatisfiesFrobeniusCriterion Q := by
  let eQ : P ⧸ f.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective f hf
  rcases hP with hcyc | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
  · exact Or.inl (isCyclic_of_surjective f hf)
  · let N : Subgroup (DihedralGroup n) := f.ker.map e.toMonoidHom
    have hN : N.Normal := Subgroup.Normal.map inferInstance _ e.surjective
    let e1 : P ⧸ f.ker ≃* DihedralGroup n ⧸ N := QuotientGroup.congr f.ker N e rfl
    exact (satisfiesFrobeniusCriterion_quotient_dihedral hn N).of_mulEquiv (e1.symm.trans eQ)
  · let N : Subgroup (QuaternionGroup n) := f.ker.map e.toMonoidHom
    have hN : N.Normal := Subgroup.Normal.map inferInstance _ e.surjective
    let e1 : P ⧸ f.ker ≃* QuaternionGroup n ⧸ N := QuotientGroup.congr f.ker N e rfl
    exact (satisfiesFrobeniusCriterion_quotient_quaternion hn N).of_mulEquiv (e1.symm.trans eQ)

end FrobeniusCriterionAPI

end Group

namespace MulEquiv

/-- Isomorphic groups satisfy `Group.SatisfiesFrobeniusCriterion` simultaneously. -/
theorem satisfiesFrobeniusCriterion_iff {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) :
    Group.SatisfiesFrobeniusCriterion P ↔ Group.SatisfiesFrobeniusCriterion Q :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end MulEquiv

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

namespace Group

section TSolvableWitnesses

/-- Concrete `[Nontrivial]` witness: `DihedralGroup 3` is $A_5$-solvable (being solvable) yet not
strictly $A_5$-solvable. -/
theorem witness_isTSolvable_not_strict_dihedralGroup_three :
    Nontrivial (DihedralGroup 3) ∧
      IsTSolvable (alternatingGroup (Fin 5)) (DihedralGroup 3) ∧
      ¬ IsStrictlyTSolvable (alternatingGroup (Fin 5)) (DihedralGroup 3) := by
  have hsol : IsSolvable (DihedralGroup 3) := by
    have : IsSolvable (TauCeti.dihedralRotations 3) := inferInstance
    have hq : IsSolvable (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcard : Nat.card (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) = 2 := by
        rw [← Subgroup.index_eq_card, TauCeti.index_dihedralRotations 3]
      have : IsCyclic (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) :=
        isCyclic_of_prime_card hcard
      infer_instance
    exact isSolvable_of_ker_le_range (TauCeti.dihedralRotations 3).subtype
      (QuotientGroup.mk' (TauCeti.dihedralRotations 3)) (by
        rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  have hts : IsTSolvable (alternatingGroup (Fin 5)) (DihedralGroup 3) := IsTSolvable.of_isSolvable
  have hna : Group.IsNonabelianSimple (alternatingGroup (Fin 5)) :=
    ⟨by
      intro hcomm
      let c₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2
      let c₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 3
      have h123 : c₁ ∈ alternatingGroup (Fin 5) :=
        (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
          (by decide)).mem_alternatingGroup
      have h124 : c₂ ∈ alternatingGroup (Fin 5) :=
        (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide)
          (by decide)).mem_alternatingGroup
      have hc : c₁ * c₂ = c₂ * c₁ := congrArg Subtype.val (hcomm.is_comm.comm ⟨c₁, h123⟩ ⟨c₂, h124⟩)
      have h0 : (c₁ * c₂) 0 = (c₂ * c₁) 0 := congrArg (fun σ : Equiv.Perm (Fin 5) ↦ σ 0) hc
      revert h0; decide⟩
  refine ⟨inferInstance, hts, ?_⟩
  rw [isStrictlyTSolvable_iff_not_isSolvable_of_isTSolvable hts]
  exact not_not.mpr hsol

/-- Concrete `[Nontrivial]` witness: `alternatingGroup (Fin 5)` and
`Multiplicative (ZMod 2) × alternatingGroup (Fin 5)` are strictly $A_5$-solvable. -/
theorem witness_isStrictlyTSolvable_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      IsStrictlyTSolvable (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5)) ∧
      IsStrictlyTSolvable (alternatingGroup (Fin 5))
        (Multiplicative (ZMod 2) × alternatingGroup (Fin 5)) := by
  have hA5 : IsStrictlyTSolvable (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5)) :=
    IsStrictlyTSolvable.of_self
  have hC2 : IsTSolvable (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2)) :=
    IsTSolvable.of_isSolvable
  exact ⟨inferInstance, hA5, isStrictlyTSolvable_prod_iff.mpr ⟨hC2, hA5.1, Or.inr hA5⟩⟩

/-- Concrete `[Nontrivial]` witnesses for `Group.SatisfiesFrobeniusCriterion`:
`DihedralGroup 2` and `QuaternionGroup 2` satisfy the Frobenius criterion, while the non-cyclic
elementary abelian group $C_3 \times C_3$ (`Multiplicative (ZMod 3) × Multiplicative (ZMod 3)`)
does not. -/
theorem witness_satisfiesFrobeniusCriterion_separation :
    (Nontrivial (DihedralGroup 2) ∧ SatisfiesFrobeniusCriterion (DihedralGroup 2)) ∧
      (Nontrivial (QuaternionGroup 2) ∧ SatisfiesFrobeniusCriterion (QuaternionGroup 2)) ∧
      (Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
        ¬ SatisfiesFrobeniusCriterion (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) := by
  refine ⟨⟨inferInstance, satisfiesFrobeniusCriterion_dihedralGroup le_rfl⟩,
    ⟨inferInstance, satisfiesFrobeniusCriterion_quaternionGroup le_rfl⟩, ⟨inferInstance, ?_⟩⟩
  rintro (hcyc | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩)
  · obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hcard : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 9 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hord : orderOf g = 9 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcard]
    have hg3 : g ^ 3 = 1 := by
      rcases g with ⟨x, y⟩
      have h3 : ∀ u : Multiplicative (ZMod 3), u ^ 3 = 1 := by decide
      exact Prod.ext (h3 x) (h3 y)
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
    rw [hord] at hdvd; omega
  · have hcard := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      DihedralGroup.nat_card] at hcard
    omega
  · have hcard := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      QuaternionGroup.nat_card] at hcard
    omega

end TSolvableWitnesses

end Group

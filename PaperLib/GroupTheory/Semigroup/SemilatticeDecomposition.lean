module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Data.List.TFAE

/-!
# Semilattice Decompositions into Left Simple and Completely Simple Semigroups

This module establishes the classical semilattice decomposition theorems for left regular and
completely regular semigroups under standard Lean axioms:

1. **Left regular semigroups and Saito's Theorem (1973)** (`Semigroup.IsLeftRegularSemigroup`,
   `Semigroup.IsSemilatticeOfLeftSimple`, `Semigroup.saito_tfae`): a semigroup $S$ is a semilattice
   of left simple semigroups if and only if $L_1 \cap L_2 = L_1 L_2$ for all left ideals
   $L_1, L_2$, if and only if the set of left ideals of $S$ is a commutative idempotent semigroup
   under pointwise set multiplication, if and only if $S$ is left regular
   ($\forall a,\, \exists x,\, x a^2 = a$) and every left ideal of $S$ is a two-sided ideal.
2. **Completely regular semigroups and the Clifford–Howie Theorem (1941 / 1995)**
   (`Semigroup.memSubgroup_iff_greenH_mul_self`,
   `Semigroup.memSubgroup_iff_exists_comm_semigroup_inverse`,
   `Semigroup.isUnionOfGroups_iff_forall_exists_comm_inverse`,
   `Semigroup.IsCompletelySimple.isUnionOfGroups`, `Semigroup.IsSemilatticeOfCompletelySimple`,
   `Semigroup.isUnionOfGroups_iff_isSemilatticeOfCompletelySimple`): every completely simple
   semigroup is a union of groups (Howie Proposition 4.1.2), and a semigroup is a union of groups
   if and only if it is a semilattice of completely simple semigroups (Howie Theorem 4.1.3).
3. **Positive and negative witnesses**: `LeftZeroSemigroup Bool × InfSemigroup Bool` is a
   non-commutative, non-group semilattice of left simple semigroups and completely regular semigroup
   satisfying Saito's and Clifford–Howie's equivalences, whereas `Multiplicative ℕ` is neither left
   regular nor a union of groups.

## Main declarations

- `Semigroup.IsLeftRegularSemigroup`, `Semigroup.isLeftRegularSemigroup_def`,
  `Semigroup.isLeftRegularSemigroup_iff`.
- `Semigroup.IsSemilatticeOfLeftSimple`, `Semigroup.isSemilatticeOfLeftSimple_def`,
  `Semigroup.isSemilatticeOfLeftSimple_iff`,
  `Semigroup.isSemilatticeOfLeftSimple_of_partition`,
  `Semigroup.isLeftRegularSemigroup_and_twoSided_of_semilatticePartition_leftSimple`,
  `Semigroup.saito_tfae`.
- `Semigroup.memSubgroup_iff_greenH_mul_self`,
  `Semigroup.memSubgroup_iff_exists_comm_semigroup_inverse`,
  `Semigroup.isUnionOfGroups_iff_forall_exists_comm_inverse`.
- `Semigroup.IsCompletelySimple.isUnionOfGroups`, `Semigroup.IsSemilatticeOfCompletelySimple`,
  `Semigroup.isSemilatticeOfCompletelySimple_def`,
  `Semigroup.isSemilatticeOfCompletelySimple_iff`,
  `Semigroup.isUnionOfGroups_of_semilatticePartition_completelySimple`,
  `Semigroup.isUnionOfGroups_iff_isSemilatticeOfCompletelySimple`.
- `Semigroup.leftZero_prod_inf_witness`,
  `Semigroup.not_isLeftRegularSemigroup_multiplicative_nat`.

## References

* Anjeza Krakulli, Elton Pasku, *Fuzzy semigroups via semigroups*, arXiv:2310.06728 (2023)
  (source licensed under CC0 1.0).
-/

public section

namespace Semigroup

open scoped Pointwise

universe u v

/-! ### 1. Left Regular Semigroups and Saito's Theorem (1973) -/

section LeftRegularAndSaito

/-- A semigroup $S$ is *left regular* if every $a \in S$ satisfies $a \in S a^2$, i.e.,
$\exists x \in S,\, x (a a) = a$. -/
@[expose] def IsLeftRegularSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ x : S, x * (a * a) = a

/-- Definitional unfolding of `Semigroup.IsLeftRegularSemigroup`. -/
lemma isLeftRegularSemigroup_def (S : Type*) [Semigroup S] :
    IsLeftRegularSemigroup S = ∀ a : S, ∃ x : S, x * (a * a) = a := rfl

/-- Simp characterization of `Semigroup.IsLeftRegularSemigroup`. -/
@[simp, grind =] theorem isLeftRegularSemigroup_iff {S : Type*} [Semigroup S] :
    IsLeftRegularSemigroup S ↔ ∀ a : S, ∃ x : S, x * (a * a) = a := Iff.rfl

/-- A semigroup $S : \mathrm{Type}\, u$ is a *semilattice of left simple semigroups* if it admits
a full semilattice partition over some meet-semilattice $Y : \mathrm{Type}\, u$ whose fibers are
left simple subsemigroups. -/
@[expose] def IsSemilatticeOfLeftSimple (S : Type u) [Semigroup S] : Prop :=
  ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
    IsSemilatticePartition F ∧ (∀ α : Y, (F α : Set S).Nonempty) ∧ ∀ α : Y, IsLeftSimple (F α)

/-- Definitional unfolding of `Semigroup.IsSemilatticeOfLeftSimple`. -/
lemma isSemilatticeOfLeftSimple_def (S : Type u) [Semigroup S] :
    IsSemilatticeOfLeftSimple S =
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        IsSemilatticePartition F ∧ (∀ α : Y, (F α : Set S).Nonempty) ∧
          ∀ α : Y, IsLeftSimple (F α) := rfl

/-- Simp characterization of `Semigroup.IsSemilatticeOfLeftSimple`. -/
@[simp, grind =] theorem isSemilatticeOfLeftSimple_iff {S : Type u} [Semigroup S] :
    IsSemilatticeOfLeftSimple S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        IsSemilatticePartition F ∧ (∀ α : Y, (F α : Set S).Nonempty) ∧
          ∀ α : Y, IsLeftSimple (F α) := Iff.rfl

/-- Any semilattice partition into left simple subsemigroups over a meet-semilattice `Y` in an
arbitrary universe forces `S` to be left regular and every left ideal of `S` to be two-sided. -/
theorem isLeftRegularSemigroup_and_twoSided_of_semilatticePartition_leftSimple
    {S : Type u} {Y : Type v} [Semigroup S] [SemilatticeInf Y] {F : Y → Subsemigroup S}
    (hF : IsSemilatticePartition F) (hL : ∀ α : Y, IsLeftSimple (F α)) :
    IsLeftRegularSemigroup S ∧ ∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L := by
  refine ⟨fun a ↦ ?_, fun L hLI ↦ isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mpr
    ⟨hLI, fun a s ha ↦ ?_⟩⟩
  · obtain ⟨α, ha⟩ := hF.exists_mem a
    let a' : F α := ⟨a, ha⟩
    obtain ⟨x, hx⟩ := isLeftSimple_iff_forall_exists_mul.mp (hL α) (a' * a') a'
    exact ⟨x.val, congrArg Subtype.val hx⟩
  · obtain ⟨α, haF⟩ := hF.exists_mem a
    obtain ⟨β, hsF⟩ := hF.exists_mem s
    have h₁ : a * s ∈ F (α ⊓ β) := hF.mul_mem haF hsF
    have h₂ : s * a ∈ F (α ⊓ β) := by
      simpa only [inf_comm] using hF.mul_mem hsF haF
    obtain ⟨x, hx⟩ := isLeftSimple_iff_forall_exists_mul.mp (hL (α ⊓ β))
      ⟨s * a, h₂⟩ ⟨a * s, h₁⟩
    have hx' : x.val * (s * a) = a * s := congrArg Subtype.val hx
    rw [← hx']
    exact (isLeftIdealSet_iff.mp hLI) x.val (s * a) ((isLeftIdealSet_iff.mp hLI) s a ha)

private lemma set_mul_subset_leftIdeal {S : Type*} [Semigroup S] {L : Set S}
    (hL : IsLeftIdealSet L) (A : Set S) : A * L ⊆ L := by
  rintro _ hx
  rcases Set.mem_mul.mp hx with ⟨a, -, b, hb, rfl⟩
  exact (isLeftIdealSet_iff.mp hL) a b hb

private lemma isLeftIdealSet_univ_mul {S : Type*} [Semigroup S] (a : S) :
    IsLeftIdealSet ((Set.univ : Set S) * {a}) := by
  refine isLeftIdealSet_iff.mpr fun s _ hx ↦ ?_
  rcases Set.mem_mul.mp hx with ⟨t, -, b, hb, rfl⟩
  rw [← mul_assoc]
  exact Set.mul_mem_mul (Set.mem_univ (s * t)) hb

private lemma mem_univ_mul_of_isLeftRegular {S : Type*} [Semigroup S]
    (hLR : IsLeftRegularSemigroup S) (a : S) : a ∈ (Set.univ : Set S) * {a} := by
  obtain ⟨x, hx⟩ := hLR a
  refine Set.mem_mul.mpr ⟨x * a, Set.mem_univ _, a, Set.mem_singleton a, ?_⟩
  rw [mul_assoc, hx]

private lemma leftPrincipalIdeal_eq_univ_mul_of_isLeftRegular {S : Type*} [Semigroup S]
    (hLR : IsLeftRegularSemigroup S) (a : S) :
    leftPrincipalIdeal a = (Set.univ : Set S) * {a} := by
  refine Set.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · rcases greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hb) with ⟨u, hu⟩
    cases u with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hu
      exact hu ▸ mem_univ_mul_of_isLeftRegular hLR a
    | coe s =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      exact hu ▸ Set.mul_mem_mul (Set.mem_univ s) (Set.mem_singleton a)
  · rcases Set.mem_mul.mp hb with ⟨s, -, x, hx, hsb⟩
    rw [Set.mem_singleton_iff] at hx
    rw [← hsb, hx]
    exact mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left s a)

private lemma isLeftIdealSet_leftPrincipalIdeal {S : Type*} [Semigroup S] (a : S) :
    IsLeftIdealSet (leftPrincipalIdeal a) :=
  isLeftIdealSet_iff.mpr fun s x hx ↦
    mem_leftPrincipalIdeal_iff.mpr
      ((greenLLE_mul_left s x).trans (mem_leftPrincipalIdeal_iff.mp hx))

private lemma inter_eq_mul_of_saito {S : Type*} [Semigroup S]
    (hLR : IsLeftRegularSemigroup S)
    (hTS : ∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L)
    {L₁ L₂ : Set S} (hL₁ : IsLeftIdealSet L₁) (hL₂ : IsLeftIdealSet L₂) :
    L₁ ∩ L₂ = L₁ * L₂ := by
  refine Set.Subset.antisymm (fun c hc ↦ ?_) ?_
  · obtain ⟨x, hx⟩ := hLR c
    have hxc : x * c ∈ L₁ := (isLeftIdealSet_iff.mp hL₁) x c hc.1
    rw [← hx, ← mul_assoc]
    exact Set.mul_mem_mul hxc hc.2
  · rintro _ hx
    rcases Set.mem_mul.mp hx with ⟨l₁, hl₁, l₂, hl₂, rfl⟩
    exact ⟨(hTS L₁ hL₁).mul_right hl₁ l₂, (isLeftIdealSet_iff.mp hL₂) l₁ l₂ hl₂⟩

private lemma leftPrincipalIdeal_inter_eq_mul_of_saito {S : Type*} [Semigroup S]
    (hLR : IsLeftRegularSemigroup S)
    (hTS : ∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L) (a b : S) :
    leftPrincipalIdeal (a * b) = leftPrincipalIdeal a ∩ leftPrincipalIdeal b := by
  rw [inter_eq_mul_of_saito hLR hTS (isLeftIdealSet_leftPrincipalIdeal a)
      (isLeftIdealSet_leftPrincipalIdeal b),
    leftPrincipalIdeal_eq_univ_mul_of_isLeftRegular hLR a,
    leftPrincipalIdeal_eq_univ_mul_of_isLeftRegular hLR b,
    leftPrincipalIdeal_eq_univ_mul_of_isLeftRegular hLR (a * b)]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ hx
    rcases Set.mem_mul.mp hx with ⟨s, -, y, hy, hxy⟩
    rw [Set.mem_singleton_iff] at hy
    rw [← hxy, hy]
    have ha_mem : a ∈ (Set.univ : Set S) * {a} := mem_univ_mul_of_isLeftRegular hLR a
    have hb_mem : b ∈ (Set.univ : Set S) * {b} := mem_univ_mul_of_isLeftRegular hLR b
    have hsa : s * a ∈ (Set.univ : Set S) * {a} :=
      (isLeftIdealSet_iff.mp (isLeftIdealSet_univ_mul a)) s a ha_mem
    have hmem : (s * a) * b ∈ ((Set.univ : Set S) * {a}) * ((Set.univ : Set S) * {b}) :=
      Set.mul_mem_mul hsa hb_mem
    simpa only [mul_assoc] using hmem
  · rintro _ hx
    rcases Set.mem_mul.mp hx with ⟨u, hu, v, hv, huv⟩
    rcases Set.mem_mul.mp hu with ⟨s, -, x, hx', hsx⟩
    rcases Set.mem_mul.mp hv with ⟨t, -, y, hy', hty⟩
    rw [Set.mem_singleton_iff] at hx' hy'
    rw [hx'] at hsx
    rw [hy'] at hty
    have h_two := hTS ((Set.univ : Set S) * {a}) (isLeftIdealSet_univ_mul a)
    have hsat : (s * a) * t ∈ (Set.univ : Set S) * {a} :=
      h_two.mul_right (Set.mul_mem_mul (Set.mem_univ s) (Set.mem_singleton a)) t
    rcases Set.mem_mul.mp hsat with ⟨r, -, z, hz, hrz⟩
    rw [Set.mem_singleton_iff] at hz
    rw [hz] at hrz
    refine Set.mem_mul.mpr ⟨r, Set.mem_univ r, a * b, Set.mem_singleton (a * b), ?_⟩
    rw [← huv, ← hsx, ← hty, ← mul_assoc, ← mul_assoc, ← hrz, mul_assoc]

private lemma greenLPoset_semilattice_of_saito {S : Type u} [Semigroup S]
    (hLR : IsLeftRegularSemigroup S)
    (hTS : ∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L) :
    IsSemilatticeOfLeftSimple S := by
  have hinter : ∀ a b : S,
      leftPrincipalIdeal (a * b) = leftPrincipalIdeal a ∩ leftPrincipalIdeal b :=
    leftPrincipalIdeal_inter_eq_mul_of_saito hLR hTS
  have hwell : ∀ a₁ a₂ b₁ b₂ : S, GreenL a₁ b₁ → GreenL a₂ b₂ →
      GreenL (a₁ * a₂) (b₁ * b₂) := fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
    rw [greenL_iff_leftPrincipalIdeal_eq] at h₁ h₂ ⊢
    rw [hinter, hinter, h₁, h₂]
  let sl : SemilatticeInf (GreenLPoset S) :=
    { toPartialOrder := GreenLPoset.instPartialOrder
      inf := Quotient.lift₂ (fun a b ↦ GreenLPoset.mk (a * b))
        fun _ _ _ _ h₁ h₂ ↦ GreenLPoset.mk_eq_mk_iff.mpr (hwell _ _ _ _ h₁ h₂)
      inf_le_left := fun x y ↦ by
        induction x using GreenLPoset.inductionOn with | _ a =>
        induction y using GreenLPoset.inductionOn with | _ b =>
        change GreenLPoset.mk (a * b) ≤ GreenLPoset.mk a
        rw [GreenLPoset.le_iff_leftPrincipalIdeal_subset, hinter]
        exact Set.inter_subset_left
      inf_le_right := fun x y ↦ by
        induction x using GreenLPoset.inductionOn with | _ a =>
        induction y using GreenLPoset.inductionOn with | _ b =>
        change GreenLPoset.mk (a * b) ≤ GreenLPoset.mk b
        rw [GreenLPoset.le_iff_leftPrincipalIdeal_subset, hinter]
        exact Set.inter_subset_right
      le_inf := fun z x y hzx hzy ↦ by
        induction z using GreenLPoset.inductionOn with | _ c =>
        induction x using GreenLPoset.inductionOn with | _ a =>
        induction y using GreenLPoset.inductionOn with | _ b =>
        change GreenLPoset.mk c ≤ GreenLPoset.mk (a * b)
        rw [GreenLPoset.le_iff_leftPrincipalIdeal_subset] at hzx hzy ⊢
        rw [hinter]
        exact Set.subset_inter hzx hzy }
  let D : @SemilatticeDecomp S (GreenLPoset S) _ sl :=
    { toInf :=
        { toFun := fun s ↦ ⟨GreenLPoset.mk s⟩
          map_mul' := fun _ _ ↦ rfl } }
  let F : GreenLPoset S → Subsemigroup S := @SemilatticeDecomp.fiber S (GreenLPoset S) _ sl D
  have hpart : @IsSemilatticePartition S (GreenLPoset S) _ sl F :=
    @SemilatticeDecomp.isSemilatticePartition_fiber S (GreenLPoset S) _ sl D
  have hne : ∀ α : GreenLPoset S, (F α : Set S).Nonempty := fun α ↦ by
    induction α using GreenLPoset.inductionOn with | _ a =>
    exact ⟨a, rfl⟩
  have hLS : ∀ α : GreenLPoset S, IsLeftSimple (F α) := fun α ↦ by
    refine isLeftSimple_iff_forall_exists_mul.mpr fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    have hx_eq : GreenLPoset.mk x = α := (@SemilatticeDecomp.mem_fiber_iff _ _ _ sl D α x).mp hx
    have hy_eq : GreenLPoset.mk y = α := (@SemilatticeDecomp.mem_fiber_iff _ _ _ sl D α y).mp hy
    have hLxy : GreenL x y := GreenLPoset.mk_eq_mk_iff.mp (hx_eq.trans hy_eq.symm)
    have hyL : y ∈ leftPrincipalIdeal x :=
      (greenL_iff_leftPrincipalIdeal_eq.mp hLxy).symm ▸ (mem_leftPrincipalIdeal_iff.mpr (.refl y))
    rw [leftPrincipalIdeal_eq_univ_mul_of_isLeftRegular hLR] at hyL
    rcases Set.mem_mul.mp hyL with ⟨s, -, x', hx', hsx⟩
    rw [Set.mem_singleton_iff] at hx'
    rw [hx'] at hsx
    obtain ⟨r, hr⟩ := hLR y
    have hy_in_r : y ∈ leftPrincipalIdeal r := by
      have hr_mem : r * y ∈ leftPrincipalIdeal r :=
        (hTS (leftPrincipalIdeal r) (isLeftIdealSet_leftPrincipalIdeal r)).mul_right
          (mem_leftPrincipalIdeal_iff.mpr (.refl r)) y
      have h1 : y = (r * y) * y := by rw [mul_assoc, hr]
      rw [h1]
      exact (hTS (leftPrincipalIdeal r) (isLeftIdealSet_leftPrincipalIdeal r)).mul_right
        hr_mem y
    have hy_in_s : y ∈ leftPrincipalIdeal s := by
      rw [← hsx]
      exact (hTS (leftPrincipalIdeal s) (isLeftIdealSet_leftPrincipalIdeal s)).mul_right
        (mem_leftPrincipalIdeal_iff.mpr (.refl s)) x
    have hL_same : leftPrincipalIdeal (r * y * s) = leftPrincipalIdeal y := by
      rw [hinter, hinter]
      refine Set.Subset.antisymm (fun _ hw ↦ hw.1.2) fun w hw ↦ ⟨⟨?_, hw⟩, ?_⟩
      · exact (greenLLE_iff_leftPrincipalIdeal_subset.mp
          (mem_leftPrincipalIdeal_iff.mp hy_in_r)) hw
      · exact (greenLLE_iff_leftPrincipalIdeal_subset.mp
          (mem_leftPrincipalIdeal_iff.mp hy_in_s)) hw
    have hz_mem : r * y * s ∈ F α := by
      change GreenLPoset.mk (r * y * s) = α
      rw [← hy_eq, GreenLPoset.mk_eq_mk_iff, greenL_iff_leftPrincipalIdeal_eq]
      exact hL_same
    refine ⟨⟨r * y * s, hz_mem⟩, Subtype.ext ?_⟩
    change r * y * s * x = y
    rw [mul_assoc (r * y) s x, hsx, mul_assoc r y y, hr]
  exact ⟨GreenLPoset S, sl, F, hpart, hne, hLS⟩

/-- Universe-transfer lemma: a full semilattice partition into left simple subsemigroups over a
meet-semilattice `Y : Type v` yields `IsSemilatticeOfLeftSimple S` with a `Type u` semilattice. -/
theorem isSemilatticeOfLeftSimple_of_partition {S : Type u} {Y : Type v}
    [Semigroup S] [SemilatticeInf Y] {F : Y → Subsemigroup S}
    (hF : IsSemilatticePartition F) (_ : ∀ α : Y, (F α : Set S).Nonempty)
    (hL : ∀ α : Y, IsLeftSimple (F α)) : IsSemilatticeOfLeftSimple S :=
  let ⟨hLR, hTS⟩ := isLeftRegularSemigroup_and_twoSided_of_semilatticePartition_leftSimple hF hL
  greenLPoset_semilattice_of_saito hLR hTS

/-- **Saito's Theorem (1973)**: four-way characterization of semigroups that decompose as a
semilattice of left simple semigroups. -/
theorem saito_tfae (S : Type u) [Semigroup S] :
    List.TFAE
      [IsSemilatticeOfLeftSimple S,
       ∀ L₁ L₂ : Set S, IsLeftIdealSet L₁ → IsLeftIdealSet L₂ → L₁ ∩ L₂ = L₁ * L₂,
       (∀ L₁ L₂ : Set S, IsLeftIdealSet L₁ → IsLeftIdealSet L₂ → IsLeftIdealSet (L₁ * L₂)) ∧
         (∀ L : Set S, IsLeftIdealSet L → L * L = L) ∧
         (∀ L₁ L₂ : Set S, IsLeftIdealSet L₁ → IsLeftIdealSet L₂ → L₁ * L₂ = L₂ * L₁),
       IsLeftRegularSemigroup S ∧ ∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L] := by
  tfae_have 1 → 4 := fun ⟨_, _, _, hF, _, hL⟩ ↦
    isLeftRegularSemigroup_and_twoSided_of_semilatticePartition_leftSimple hF hL
  tfae_have 4 → 2 := fun ⟨hLR, hTS⟩ _ _ hL₁ hL₂ ↦ inter_eq_mul_of_saito hLR hTS hL₁ hL₂
  tfae_have 2 → 3 := fun h2 ↦ by
    refine ⟨fun L₁ L₂ hL₁ hL₂ ↦ ?_, fun L hL ↦ (h2 L L hL hL).symm.trans (Set.inter_self L),
      fun L₁ L₂ hL₁ hL₂ ↦ ?_⟩
    · rw [← h2 L₁ L₂ hL₁ hL₂]
      exact isLeftIdealSet_iff.mpr fun s x hx ↦
        ⟨(isLeftIdealSet_iff.mp hL₁) s x hx.1, (isLeftIdealSet_iff.mp hL₂) s x hx.2⟩
    · rw [← h2 L₁ L₂ hL₁ hL₂, ← h2 L₂ L₁ hL₂ hL₁, Set.inter_comm]
  tfae_have 3 → 4 := fun ⟨_, hidem, hcomm⟩ ↦ by
    have hTS : ∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L := fun L hL ↦ by
      refine isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mpr ⟨hL, fun a s ha ↦ ?_⟩
      have hUs : IsLeftIdealSet (Set.univ : Set S) := isLeftIdealSet_iff.mpr fun _ _ _ ↦ trivial
      have has : a * s ∈ L * Set.univ := Set.mul_mem_mul ha (Set.mem_univ s)
      rw [hcomm L (Set.univ : Set S) hL hUs] at has
      exact set_mul_subset_leftIdeal hL Set.univ has
    refine ⟨fun a ↦ ?_, hTS⟩
    let La := leftPrincipalIdeal a
    have hLa : IsLeftIdealSet La := isLeftIdealSet_leftPrincipalIdeal a
    have ha_in_La2 : a ∈ La * La := by
      rw [hidem La hLa]
      exact mem_leftPrincipalIdeal_iff.mpr (.refl a)
    rcases Set.mem_mul.mp ha_in_La2 with ⟨p, hp, q, hq, hpq⟩
    have ha_univ : a ∈ (Set.univ : Set S) * {a} := by
      rcases greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hq) with ⟨v, hv⟩
      cases v with
      | one =>
        rw [one_mul, WithOne.coe_inj] at hv
        rw [← hv] at hpq
        rcases greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hp) with ⟨u, hu⟩
        cases u with
        | one =>
          rw [one_mul, WithOne.coe_inj] at hu
          rw [← hu] at hpq
          exact Set.mem_mul.mpr ⟨a, Set.mem_univ a, a, Set.mem_singleton a, hpq⟩
        | coe u₀ =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
          rw [← hu] at hpq
          exact Set.mem_mul.mpr ⟨u₀ * a, Set.mem_univ _, a, Set.mem_singleton a, hpq⟩
      | coe v₀ =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
        rw [← hv, ← mul_assoc] at hpq
        exact Set.mem_mul.mpr ⟨p * v₀, Set.mem_univ _, a, Set.mem_singleton a, hpq⟩
    let Sa : Set S := (Set.univ : Set S) * {a}
    have hSa : IsLeftIdealSet Sa := isLeftIdealSet_univ_mul a
    have ha_Sa2 : a ∈ Sa * Sa := by rw [hidem Sa hSa]; exact ha_univ
    rcases Set.mem_mul.mp ha_Sa2 with ⟨u₁, hu₁, u₂, hu₂, hu⟩
    rcases Set.mem_mul.mp hu₁ with ⟨s, -, x₁, hx₁, hsx₁⟩
    rcases Set.mem_mul.mp hu₂ with ⟨t, -, x₂, hx₂, htx₂⟩
    rw [Set.mem_singleton_iff] at hx₁ hx₂
    rw [hx₁] at hsx₁
    rw [hx₂] at htx₂
    have hsat : (s * a) * t ∈ Sa := (hTS Sa hSa).mul_right
      (Set.mul_mem_mul (Set.mem_univ s) (Set.mem_singleton a)) t
    rcases Set.mem_mul.mp hsat with ⟨r, -, y, hy, hry⟩
    rw [Set.mem_singleton_iff] at hy
    rw [hy] at hry
    refine ⟨r, ?_⟩
    calc r * (a * a) = (r * a) * a := (mul_assoc r a a).symm
      _ = (s * a * t) * a := by rw [hry]
      _ = (s * a) * (t * a) := mul_assoc (s * a) t a
      _ = a := by rw [hsx₁, htx₂, hu]
  tfae_have 4 → 1 := fun ⟨hLR, hTS⟩ ↦ greenLPoset_semilattice_of_saito hLR hTS
  tfae_finish

end LeftRegularAndSaito

/-! ### 2. Completely Regular Semigroups and the Clifford–Howie Theorem -/

section CompletelyRegularAndCliffordHowie

/-- An element $a \in S$ belongs to a subgroup of $S$ if and only if $a \mathrel{\mathcal{H}}
a^2$. -/
theorem memSubgroup_iff_greenH_mul_self {S : Type*} [Semigroup S] {a : S} :
    MemSubgroup a ↔ GreenH a (a * a) := by
  rw [memSubgroup_iff_isSubgroupSet_greenHClass]
  have htfae : (a * a ∈ greenHClass a) ↔ IsSubgroupSet (greenHClass a) :=
    (isSubgroupSet_greenHClass_tfae a).out 3 4
  rw [← htfae, mem_greenHClass_iff]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- An element $a \in S$ belongs to a subgroup of $S$ if and only if $a$ admits a commuting
semigroup inverse $x \in S$: $a x a = a$, $x a x = x$, and $a x = x a$. -/
theorem memSubgroup_iff_exists_comm_semigroup_inverse {S : Type*} [Semigroup S] {a : S} :
    MemSubgroup a ↔ ∃ x : S, a * x * a = a ∧ x * a * x = x ∧ a * x = x * a := by
  refine ⟨fun ha ↦ ?_, fun ⟨x, haxa, _, hcomm⟩ ↦ ?_⟩
  · obtain ⟨G, ⟨e, _, _, hid, _, hinv⟩, haG⟩ := memSubgroup_iff.mp ha
    obtain ⟨x, hxG, hax, hxa⟩ := hinv a haG
    exact ⟨x, by rw [hax, (hid a haG).1], by rw [hxa, (hid x hxG).1], hax.trans hxa.symm⟩
  · refine memSubgroup_iff_exists_idempotent_greenH.mpr ⟨a * x, ?_, ?_⟩
    · refine greenH_iff.mpr ⟨greenL_iff.mpr ⟨?_, ?_⟩, greenR_iff.mpr ⟨?_, ?_⟩⟩
      · exact greenLLE_iff.mpr ⟨a, by rw [← WithOne.coe_mul, hcomm, ← mul_assoc, haxa]⟩
      · exact greenLLE_iff.mpr ⟨x, by rw [← WithOne.coe_mul, ← hcomm]⟩
      · exact greenRLE_iff.mpr ⟨a, by rw [← WithOne.coe_mul, haxa]⟩
      · exact greenRLE_iff.mpr ⟨x, (WithOne.coe_mul a x).symm⟩
    · change (a * x) * (a * x) = a * x
      rw [← mul_assoc, haxa]

/-- A semigroup $S$ is completely regular (`Semigroup.IsUnionOfGroups S`) if and only if every
$a \in S$ admits a commuting semigroup inverse $x \in S$. -/
theorem isUnionOfGroups_iff_forall_exists_comm_inverse {S : Type*} [Semigroup S] :
    IsUnionOfGroups S ↔ ∀ a : S, ∃ x : S, a * x * a = a ∧ x * a * x = x ∧ a * x = x * a := by
  rw [isUnionOfGroups_iff]
  exact forall_congr' fun _ ↦ memSubgroup_iff_exists_comm_semigroup_inverse

private lemma minimal_rightIdeal_of_primitive {S : Type*} [Semigroup S] {e : S}
    (hSimp : IsSimple S) (he : IsPrimitiveIdempotent e) :
    ∀ R : Set S, IsRightIdealSet R → R.Nonempty → R ⊆ {y : S | ∃ s : S, e * s = y} →
      {y : S | ∃ s : S, e * s = y} ⊆ R := by
  intro R hR ⟨r, hrR⟩ hsub y ⟨s, hys⟩
  obtain ⟨u, v, huv⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp r e
  let f : S := r * (v * e * u)
  have hfR : f ∈ R := (isRightIdealSet_iff.mp hR) r (v * e * u) hrR
  have hef : e * f = f := by
    obtain ⟨w, hw⟩ := hsub hrR
    calc e * f = e * (e * w * (v * e * u)) := by dsimp only [f]; rw [← hw]
      _ = (e * e) * (w * (v * e * u)) := by simp only [mul_assoc]
      _ = e * (w * (v * e * u)) := by rw [he.1.eq]
      _ = f := by rw [← mul_assoc, hw]
  have hff : f * f = f := by
    calc f * f = r * (v * (e * (u * r * v) * e) * u) := by
          change (r * (v * e * u)) * (r * (v * e * u)) = _
          simp only [mul_assoc]
      _ = r * (v * (e * e * e) * u) := by rw [huv]
      _ = f := by rw [he.1.eq, he.1.eq]
  have hg_idem : IsIdempotentElem (f * e) := by
    change (f * e) * (f * e) = f * e
    calc (f * e) * (f * e) = f * (e * f) * e := by simp only [mul_assoc]
      _ = (f * f) * e := by rw [hef]
      _ = f * e := by rw [hff]
  have hge : (f * e) * e = f * e := by rw [mul_assoc, he.1.eq]
  have heg : e * (f * e) = f * e := by rw [← mul_assoc, hef]
  have hfe_eq : f * e = e := he.2 hg_idem hge heg
  have heR : e ∈ R := hfe_eq ▸ (isRightIdealSet_iff.mp hR) f e hfR
  rw [← hys]
  exact (isRightIdealSet_iff.mp hR) e s heR

private lemma greenRLE_mul_self_of_isCompletelySimple {S : Type*} [Semigroup S]
    (hCS : IsCompletelySimple S) (a : S) : GreenRLE a (a * a) := by
  obtain ⟨hNe, hSimp, e, he⟩ := isCompletelySimple_iff.mp hCS
  have hmin := minimal_rightIdeal_of_primitive hSimp he
  obtain ⟨x, y, hxy⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp e a
  let R₀ : Set S := {z : S | ∃ s : S, (x * e) * s = z}
  let Ra : Set S := {z : S | ∃ s : S, (a * a) * s = z}
  have hRa_ideal : IsRightIdealSet Ra := isRightIdealSet_iff.mpr fun z t ⟨s, hs⟩ ↦
    ⟨s * t, by rw [← hs, ← mul_assoc]⟩
  have hRa_ne : Ra.Nonempty := ⟨(a * a) * a, a, rfl⟩
  let R' : Set S := {w : S | ∃ s : S, e * s = w ∧ x * w ∈ Ra}
  have hR'_ideal : IsRightIdealSet R' := isRightIdealSet_iff.mpr fun w t ⟨s, hsw, hxRa⟩ ↦
    ⟨s * t, by rw [← mul_assoc, hsw], by
      rw [← mul_assoc]; exact (isRightIdealSet_iff.mp hRa_ideal) (x * w) t hxRa⟩
  have hR'_sub : R' ⊆ {w : S | ∃ s : S, e * s = w} := fun _ ⟨s, hsw, _⟩ ↦ ⟨s, hsw⟩
  have hR'_ne : R'.Nonempty := by
    refine ⟨e * (y * (a * a)), y * (a * a), rfl, ?_⟩
    have heq : x * (e * (y * (a * a))) = (a * a) * a := by
      calc x * (e * (y * (a * a))) = (x * e * y) * (a * a) := by simp only [mul_assoc]
        _ = a * (a * a) := by rw [hxy]
        _ = (a * a) * a := (mul_assoc a a a).symm
    change x * (e * (y * (a * a))) ∈ Ra
    rw [heq]
    exact ⟨a, rfl⟩
  have hy_in : e * y ∈ R' := hmin R' hR'_ideal hR'_ne hR'_sub ⟨y, rfl⟩
  have ha_Ra : a ∈ Ra := by
    rcases hy_in with ⟨s, hsy, hxs⟩
    have h1 : x * (e * y) = a := by rw [← mul_assoc, hxy]
    rwa [h1] at hxs
  rcases ha_Ra with ⟨s, hs⟩
  exact greenRLE_iff.mpr ⟨s, by rw [← WithOne.coe_mul, hs]⟩

private lemma isCompletelySimple_mulOpposite {S : Type*} [Semigroup S]
    (hCS : IsCompletelySimple S) : IsCompletelySimple Sᵐᵒᵖ := by
  obtain ⟨⟨a₀⟩, hSimp, e, he⟩ := isCompletelySimple_iff.mp hCS
  refine isCompletelySimple_iff.mpr ⟨⟨MulOpposite.op a₀⟩, isSimple_iff.mpr fun a b ↦ ?_,
    MulOpposite.op e, ?_⟩
  · induction a using MulOpposite.rec' with | h a =>
    induction b using MulOpposite.rec' with | h b =>
    exact greenJ_op_iff.mpr (hSimp a b)
  · have he_op : IsIdempotentElem (MulOpposite.op e) := by
      change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
      rw [← MulOpposite.op_mul, he.1.eq]
    refine isPrimitiveIdempotent_iff.mpr ⟨he_op, fun f hf hfe hef ↦ ?_⟩
    have hf' : IsIdempotentElem f.unop := by
      simpa only [IsIdempotentElem, MulOpposite.unop_mul] using congrArg MulOpposite.unop hf.eq
    have hfe' : e * f.unop = f.unop := by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using congrArg MulOpposite.unop hfe
    have hef' : f.unop * e = f.unop := by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using congrArg MulOpposite.unop hef
    exact MulOpposite.unop_injective (he.2 hf' hef' hfe')

/-- **Howie Proposition 4.1.2**: every completely simple semigroup is a union of groups
(completely regular). -/
theorem IsCompletelySimple.isUnionOfGroups {S : Type*} [Semigroup S]
    (hCS : IsCompletelySimple S) : IsUnionOfGroups S := fun a ↦ by
  refine memSubgroup_iff_greenH_mul_self.mpr (greenH_iff.mpr ⟨⟨?_, greenLLE_mul_left a a⟩,
    ⟨greenRLE_mul_self_of_isCompletelySimple hCS a, greenRLE_mul_right a a⟩⟩)
  have hop := greenRLE_mul_self_of_isCompletelySimple
    (isCompletelySimple_mulOpposite hCS) (MulOpposite.op a)
  rw [← MulOpposite.op_mul, greenRLE_op_iff_greenLLE] at hop
  exact hop

/-- A semigroup $S : \mathrm{Type}\, u$ is a *semilattice of completely simple semigroups* if it
admits a semilattice partition over some meet-semilattice $Y : \mathrm{Type}\, u$ whose fibers
are completely simple subsemigroups. -/
@[expose] def IsSemilatticeOfCompletelySimple (S : Type u) [Semigroup S] : Prop :=
  ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
    IsSemilatticePartition F ∧ ∀ α : Y, IsCompletelySimple (F α)

/-- Definitional unfolding of `Semigroup.IsSemilatticeOfCompletelySimple`. -/
lemma isSemilatticeOfCompletelySimple_def (S : Type u) [Semigroup S] :
    IsSemilatticeOfCompletelySimple S =
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        IsSemilatticePartition F ∧ ∀ α : Y, IsCompletelySimple (F α) := rfl

/-- Simp characterization of `Semigroup.IsSemilatticeOfCompletelySimple`. -/
@[simp, grind =] theorem isSemilatticeOfCompletelySimple_iff {S : Type u} [Semigroup S] :
    IsSemilatticeOfCompletelySimple S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        IsSemilatticePartition F ∧ ∀ α : Y, IsCompletelySimple (F α) := Iff.rfl

/-- Any semilattice partition into completely simple subsemigroups over a meet-semilattice `Y` in
an arbitrary universe forces `S` to be a union of groups. -/
theorem isUnionOfGroups_of_semilatticePartition_completelySimple
    {S : Type u} {Y : Type v} [Semigroup S] [SemilatticeInf Y] {F : Y → Subsemigroup S}
    (hF : IsSemilatticePartition F) (hCS : ∀ α : Y, IsCompletelySimple (F α)) :
    IsUnionOfGroups S := fun a ↦ by
  obtain ⟨α, ha⟩ := hF.exists_mem a
  obtain ⟨x, hx₁, hx₂, hx₃⟩ := memSubgroup_iff_exists_comm_semigroup_inverse.mp
    ((hCS α).isUnionOfGroups ⟨a, ha⟩)
  exact memSubgroup_iff_exists_comm_semigroup_inverse.mpr
    ⟨x.val, congrArg Subtype.val hx₁, congrArg Subtype.val hx₂, congrArg Subtype.val hx₃⟩

private lemma greenJ_mul_self_of_isUnionOfGroups {S : Type*} [Semigroup S]
    (hU : IsUnionOfGroups S) (a : S) : GreenJ a (a * a) :=
  (memSubgroup_iff_greenH_mul_self.mp (hU a)).greenD.greenJ

private lemma greenJ_mul_comm_of_isUnionOfGroups {S : Type*} [Semigroup S]
    (hU : IsUnionOfGroups S) (a b : S) : GreenJ (a * b) (b * a) := by
  have hle : ∀ x y : S, GreenJLE (x * y) (y * x) := fun x y ↦ by
    have hJ : GreenJLE (x * y) ((x * y) * (x * y)) :=
      (greenJ_mul_self_of_isUnionOfGroups hU (x * y)).1
    have hJ' : GreenJLE ((x * y) * (x * y)) (y * x) :=
      ⟨x, y, by rw [← WithOne.coe_mul, ← WithOne.coe_mul]; simp only [mul_assoc]⟩
    exact hJ.trans hJ'
  exact ⟨hle a b, hle b a⟩

private lemma greenJLE_mul_middle_of_isUnionOfGroups {S : Type*} [Semigroup S]
    (hU : IsUnionOfGroups S) (a y b : S) : GreenJLE (a * y * b) (a * b) := by
  have h1 : GreenJLE (a * y * b) (b * (a * y)) :=
    (greenJ_mul_comm_of_isUnionOfGroups hU (a * y) b).1
  have h2 : GreenJLE (b * a * y) (b * a) := greenJLE_mul_right (b * a) y
  have h3 : GreenJLE (b * a) (a * b) := (greenJ_mul_comm_of_isUnionOfGroups hU b a).1
  rw [← mul_assoc] at h1
  exact (h1.trans h2).trans h3

private lemma greenJLE_of_greenJLE_of_greenJLE_of_isUnionOfGroups {S : Type*} [Semigroup S]
    (hU : IsUnionOfGroups S) {x a b : S} (ha : GreenJLE x a) (hb : GreenJLE x b) :
    GreenJLE x (a * b) := by
  rcases ha with ⟨u₁, v₁, huv₁⟩
  rcases hb with ⟨u₂, v₂, huv₂⟩
  have hxx : GreenJLE (x * x) (a * b) := by
    have hmul : (u₁ * (a : WithOne S) * v₁) * (u₂ * (b : WithOne S) * v₂) =
        ((x * x : S) : WithOne S) := by
      rw [huv₁, huv₂, WithOne.coe_mul]
    have hmid : u₁ * ((a : WithOne S) * (v₁ * u₂) * (b : WithOne S)) * v₂ =
        ((x * x : S) : WithOne S) := by
      simpa only [mul_assoc] using hmul
    cases hvu : (v₁ * u₂ : WithOne S) with
    | one =>
      rw [hvu, mul_one, ← WithOne.coe_mul] at hmid
      exact ⟨u₁, v₂, hmid⟩
    | coe s =>
      rw [hvu, ← WithOne.coe_mul, ← WithOne.coe_mul] at hmid
      exact GreenJLE.trans ⟨u₁, v₂, hmid⟩ (greenJLE_mul_middle_of_isUnionOfGroups hU a s b)
  exact (greenJ_mul_self_of_isUnionOfGroups hU x).1.trans hxx

private lemma twoSidedPrincipalIdeal_mul_of_isUnionOfGroups {S : Type*} [Semigroup S]
    (hU : IsUnionOfGroups S) (a b : S) :
    twoSidedPrincipalIdeal (a * b) = twoSidedPrincipalIdeal a ∩ twoSidedPrincipalIdeal b :=
  Set.Subset.antisymm
    (Set.subset_inter
      (greenJLE_iff_twoSidedPrincipalIdeal_subset.mp (greenJLE_mul_right a b))
      (greenJLE_iff_twoSidedPrincipalIdeal_subset.mp (greenJLE_mul_left a b)))
    fun _ ⟨ha, hb⟩ ↦ mem_twoSidedPrincipalIdeal_iff.mpr
      (greenJLE_of_greenJLE_of_greenJLE_of_isUnionOfGroups hU ha hb)

/-- **Clifford–Howie Theorem (1941 / Howie 1995, Theorem 4.1.3)**: a semigroup $S$ is completely
regular (`Semigroup.IsUnionOfGroups S`) if and only if $S$ is a semilattice of completely simple
semigroups (`Semigroup.IsSemilatticeOfCompletelySimple S`). -/
theorem isUnionOfGroups_iff_isSemilatticeOfCompletelySimple (S : Type u) [Semigroup S] :
    IsUnionOfGroups S ↔ IsSemilatticeOfCompletelySimple S := by
  refine ⟨fun hU ↦ ?_, fun ⟨_, _, _, hF, hCS⟩ ↦
    isUnionOfGroups_of_semilatticePartition_completelySimple hF hCS⟩
  have hinter : ∀ a b : S,
      twoSidedPrincipalIdeal (a * b) = twoSidedPrincipalIdeal a ∩ twoSidedPrincipalIdeal b :=
    twoSidedPrincipalIdeal_mul_of_isUnionOfGroups hU
  have hwell : ∀ a₁ a₂ b₁ b₂ : S, GreenJ a₁ b₁ → GreenJ a₂ b₂ →
      GreenJ (a₁ * a₂) (b₁ * b₂) := fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
    rw [greenJ_iff_twoSidedPrincipalIdeal_eq] at h₁ h₂ ⊢
    rw [hinter, hinter, h₁, h₂]
  let sl : SemilatticeInf (GreenJPoset S) :=
    { toPartialOrder := GreenJPoset.instPartialOrder
      inf := Quotient.lift₂ (fun a b ↦ GreenJPoset.mk (a * b))
        fun _ _ _ _ h₁ h₂ ↦ GreenJPoset.mk_eq_mk_iff.mpr (hwell _ _ _ _ h₁ h₂)
      inf_le_left := fun x y ↦ by
        induction x using GreenJPoset.inductionOn with | _ a =>
        induction y using GreenJPoset.inductionOn with | _ b =>
        change GreenJPoset.mk (a * b) ≤ GreenJPoset.mk a
        rw [GreenJPoset.le_iff_twoSidedPrincipalIdeal_subset, hinter]
        exact Set.inter_subset_left
      inf_le_right := fun x y ↦ by
        induction x using GreenJPoset.inductionOn with | _ a =>
        induction y using GreenJPoset.inductionOn with | _ b =>
        change GreenJPoset.mk (a * b) ≤ GreenJPoset.mk b
        rw [GreenJPoset.le_iff_twoSidedPrincipalIdeal_subset, hinter]
        exact Set.inter_subset_right
      le_inf := fun z x y hzx hzy ↦ by
        induction z using GreenJPoset.inductionOn with | _ c =>
        induction x using GreenJPoset.inductionOn with | _ a =>
        induction y using GreenJPoset.inductionOn with | _ b =>
        change GreenJPoset.mk c ≤ GreenJPoset.mk (a * b)
        rw [GreenJPoset.le_iff_twoSidedPrincipalIdeal_subset] at hzx hzy ⊢
        rw [hinter]
        exact Set.subset_inter hzx hzy }
  let D : @SemilatticeDecomp S (GreenJPoset S) _ sl :=
    { toInf :=
        { toFun := fun s ↦ ⟨GreenJPoset.mk s⟩
          map_mul' := fun _ _ ↦ rfl } }
  let F : GreenJPoset S → Subsemigroup S := @SemilatticeDecomp.fiber S (GreenJPoset S) _ sl D
  have hpart : @IsSemilatticePartition S (GreenJPoset S) _ sl F :=
    @SemilatticeDecomp.isSemilatticePartition_fiber S (GreenJPoset S) _ sl D
  have hmem_iff : ∀ {α : GreenJPoset S} {x : S}, x ∈ F α ↔ GreenJPoset.mk x = α := fun {_ _} ↦
    Iff.rfl
  have hCS : ∀ α : GreenJPoset S, IsCompletelySimple (F α) := fun α ↦ by
    induction α using GreenJPoset.inductionOn with | _ a =>
    have hNe : Nonempty (F (GreenJPoset.mk a)) := ⟨⟨a, rfl⟩⟩
    have hSimp : IsSimple (F (GreenJPoset.mk a)) :=
      isSimple_iff_forall_exists_mul_mul.mpr fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hJa : GreenJPoset.mk x = GreenJPoset.mk a := hmem_iff.mp hx
        have hJb : GreenJPoset.mk y = GreenJPoset.mk a := hmem_iff.mp hy
        have hJyx : GreenJ y x := GreenJPoset.mk_eq_mk_iff.mp (hJb.trans hJa.symm)
        obtain ⟨p, q, hpq⟩ := hJyx.1
        obtain ⟨y', hyxy, _, _⟩ := memSubgroup_iff_exists_comm_semigroup_inverse.mp (hU y)
        let u : S := mulWithOneRight (y * y') p
        let v : S := mulWithOneLeft q (y' * y)
        have hpxq : u * x * v = y := by
          apply WithOne.coe_inj.mp
          calc ((u * x * v : S) : WithOne S)
              = (((y * y' : S) : WithOne S) * p) * (x : WithOne S) *
                  (q * ((y' * y : S) : WithOne S)) := by
                rw [WithOne.coe_mul, WithOne.coe_mul, coe_mulWithOneRight, coe_mulWithOneLeft]
            _ = ((y * y' : S) : WithOne S) * (p * (x : WithOne S) * q) *
                  ((y' * y : S) : WithOne S) := by
                simp only [mul_assoc]
            _ = ((y * y' * y * y' * y : S) : WithOne S) := by
                rw [hpq, ← WithOne.coe_mul, ← WithOne.coe_mul]
                simp only [mul_assoc]
            _ = (y : WithOne S) := by rw [hyxy, hyxy]
        have hJ_y : GreenJ y a := GreenJPoset.mk_eq_mk_iff.mp hJb
        have hJu : GreenJ u a := by
          refine ⟨(greenJLE_iff_twoSidedPrincipalIdeal_subset.mpr ?_).trans hJ_y.1, ?_⟩
          · intro z hz
            have hle_u : GreenJLE u (y * y') := by
              cases p with
              | one => exact GreenJLE.refl _
              | coe p₀ => exact greenJLE_mul_right _ p₀
            exact (mem_twoSidedPrincipalIdeal_iff.mp hz).trans
              (hle_u.trans (greenJLE_mul_right y y'))
          · refine hJ_y.2.trans ⟨1, (x * v : S), ?_⟩
            rw [one_mul, ← WithOne.coe_mul, ← mul_assoc, hpxq]
        have hJv : GreenJ v a := by
          refine ⟨(greenJLE_iff_twoSidedPrincipalIdeal_subset.mpr ?_).trans hJ_y.1, ?_⟩
          · intro z hz
            have hle_v : GreenJLE v (y' * y) := by
              cases q with
              | one => exact GreenJLE.refl _
              | coe q₀ => exact greenJLE_mul_left q₀ _
            exact (mem_twoSidedPrincipalIdeal_iff.mp hz).trans
              (hle_v.trans (greenJLE_mul_left y' y))
          · refine hJ_y.2.trans ⟨(u * x : S), 1, ?_⟩
            rw [mul_one, ← WithOne.coe_mul, hpxq]
        exact ⟨⟨u, hmem_iff.mpr (GreenJPoset.mk_eq_mk_iff.mpr hJu)⟩,
          ⟨v, hmem_iff.mpr (GreenJPoset.mk_eq_mk_iff.mpr hJv)⟩, Subtype.ext hpxq⟩
    obtain ⟨e, hHea, he_idem⟩ := memSubgroup_iff_exists_idempotent_greenH.mp (hU a)
    have he_mem : e ∈ F (GreenJPoset.mk a) :=
      hmem_iff.mpr (GreenJPoset.mk_eq_mk_iff.mpr hHea.greenD.greenJ.symm)
    refine isCompletelySimple_iff.mpr ⟨hNe, hSimp, ⟨e, he_mem⟩,
      isPrimitiveIdempotent_iff.mpr ⟨Subtype.ext he_idem.eq, fun ⟨f, hf_mem⟩ hf hfe hef ↦ ?_⟩⟩
    have hf_idem : IsIdempotentElem f := congrArg Subtype.val hf.eq
    have hfe' : f * e = f := congrArg Subtype.val hfe
    have hef' : e * f = f := congrArg Subtype.val hef
    obtain ⟨⟨u, _⟩, ⟨v, _⟩, huv⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp
      ⟨f, hf_mem⟩ ⟨e, he_mem⟩
    have huv' : u * f * v = e := congrArg Subtype.val huv
    let u' : S := e * u * f
    let v' : S := f * v * e
    have huv'_eq : u' * v' = e := by
      calc (e * u * f) * (f * v * e) = e * (u * (f * f) * v) * e := by simp only [mul_assoc]
        _ = e * (e * e) := by rw [hf_idem.eq, huv', mul_assoc]
        _ = e := by rw [he_idem.eq, he_idem.eq]
    have hu'_f : u' * f = u' := by
      change (e * u * f) * f = e * u * f
      rw [mul_assoc, hf_idem.eq]
    have hu'_e : u' * e = u' := by
      change (e * u * f) * e = e * u * f
      rw [mul_assoc, hfe']
    obtain ⟨x, huxu, hxux, hcomm⟩ := memSubgroup_iff_exists_comm_semigroup_inverse.mp (hU u')
    have hxe : x * e = x := by
      calc x * e = (x * (u' * x)) * e := by rw [← mul_assoc, hxux]
        _ = (x * (x * u')) * e := by rw [hcomm]
        _ = x * x * (u' * e) := by simp only [mul_assoc]
        _ = x * x * u' := by rw [hu'_e]
        _ = x * (x * u') := mul_assoc x x u'
        _ = x * (u' * x) := by rw [hcomm]
        _ = x := by rw [← mul_assoc, hxux]
    have hux_e : u' * x = e := by
      calc u' * x = u' * (x * e) := by rw [hxe]
        _ = (u' * x) * e := (mul_assoc u' x e).symm
        _ = (u' * x) * (u' * v') := by rw [huv'_eq]
        _ = (u' * x * u') * v' := by simp only [mul_assoc]
        _ = u' * v' := by rw [huxu]
        _ = e := huv'_eq
    have hxu_e : x * u' = e := hcomm.symm.trans hux_e
    apply Subtype.ext
    change f = e
    calc f = e * f := hef'.symm
      _ = (x * u') * f := by rw [hxu_e]
      _ = x * (u' * f) := mul_assoc x u' f
      _ = x * u' := by rw [hu'_f]
      _ = e := hxu_e
  exact ⟨GreenJPoset S, sl, F, hpart, hCS⟩

end CompletelyRegularAndCliffordHowie

/-! ### 3. Positive and Negative Witnesses -/

section Witnesses

/-- Positive non-commutative, non-group witness: `LeftZeroSemigroup Bool × InfSemigroup Bool` is a
semilattice of left simple semigroups, is completely regular (`IsUnionOfGroups`), is a semilattice
of completely simple semigroups, satisfies Saito's ideal conditions, and is neither commutative nor
a group (fails `GreenH`). -/
theorem leftZero_prod_inf_witness :
    let S := LeftZeroSemigroup Bool × InfSemigroup Bool
    Nontrivial S ∧ IsSemilatticeOfLeftSimple S ∧ IsUnionOfGroups S ∧
      IsSemilatticeOfCompletelySimple S ∧ IsLeftRegularSemigroup S ∧
      (∀ L : Set S, IsLeftIdealSet L → IsTwoSidedIdeal L) ∧
      (¬ ∀ a b : S, a * b = b * a) ∧ (¬ ∀ a b : S, GreenH a b) := by
  let S := LeftZeroSemigroup Bool × InfSemigroup Bool
  let F : Bool → Subsemigroup S := fun β ↦
    { carrier := {p : S | p.2.val = β}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a.2 * b.2).val = β
        rw [InfSemigroup.mul_val, ha, hb, inf_idem] }
  have hpart : IsSemilatticePartition F :=
    ⟨fun α β hne ↦ Set.disjoint_left.mpr fun p ha hb ↦ hne (ha.symm.trans hb),
      fun p ↦ ⟨p.2.val, rfl⟩,
      fun α β a b ha hb ↦ by
        change (a.2 * b.2).val = α ⊓ β
        rw [InfSemigroup.mul_val, ha, hb]⟩
  have hne : ∀ β : Bool, (F β : Set S).Nonempty := fun β ↦ ⟨(⟨true⟩, ⟨β⟩), rfl⟩
  have hL : ∀ β : Bool, IsLeftSimple (F β) := fun β ↦
    isLeftSimple_iff_forall_exists_mul.mpr fun ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨b₁, b₂⟩, hb⟩ ↦ by
      have ha' : a₂.val = β := ha
      have hb' : b₂.val = β := hb
      refine ⟨⟨(⟨b₁.val⟩, ⟨β⟩), rfl⟩, Subtype.ext (Prod.ext rfl (InfSemigroup.ext ?_))⟩
      change β ⊓ a₂.val = b₂.val
      rw [ha', hb', inf_idem]
  have hSL : IsSemilatticeOfLeftSimple S := isSemilatticeOfLeftSimple_of_partition hpart hne hL
  have h4 := ((saito_tfae S).out 1 4).mp hSL
  have hU : IsUnionOfGroups S := fun ⟨a₁, a₂⟩ ↦
    memSubgroup_iff_exists_comm_semigroup_inverse.mpr
      ⟨(a₁, a₂),
        Prod.ext rfl (InfSemigroup.ext (by
          change ((a₂ * a₂) * a₂).val = a₂.val
          rw [InfSemigroup.mul_val, InfSemigroup.mul_val, inf_idem, inf_idem])),
        Prod.ext rfl (InfSemigroup.ext (by
          change ((a₂ * a₂) * a₂).val = a₂.val
          rw [InfSemigroup.mul_val, InfSemigroup.mul_val, inf_idem, inf_idem])),
        rfl⟩
  have hCS : IsSemilatticeOfCompletelySimple S :=
    (isUnionOfGroups_iff_isSemilatticeOfCompletelySimple S).mp hU
  refine ⟨inferInstance, hSL, hU, hCS, h4.1, h4.2, fun hc ↦ ?_, fun hH ↦ ?_⟩
  · have h1 := congrArg (fun p : S ↦ p.1.val) (hc (⟨true⟩, ⟨true⟩) (⟨false⟩, ⟨true⟩))
    simp only [Prod.fst_mul] at h1
    change true = false at h1
    simp at h1
  · obtain ⟨u, hu⟩ := (hH (⟨true⟩, ⟨true⟩) (⟨true⟩, ⟨false⟩)).1.1
    cases u with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hu
      have hfalse := congrArg (fun p : S ↦ p.2.val) hu
      simp at hfalse
    | coe x =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have hfalse := congrArg (fun p : S ↦ p.2.val) hu
      change (x.2.val && false) = true at hfalse
      simp at hfalse

/-- Negative witness: `Multiplicative ℕ` is neither left regular nor a union of groups, and
does not decompose as a semilattice of left simple or completely simple semigroups. -/
theorem not_isLeftRegularSemigroup_multiplicative_nat :
    ¬ IsLeftRegularSemigroup (Multiplicative ℕ) ∧
      ¬ IsUnionOfGroups (Multiplicative ℕ) ∧
      ¬ IsSemilatticeOfLeftSimple (Multiplicative ℕ) ∧
      ¬ IsSemilatticeOfCompletelySimple (Multiplicative ℕ) := by
  have hnotLR : ¬ IsLeftRegularSemigroup (Multiplicative ℕ) := fun h ↦ by
    obtain ⟨x, hx⟩ := h (Multiplicative.ofAdd 1)
    have hadd := congrArg Multiplicative.toAdd hx
    simp only [toAdd_mul, toAdd_ofAdd] at hadd
    omega
  have hnotU : ¬ IsUnionOfGroups (Multiplicative ℕ) := not_isUnionOfGroups_multiplicative_nat
  have hnotSL : ¬ IsSemilatticeOfLeftSimple (Multiplicative ℕ) := fun hSL ↦ by
    have h4 := ((saito_tfae (Multiplicative ℕ)).out 1 4).mp hSL
    exact hnotLR h4.1
  exact ⟨hnotLR, hnotU, hnotSL,
    fun hCS ↦ hnotU ((isUnionOfGroups_iff_isSemilatticeOfCompletelySimple _).mpr hCS)⟩

end Witnesses

end Semigroup

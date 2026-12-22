module

public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Growth
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FinCases

/-!
# Open Conjectures on Exponential Graph Growth of Transitive Permutation Groups

Canonical `Prop` formulations and unconditional supporting results (under standard Lean axioms)
for the two open conjectures of Đorđe Mitrović and Gabriel Verret, *On transitive permutation
groups with exponential graph growth* (2025):

1. **Block-kernel characterization conjecture**: a finite transitive permutation group $L$ has
   exponential graph growth if and only if $L$ admits a proper nonempty block $B$ such that the
   kernel $N$ of the action of $L$ on the block system of $B$ fixes $B$ pointwise nontrivially
   ($N_{(B)} \ne 1$, `Equiv.Perm.BlockKernelExponentialGrowthConjecture`).
2. **Asymptotic density conjecture**: almost all transitive permutation groups up to permutation
   isomorphism have exponential graph growth,
   $\lim_{n \to \infty} \mathrm{Exp}(n) / \mathrm{Perm}(n) = 1$
   (`Equiv.Perm.AlmostAllTransitiveGroupsExpGrowthConjecture`).

## Main declarations

- **Block-kernel condition & characterization conjecture**:
  `Equiv.Perm.HasBlockKernelFixedComplement`,
  `Equiv.Perm.hasBlockKernelFixedComplement_iff_exists`,
  `Equiv.Perm.PermIso.hasBlockKernelFixedComplement_iff`,
  `Equiv.Perm.IsPermIso.hasBlockKernelFixedComplement_iff`,
  `Equiv.Perm.BlockKernelExponentialGrowthConjecture`,
  `Equiv.Perm.blockKernelExponentialGrowthConjecture_iff_forall_finite`.
- **Unconditional block-kernel implications, primitive obstructions & witnesses**:
  `Equiv.Perm.hasBlockKernelFixedComplement_of_fixingSubgroup_compl_ne_bot`,
  `Equiv.Perm.BlockKernelExponentialGrowthConjecture.hasExponentialGraphGrowth_of_compl_fixer`,
  `Equiv.Perm.not_hasBlockKernelFixedComplement_of_isPreprimitive`,
  `Equiv.Perm.not_hasBlockKernelFixedComplement_of_prime_card`,
  `Equiv.Perm.not_hasBlockKernelFixedComplement_of_natCard_le_two`,
  `Equiv.Perm.hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_of_natCard_le_two`,
  `Equiv.Perm.hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_fin_zero`,
  `Equiv.Perm.hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_fin_one`,
  `Equiv.Perm.hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_fin_two`,
  `Equiv.Perm.dihedralFourPermGroup`,
  `Equiv.Perm.isPretransitive_dihedralFourPermGroup`,
  `Equiv.Perm.hasBlockKernelFixedComplement_dihedralFourPermGroup`.
- **Isomorphism-class enumeration & asymptotic density conjecture**:
  `Equiv.Perm.TransitivePermGroup`, `Equiv.Perm.transitivePermGroupSetoid`,
  `Equiv.Perm.TransitivePermGroupIsoClass`,
  `Equiv.Perm.exists_transitivePermGroup_isPermIso`,
  `Equiv.Perm.TransitivePermGroupIsoClass.HasExponentialGraphGrowth`,
  `Equiv.Perm.transitivePermGroupCount`, `Equiv.Perm.expGrowthTransitivePermGroupCount`,
  `Equiv.Perm.permCountUpTo`, `Equiv.Perm.expGrowthCountUpTo`,
  `Equiv.Perm.permCountFromTwoUpTo`, `Equiv.Perm.expGrowthCountFromTwoUpTo`,
  `Equiv.Perm.AlmostAllTransitiveGroupsExpGrowthConjecture`,
  `Equiv.Perm.one_le_transitivePermGroupCount`,
  `Equiv.Perm.expGrowthTransitivePermGroupCount_le`,
  `Equiv.Perm.le_permCountUpTo`, `Equiv.Perm.permCountUpTo_pos`,
  `Equiv.Perm.expGrowthCountUpTo_le`,
  `Equiv.Perm.transitivePermGroupCount_one`, `Equiv.Perm.transitivePermGroupCount_two`,
  `Equiv.Perm.expGrowthTransitivePermGroupCount_eq_zero_of_le_two`,
  `Equiv.Perm.expGrowthTransitivePermGroupCount_one`,
  `Equiv.Perm.expGrowthTransitivePermGroupCount_two`,
  `Equiv.Perm.almostAllTransitiveGroupsExpGrowthConjecture_iff_icc_two`.
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace Equiv.Perm

/-! ### 1. Block-Kernel Characterization Conjecture (Mitrović–Verret) -/

section BlockKernelConjecture

universe u

variable {Ω Ω' : Type*}

/-- A permutation group $L \le \mathrm{Perm}(\Omega)$ satisfies
`HasBlockKernelFixedComplement` if $L$ admits a nonempty proper block $B \subsetneq \Omega$ such
that the pointwise stabilizer $N_{(B)}$ of $B$ inside the block-system kernel
$N = \ker(L \to \mathrm{Perm}(\mathrm{orbit}_L(B)))$ is nontrivial. -/
def HasBlockKernelFixedComplement (L : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ B : Set Ω, MulAction.IsBlock L B ∧ B.Nonempty ∧ B ≠ _root_.Set.univ ∧
    fixingSubgroup (MulAction.toPermHom L (MulAction.orbit L B)).ker B ≠ ⊥

/-- Definitional expansion of `Equiv.Perm.HasBlockKernelFixedComplement`. -/
lemma hasBlockKernelFixedComplement_def (L : Subgroup (Equiv.Perm Ω)) :
    HasBlockKernelFixedComplement L =
      (∃ B : Set Ω, MulAction.IsBlock L B ∧ B.Nonempty ∧ B ≠ _root_.Set.univ ∧
        fixingSubgroup (MulAction.toPermHom L (MulAction.orbit L B)).ker B ≠ ⊥) :=
  rfl

/-- Characterization unfolding `Equiv.Perm.HasBlockKernelFixedComplement`. -/
@[simp, grind =]
lemma hasBlockKernelFixedComplement_iff {L : Subgroup (Equiv.Perm Ω)} :
    HasBlockKernelFixedComplement L ↔
      ∃ B : Set Ω, MulAction.IsBlock L B ∧ B.Nonempty ∧ B ≠ _root_.Set.univ ∧
        fixingSubgroup (MulAction.toPermHom L (MulAction.orbit L B)).ker B ≠ ⊥ :=
  Iff.rfl

/-- Element-level characterization of `Equiv.Perm.HasBlockKernelFixedComplement`: there exist a
nonempty proper block $B \subsetneq \Omega$ and a non-identity element $g \in L$ fixing every
translate $h \cdot B$ setwise and fixing $B$ pointwise. -/
theorem hasBlockKernelFixedComplement_iff_exists {L : Subgroup (Equiv.Perm Ω)} :
    HasBlockKernelFixedComplement L ↔
      ∃ B : Set Ω, MulAction.IsBlock L B ∧ B.Nonempty ∧ B ≠ _root_.Set.univ ∧
        ∃ g : L, g ≠ 1 ∧ (∀ h : L, g • (h • B) = h • B) ∧ ∀ x ∈ B, g • x = x := by
  rw [hasBlockKernelFixedComplement_iff]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  set N : Subgroup L := (MulAction.toPermHom L (MulAction.orbit L B)).ker
  have hmemN : ∀ g : L, g ∈ N ↔ ∀ h : L, g • (h • B) = h • B := fun g ↦ by
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
    refine ⟨fun hg h ↦ congrArg Subtype.val (hg ⟨h • B, h, rfl⟩), fun hg ⟨_, h, rfl⟩ ↦ ?_⟩
    exact Subtype.ext (hg h)
  constructor
  · intro hne_bot
    have hex : ∃ k ∈ fixingSubgroup N B, k ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hne_bot ((Subgroup.eq_bot_iff_forall _).mpr hall)
    obtain ⟨k, hk_fix, hk_ne⟩ := hex
    refine ⟨k.val, fun h1 ↦ hk_ne (Subtype.ext h1), (hmemN k.val).mp k.property, fun x hx ↦ ?_⟩
    exact (mem_fixingSubgroup_iff N).mp hk_fix x hx
  · rintro ⟨g, hg_ne, hg_ker, hg_fix⟩
    intro hbot
    let k : N := ⟨g, (hmemN g).mpr hg_ker⟩
    have hk_mem : k ∈ fixingSubgroup N B := (mem_fixingSubgroup_iff N).mpr hg_fix
    have hk1 : k = 1 := Subgroup.mem_bot.mp (hbot ▸ hk_mem)
    exact hg_ne (congrArg Subtype.val hk1)

private lemma permIso_image_smul_set {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (e : PermIso L₁ L₂) (g : L₁) (S : Set Ω) :
    e.toMulEquiv g • (e.equiv '' S) = e.equiv '' (g • S) := by
  ext y
  simp only [_root_.Set.mem_smul_set, _root_.Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g • x, ⟨x, hx, rfl⟩, e.equiv_smul g x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e.equiv x, ⟨x, hx, rfl⟩, (e.equiv_smul g x).symm⟩

private lemma hasBlockKernelFixedComplement_of_permIso {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (e : PermIso L₁ L₂)
    (h : HasBlockKernelFixedComplement L₁) : HasBlockKernelFixedComplement L₂ := by
  rw [hasBlockKernelFixedComplement_iff_exists] at h ⊢
  obtain ⟨B, hB, hne, hproper, g, hg_ne, hg_ker, hg_fix⟩ := h
  refine ⟨e.equiv '' B, ?_, hne.image e.equiv, ?_, e.toMulEquiv g, ?_, ?_, ?_⟩
  · intro h₁' h₂' hne_smul
    obtain ⟨h₁, rfl⟩ := e.toMulEquiv.surjective h₁'
    obtain ⟨h₂, rfl⟩ := e.toMulEquiv.surjective h₂'
    rw [permIso_image_smul_set, permIso_image_smul_set] at hne_smul ⊢
    exact _root_.Set.disjoint_image_of_injective e.equiv.injective
      (hB fun hEq ↦ hne_smul (congrArg (_root_.Set.image e.equiv) hEq))
  · intro huniv
    apply hproper
    ext x
    simp only [_root_.Set.mem_univ, iff_true]
    have hx : e.equiv x ∈ e.equiv '' B := huniv ▸ _root_.Set.mem_univ (e.equiv x)
    exact (e.equiv.injective.mem_set_image).mp hx
  · exact fun h1 ↦ hg_ne (e.toMulEquiv.injective (h1.trans (map_one e.toMulEquiv).symm))
  · intro h'
    obtain ⟨h₀, rfl⟩ := e.toMulEquiv.surjective h'
    rw [permIso_image_smul_set, permIso_image_smul_set, hg_ker h₀]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← e.equiv_smul g x, hg_fix x hx]

/-- Bundled permutation isomorphism preserves `HasBlockKernelFixedComplement`. -/
theorem PermIso.hasBlockKernelFixedComplement_iff {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (e : PermIso L₁ L₂) :
    HasBlockKernelFixedComplement L₁ ↔ HasBlockKernelFixedComplement L₂ :=
  ⟨hasBlockKernelFixedComplement_of_permIso e, hasBlockKernelFixedComplement_of_permIso e.symm⟩

/-- Permutation isomorphism preserves `HasBlockKernelFixedComplement`. -/
theorem IsPermIso.hasBlockKernelFixedComplement_iff {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (h : IsPermIso L₁ L₂) :
    HasBlockKernelFixedComplement L₁ ↔ HasBlockKernelFixedComplement L₂ :=
  let ⟨e⟩ := h; e.hasBlockKernelFixedComplement_iff

/-- **Block-Kernel Exponential Graph Growth Conjecture** (Đorđe Mitrović and Gabriel Verret,
*On transitive permutation groups with exponential graph growth* (2025),
Conjecture 1.3; open): a finite transitive permutation group $L \le \mathrm{Perm}(\Omega)$ has
exponential graph growth if and only if $L$ admits a proper nonempty block $B$ whose block-system
kernel fixes $B$ pointwise nontrivially (`HasBlockKernelFixedComplement`). -/
def BlockKernelExponentialGrowthConjecture : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (L : Subgroup (Equiv.Perm Ω)),
    MulAction.IsPretransitive L Ω →
      (HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L)

/-- Definitional expansion of `Equiv.Perm.BlockKernelExponentialGrowthConjecture`. -/
lemma blockKernelExponentialGrowthConjecture_def :
    BlockKernelExponentialGrowthConjecture =
      (∀ (Ω : Type) [Fintype Ω] (L : Subgroup (Equiv.Perm Ω)),
        MulAction.IsPretransitive L Ω →
          (HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L)) :=
  rfl

/-- Characterization unfolding `Equiv.Perm.BlockKernelExponentialGrowthConjecture`. -/
@[simp, grind =]
lemma blockKernelExponentialGrowthConjecture_iff :
    BlockKernelExponentialGrowthConjecture ↔
      ∀ (Ω : Type) [Fintype Ω] (L : Subgroup (Equiv.Perm Ω)),
        MulAction.IsPretransitive L Ω →
          (HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L) :=
  Iff.rfl

/-- Universe-polymorphic `[Finite Ω]` equivalence for
`Equiv.Perm.BlockKernelExponentialGrowthConjecture`. -/
theorem blockKernelExponentialGrowthConjecture_iff_forall_finite :
    BlockKernelExponentialGrowthConjecture ↔
      ∀ (Ω : Type u) [Finite Ω] (L : Subgroup (Equiv.Perm Ω)),
        MulAction.IsPretransitive L Ω →
          (HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L) := by
  refine ⟨fun h Ω _ L htr ↦ ?_, fun h Ω _ L htr ↦ ?_⟩
  · let e : Ω ≃ Fin (Nat.card Ω) := Finite.equivFin Ω
    let L' : Subgroup (Equiv.Perm (Fin (Nat.card Ω))) := L.map e.permCongrHom.toMonoidHom
    have hiso : IsPermIso L L' := ⟨⟨e, rfl⟩⟩
    rw [hiso.hasExponentialGraphGrowth_iff, hiso.hasBlockKernelFixedComplement_iff]
    exact h (Fin (Nat.card Ω)) L' (hiso.isPretransitive_iff.mp htr)
  · let e : Ω ≃ ULift.{u} Ω := Equiv.ulift.symm
    let L' : Subgroup (Equiv.Perm (ULift.{u} Ω)) := L.map e.permCongrHom.toMonoidHom
    have hiso : IsPermIso L L' := ⟨⟨e, rfl⟩⟩
    rw [hiso.hasExponentialGraphGrowth_iff, hiso.hasBlockKernelFixedComplement_iff]
    exact h (ULift.{u} Ω) L' (hiso.isPretransitive_iff.mp htr)

/-- **Pointwise complement fixer implies block-kernel condition**: if $L \le \mathrm{Perm}(\Omega)$
acts pretransitively on $\Omega$ and admits a nonempty proper block $B$ such that
$L_{(\Omega \setminus B)} \ne 1$ (`fixingSubgroup L Bᶜ ≠ ⊥`), then
`HasBlockKernelFixedComplement L` holds. -/
theorem hasBlockKernelFixedComplement_of_fixingSubgroup_compl_ne_bot
    {L : Subgroup (Equiv.Perm Ω)} [MulAction.IsPretransitive L Ω] {B : Set Ω}
    (hB : MulAction.IsBlock L B) (hne : B.Nonempty) (hproper : B ≠ _root_.Set.univ)
    (hfix : fixingSubgroup L Bᶜ ≠ ⊥) : HasBlockKernelFixedComplement L := by
  have hex_g : ∃ g ∈ fixingSubgroup L Bᶜ, g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hfix ((Subgroup.eq_bot_iff_forall _).mpr hall)
  obtain ⟨g, hg_compl, hg_ne⟩ := hex_g
  have hg_inv_compl : g⁻¹ ∈ fixingSubgroup L Bᶜ := (fixingSubgroup L Bᶜ).inv_mem hg_compl
  have hg_fix_compl : ∀ y ∈ Bᶜ, g • y = y := (mem_fixingSubgroup_iff L).mp hg_compl
  have hginv_fix_compl : ∀ y ∈ Bᶜ, g⁻¹ • y = y := (mem_fixingSubgroup_iff L).mp hg_inv_compl
  have hgB : g • B = B := by
    ext y
    simp only [_root_.Set.mem_smul_set]
    refine ⟨?_, fun hy ↦ ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      by_contra hyB
      have hEq : g⁻¹ • (g • x) = g • x := hginv_fix_compl (g • x) hyB
      rw [inv_smul_smul] at hEq
      exact hyB (hEq ▸ hx)
    · by_contra hxB
      have hEq : g • (g⁻¹ • y) = g⁻¹ • y := hg_fix_compl (g⁻¹ • y) hxB
      rw [smul_inv_smul] at hEq
      exact hxB (hEq ▸ hy)
  have hg_ker : ∀ k : L, g • (k • B) = k • B := fun k ↦ by
    rcases hB.smul_eq_or_disjoint k with hkEq | hkDisj
    · rw [hkEq, hgB]
    · have hk_sub : k • B ⊆ Bᶜ := Disjoint.subset_compl_right hkDisj
      ext y
      simp only [_root_.Set.mem_smul_set]
      refine ⟨?_, fun hy ↦ ⟨y, hy, hg_fix_compl y (hk_sub hy)⟩⟩
      rintro ⟨z, hz, rfl⟩
      rwa [hg_fix_compl z (hk_sub hz)]
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Ω, y₀ ∉ B := by
    by_contra! hall
    exact hproper (_root_.Set.eq_univ_of_forall hall)
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq L b₀ y₀
  have hh_ne : h • B ≠ B := fun hEq ↦ hy₀ (hEq ▸ ⟨b₀, hb₀, hh⟩)
  have hh_sub : h • B ⊆ Bᶜ := Disjoint.subset_compl_right (hB.disjoint_smul_of_ne hh_ne)
  rw [hasBlockKernelFixedComplement_iff_exists]
  refine ⟨B, hB, ⟨b₀, hb₀⟩, hproper, h⁻¹ * g * h, ?_, ?_, ?_⟩
  · intro h1
    apply hg_ne
    calc
      g = h * (h⁻¹ * g * h) * h⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · intro k
    calc
      (h⁻¹ * g * h) • (k • B)
        = h⁻¹ • (g • ((h * k) • B)) := by simp [mul_smul]
      _ = h⁻¹ • ((h * k) • B) := by rw [hg_ker (h * k)]
      _ = k • B := by simp [mul_smul]
  · intro x hx
    have hhx : h • x ∈ Bᶜ := hh_sub ⟨x, hx, rfl⟩
    calc
      (h⁻¹ * g * h) • x = h⁻¹ • (g • (h • x)) := by simp [mul_smul]
      _ = h⁻¹ • (h • x) := by rw [hg_fix_compl (h • x) hhx]
      _ = x := inv_smul_smul h x

/-- Conditional consequence: `BlockKernelExponentialGrowthConjecture` implies exponential graph
growth for every finite transitive permutation group admitting a nontrivial block whose complement
stabilizer is nontrivial. -/
theorem BlockKernelExponentialGrowthConjecture.hasExponentialGraphGrowth_of_compl_fixer
    (hConj : BlockKernelExponentialGrowthConjecture) {Ω : Type u} [Finite Ω]
    {L : Subgroup (Equiv.Perm Ω)} [MulAction.IsPretransitive L Ω] {B : Set Ω}
    (hB : MulAction.IsBlock L B) (hne : B.Nonempty) (hproper : B ≠ _root_.Set.univ)
    (hfix : fixingSubgroup L Bᶜ ≠ ⊥) : HasExponentialGraphGrowth L :=
  ((blockKernelExponentialGrowthConjecture_iff_forall_finite.mp hConj Ω L inferInstance).mpr
    (hasBlockKernelFixedComplement_of_fixingSubgroup_compl_ne_bot hB hne hproper hfix))

/-- No preprimitive permutation group satisfies `HasBlockKernelFixedComplement`. -/
theorem not_hasBlockKernelFixedComplement_of_isPreprimitive (L : Subgroup (Equiv.Perm Ω))
    [MulAction.IsPreprimitive L Ω] : ¬ HasBlockKernelFixedComplement L := by
  rw [hasBlockKernelFixedComplement_iff_exists]
  rintro ⟨B, hB, ⟨b₀, hb₀⟩, hproper, g, hg_ne, hg_ker, _⟩
  have hsub : B.Subsingleton := (hB.subsingleton_or_eq_univ).resolve_right hproper
  have hB_eq : B = {b₀} := hsub.eq_singleton_of_mem hb₀
  apply hg_ne
  ext y
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq L b₀ y
  have hky := hg_ker h
  rw [hB_eq, _root_.Set.smul_set_singleton, _root_.Set.smul_set_singleton,
    _root_.Set.singleton_eq_singleton_iff] at hky
  exact hky

/-- No transitive permutation group of prime degree satisfies `HasBlockKernelFixedComplement`. -/
theorem not_hasBlockKernelFixedComplement_of_prime_card (hp : (Nat.card Ω).Prime)
    {L : Subgroup (Equiv.Perm Ω)} [MulAction.IsPretransitive L Ω] :
    ¬ HasBlockKernelFixedComplement L := by
  have : MulAction.IsPreprimitive L Ω := MulAction.IsPreprimitive.of_prime_card hp
  exact not_hasBlockKernelFixedComplement_of_isPreprimitive L

/-- On any finite domain of cardinality at most $2$, no transitive permutation group satisfies
`HasBlockKernelFixedComplement`. -/
theorem not_hasBlockKernelFixedComplement_of_natCard_le_two [Finite Ω] (hΩ : Nat.card Ω ≤ 2)
    {L : Subgroup (Equiv.Perm Ω)} [MulAction.IsPretransitive L Ω] :
    ¬ HasBlockKernelFixedComplement L := by
  have : MulAction.IsPreprimitive L Ω :=
    { isTrivialBlock_of_isBlock := fun _ ↦ MulAction.isTrivialBlock_of_card_le_two hΩ _ }
  exact not_hasBlockKernelFixedComplement_of_isPreprimitive L

/-- **Unconditional low-degree verification of Conjecture 1.3**: for every finite domain $\Omega$
with $|\Omega| \le 2$ and every transitive permutation group $L \le \mathrm{Perm}(\Omega)$,
`HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L` holds unconditionally (both sides
are false). -/
theorem hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_of_natCard_le_two
    [Finite Ω] (hΩ : Nat.card Ω ≤ 2) (L : Subgroup (Equiv.Perm Ω))
    [MulAction.IsPretransitive L Ω] :
    HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L :=
  iff_of_false (not_hasExponentialGraphGrowth_of_natCard_le_two hΩ L)
    (not_hasBlockKernelFixedComplement_of_natCard_le_two hΩ)

/-- Unconditional verification of Conjecture 1.3 on `Fin 0`. -/
theorem hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_fin_zero
    (L : Subgroup (Equiv.Perm (Fin 0))) :
    HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L := by
  have : MulAction.IsPretransitive L (Fin 0) := ⟨fun x ↦ isEmptyElim x⟩
  exact hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_of_natCard_le_two
    (by rw [Nat.card_fin]; decide) L

/-- Unconditional verification of Conjecture 1.3 on `Fin 1`. -/
theorem hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_fin_one
    (L : Subgroup (Equiv.Perm (Fin 1))) :
    HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L := by
  have : MulAction.IsPretransitive L (Fin 1) :=
    ⟨fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  exact hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_of_natCard_le_two
    (by rw [Nat.card_fin]; decide) L

/-- Unconditional verification of Conjecture 1.3 on `Fin 2`. -/
theorem hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_fin_two
    (L : Subgroup (Equiv.Perm (Fin 2))) [MulAction.IsPretransitive L (Fin 2)] :
    HasExponentialGraphGrowth L ↔ HasBlockKernelFixedComplement L :=
  hasExponentialGraphGrowth_iff_hasBlockKernelFixedComplement_of_natCard_le_two
    (by rw [Nat.card_fin]) L

/-- Imprimitive dihedral permutation group $D_8 = \mathrm{Sym}(2) \wr \mathrm{Sym}(2) \le
\mathrm{Perm}(\mathrm{Fin}\, 4)$ generated by $(0\;1)$ and $(0\;2)(1\;3)$, the unique transitive
group of degree $4$ with exponential graph growth in Mitrović–Verret Table 1. -/
def dihedralFourPermGroup : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 1 3}

/-- `dihedralFourPermGroup` acts transitively on `Fin 4`. -/
theorem isPretransitive_dihedralFourPermGroup :
    MulAction.IsPretransitive dihedralFourPermGroup (Fin 4) := by
  let σ : dihedralFourPermGroup :=
    ⟨Equiv.swap 0 1, Subgroup.subset_closure (by simp)⟩
  let τ : dihedralFourPermGroup :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Subgroup.subset_closure (by simp)⟩
  have horb0 : ∀ y : Fin 4, ∃ g : dihedralFourPermGroup, g • (0 : Fin 4) = y := fun y ↦ by
    fin_cases y
    · exact ⟨1, rfl⟩
    · exact ⟨σ, by decide⟩
    · exact ⟨τ, by decide⟩
    · exact ⟨τ * σ, by decide⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨gx, hgx⟩ := horb0 x
  obtain ⟨gy, hgy⟩ := horb0 y
  exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩

/-- Positive non-vacuity witness: `dihedralFourPermGroup` on `Fin 4` satisfies
`HasBlockKernelFixedComplement` (with nontrivial block $B = \{0, 1\}$). -/
theorem hasBlockKernelFixedComplement_dihedralFourPermGroup :
    HasBlockKernelFixedComplement dihedralFourPermGroup := by
  have := isPretransitive_dihedralFourPermGroup
  let B : Set (Fin 4) := {0, 1}
  have hpart : ∀ g ∈ dihedralFourPermGroup, (∀ x : Fin 4, x ∈ B ↔ g x ∈ B) ∨
      (∀ x : Fin 4, x ∈ B ↔ g x ∉ B) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ ↦
        (∀ x : Fin 4, x ∈ B ↔ g x ∈ B) ∨ (∀ x : Fin 4, x ∈ B ↔ g x ∉ B)) ?_ ?_ ?_ ?_ hg
    · intro s hs
      rcases _root_.Set.mem_insert_iff.mp hs with rfl | hs'
      · left; intro x; fin_cases x <;> decide
      · rw [_root_.Set.mem_singleton_iff.mp hs']
        right; intro x; fin_cases x <;> decide
    · left; intro _; rfl
    · rintro g₁ g₂ _ _ (h₁ | h₁) (h₂ | h₂)
      · left; intro x; exact (h₂ x).trans (h₁ (g₂ x))
      · right; intro x
        change x ∈ B ↔ g₁ (g₂ x) ∉ B
        exact (h₂ x).trans (not_congr (h₁ (g₂ x)))
      · right; intro x; exact (h₂ x).trans (h₁ (g₂ x))
      · left; intro x
        change x ∈ B ↔ g₁ (g₂ x) ∈ B
        exact ((h₂ x).trans (not_congr (h₁ (g₂ x)))).trans Classical.not_not
    · rintro g₁ _ (h₁ | h₁)
      · left; intro x
        have := h₁ (g₁⁻¹ x)
        change g₁⁻¹ x ∈ B ↔ g₁ (g₁.symm x) ∈ B at this
        rw [g₁.apply_symm_apply] at this
        exact this.symm
      · right; intro x
        have := h₁ (g₁⁻¹ x)
        change g₁⁻¹ x ∈ B ↔ g₁ (g₁.symm x) ∉ B at this
        rw [g₁.apply_symm_apply] at this
        exact Classical.not_not.symm.trans (not_congr this).symm
  have hsmulB : ∀ g : dihedralFourPermGroup, g • B = B ∨ g • B = Bᶜ := fun g ↦ by
    rcases hpart g.val g.property with hsame | hflip
    · left
      ext y
      simp only [_root_.Set.mem_smul_set]
      refine ⟨?_, fun hy ↦ ⟨g.val⁻¹ y, ?_, g.val.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hsame x).mp hx
      · have h := hsame (g.val⁻¹ y)
        change g.val⁻¹ y ∈ B ↔ g.val (g.val.symm y) ∈ B at h
        rw [g.val.apply_symm_apply] at h
        exact h.mpr hy
    · right
      ext y
      simp only [_root_.Set.mem_smul_set, _root_.Set.mem_compl_iff]
      refine ⟨?_, fun hy ↦ ⟨g.val⁻¹ y, ?_, g.val.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hflip x).mp hx
      · have h := hflip (g.val⁻¹ y)
        change g.val⁻¹ y ∈ B ↔ g.val (g.val.symm y) ∉ B at h
        rw [g.val.apply_symm_apply] at h
        exact h.mpr hy
  have hB : MulAction.IsBlock dihedralFourPermGroup B := by
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
    intro g
    rcases hsmulB g with hEq | hCompl
    · exact Or.inl hEq
    · rw [hCompl]
      exact Or.inr disjoint_compl_left
  have hne : B.Nonempty := ⟨0, by simp [B]⟩
  have hproper : B ≠ _root_.Set.univ := fun hEq ↦ by
    have h2 : (2 : Fin 4) ∈ B := hEq ▸ _root_.Set.mem_univ 2
    simp [B] at h2
  have hfix : fixingSubgroup dihedralFourPermGroup Bᶜ ≠ ⊥ := by
    intro hbot
    let σ : dihedralFourPermGroup :=
      ⟨Equiv.swap 0 1, Subgroup.subset_closure (by simp)⟩
    have hσ_mem : σ ∈ fixingSubgroup dihedralFourPermGroup Bᶜ := by
      rw [mem_fixingSubgroup_iff]
      intro y hy
      fin_cases y
      · exfalso; exact hy (by simp [B])
      · exfalso; exact hy (by simp [B])
      · decide
      · decide
    have hσ1 : σ = 1 := Subgroup.mem_bot.mp (hbot ▸ hσ_mem)
    have h01 : (Equiv.swap (0 : Fin 4) 1) 0 = (1 : Equiv.Perm (Fin 4)) 0 :=
      DFunLike.congr_fun (congrArg Subtype.val hσ1) 0
    revert h01; decide
  exact hasBlockKernelFixedComplement_of_fixingSubgroup_compl_ne_bot hB hne hproper hfix

end BlockKernelConjecture

/-! ### 2. Asymptotic Density Conjecture (Mitrović–Verret) -/

section AlmostAllConjecture

/-- Bundled transitive permutation subgroup of `Equiv.Perm (Fin d)`. -/
def TransitivePermGroup (d : ℕ) : Type :=
  { L : Subgroup (Equiv.Perm (Fin d)) // MulAction.IsPretransitive L (Fin d) }

/-- Finiteness of `TransitivePermGroup d`. -/
instance instFiniteTransitivePermGroup (d : ℕ) : Finite (TransitivePermGroup d) := by
  have : Finite (Subgroup (Equiv.Perm (Fin d))) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Subtype.finite

/-- Permutation-isomorphism setoid on `TransitivePermGroup d`. -/
def transitivePermGroupSetoid (d : ℕ) : Setoid (TransitivePermGroup d) where
  r L₁ L₂ := IsPermIso L₁.val L₂.val
  iseqv := ⟨fun L ↦ IsPermIso.refl L.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Relation characterization for `transitivePermGroupSetoid`. -/
@[simp, grind =]
lemma transitivePermGroupSetoid_r_iff {d : ℕ} {L₁ L₂ : TransitivePermGroup d} :
    (transitivePermGroupSetoid d).r L₁ L₂ ↔ IsPermIso L₁.val L₂.val :=
  Iff.rfl

/-- Quotient type of permutation-isomorphism classes of transitive permutation groups of degree
$d$. -/
def TransitivePermGroupIsoClass (d : ℕ) : Type :=
  Quotient (transitivePermGroupSetoid d)

/-- Finiteness of `TransitivePermGroupIsoClass d`. -/
instance instFiniteTransitivePermGroupIsoClass (d : ℕ) :
    Finite (TransitivePermGroupIsoClass d) :=
  Quotient.finite (transitivePermGroupSetoid d)

/-- Every transitive permutation group $L \le \mathrm{Perm}(\Omega)$ on a finite domain of
cardinality $d$ is permutation isomorphic to a representative in `TransitivePermGroup d`. -/
theorem exists_transitivePermGroup_isPermIso {Ω : Type*} [Finite Ω] {d : ℕ}
    (hd : Nat.card Ω = d) (L : Subgroup (Equiv.Perm Ω)) [MulAction.IsPretransitive L Ω] :
    ∃ L' : TransitivePermGroup d, IsPermIso L L'.val := by
  let e : Ω ≃ Fin d := (Finite.equivFin Ω).trans (finCongr hd)
  let L₀ : Subgroup (Equiv.Perm (Fin d)) := L.map e.permCongrHom.toMonoidHom
  have hiso : IsPermIso L L₀ := ⟨⟨e, rfl⟩⟩
  exact ⟨⟨L₀, hiso.isPretransitive_iff.mp inferInstance⟩, hiso⟩

/-- Exponential graph growth lifted to permutation-isomorphism classes of transitive permutation
groups of degree $d$. -/
def TransitivePermGroupIsoClass.HasExponentialGraphGrowth {d : ℕ} :
    TransitivePermGroupIsoClass d → Prop :=
  Quotient.lift (fun L : TransitivePermGroup d ↦ Equiv.Perm.HasExponentialGraphGrowth L.val)
    fun _ _ h ↦ propext h.hasExponentialGraphGrowth_iff

/-- Quotient evaluation of `TransitivePermGroupIsoClass.HasExponentialGraphGrowth`. -/
@[simp, grind =]
lemma TransitivePermGroupIsoClass.hasExponentialGraphGrowth_mk {d : ℕ}
    (L : TransitivePermGroup d) :
    TransitivePermGroupIsoClass.HasExponentialGraphGrowth
      (Quotient.mk (transitivePermGroupSetoid d) L) ↔
        Equiv.Perm.HasExponentialGraphGrowth L.val :=
  Iff.rfl

/-- Number of permutation-isomorphism classes of transitive permutation groups of degree $d$. -/
noncomputable def transitivePermGroupCount (d : ℕ) : ℕ :=
  Nat.card (TransitivePermGroupIsoClass d)

/-- Definitional expansion of `Equiv.Perm.transitivePermGroupCount`. -/
lemma transitivePermGroupCount_def (d : ℕ) :
    transitivePermGroupCount d = Nat.card (TransitivePermGroupIsoClass d) :=
  rfl

/-- Number of permutation-isomorphism classes of transitive permutation groups of degree $d$ with
exponential graph growth. -/
noncomputable def expGrowthTransitivePermGroupCount (d : ℕ) : ℕ :=
  Nat.card { C : TransitivePermGroupIsoClass d // C.HasExponentialGraphGrowth }

/-- Definitional expansion of `Equiv.Perm.expGrowthTransitivePermGroupCount`. -/
lemma expGrowthTransitivePermGroupCount_def (d : ℕ) :
    expGrowthTransitivePermGroupCount d =
      Nat.card { C : TransitivePermGroupIsoClass d // C.HasExponentialGraphGrowth } :=
  rfl

/-- Cumulative count $\mathrm{Perm}(n) = \sum_{d=1}^n \mathrm{transitivePermGroupCount}(d)$ of
isomorphism classes of transitive permutation groups of degree $1 \le d \le n$. -/
noncomputable def permCountUpTo (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 n, transitivePermGroupCount d

/-- Definitional expansion of `Equiv.Perm.permCountUpTo`. -/
lemma permCountUpTo_def (n : ℕ) :
    permCountUpTo n = ∑ d ∈ Finset.Icc 1 n, transitivePermGroupCount d :=
  rfl

/-- Cumulative count $\mathrm{Exp}(n) = \sum_{d=1}^n \mathrm{expGrowthTransitivePermGroupCount}(d)$
of isomorphism classes of transitive permutation groups of degree $1 \le d \le n$ with exponential
graph growth. -/
noncomputable def expGrowthCountUpTo (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 n, expGrowthTransitivePermGroupCount d

/-- Definitional expansion of `Equiv.Perm.expGrowthCountUpTo`. -/
lemma expGrowthCountUpTo_def (n : ℕ) :
    expGrowthCountUpTo n = ∑ d ∈ Finset.Icc 1 n, expGrowthTransitivePermGroupCount d :=
  rfl

/-- Cumulative count $\sum_{d=2}^n \mathrm{transitivePermGroupCount}(d)$ starting at degree $2$
(matching Mitrović–Verret Table 1). -/
noncomputable def permCountFromTwoUpTo (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 2 n, transitivePermGroupCount d

/-- Definitional expansion of `Equiv.Perm.permCountFromTwoUpTo`. -/
lemma permCountFromTwoUpTo_def (n : ℕ) :
    permCountFromTwoUpTo n = ∑ d ∈ Finset.Icc 2 n, transitivePermGroupCount d :=
  rfl

/-- Cumulative exponential-growth count $\sum_{d=2}^n \mathrm{expGrowthTransitivePermGroupCount}(d)$
starting at degree $2$. -/
noncomputable def expGrowthCountFromTwoUpTo (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 2 n, expGrowthTransitivePermGroupCount d

/-- Definitional expansion of `Equiv.Perm.expGrowthCountFromTwoUpTo`. -/
lemma expGrowthCountFromTwoUpTo_def (n : ℕ) :
    expGrowthCountFromTwoUpTo n = ∑ d ∈ Finset.Icc 2 n, expGrowthTransitivePermGroupCount d :=
  rfl

/-- **Almost All Transitive Permutation Groups Have Exponential Graph Growth Conjecture**
(Đorđe Mitrović and Gabriel Verret, *On transitive permutation groups with exponential graph
growth*, `arXiv:2508.12588` (2025), Conjecture 1.5; open):
$\lim_{n \to \infty} \mathrm{Exp}(n) / \mathrm{Perm}(n) = 1$. -/
def AlmostAllTransitiveGroupsExpGrowthConjecture : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (expGrowthCountUpTo n : ℝ) / (permCountUpTo n : ℝ))
    Filter.atTop (nhds 1)

/-- Definitional expansion of `Equiv.Perm.AlmostAllTransitiveGroupsExpGrowthConjecture`. -/
lemma almostAllTransitiveGroupsExpGrowthConjecture_def :
    AlmostAllTransitiveGroupsExpGrowthConjecture =
      Filter.Tendsto (fun n : ℕ ↦ (expGrowthCountUpTo n : ℝ) / (permCountUpTo n : ℝ))
        Filter.atTop (nhds 1) :=
  rfl

/-- Characterization unfolding `Equiv.Perm.AlmostAllTransitiveGroupsExpGrowthConjecture`. -/
@[simp, grind =]
lemma almostAllTransitiveGroupsExpGrowthConjecture_iff :
    AlmostAllTransitiveGroupsExpGrowthConjecture ↔
      Filter.Tendsto (fun n : ℕ ↦ (expGrowthCountUpTo n : ℝ) / (permCountUpTo n : ℝ))
        Filter.atTop (nhds 1) :=
  Iff.rfl

private def topTransitivePermGroup (d : ℕ) : TransitivePermGroup d :=
  ⟨⊤, ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩⟩

/-- For every degree $d$, there is at least one transitive permutation group isomorphism class
(witnessed by $\mathrm{Sym}(d) = \top$). -/
theorem one_le_transitivePermGroupCount (d : ℕ) : 1 ≤ transitivePermGroupCount d := by
  have : Nonempty (TransitivePermGroupIsoClass d) :=
    ⟨Quotient.mk (transitivePermGroupSetoid d) (topTransitivePermGroup d)⟩
  exact Nat.card_pos

/-- At every degree $d$, the number of exponential-growth classes is at most the total number of
transitive classes. -/
theorem expGrowthTransitivePermGroupCount_le (d : ℕ) :
    expGrowthTransitivePermGroupCount d ≤ transitivePermGroupCount d :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- For every $n \in \mathbb{N}$, $n \le \mathrm{Perm}(n)$ (`permCountUpTo n`). -/
theorem le_permCountUpTo (n : ℕ) : n ≤ permCountUpTo n := by
  calc
    n = ∑ _d ∈ Finset.Icc 1 n, 1 := by simp [Nat.card_Icc]
    _ ≤ ∑ d ∈ Finset.Icc 1 n, transitivePermGroupCount d :=
      Finset.sum_le_sum fun d _ ↦ one_le_transitivePermGroupCount d

/-- For $n \ge 1$, the denominator $\mathrm{Perm}(n)$ is strictly positive. -/
theorem permCountUpTo_pos {n : ℕ} (hn : 1 ≤ n) : 0 < permCountUpTo n :=
  lt_of_lt_of_le hn (le_permCountUpTo n)

/-- For every $n \in \mathbb{N}$, $\mathrm{Exp}(n) \le \mathrm{Perm}(n)$. -/
theorem expGrowthCountUpTo_le (n : ℕ) : expGrowthCountUpTo n ≤ permCountUpTo n :=
  Finset.sum_le_sum fun d _ ↦ expGrowthTransitivePermGroupCount_le d

/-- Exact evaluation at degree $1$: there is exactly $1$ transitive permutation group of degree
$1$. -/
@[simp]
theorem transitivePermGroupCount_one : transitivePermGroupCount 1 = 1 := by
  have hsub : Subsingleton (TransitivePermGroup 1) := ⟨fun L₁ L₂ ↦ Subtype.ext <| by
    ext σ
    exact ⟨fun _ ↦ by rw [Subsingleton.elim σ 1]; exact L₂.val.one_mem,
      fun _ ↦ by rw [Subsingleton.elim σ 1]; exact L₁.val.one_mem⟩⟩
  have : Unique (TransitivePermGroupIsoClass 1) :=
    { default := Quotient.mk (transitivePermGroupSetoid 1) (topTransitivePermGroup 1)
      uniq := Quotient.ind fun L ↦ congrArg (Quotient.mk _) (Subsingleton.elim L _) }
  exact Nat.card_unique

/-- Exact evaluation at degree $2$: there is exactly $1$ transitive permutation group of degree $2$
($\mathrm{Sym}(2) = \top$). -/
@[simp]
theorem transitivePermGroupCount_two : transitivePermGroupCount 2 = 1 := by
  have htop : ∀ L : TransitivePermGroup 2, L = topTransitivePermGroup 2 := fun ⟨L, hL⟩ ↦ by
    apply Subtype.ext
    change L = ⊤
    rw [eq_top_iff]
    intro σ _
    obtain ⟨g, hg⟩ := hL.exists_smul_eq 0 (σ 0)
    have hEq : g.val = σ := Equiv.ext fun x ↦ by
      have hg0 : g.val 0 = σ 0 := hg
      match x with
      | 0 => exact hg0
      | 1 =>
        apply Fin.ext
        have h1 : (g.val 1).val ≠ (σ 0).val := fun h ↦
          g.val.injective.ne (by decide) (Fin.ext (h.trans (congrArg Fin.val hg0).symm))
        have h2 : (σ 1).val ≠ (σ 0).val := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
        have hlt_g := (g.val 1).isLt
        have hlt_σ := (σ 1).isLt
        have hlt_0 := (σ 0).isLt
        omega
    exact hEq ▸ g.property
  have : Unique (TransitivePermGroupIsoClass 2) :=
    { default := Quotient.mk (transitivePermGroupSetoid 2) (topTransitivePermGroup 2)
      uniq := Quotient.ind fun L ↦ congrArg (Quotient.mk _) (htop L) }
  exact Nat.card_unique

/-- For every degree $d \le 2$, no transitive permutation group of degree $d$ has exponential graph
growth (`expGrowthTransitivePermGroupCount d = 0`). -/
theorem expGrowthTransitivePermGroupCount_eq_zero_of_le_two {d : ℕ} (hd : d ≤ 2) :
    expGrowthTransitivePermGroupCount d = 0 := by
  have : IsEmpty { C : TransitivePermGroupIsoClass d // C.HasExponentialGraphGrowth } :=
    ⟨fun ⟨C, hC⟩ ↦ by
      induction C using Quotient.ind with
      | _ L =>
        exact not_hasExponentialGraphGrowth_of_natCard_le_two
          (by simpa only [Nat.card_fin] using hd) L.val hC⟩
  exact Nat.card_of_isEmpty

/-- Exact evaluation at degree $1$: `expGrowthTransitivePermGroupCount 1 = 0`. -/
@[simp]
theorem expGrowthTransitivePermGroupCount_one : expGrowthTransitivePermGroupCount 1 = 0 :=
  expGrowthTransitivePermGroupCount_eq_zero_of_le_two (by decide)

/-- Exact evaluation at degree $2$: `expGrowthTransitivePermGroupCount 2 = 0` (matching Degree $2$
of Mitrović–Verret Table 1). -/
@[simp]
theorem expGrowthTransitivePermGroupCount_two : expGrowthTransitivePermGroupCount 2 = 0 :=
  expGrowthTransitivePermGroupCount_eq_zero_of_le_two (by decide)

/-- Because degree $1$ contributes zero exponential-growth groups, summing from degree $2$ equals
summing from degree $1$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem expGrowthCountFromTwoUpTo_eq (n : ℕ) :
    expGrowthCountFromTwoUpTo n = expGrowthCountUpTo n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [expGrowthCountFromTwoUpTo_def, expGrowthCountUpTo_def]
  · have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [expGrowthCountUpTo_def, expGrowthCountFromTwoUpTo_def, hIcc,
      Finset.sum_insert hnotMem, expGrowthTransitivePermGroupCount_one, zero_add]

/-- For $n \ge 1$, $\mathrm{Perm}(n)$ exceeds the degree-$\ge 2$ cumulative count by $1$. -/
theorem permCountUpTo_eq_add_one {n : ℕ} (hn : 1 ≤ n) :
    permCountUpTo n = permCountFromTwoUpTo n + 1 := by
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [permCountUpTo_def, permCountFromTwoUpTo_def, hIcc, Finset.sum_insert hnotMem,
    transitivePermGroupCount_one, add_comm]

/-- **Equivalence of Conjecture 1.5 with the degree-$\ge 2$ cumulative ratio**:
$\lim_{n \to \infty} \mathrm{Exp}(n) / \mathrm{Perm}(n) = 1$ holds if and only if the corresponding
ratio summed over degrees $2 \le d \le n$ (as tabulated in Mitrović–Verret Table 1) tends to $1$. -/
theorem almostAllTransitiveGroupsExpGrowthConjecture_iff_icc_two :
    AlmostAllTransitiveGroupsExpGrowthConjecture ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          ((∑ d ∈ Finset.Icc 2 n, expGrowthTransitivePermGroupCount d : ℕ) : ℝ) /
            ((∑ d ∈ Finset.Icc 2 n, transitivePermGroupCount d : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
  rw [almostAllTransitiveGroupsExpGrowthConjecture_iff]
  simp only [← expGrowthCountFromTwoUpTo_def, ← permCountFromTwoUpTo_def,
    expGrowthCountFromTwoUpTo_eq]
  have hP1_atTop : Filter.Tendsto (fun n : ℕ ↦ (permCountUpTo n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono
      (fun n ↦ (by exact_mod_cast le_permCountUpTo n : (n : ℝ) ≤ (permCountUpTo n : ℝ)))
      tendsto_natCast_atTop_atTop
  have hP2_le : ∀ n : ℕ, n - 1 ≤ permCountFromTwoUpTo n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := le_permCountUpTo n
      have := permCountUpTo_eq_add_one hn
      omega
  have hP2_atTop : Filter.Tendsto (fun n : ℕ ↦ (permCountFromTwoUpTo n : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop (B + 1)).exists
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    have h1 : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ n - 1 by omega)
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ (permCountFromTwoUpTo n : ℝ) := by exact_mod_cast hP2_le n
    linarith
  have hratio_12 : Filter.Tendsto
      (fun n : ℕ ↦ (permCountUpTo n : ℝ) / (permCountFromTwoUpTo n : ℝ))
      Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + 1 / (permCountFromTwoUpTo n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hP2_atTop)
    rw [add_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only
    have hpos : (0 : ℝ) < (permCountFromTwoUpTo n : ℝ) := by
      have : 1 ≤ permCountFromTwoUpTo n := by have := hP2_le n; omega
      exact_mod_cast this
    rw [permCountUpTo_eq_add_one (by omega)]
    push_cast
    rw [add_div, div_self hpos.ne']
  have hratio_21 : Filter.Tendsto
      (fun n : ℕ ↦ (permCountFromTwoUpTo n : ℝ) / (permCountUpTo n : ℝ))
      Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) - 1 / (permCountUpTo n : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hP1_atTop)
    rw [sub_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    have hpos : (0 : ℝ) < (permCountUpTo n : ℝ) := by exact_mod_cast permCountUpTo_pos hn
    have hEq : (permCountFromTwoUpTo n : ℝ) = (permCountUpTo n : ℝ) - 1 := by
      have := permCountUpTo_eq_add_one hn
      have hcast : (permCountUpTo n : ℝ) = (permCountFromTwoUpTo n : ℝ) + 1 := by
        exact_mod_cast this
      linarith
    rw [hEq, sub_div, div_self hpos.ne']
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hmul := h1.mul hratio_12
    rw [mul_one] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only
    have hpos1 : (permCountUpTo n : ℝ) ≠ 0 := by
      have : 0 < permCountUpTo n := permCountUpTo_pos (by omega)
      exact_mod_cast this.ne'
    field_simp
  · have hmul := h2.mul hratio_21
    rw [mul_one] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only
    have hpos2 : (permCountFromTwoUpTo n : ℝ) ≠ 0 := by
      have : 1 ≤ permCountFromTwoUpTo n := by have := hP2_le n; omega
      exact_mod_cast (show 0 < permCountFromTwoUpTo n by omega).ne'
    field_simp

end AlmostAllConjecture

end Equiv.Perm

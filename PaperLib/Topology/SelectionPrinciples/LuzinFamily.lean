module

public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell

import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Luzin Almost Disjoint Families, $\Psi$-Space Regularity, and Clopen Separation on $\omega_1$

This module relates `Topology.IsMaximalAlmostDisjointFamily` to order-theoretic maximality
(`Maximal Topology.IsAlmostDisjointFamily`), proves density of `Topology.PsiSpace.nat`,
separability, regularity, and the Tychonoff ($T_{3.5}$) property for Mrówka–Isbell spaces
$\Psi(\mathcal{A})$ of almost disjoint families, defines Luzin sequences (`Topology.IsLuzinSeq`)
and Luzin almost disjoint families (`Topology.IsLuzinFamily`) indexed by the space of countable
ordinals `TopologicalSpace.FirstUncountableOrdinal`, proves Luzin's 1947 existence theorem under
standard Lean axioms via transfinite recursion on $\omega_1$, and establishes order-topological
properties of `TopologicalSpace.FirstUncountableOrdinal` including equivalence of countability and
boundedness above, non-disjointness of closed unbounded subsets, zero-dimensionality, and
cofinality-preserving disjoint clopen separation of disjoint closed subsets.

## Main declarations

- `Topology.maximal_isAlmostDisjointFamily_iff`,
  `Topology.isMaximalAlmostDisjointFamily_iff_maximal_and_infinite`,
  `Topology.IsMaximalAlmostDisjointFamily.maximal`: bridge between `Maximal IsAlmostDisjointFamily`
  and `IsMaximalAlmostDisjointFamily` (with finite singleton sharpness witness
  `Topology.maximal_isAlmostDisjointFamily_singleton_univ`).
- `Topology.denseRange_psiSpace_nat`, `Topology.separableSpace_psiSpace`,
  `Topology.completelyRegularSpace_psiSpace`, `Topology.regularSpace_psiSpace`,
  `Topology.t3Space_psiSpace`, `Topology.t35Space_psiSpace`: density of isolated natural numbers,
  separability, regularity, and the Tychonoff property for $\Psi(\mathcal{A})$.
- `Topology.IsLuzinSeq`, `Topology.IsLuzinFamily`, `Topology.isLuzinSeq_iff_Iic`,
  `Topology.IsLuzinFamily.isAlmostDisjointFamily`,
  `Topology.IsLuzinFamily.cardinal_mk_eq_aleph_one`, `Topology.IsLuzinFamily.infinite`,
  `Topology.not_isLuzinFamily_of_countable`: Luzin sequences and Luzin almost disjoint families of
  cardinality $\aleph_1$.
- `Topology.exists_isLuzinSeq`, `Topology.luzinSeq`, `Topology.isLuzinSeq_luzinSeq`,
  `Topology.luzinFamily`, `Topology.isLuzinFamily_luzinFamily`,
  `Topology.cardinal_mk_luzinFamily`: Luzin's 1947 existence theorem under standard Lean axioms.
- `TopologicalSpace.bddAbove_of_countable_firstUncountableOrdinal`,
  `TopologicalSpace.countable_iff_bddAbove_firstUncountableOrdinal`,
  `TopologicalSpace.not_disjoint_of_isClosed_not_bddAbove_firstUncountableOrdinal`,
  `TopologicalSpace.isClopen_Iic_firstUncountableOrdinal`,
  `TopologicalSpace.isCompact_Iic_firstUncountableOrdinal`,
  `TopologicalSpace.zeroDimensionalSpace_firstUncountableOrdinal`,
  `TopologicalSpace.exists_clopen_disjoint_superset_bddAbove_iff_firstUncountableOrdinal`:
  club intersection, zero-dimensionality, and cofinality-preserving clopen separation on
  `FirstUncountableOrdinal`.

## References

* Javier Casas-de la Rosa, William Chen-Mertens, Sergio Garcia-Balan, *Iterations and unions of
  star selection properties on topological spaces*, arXiv:2210.16638 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Cardinal Filter Function Ordinal Set TopologicalSpace

namespace Topology

/-! ### Order-theoretic maximality, separability, and Tychonoff property of `PsiSpace` -/

section MadAndPsiProperties

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\mathbb{N})$ is inclusion-maximal among almost
disjoint families if and only if it is almost disjoint and every infinite subset of $\mathbb{N}$ has
infinite intersection with some member of $\mathcal{A}$. -/
theorem maximal_isAlmostDisjointFamily_iff {𝒜 : Set (Set ℕ)} :
    Maximal IsAlmostDisjointFamily 𝒜 ↔
      IsAlmostDisjointFamily 𝒜 ∧ ∀ B : Set ℕ, B.Infinite → ∃ A ∈ 𝒜, (B ∩ A).Infinite := by
  rw [Set.maximal_iff_forall_insert (fun _ _ ht hst ↦ ht.mono hst)]
  refine ⟨fun ⟨h𝒜, hmax⟩ ↦ ⟨h𝒜, fun B hBinf ↦ ?_⟩, fun ⟨h𝒜, hinter⟩ ↦ ⟨h𝒜, fun B hBnot hins ↦ ?_⟩⟩
  · by_cases hB𝒜 : B ∈ 𝒜
    · exact ⟨B, hB𝒜, by simpa using hBinf⟩
    · by_contra hfin
      push Not at hfin
      refine hmax B hB𝒜 (isAlmostDisjointFamily_iff _ |>.mpr ⟨?_, ?_⟩)
      · rintro A (rfl | hA)
        · exact hBinf
        · exact h𝒜.infinite_of_mem hA
      · rintro A₁ (rfl | hA₁) A₂ (rfl | hA₂) hne
        · exact (hne rfl).elim
        · exact hfin A₂ hA₂
        · simpa [Set.inter_comm] using hfin A₁ hA₁
        · exact h𝒜.finite_inter hA₁ hA₂ hne
  · obtain ⟨A, hA𝒜, hBAinf⟩ := hinter B (hins.infinite_of_mem (Set.mem_insert B 𝒜))
    have hne : B ≠ A := fun h ↦ hBnot (h ▸ hA𝒜)
    exact hBAinf (hins.finite_inter (Set.mem_insert B 𝒜) (Set.mem_insert_of_mem B hA𝒜) hne)

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\mathbb{N})$ satisfies
`IsMaximalAlmostDisjointFamily` if and only if it is inclusion-maximal among almost disjoint
families and infinite. -/
theorem isMaximalAlmostDisjointFamily_iff_maximal_and_infinite {𝒜 : Set (Set ℕ)} :
    IsMaximalAlmostDisjointFamily 𝒜 ↔ Maximal IsAlmostDisjointFamily 𝒜 ∧ 𝒜.Infinite := by
  rw [maximal_isAlmostDisjointFamily_iff, isMaximalAlmostDisjointFamily_iff,
    ← isAlmostDisjointFamily_iff]
  tauto

/-- Every maximal almost disjoint family (`IsMaximalAlmostDisjointFamily`) is inclusion-maximal
among almost disjoint families. -/
theorem IsMaximalAlmostDisjointFamily.maximal {𝒜 : Set (Set ℕ)}
    (h : IsMaximalAlmostDisjointFamily 𝒜) : Maximal IsAlmostDisjointFamily 𝒜 :=
  (isMaximalAlmostDisjointFamily_iff_maximal_and_infinite.mp h).1

/-- The singleton family $\{\mathbb{N}\}$ is inclusion-maximal among almost disjoint families. -/
theorem maximal_isAlmostDisjointFamily_singleton_univ :
    Maximal IsAlmostDisjointFamily ({Set.univ} : Set (Set ℕ)) := by
  rw [maximal_isAlmostDisjointFamily_iff]
  refine ⟨isAlmostDisjointFamily_iff _ |>.mpr ⟨?_, ?_⟩,
    fun B hB ↦ ⟨Set.univ, rfl, by simpa using hB⟩⟩
  · rintro A rfl; exact Set.infinite_univ
  · rintro A rfl B rfl hne; exact (hne rfl).elim

/-- Whenever every member of $\mathcal{A}$ is infinite, the isolated natural numbers `PsiSpace.nat`
have dense range in $\Psi(\mathcal{A})$. -/
theorem denseRange_psiSpace_nat {𝒜 : Set (Set ℕ)} (h𝒜 : ∀ A ∈ 𝒜, A.Infinite) :
    DenseRange (PsiSpace.nat (𝒜 := 𝒜)) := by
  intro x
  rw [mem_closure_iff]
  intro U hUo hxU
  rcases PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
  · exact ⟨PsiSpace.nat n, hxU, n, rfl⟩
  · have hfin := isOpen_psiSpace_iff.mp hUo A hxU
    obtain ⟨n, hnA, hnot⟩ := ((h𝒜 A.val A.property).sdiff hfin).nonempty
    have hnU : PsiSpace.nat n ∈ U := by
      by_contra hnU
      exact hnot ⟨hnA, hnU⟩
    exact ⟨PsiSpace.nat n, hnU, n, rfl⟩

/-- For any almost disjoint family $\mathcal{A}$ on $\mathbb{N}$, the Mrówka–Isbell space
$\Psi(\mathcal{A})$ is separable. -/
theorem separableSpace_psiSpace {𝒜 : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    SeparableSpace (PsiSpace 𝒜) :=
  ⟨⟨Set.range PsiSpace.nat, Set.countable_range PsiSpace.nat,
    denseRange_psiSpace_nat fun _ hA ↦ h𝒜.infinite_of_mem hA⟩⟩

/-- For any almost disjoint family $\mathcal{A}$ on $\mathbb{N}$, $\Psi(\mathcal{A})$ is completely
regular. -/
theorem completelyRegularSpace_psiSpace {𝒜 : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    CompletelyRegularSpace (PsiSpace 𝒜) :=
  have := zeroDimensionalSpace_psiSpace h𝒜
  inferInstance

/-- For any almost disjoint family $\mathcal{A}$ on $\mathbb{N}$, $\Psi(\mathcal{A})$ is a Tychonoff
($T_{3.5}$) space. -/
theorem t35Space_psiSpace {𝒜 : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    T35Space (PsiSpace 𝒜) :=
  have := t2Space_psiSpace h𝒜
  have := zeroDimensionalSpace_psiSpace h𝒜
  inferInstance

/-- For any almost disjoint family $\mathcal{A}$ on $\mathbb{N}$, $\Psi(\mathcal{A})$ is $T_3$. -/
theorem t3Space_psiSpace {𝒜 : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    T3Space (PsiSpace 𝒜) :=
  have := t35Space_psiSpace h𝒜
  inferInstance

/-- For any almost disjoint family $\mathcal{A}$ on $\mathbb{N}$, $\Psi(\mathcal{A})$ is regular. -/
theorem regularSpace_psiSpace {𝒜 : Set (Set ℕ)} (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    RegularSpace (PsiSpace 𝒜) :=
  have := t3Space_psiSpace h𝒜
  inferInstance

end MadAndPsiProperties

/-! ### Luzin almost disjoint families and Luzin's 1947 existence theorem -/

section LuzinFamilies

/-- A transfinite sequence $a : \omega_1 \to \mathcal{P}(\mathbb{N})$ indexed by
`TopologicalSpace.FirstUncountableOrdinal` is a *Luzin sequence* if it is injective, its range is an
almost disjoint family on $\mathbb{N}$, and for every $\alpha < \omega_1$ and $n \in \mathbb{N}$ the
set $\{\beta < \alpha \mid a_\beta \cap a_\alpha \subseteq \{0, \dots, n - 1\}\}$ is finite. -/
def IsLuzinSeq (a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ) : Prop :=
  Function.Injective a ∧ IsAlmostDisjointFamily (Set.range a) ∧
    ∀ (α : TopologicalSpace.FirstUncountableOrdinal) (n : ℕ),
      {β : TopologicalSpace.FirstUncountableOrdinal | β < α ∧ a β ∩ a α ⊆ Set.Iio n}.Finite

/-- Definitional unfolding of `IsLuzinSeq`. -/
lemma isLuzinSeq_def (a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ) :
    IsLuzinSeq a = (Function.Injective a ∧ IsAlmostDisjointFamily (Set.range a) ∧
      ∀ (α : TopologicalSpace.FirstUncountableOrdinal) (n : ℕ),
        {β : TopologicalSpace.FirstUncountableOrdinal |
          β < α ∧ a β ∩ a α ⊆ Set.Iio n}.Finite) := by rfl

@[simp, grind =]
theorem isLuzinSeq_iff {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ} :
    IsLuzinSeq a ↔ Function.Injective a ∧ IsAlmostDisjointFamily (Set.range a) ∧
      ∀ (α : TopologicalSpace.FirstUncountableOrdinal) (n : ℕ),
        {β : TopologicalSpace.FirstUncountableOrdinal |
          β < α ∧ a β ∩ a α ⊆ Set.Iio n}.Finite := Iff.rfl

/-- Characterization of `IsLuzinSeq` replacing strict initial segments `Set.Iio n` by closed initial
segments `Set.Iic n`. -/
theorem isLuzinSeq_iff_Iic {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ} :
    IsLuzinSeq a ↔ Function.Injective a ∧ IsAlmostDisjointFamily (Set.range a) ∧
      ∀ (α : TopologicalSpace.FirstUncountableOrdinal) (n : ℕ),
        {β : TopologicalSpace.FirstUncountableOrdinal |
          β < α ∧ a β ∩ a α ⊆ Set.Iic n}.Finite := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h α n ↦ ?_, fun h α n ↦ ?_⟩
  · exact (h α (n + 1)).subset fun β ⟨hβ, hsub⟩ ↦
      ⟨hβ, hsub.trans fun k hk ↦ Nat.lt_succ_of_le hk⟩
  · exact (h α n).subset fun β ⟨hβ, hsub⟩ ↦ ⟨hβ, hsub.trans Set.Iio_subset_Iic_self⟩

/-- Every Luzin sequence is injective. -/
theorem IsLuzinSeq.injective {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ}
    (ha : IsLuzinSeq a) : Function.Injective a := ha.1

/-- The range of any Luzin sequence is an almost disjoint family on $\mathbb{N}$. -/
theorem IsLuzinSeq.isAlmostDisjointFamily_range
    {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ} (ha : IsLuzinSeq a) :
    IsAlmostDisjointFamily (Set.range a) := ha.2.1

/-- Every term $a_\alpha$ of a Luzin sequence is infinite. -/
theorem IsLuzinSeq.infinite_apply {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ}
    (ha : IsLuzinSeq a) (α : TopologicalSpace.FirstUncountableOrdinal) : (a α).Infinite :=
  ha.isAlmostDisjointFamily_range.infinite_of_mem (Set.mem_range_self α)

/-- Distinct indices in a Luzin sequence have finite intersection. -/
theorem IsLuzinSeq.finite_inter {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ}
    (ha : IsLuzinSeq a) {α β : TopologicalSpace.FirstUncountableOrdinal} (hne : α ≠ β) :
    (a α ∩ a β).Finite :=
  ha.isAlmostDisjointFamily_range.finite_inter (Set.mem_range_self α) (Set.mem_range_self β)
    (fun h ↦ hne (ha.injective h))

/-- For a Luzin sequence $a$, any $\alpha < \omega_1$, and any $n \in \mathbb{N}$, only finitely
many $\beta < \alpha$ satisfy $a_\beta \cap a_\alpha \subseteq \mathrm{Iio}\,n$. -/
theorem IsLuzinSeq.finite_lt_inter_subset_Iio
    {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ} (ha : IsLuzinSeq a)
    (α : TopologicalSpace.FirstUncountableOrdinal) (n : ℕ) :
    {β : TopologicalSpace.FirstUncountableOrdinal | β < α ∧ a β ∩ a α ⊆ Set.Iio n}.Finite :=
  ha.2.2 α n

/-- For a Luzin sequence $a$, any $\alpha < \omega_1$, and any $n \in \mathbb{N}$, only finitely
many $\beta < \alpha$ satisfy $a_\beta \cap a_\alpha \subseteq \mathrm{Iic}\,n$. -/
theorem IsLuzinSeq.finite_lt_inter_subset_Iic
    {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ} (ha : IsLuzinSeq a)
    (α : TopologicalSpace.FirstUncountableOrdinal) (n : ℕ) :
    {β : TopologicalSpace.FirstUncountableOrdinal | β < α ∧ a β ∩ a α ⊆ Set.Iic n}.Finite :=
  (isLuzinSeq_iff_Iic.mp ha).2.2 α n

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\mathbb{N})$ is a *Luzin family* if it is the range
of a Luzin sequence indexed by `TopologicalSpace.FirstUncountableOrdinal`. -/
def IsLuzinFamily (𝒜 : Set (Set ℕ)) : Prop :=
  ∃ a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ, IsLuzinSeq a ∧ Set.range a = 𝒜

/-- Definitional unfolding of `IsLuzinFamily`. -/
lemma isLuzinFamily_def (𝒜 : Set (Set ℕ)) :
    IsLuzinFamily 𝒜 =
      ∃ a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ, IsLuzinSeq a ∧ Set.range a = 𝒜 := by
  rfl

@[simp, grind =]
theorem isLuzinFamily_iff {𝒜 : Set (Set ℕ)} :
    IsLuzinFamily 𝒜 ↔
      ∃ a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ, IsLuzinSeq a ∧ Set.range a = 𝒜 :=
  Iff.rfl

/-- The range of any Luzin sequence is a Luzin family. -/
theorem IsLuzinSeq.isLuzinFamily_range {a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ}
    (ha : IsLuzinSeq a) : IsLuzinFamily (Set.range a) :=
  ⟨a, ha, rfl⟩

/-- Every Luzin family on $\mathbb{N}$ is an almost disjoint family. -/
theorem IsLuzinFamily.isAlmostDisjointFamily {𝒜 : Set (Set ℕ)} (h : IsLuzinFamily 𝒜) :
    IsAlmostDisjointFamily 𝒜 := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ha.isAlmostDisjointFamily_range

/-- Every Luzin family on $\mathbb{N}$ has cardinality $\aleph_1$. -/
theorem IsLuzinFamily.cardinal_mk_eq_aleph_one {𝒜 : Set (Set ℕ)} (h : IsLuzinFamily 𝒜) :
    #𝒜 = Cardinal.aleph 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have heq : Cardinal.lift.{1, 0} #(Set.range a) =
      Cardinal.lift.{0, 1} #TopologicalSpace.FirstUncountableOrdinal :=
    Cardinal.mk_congr_lift (Equiv.ofInjective a ha.injective).symm
  rw [Cardinal.lift_id', Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_inj] at heq
  exact heq

/-- Every Luzin family on $\mathbb{N}$ is infinite. -/
theorem IsLuzinFamily.infinite {𝒜 : Set (Set ℕ)} (h : IsLuzinFamily 𝒜) : 𝒜.Infinite := by
  rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff, h.cardinal_mk_eq_aleph_one]
  exact Cardinal.aleph0_le_aleph 1

/-- No countable family of subsets of $\mathbb{N}$ is a Luzin family. -/
theorem not_isLuzinFamily_of_countable {𝒜 : Set (Set ℕ)} (h : 𝒜.Countable) :
    ¬ IsLuzinFamily 𝒜 := by
  intro hL
  have hle : #𝒜 ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr h
  rw [hL.cardinal_mk_eq_aleph_one, ← Cardinal.aleph_zero] at hle
  exact not_lt_of_ge hle (Cardinal.aleph_lt_aleph.mpr zero_lt_one)

private lemma countable_Iio_firstUncountableOrdinal
    (α : TopologicalSpace.FirstUncountableOrdinal) : (Set.Iio α).Countable := by
  have hα : α.val < ω₁ := by simpa [Cardinal.ord_aleph] using α.property
  refine ((Cardinal.countable_Iio_of_lt_omega_one hα).preimage Subtype.val_injective).mono ?_
  intro β hβ
  exact Set.mem_preimage.mpr (Set.mem_Iio.mpr (Subtype.coe_lt_coe.mpr (Set.mem_Iio.mp hβ)))

private noncomputable def enumIioFirstUncountable
    (α : TopologicalSpace.FirstUncountableOrdinal) (hinf : ¬ (Set.Iio α).Finite) :
    ℕ ≃ ↥(Set.Iio α) := by
  have : Countable ↥(Set.Iio α) := (countable_Iio_firstUncountableOrdinal α).to_subtype
  have : Infinite ↥(Set.Iio α) := Set.infinite_coe_iff.mpr hinf
  exact (nonempty_equiv_of_countable (α := ℕ) (β := ↥(Set.Iio α))).some

private noncomputable def luzinCand (α : TopologicalSpace.FirstUncountableOrdinal)
    (rec : ∀ β < α, Set ℕ) (hinf : ¬ (Set.Iio α).Finite) (m : ℕ) : Set ℕ :=
  let e := enumIioFirstUncountable α hinf
  (rec (e m).val (e m).property \ ⋃ j < m, rec (e j).val (e j).property) ∩ Set.Ici m

private noncomputable def luzinStep (α : TopologicalSpace.FirstUncountableOrdinal)
    (rec : ∀ β < α, Set ℕ) : Set ℕ := by
  classical
  exact if hfin : (Set.Iio α).Finite then
    Set.range (Nat.pair (Nat.card ↥(Set.Iio α)))
  else if hcand : ∀ m : ℕ, (luzinCand α rec hfin m).Nonempty then
    Set.range (fun m : ℕ ↦ (hcand m).choose)
  else
    Set.univ

private noncomputable def luzinSeqAux : TopologicalSpace.FirstUncountableOrdinal → Set ℕ :=
  WellFoundedLT.fix luzinStep

private lemma luzinSeqAux_eq (α : TopologicalSpace.FirstUncountableOrdinal) :
    luzinSeqAux α = luzinStep α (fun β _ ↦ luzinSeqAux β) :=
  WellFoundedLT.fix_eq luzinStep α

private lemma infinite_range_natPair (k : ℕ) : (Set.range (Nat.pair k)).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ by
    simpa [Nat.unpair_pair] using congr_arg (fun p ↦ (Nat.unpair p).2) h

private lemma disjoint_range_natPair {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Set.range (Nat.pair k₁) ∩ Set.range (Nat.pair k₂) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨m₁, rfl⟩ ⟨m₂, hm⟩
  have h1 := congr_arg (fun p ↦ (Nat.unpair p).1) hm
  simp only [Nat.unpair_pair] at h1
  exact hne h1.symm

private lemma luzinCand_nonempty_of_ih {α : TopologicalSpace.FirstUncountableOrdinal}
    (hinf : ¬ (Set.Iio α).Finite)
    (ih : ∀ γ < α, (luzinSeqAux γ).Infinite ∧ ∀ δ < γ, (luzinSeqAux δ ∩ luzinSeqAux γ).Finite)
    (m : ℕ) : (luzinCand α (fun β _ ↦ luzinSeqAux β) hinf m).Nonempty := by
  let e := enumIioFirstUncountable α hinf
  have hpair_fin : ∀ j < m, (luzinSeqAux (e m).val ∩ luzinSeqAux (e j).val).Finite := fun j hj ↦ by
    have hne : (e m).val ≠ (e j).val := fun h ↦
      hj.ne' (e.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ih (e j).val (e j).property).2 (e m).val hlt
    · simpa [Set.inter_comm] using (ih (e m).val (e m).property).2 (e j).val hgt
  have hbad_fin :
      ((⋃ j < m, luzinSeqAux (e m).val ∩ luzinSeqAux (e j).val) ∪ Set.Iio m).Finite :=
    ((Set.finite_Iio m).biUnion fun j hj ↦ hpair_fin j hj).union (Set.finite_Iio m)
  obtain ⟨y, hyA, hynot⟩ := ((ih (e m).val (e m).property).1.sdiff hbad_fin).nonempty
  refine ⟨y, ⟨hyA, fun hyU ↦ ?_⟩, ?_⟩
  · obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hyU
    exact hynot (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hyA, hyj⟩))
  · exact Set.mem_Ici.mpr (not_lt.mp fun hlt ↦ hynot (Or.inr (Set.mem_Iio.mpr hlt)))

private lemma luzinSeqAux_invariant (α : TopologicalSpace.FirstUncountableOrdinal) :
    ((luzinSeqAux α).Infinite ∧ ∀ β < α, (luzinSeqAux β ∩ luzinSeqAux α).Finite) ∧
      ∀ n : ℕ,
        {β : TopologicalSpace.FirstUncountableOrdinal |
          β < α ∧ luzinSeqAux β ∩ luzinSeqAux α ⊆ Set.Iio n}.Finite := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have ih' : ∀ γ < α,
        (luzinSeqAux γ).Infinite ∧ ∀ δ < γ, (luzinSeqAux δ ∩ luzinSeqAux γ).Finite :=
      fun γ hγ ↦ (ih γ hγ).1
    by_cases hfin : (Set.Iio α).Finite
    · have haα : luzinSeqAux α = Set.range (Nat.pair (Nat.card ↥(Set.Iio α))) := by
        rw [luzinSeqAux_eq, luzinStep]; simp [hfin]
      refine ⟨⟨haα ▸ infinite_range_natPair _, fun β hβα ↦ ?_⟩,
        fun _ ↦ hfin.subset fun _ hβ ↦ hβ.1⟩
      have hfinβ : (Set.Iio β).Finite := hfin.subset (Set.Iio_subset_Iio hβα.le)
      have haβ : luzinSeqAux β = Set.range (Nat.pair (Nat.card ↥(Set.Iio β))) := by
        rw [luzinSeqAux_eq, luzinStep]; simp [hfinβ]
      let _ : Fintype ↥(Set.Iio α) := hfin.fintype
      let _ : Fintype ↥(Set.Iio β) := hfinβ.fintype
      have hssub : Set.Iio β ⊂ Set.Iio α :=
        ⟨Set.Iio_subset_Iio hβα.le, fun h ↦ lt_irrefl β (h hβα)⟩
      have hlt : Nat.card ↥(Set.Iio β) < Nat.card ↥(Set.Iio α) := by
        simpa [Nat.card_eq_fintype_card] using Set.card_lt_card hssub
      rw [haβ, haα, disjoint_range_natPair hlt.ne]
      exact Set.finite_empty
    · have hcand : ∀ m : ℕ, (luzinCand α (fun β _ ↦ luzinSeqAux β) hfin m).Nonempty :=
        luzinCand_nonempty_of_ih hfin ih'
      let x : ℕ → ℕ := fun m ↦ (hcand m).choose
      have haα : luzinSeqAux α = Set.range x := by
        rw [luzinSeqAux_eq, luzinStep]; simp [hfin, hcand, x]
      let e := enumIioFirstUncountable α hfin
      have hx_spec : ∀ m : ℕ,
          (x m ∈ luzinSeqAux (e m).val ∧ ∀ j < m, x m ∉ luzinSeqAux (e j).val) ∧ m ≤ x m := by
        intro m
        have hm := (hcand m).choose_spec
        refine ⟨⟨hm.1.1, fun j hj hmem ↦ hm.1.2 (Set.mem_iUnion₂.mpr ⟨j, hj, hmem⟩)⟩,
          Set.mem_Ici.mp hm.2⟩
      refine ⟨⟨?_, fun β hβα ↦ ?_⟩, fun n ↦ ?_⟩
      · rw [haα]
        intro hfin_range
        obtain ⟨M, hM⟩ := hfin_range.bddAbove
        have hle : x (M + 1) ≤ M := hM (Set.mem_range_self (M + 1))
        have hge : M + 1 ≤ x (M + 1) := (hx_spec (M + 1)).2
        omega
      · rw [haα]
        let j₀ : ℕ := e.symm ⟨β, hβα⟩
        have hej₀ : (e j₀).val = β := congr_arg Subtype.val (e.apply_symm_apply ⟨β, hβα⟩)
        refine ((Set.finite_Iic j₀).image x).subset ?_
        rintro z ⟨hzβ, m, rfl⟩
        refine ⟨m, ?_, rfl⟩
        by_contra hgt
        exact (hx_spec m).1.2 j₀ (Nat.lt_of_not_ge hgt) (hej₀.symm ▸ hzβ)
      · rw [haα]
        refine ((Set.finite_Iio n).image (fun m ↦ (e m).val)).subset ?_
        rintro β ⟨hβα, hsub⟩
        let m : ℕ := e.symm ⟨β, hβα⟩
        have hem : (e m).val = β := congr_arg Subtype.val (e.apply_symm_apply ⟨β, hβα⟩)
        have hxm_mem : x m ∈ luzinSeqAux β ∩ Set.range x :=
          ⟨hem ▸ (hx_spec m).1.1, Set.mem_range_self m⟩
        have hxm_lt : x m < n := hsub hxm_mem
        have hm_le : m ≤ x m := (hx_spec m).2
        exact ⟨m, Nat.lt_of_le_of_lt hm_le hxm_lt, hem⟩

/-- **Luzin's existence theorem** (1947): under standard Lean axioms, there exists a Luzin
sequence indexed by `TopologicalSpace.FirstUncountableOrdinal`. -/
theorem exists_isLuzinSeq :
    ∃ a : TopologicalSpace.FirstUncountableOrdinal → Set ℕ, IsLuzinSeq a := by
  refine ⟨luzinSeqAux, ?_, isAlmostDisjointFamily_iff _ |>.mpr ⟨?_, ?_⟩,
    fun α n ↦ (luzinSeqAux_invariant α).2 n⟩
  · intro α β hαβ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfin := (luzinSeqAux_invariant β).1.2 α hlt
      rw [hαβ, Set.inter_self] at hfin
      exact (luzinSeqAux_invariant β).1.1 hfin
    · have hfin := (luzinSeqAux_invariant α).1.2 β hgt
      rw [hαβ, Set.inter_self] at hfin
      exact (luzinSeqAux_invariant β).1.1 hfin
  · rintro _ ⟨α, rfl⟩
    exact (luzinSeqAux_invariant α).1.1
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
    have hαβ : α ≠ β := fun h ↦ hne (congr_arg luzinSeqAux h)
    rcases lt_or_gt_of_ne hαβ with hlt | hgt
    · exact (luzinSeqAux_invariant β).1.2 α hlt
    · simpa [Set.inter_comm] using (luzinSeqAux_invariant α).1.2 β hgt

/-- A canonical Luzin sequence $\omega_1 \to \mathcal{P}(\mathbb{N})$ constructed in Lean with
standard axioms. -/
noncomputable def luzinSeq : TopologicalSpace.FirstUncountableOrdinal → Set ℕ :=
  exists_isLuzinSeq.choose

/-- `luzinSeq` is a Luzin sequence. -/
theorem isLuzinSeq_luzinSeq : IsLuzinSeq luzinSeq :=
  exists_isLuzinSeq.choose_spec

/-- The canonical Luzin almost disjoint family on $\mathbb{N}$, defined as `Set.range luzinSeq`. -/
noncomputable def luzinFamily : Set (Set ℕ) :=
  Set.range luzinSeq

/-- Definitional unfolding of `luzinFamily`. -/
lemma luzinFamily_def : luzinFamily = Set.range luzinSeq := by rfl

@[simp, grind =]
theorem mem_luzinFamily {A : Set ℕ} :
    A ∈ luzinFamily ↔ ∃ α : TopologicalSpace.FirstUncountableOrdinal, luzinSeq α = A := Iff.rfl

/-- `luzinFamily` is a Luzin almost disjoint family on $\mathbb{N}$. -/
theorem isLuzinFamily_luzinFamily : IsLuzinFamily luzinFamily :=
  isLuzinSeq_luzinSeq.isLuzinFamily_range

/-- The canonical Luzin family `luzinFamily` has cardinality $\aleph_1$. -/
theorem cardinal_mk_luzinFamily : #luzinFamily = Cardinal.aleph 1 :=
  isLuzinFamily_luzinFamily.cardinal_mk_eq_aleph_one

/-- Under standard Lean axioms, there exists a Luzin almost disjoint family on $\mathbb{N}$. -/
theorem exists_isLuzinFamily : ∃ 𝒜 : Set (Set ℕ), IsLuzinFamily 𝒜 :=
  ⟨luzinFamily, isLuzinFamily_luzinFamily⟩

/-- Sharpness witness: there exists an infinite almost disjoint family on $\mathbb{N}$ that is not a
Luzin family. -/
theorem exists_infinite_isAlmostDisjointFamily_not_isLuzinFamily :
    ∃ 𝒜 : Set (Set ℕ), IsAlmostDisjointFamily 𝒜 ∧ 𝒜.Infinite ∧ ¬ IsLuzinFamily 𝒜 := by
  let col : ℕ → Set ℕ := fun k ↦ Set.range (Nat.pair k)
  have hinj : Injective col := fun k₁ k₂ h ↦ by
    by_contra hne
    have h0 : Nat.pair k₁ 0 ∈ col k₁ ∩ col k₂ := ⟨⟨0, rfl⟩, h ▸ ⟨0, rfl⟩⟩
    rw [disjoint_range_natPair hne] at h0
    exact h0
  refine ⟨Set.range col, isAlmostDisjointFamily_iff _ |>.mpr ⟨?_, ?_⟩,
    Set.infinite_range_of_injective hinj,
    not_isLuzinFamily_of_countable (Set.countable_range col)⟩
  · rintro _ ⟨k, rfl⟩; exact infinite_range_natPair k
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    rw [disjoint_range_natPair (fun h ↦ hne (congr_arg col h))]
    exact Set.finite_empty

end LuzinFamilies

end Topology

/-! ### Clopen and cofinality-preserving separation on `FirstUncountableOrdinal` -/

namespace TopologicalSpace

section FirstUncountableOrdinal

private lemma zero_lt_ord_aleph_one :
    (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph]
  exact Ordinal.omega_pos 1

private lemma succ_lt_ord_aleph_one {o : Ordinal.{0}}
    (ho : o < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Order.succ o < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ho

/-- Every countable subset of `FirstUncountableOrdinal` is bounded above in
`FirstUncountableOrdinal`. -/
theorem bddAbove_of_countable_firstUncountableOrdinal {S : Set FirstUncountableOrdinal}
    (hS : S.Countable) : BddAbove S := by
  obtain ⟨β, hβ_lt, hβ⟩ := hS.exists_lt_omega_one_forall_lt (r := Subtype.val)
    (fun x _ ↦ by simpa [Cardinal.ord_aleph] using x.property)
  exact ⟨⟨β, by rwa [Cardinal.ord_aleph]⟩, fun x hx ↦ (hβ x hx).le⟩

/-- A subset of `FirstUncountableOrdinal` is countable if and only if it is bounded above. -/
theorem countable_iff_bddAbove_firstUncountableOrdinal {S : Set FirstUncountableOrdinal} :
    S.Countable ↔ BddAbove S := by
  refine ⟨bddAbove_of_countable_firstUncountableOrdinal, fun ⟨b, hb⟩ ↦ ?_⟩
  have hb' : Order.succ b.val < ω₁ := by
    simpa [Cardinal.ord_aleph] using succ_lt_ord_aleph_one b.property
  refine ((Cardinal.countable_Iio_of_lt_omega_one hb').preimage Subtype.val_injective).mono ?_
  intro x hx
  exact Set.mem_preimage.mpr (Set.mem_Iio.mpr (Order.lt_succ_of_le (hb hx)))

/-- Any two closed subsets of `FirstUncountableOrdinal` that are unbounded above intersect
nontrivially (`¬ Disjoint A B`). -/
theorem not_disjoint_of_isClosed_not_bddAbove_firstUncountableOrdinal
    {A B : Set FirstUncountableOrdinal} (hA : IsClosed A) (hB : IsClosed B)
    (hAb : ¬ BddAbove A) (hBb : ¬ BddAbove B) : ¬ Disjoint A B := by
  intro hAB
  have hexA : ∀ x : FirstUncountableOrdinal, ∃ a ∈ A, x < a := fun x ↦ by
    by_contra h
    push Not at h
    exact hAb ⟨x, h⟩
  have hexB : ∀ x : FirstUncountableOrdinal, ∃ b ∈ B, x < b := fun x ↦ by
    by_contra h
    push Not at h
    exact hBb ⟨x, h⟩
  choose nextA hnextA_mem hnextA_gt using hexA
  choose nextB hnextB_mem hnextB_gt using hexB
  let x₀ : FirstUncountableOrdinal := ⟨0, zero_lt_ord_aleph_one⟩
  let p : ℕ → FirstUncountableOrdinal × FirstUncountableOrdinal :=
    Nat.rec (nextA x₀, nextB (nextA x₀)) fun _ ih ↦
      let a' := nextA ih.2
      (a', nextB a')
  have hpA : ∀ n, (p n).1 ∈ A := by rintro (_ | n) <;> exact hnextA_mem _
  have hpB : ∀ n, (p n).2 ∈ B := by rintro (_ | n) <;> exact hnextB_mem _
  have hp_lt₁ : ∀ n, (p n).1 < (p n).2 := by rintro (_ | n) <;> exact hnextB_gt _
  have hp_lt₂ : ∀ n, (p n).2 < (p (n + 1)).1 := fun _ ↦ hnextA_gt _
  let SA : Set FirstUncountableOrdinal := Set.range (fun n ↦ (p n).1)
  let SB : Set FirstUncountableOrdinal := Set.range (fun n ↦ (p n).2)
  have hub_eq : upperBounds SA = upperBounds SB := by
    ext z
    simp only [mem_upperBounds, SA, SB, Set.forall_mem_range]
    exact ⟨fun h n ↦ (hp_lt₂ n).le.trans (h (n + 1)), fun h n ↦ (hp_lt₁ n).le.trans (h n)⟩
  have hSA_bdd : BddAbove SA :=
    bddAbove_of_countable_firstUncountableOrdinal (Set.countable_range _)
  let γ : FirstUncountableOrdinal := WellFounded.min wellFounded_lt (upperBounds SA) hSA_bdd
  have hγ_mem : γ ∈ upperBounds SA := WellFounded.min_mem wellFounded_lt (upperBounds SA) hSA_bdd
  have hγ_le : ∀ z ∈ upperBounds SA, γ ≤ z := fun z hz ↦
    not_lt.mp (wellFounded_lt.not_lt_min (upperBounds SA) hz)
  have hLUB_A : IsLUB SA γ := ⟨hγ_mem, hγ_le⟩
  have hLUB_B : IsLUB SB γ := ⟨hub_eq ▸ hγ_mem, fun z hz ↦ hγ_le z (hub_eq.symm ▸ hz)⟩
  have hγA : γ ∈ A :=
    hA.closure_eq ▸ closure_mono (Set.range_subset_iff.mpr hpA)
      (hLUB_A.mem_closure (Set.range_nonempty _))
  have hγB : γ ∈ B :=
    hB.closure_eq ▸ closure_mono (Set.range_subset_iff.mpr hpB)
      (hLUB_B.mem_closure (Set.range_nonempty _))
  exact Set.disjoint_left.mp hAB hγA hγB

/-- Every closed initial segment `Set.Iic γ` in `FirstUncountableOrdinal` is clopen. -/
theorem isClopen_Iic_firstUncountableOrdinal (γ : FirstUncountableOrdinal) :
    IsClopen (Set.Iic γ) := by
  refine ⟨isClosed_Iic, ?_⟩
  let γ' : FirstUncountableOrdinal := ⟨Order.succ γ.val, succ_lt_ord_aleph_one γ.property⟩
  have heq : Set.Iic γ = Set.Iio γ' := by
    ext x
    rw [Set.mem_Iic, Set.mem_Iio, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
    exact (Order.lt_succ_iff (a := x.val) (b := γ.val)).symm
  rw [heq]
  exact isOpen_Iio

/-- Every closed initial segment `Set.Iic γ` in `FirstUncountableOrdinal` is compact. -/
theorem isCompact_Iic_firstUncountableOrdinal (γ : FirstUncountableOrdinal) :
    IsCompact (Set.Iic γ) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have heq : Subtype.val '' (Set.Iic γ) = Set.Icc (0 : Ordinal.{0}) γ.val := by
    ext o
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc]
    refine ⟨?_, fun ⟨_, hle⟩ ↦ ⟨⟨o, lt_of_le_of_lt hle γ.property⟩, hle, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨zero_le, hx⟩
  rw [heq]
  exact isCompact_Icc

/-- The space `FirstUncountableOrdinal` of countable ordinals is zero-dimensional. -/
theorem zeroDimensionalSpace_firstUncountableOrdinal :
    ZeroDimensionalSpace FirstUncountableOrdinal := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_,
    fun ⟨_, ⟨hVc, hxV⟩, hVU⟩ ↦ Filter.mem_of_superset (hVc.isOpen.mem_nhds hxV) hVU⟩
  let x₀ : FirstUncountableOrdinal := ⟨0, zero_lt_ord_aleph_one⟩
  by_cases hx0 : x = x₀
  · subst hx0
    have hsing : Set.Iic x₀ = {x₀} := by
      ext y
      simp only [Set.mem_Iic, Set.mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun h ↦ le_antisymm h zero_le, fun h ↦ h.le⟩
    exact ⟨Set.Iic x₀, ⟨isClopen_Iic_firstUncountableOrdinal x₀, Set.mem_Iic.mpr le_rfl⟩,
      hsing ▸ Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩
  · have hpos : x₀ < x := lt_of_le_of_ne (Subtype.coe_le_coe.mp zero_le) (Ne.symm hx0)
    let x' : FirstUncountableOrdinal := ⟨Order.succ x.val, succ_lt_ord_aleph_one x.property⟩
    have hlt_succ : x < x' := Subtype.coe_lt_coe.mp (Order.lt_succ x.val)
    obtain ⟨l, u, ⟨hlx, hxu⟩, hluU⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨x₀, hpos⟩ ⟨x', hlt_succ⟩).mp hU
    refine ⟨(Set.Iic l)ᶜ ∩ Set.Iic x,
      ⟨(isClopen_Iic_firstUncountableOrdinal l).compl.inter
        (isClopen_Iic_firstUncountableOrdinal x),
        ⟨fun hxl ↦ not_le.mpr hlx (Set.mem_Iic.mp hxl), Set.mem_Iic.mpr le_rfl⟩⟩,
      fun y ⟨hyl, hyx⟩ ↦
        hluU ⟨not_le.mp fun hy_le ↦ hyl (Set.mem_Iic.mpr hy_le),
          lt_of_le_of_lt (Set.mem_Iic.mp hyx) hxu⟩⟩

private lemma exists_isClopen_of_isCompact_disjoint_isClosed_firstUncountableOrdinal
    {K C : Set FirstUncountableOrdinal} (hK : IsCompact K) (hC : IsClosed C)
    (hKC : Disjoint K C) :
    ∃ U : Set FirstUncountableOrdinal, IsClopen U ∧ K ⊆ U ∧ Disjoint U C := by
  have := zeroDimensionalSpace_firstUncountableOrdinal
  have hsub : K ⊆ Cᶜ := Set.disjoint_left.mp hKC
  choose V hVc hxV hVC using fun x : K ↦
    exists_isClopen_mem_of_isOpen hC.isOpen_compl (hsub x.property)
  have hcov : K ⊆ ⋃ x : K, V x := fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V (fun x ↦ (hVc x).isOpen) hcov
  refine ⟨⋃ x ∈ t, V x, t.finite_toSet.isClopen_biUnion (fun x _ ↦ hVc x), ht,
    Set.disjoint_left.mpr fun y hyU hyC ↦ ?_⟩
  obtain ⟨x, _, hyVx⟩ := Set.mem_iUnion₂.mp hyU
  exact hVC x hyVx hyC

private lemma clopen_sep_of_bddAbove_not_bddAbove_firstUncountableOrdinal
    {A B : Set FirstUncountableOrdinal} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hAb : BddAbove A) (hBb : ¬ BddAbove B) :
    ∃ A' B' : Set FirstUncountableOrdinal,
      IsClopen A' ∧ IsClopen B' ∧ Disjoint A' B' ∧ A ⊆ A' ∧ B ⊆ B' ∧
        (BddAbove A' ↔ BddAbove A) ∧ (BddAbove B' ↔ BddAbove B) := by
  obtain ⟨α, hα⟩ := hAb
  have hAK : IsCompact A := (isCompact_Iic_firstUncountableOrdinal α).of_isClosed_subset hA hα
  obtain ⟨U, hUc, hAU, hUB⟩ :=
    exists_isClopen_of_isCompact_disjoint_isClosed_firstUncountableOrdinal hAK hB hAB
  let A' : Set FirstUncountableOrdinal := U ∩ Set.Iic α
  have hA'c : IsClopen A' := hUc.inter (isClopen_Iic_firstUncountableOrdinal α)
  have hAA' : A ⊆ A' := Set.subset_inter hAU hα
  have hBA'c : B ⊆ A'ᶜ := fun y hyB hyA' ↦ Set.disjoint_left.mp hUB hyA'.1 hyB
  refine ⟨A', A'ᶜ, hA'c, hA'c.compl, disjoint_compl_right, hAA', hBA'c,
    ⟨fun _ ↦ ⟨α, hα⟩, fun _ ↦ ⟨α, Set.inter_subset_right⟩⟩,
    ⟨fun h ↦ (hBb (h.mono hBA'c)).elim, fun h ↦ (hBb h).elim⟩⟩

/-- Disjoint closed subsets $A, B \subseteq \omega_1$ of `FirstUncountableOrdinal` can be separated
by disjoint clopen supersets $A' \supseteq A$ and $B' \supseteq B$ preserving boundedness above (and
hence cofinality) of both sets. -/
theorem exists_clopen_disjoint_superset_bddAbove_iff_firstUncountableOrdinal
    {A B : Set FirstUncountableOrdinal} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) :
    ∃ A' B' : Set FirstUncountableOrdinal,
      IsClopen A' ∧ IsClopen B' ∧ Disjoint A' B' ∧ A ⊆ A' ∧ B ⊆ B' ∧
        (BddAbove A' ↔ BddAbove A) ∧ (BddAbove B' ↔ BddAbove B) := by
  by_cases hAb : BddAbove A
  · by_cases hBb : BddAbove B
    · obtain ⟨α, hα⟩ := hAb
      obtain ⟨β, hβ⟩ := hBb
      have hAK : IsCompact A := (isCompact_Iic_firstUncountableOrdinal α).of_isClosed_subset hA hα
      obtain ⟨U, hUc, hAU, hUB⟩ :=
        exists_isClopen_of_isCompact_disjoint_isClosed_firstUncountableOrdinal hAK hB hAB
      let A' : Set FirstUncountableOrdinal := U ∩ Set.Iic α
      have hA'c : IsClopen A' := hUc.inter (isClopen_Iic_firstUncountableOrdinal α)
      let B' : Set FirstUncountableOrdinal := Set.Iic β ∩ A'ᶜ
      have hB'c : IsClopen B' := (isClopen_Iic_firstUncountableOrdinal β).inter hA'c.compl
      refine ⟨A', B', hA'c, hB'c, disjoint_compl_right.mono_right Set.inter_subset_right,
        Set.subset_inter hAU hα,
        fun y hyB ↦ ⟨hβ hyB, fun hyA' ↦ Set.disjoint_left.mp hUB hyA'.1 hyB⟩,
        ⟨fun _ ↦ ⟨α, hα⟩, fun _ ↦ ⟨α, Set.inter_subset_right⟩⟩,
        ⟨fun _ ↦ ⟨β, hβ⟩, fun _ ↦ ⟨β, Set.inter_subset_left⟩⟩⟩
    · exact clopen_sep_of_bddAbove_not_bddAbove_firstUncountableOrdinal hA hB hAB hAb hBb
  · have hBb : BddAbove B := by
      by_contra hBb
      exact not_disjoint_of_isClosed_not_bddAbove_firstUncountableOrdinal hA hB hAb hBb hAB
    obtain ⟨B', A', hB'c, hA'c, hdisj, hBB', hAA', hB'iff, hA'iff⟩ :=
      clopen_sep_of_bddAbove_not_bddAbove_firstUncountableOrdinal hB hA hAB.symm hBb hAb
    exact ⟨A', B', hA'c, hB'c, hdisj.symm, hAA', hBB', hA'iff, hB'iff⟩

end FirstUncountableOrdinal

end TopologicalSpace

end

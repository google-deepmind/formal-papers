module

public import PaperLib.GroupTheory.Subgroup.NormalSubgroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Atoms.Finite
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Minimal Normal Subgroups, Chief Factors, and Principal Series Characterizations

This module develops minimal normal subgroups, chief steps (`PaperLib.NormalSubgroup.IsChiefStep`),
and chief series (`PaperLib.NormalSubgroup.IsChiefSeries`) in the modular lattice
`PaperLib.NormalSubgroup G` of normal subgroups of a group $G$. It establishes the quotient lattice
correspondence, existence of chief series in finite groups, characterizations of nilpotent and
solvable groups via centrality and commutativity of chief factors, and concrete separation witnesses
on $\mathrm{Sym}(3)$, $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, and $A_5$.

## Main declarations

- `PaperLib.Subgroup.IsMinimalNormal`, `PaperLib.NormalSubgroup.isAtom_iff`,
  `PaperLib.NormalSubgroup.IsChiefStep`, `PaperLib.NormalSubgroup.IsChiefSeries`: minimal normal
  subgroups (atoms of `PaperLib.NormalSubgroup G`), chief covering steps $M \lessdot N$ in
  `PaperLib.NormalSubgroup G`, and chief series from $\bot$ to $\top$.
- `PaperLib.NormalSubgroup.quotientOrderIso`,
  `PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map`,
  `PaperLib.NormalSubgroup.isCoatom_iff_isSimpleGroup_quotient`,
  `PaperLib.NormalSubgroup.exists_isChiefSeries`: fourth isomorphism order equivalence
  `PaperLib.NormalSubgroup (G ⧸ M.toSubgroup) ≃o Set.Ici M`, reduction of chief steps to minimal
  normal subgroups in $G/M$, characterization of coatoms via simple quotients, and existence of
  chief series in finite groups.
- `PaperLib.Subgroup.IsMinimalNormal.le_center_of_isNilpotent`,
  `PaperLib.NormalSubgroup.commutator_top_le_of_isChiefStep_of_isNilpotent`,
  `PaperLib.NormalSubgroup.isNilpotent_of_central_relSeries`,
  `PaperLib.NormalSubgroup.isNilpotent_iff_forall_isChiefStep`: centrality of minimal normal
  subgroups and chief factors in nilpotent groups, converse from central normal chains, and the
  finite-group equivalence.
- `PaperLib.Subgroup.IsMinimalNormal.commutator_eq_bot_of_isSolvable`,
  `PaperLib.NormalSubgroup.commutator_le_of_isChiefStep_of_isSolvable`,
  `PaperLib.NormalSubgroup.isSolvable_of_commutator_relSeries`,
  `PaperLib.NormalSubgroup.isSolvable_iff_forall_isChiefStep`: commutativity of minimal normal
  subgroups and chief factors in solvable groups, converse from abelian-step normal chains, and the
  finite-group equivalence.
- `PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three`,
  `PaperLib.Subgroup.not_isMinimalNormal_zpowers_swap_fin_three`,
  `PaperLib.NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three`,
  `PaperLib.NormalSubgroup.isChiefStep_alternatingGroup_fin_three_top`,
  `PaperLib.NormalSubgroup.chiefSeriesPermFinThree`,
  `PaperLib.NormalSubgroup.isChiefSeries_chiefSeriesPermFinThree`,
  `PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_three`,
  `PaperLib.Subgroup.not_isMinimalNormal_top_multiplicative_zmod_four`,
  `PaperLib.NormalSubgroup.isChiefStep_bot_top_alternatingGroup_fin_five`,
  `PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_five`:
  explicit length-$2$ chief series $\bot \lessdot A_3 \lessdot \top$ of $\mathrm{Sym}(3)$ and
  nontrivial separation witnesses in $\mathrm{Sym}(3)$,
  $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, and $A_5$.

## References

- N. Bourbaki, *Algebra I, Chapters 1–3*, Springer-Verlag, Berlin, 1998.
- D. Gorenstein, *Finite Groups*, American Mathematical Society, 2007.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag, New York, 1982.
-/

public section

open scoped commutatorElement

namespace PaperLib

section MinimalNormalAndChiefDefs

variable {G : Type*} [Group G]

/-- A subgroup $N \le G$ is a *minimal normal subgroup* of $G$ if $N$ is normal, nontrivial
($N \ne \bot$), and admits no normal subgroup of $G$ strictly between $\bot$ and $N$. -/
@[expose]
def Subgroup.IsMinimalNormal (N : _root_.Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : _root_.Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

/-- Explicit equational unfolding of `Subgroup.IsMinimalNormal`. -/
theorem Subgroup.isMinimalNormal_def (N : _root_.Subgroup G) :
    Subgroup.IsMinimalNormal N ↔
      N.Normal ∧ N ≠ ⊥ ∧ ∀ K : _root_.Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N :=
  Iff.rfl

/-- Every minimal normal subgroup is normal in the ambient group $G$. -/
theorem Subgroup.IsMinimalNormal.normal {N : _root_.Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    N.Normal :=
  hN.1

/-- Every minimal normal subgroup is nontrivial ($N \ne \bot$). -/
theorem Subgroup.IsMinimalNormal.ne_bot {N : _root_.Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    N ≠ ⊥ :=
  hN.2.1

/-- Any normal subgroup of $G$ contained in a minimal normal subgroup $N$ equals $\bot$ or $N$. -/
theorem Subgroup.IsMinimalNormal.eq_bot_or_eq_self {N K : _root_.Subgroup G}
    (hN : Subgroup.IsMinimalNormal N) (hK : K.Normal) (hKN : K ≤ N) :
    K = ⊥ ∨ K = N :=
  hN.2.2 K hK hKN

namespace NormalSubgroup

/-- Atoms of the lattice `NormalSubgroup G` are precisely the minimal normal subgroups of $G$. -/
@[simp, grind =]
theorem isAtom_iff (N : NormalSubgroup G) :
    IsAtom N ↔ Subgroup.IsMinimalNormal N.toSubgroup := by
  rw [IsAtom, Subgroup.isMinimalNormal_def]
  refine ⟨fun ⟨hne, hmin⟩ ↦ ⟨N.isNormal', ?_, fun K hK hKN ↦ ?_⟩,
    fun ⟨_, hne, hmin⟩ ↦ ⟨?_, fun K hKN ↦ ?_⟩⟩
  · intro hbot
    exact hne (toSubgroup_injective hbot)
  · rcases eq_or_lt_of_le hKN with rfl | hlt
    · exact Or.inr rfl
    · have hKbot : (⟨K, hK⟩ : NormalSubgroup G) = ⊥ := hmin ⟨K, hK⟩ hlt
      exact Or.inl (congrArg toSubgroup hKbot)
  · intro hbot
    exact hne (congrArg toSubgroup hbot)
  · rcases hmin K.toSubgroup K.isNormal' hKN.le with hbot | heq
    · exact toSubgroup_injective hbot
    · exact (hKN.ne (toSubgroup_injective heq)).elim

/-- A pair $(M, N)$ of normal subgroups of $G$ is a *chief step* if $N$ covers $M$ in the lattice
`NormalSubgroup G` ($M \lessdot N$). -/
@[expose]
def IsChiefStep (M N : NormalSubgroup G) : Prop :=
  M ⋖ N

/-- Explicit equational unfolding of `NormalSubgroup.IsChiefStep`. -/
theorem isChiefStep_def (M N : NormalSubgroup G) :
    IsChiefStep M N = (M ⋖ N) :=
  rfl

/-- `NormalSubgroup.IsChiefStep M N` holds if and only if $N$ covers $M$ in `NormalSubgroup G`. -/
@[simp, grind =]
theorem isChiefStep_iff {M N : NormalSubgroup G} :
    IsChiefStep M N ↔ M ⋖ N :=
  Iff.rfl

/-- Every chief step $M \lessdot N$ satisfies the strict inclusion $M < N$. -/
theorem IsChiefStep.lt {M N : NormalSubgroup G} (h : IsChiefStep M N) : M < N :=
  h.1

/-- Every chief step $M \lessdot N$ satisfies $M \le N$. -/
theorem IsChiefStep.le {M N : NormalSubgroup G} (h : IsChiefStep M N) : M ≤ N :=
  h.1.le

/-- A composition series in `NormalSubgroup G` is a *chief series* of $G$ if it starts at $\bot$
and ends at $\top$. -/
@[expose]
def IsChiefSeries (s : CompositionSeries (NormalSubgroup G)) : Prop :=
  s.head = ⊥ ∧ s.last = ⊤

/-- Explicit equational unfolding of `NormalSubgroup.IsChiefSeries`. -/
theorem isChiefSeries_def (s : CompositionSeries (NormalSubgroup G)) :
    IsChiefSeries s = (s.head = ⊥ ∧ s.last = ⊤) :=
  rfl

/-- `NormalSubgroup.IsChiefSeries s` holds if and only if `s.head = ⊥` and `s.last = ⊤`. -/
@[grind =]
theorem isChiefSeries_iff {s : CompositionSeries (NormalSubgroup G)} :
    IsChiefSeries s ↔ s.head = ⊥ ∧ s.last = ⊤ :=
  Iff.rfl

end NormalSubgroup

end MinimalNormalAndChiefDefs

namespace NormalSubgroup

section QuotientCorrespondence

variable {G : Type*} [Group G]

/-- Fourth isomorphism (correspondence) theorem for normal subgroups: normal subgroups of the
quotient $G / M$ correspond order-isomorphically to normal subgroups of $G$ containing $M$. -/
@[expose]
def quotientOrderIso (M : NormalSubgroup G) :
    NormalSubgroup (G ⧸ M.toSubgroup) ≃o Set.Ici M where
  toFun K := ⟨K.comap (QuotientGroup.mk' M.toSubgroup),
    QuotientGroup.le_comap_mk' M.toSubgroup K.toSubgroup⟩
  invFun N := N.val.mapOfSurjective (QuotientGroup.mk'_surjective M.toSubgroup)
  left_inv K := toSubgroup_injective <|
    _root_.Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M.toSubgroup) _
  right_inv := fun ⟨N, hMN⟩ ↦ Subtype.ext <| toSubgroup_injective <| by
    change _root_.Subgroup.comap (QuotientGroup.mk' M.toSubgroup)
      (_root_.Subgroup.map (QuotientGroup.mk' M.toSubgroup) N.toSubgroup) = N.toSubgroup
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hMN]
  map_rel_iff' :=
    _root_.Subgroup.comap_le_comap_of_surjective (QuotientGroup.mk'_surjective M.toSubgroup)

/-- The underlying normal subgroup of `NormalSubgroup.quotientOrderIso M K` is the preimage of `K`
along `QuotientGroup.mk' M.toSubgroup`. -/
@[simp]
theorem quotientOrderIso_apply_coe (M : NormalSubgroup G)
    (K : NormalSubgroup (G ⧸ M.toSubgroup)) :
    (quotientOrderIso M K : NormalSubgroup G) = K.comap (QuotientGroup.mk' M.toSubgroup) :=
  rfl

/-- Applying `(NormalSubgroup.quotientOrderIso M).symm` takes a normal subgroup containing `M` to
its direct image under `QuotientGroup.mk' M.toSubgroup`. -/
@[simp]
theorem quotientOrderIso_symm_apply (M : NormalSubgroup G) (N : Set.Ici M) :
    (quotientOrderIso M).symm N =
      N.val.mapOfSurjective (QuotientGroup.mk'_surjective M.toSubgroup) :=
  rfl

/-- For normal subgroups $M \le N$ of $G$, $(M, N)$ is a chief step in `NormalSubgroup G` if and
only if $N / M$ is a minimal normal subgroup of $G / M$. -/
theorem isChiefStep_iff_isMinimalNormal_map {M N : NormalSubgroup G} (hMN : M ≤ N) :
    IsChiefStep M N ↔
      Subgroup.IsMinimalNormal (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) := by
  rw [isChiefStep_iff, covBy_iff_atom_Ici hMN,
    ← (quotientOrderIso M).symm.isAtom_iff, isAtom_iff]
  rfl

/-- A normal subgroup $M \trianglelefteq G$ is a coatom in `NormalSubgroup G` if and only if the
quotient group $G / M$ is simple. -/
theorem isCoatom_iff_isSimpleGroup_quotient (M : NormalSubgroup G) :
    IsCoatom M ↔ IsSimpleGroup (G ⧸ M.toSubgroup) := by
  rw [← Set.isSimpleOrder_Ici_iff_isCoatom,
    ← (quotientOrderIso M).isSimpleOrder_iff, isSimpleGroup_iff, isSimpleOrder_iff]
  refine ⟨fun ⟨hnt, hsimple⟩ ↦ ?_, fun ⟨hnt, hsimple⟩ ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := hnt.exists_pair_ne
    have hqnt : Nontrivial (G ⧸ M.toSubgroup) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hAB (Subsingleton.elim A B)
    refine ⟨hqnt, fun H hH ↦ ?_⟩
    rcases hsimple ⟨H, hH⟩ with hbot | htop
    · exact Or.inl (congrArg toSubgroup hbot)
    · exact Or.inr (congrArg toSubgroup htop)
  · refine ⟨inferInstance, fun K ↦ ?_⟩
    rcases @hsimple K.toSubgroup K.isNormal' with hbot | htop
    · exact Or.inl (toSubgroup_injective hbot)
    · exact Or.inr (toSubgroup_injective htop)

variable (G) in
/-- Every finite group admits a chief series. -/
theorem exists_isChiefSeries [Finite G] :
    ∃ s : CompositionSeries (NormalSubgroup G), IsChiefSeries s := by
  by_cases hnt : Nontrivial G
  · let s₀ : LTSeries (NormalSubgroup G) :=
      { length := 1
        toFun := ![⊥, ⊤]
        step := fun i ↦ by
          fin_cases i
          exact bot_lt_top (α := NormalSubgroup G) }
    obtain ⟨t, _, _, hhead, hlast⟩ :=
      s₀.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
    exact ⟨t, hhead, hlast⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨RelSeries.singleton _ ⊥, rfl, ?_⟩
    exact Subsingleton.elim ⊥ ⊤

end QuotientCorrespondence

end NormalSubgroup

section NilpotentChiefFactors

variable {G : Type*} [Group G]

/-- In a nilpotent group $G$, every minimal normal subgroup lies in the center $Z(G)$. -/
theorem Subgroup.IsMinimalNormal.le_center_of_isNilpotent [Group.IsNilpotent G]
    {N : _root_.Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    N ≤ _root_.Subgroup.center G := by
  have hnorm : N.Normal := hN.normal
  have hne : N ⊓ _root_.Subgroup.center G ≠ ⊥ :=
    Group.IsNilpotent.inf_center_ne_bot_of_normal hN.ne_bot
  rcases hN.eq_bot_or_eq_self (_root_.Subgroup.normal_inf_normal N (_root_.Subgroup.center G))
      inf_le_left
    with hbot | heq
  · exact (hne hbot).elim
  · rw [← heq]
    exact inf_le_right

/-- Every minimal normal subgroup of a nilpotent group is commutative. -/
theorem Subgroup.IsMinimalNormal.isMulCommutative_of_isNilpotent [Group.IsNilpotent G]
    {N : _root_.Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    IsMulCommutative N := by
  rw [← _root_.Subgroup.commutator_self_eq_bot_iff, eq_bot_iff]
  calc
    ⁅N, N⁆ ≤ ⁅N, ⊤⁆ := _root_.Subgroup.commutator_mono_right le_top
    _ = ⊥ :=
      _root_.Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hN.le_center_of_isNilpotent

namespace NormalSubgroup

/-- In a nilpotent group $G$, every chief step $M \lessdot N$ is central: $[N, G] \le M$. -/
theorem commutator_top_le_of_isChiefStep_of_isNilpotent [Group.IsNilpotent G]
    {M N : NormalSubgroup G} (h : IsChiefStep M N) :
    ⁅N.toSubgroup, (⊤ : _root_.Subgroup G)⁆ ≤ M.toSubgroup := by
  have hmin : Subgroup.IsMinimalNormal (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) :=
    (isChiefStep_iff_isMinimalNormal_map h.le).mp h
  have hcent : N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup) ≤
      _root_.Subgroup.center (G ⧸ M.toSubgroup) :=
    hmin.le_center_of_isNilpotent
  rw [← _root_.Subgroup.commutator_top_right_eq_bot_iff_le_center,
    ← _root_.Subgroup.map_top_of_surjective (QuotientGroup.mk' M.toSubgroup)
      (QuotientGroup.mk'_surjective M.toSubgroup),
    ← TauCeti.commutator_le_iff_map_mk'_eq_bot] at hcent
  exact hcent

/-- In a nilpotent group $G$, the chief factor $N / M$ of any chief step $M \lessdot N$ is
commutative. -/
theorem isMulCommutative_quotient_of_isChiefStep_of_isNilpotent [Group.IsNilpotent G]
    {M N : NormalSubgroup G} (h : IsChiefStep M N) :
    IsMulCommutative (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) := by
  rw [_root_.Subgroup.Normal.quotient_commutative_iff_commutator_le,
    ← _root_.Subgroup.map_subtype_le_map_subtype, _root_.Subgroup.map_subtype_commutator,
    _root_.Subgroup.subgroupOf_map_subtype]
  refine le_inf ?_ N.toSubgroup.commutator_le_self
  exact (_root_.Subgroup.commutator_mono_right le_top).trans
    (commutator_top_le_of_isChiefStep_of_isNilpotent h)

/-- If $G$ admits a finite chain of normal subgroups from $\bot$ to $\top$ with central steps
$[s_{i+1}, G] \le s_i$, then $G$ is nilpotent. -/
theorem isNilpotent_of_central_relSeries
    (s : RelSeries {(M, N) : NormalSubgroup G × NormalSubgroup G | M ≤ N})
    (hhead : s.head = ⊥) (hlast : s.last = ⊤)
    (hcent : ∀ i : Fin s.length,
      ⁅(s i.succ).toSubgroup, (⊤ : _root_.Subgroup G)⁆ ≤ (s i.castSucc).toSubgroup) :
    Group.IsNilpotent G := by
  let H : ℕ → _root_.Subgroup G := fun n ↦
    if h : n < s.length + 1 then (s ⟨n, h⟩).toSubgroup else ⊤
  rw [_root_.Subgroup.nilpotent_iff_finite_ascending_central_series]
  refine ⟨s.length, H, ⟨?_, ?_⟩, ?_⟩
  · change (if h : 0 < s.length + 1 then (s ⟨0, h⟩).toSubgroup else ⊤) = ⊥
    rw [dite_eq_left (Nat.succ_pos _)]
    exact congrArg toSubgroup hhead
  · intro x n hx g
    dsimp only [H] at hx ⊢
    by_cases hn : n < s.length
    · have hn1 : n + 1 < s.length + 1 := Nat.succ_lt_succ hn
      have hn0 : n < s.length + 1 := Nat.lt_succ_of_lt hn
      rw [dite_eq_left hn1] at hx
      rw [dite_eq_left hn0]
      exact hcent ⟨n, hn⟩
        (_root_.Subgroup.commutator_mem_commutator hx (_root_.Subgroup.mem_top g))
    · by_cases hn0 : n < s.length + 1
      · have hneq : n = s.length := by omega
        rw [dite_eq_left hn0]
        have htop : (s ⟨n, hn0⟩).toSubgroup = ⊤ := by
          have hfin : (⟨n, hn0⟩ : Fin (s.length + 1)) = Fin.last s.length := Fin.ext hneq
          rw [hfin]
          exact congrArg toSubgroup hlast
        rw [htop]
        exact _root_.Subgroup.mem_top _
      · rw [dite_eq_right hn0]
        exact _root_.Subgroup.mem_top _
  · change (if h : s.length < s.length + 1 then (s ⟨s.length, h⟩).toSubgroup else ⊤) = ⊤
    rw [dite_eq_left (Nat.lt_succ_self _)]
    exact congrArg toSubgroup hlast

/-- A finite group $G$ is nilpotent if and only if every chief step $M \lessdot N$ in
`NormalSubgroup G` is central ($[N, G] \le M$). -/
theorem isNilpotent_iff_forall_isChiefStep [Finite G] :
    Group.IsNilpotent G ↔
      ∀ M N : NormalSubgroup G, IsChiefStep M N →
        ⁅N.toSubgroup, (⊤ : _root_.Subgroup G)⁆ ≤ M.toSubgroup := by
  refine ⟨fun _ _ _ h ↦ commutator_top_le_of_isChiefStep_of_isNilpotent h, fun h ↦ ?_⟩
  obtain ⟨s, hhead, hlast⟩ := exists_isChiefSeries G
  exact isNilpotent_of_central_relSeries
    (s.ofLE fun p hp ↦ CovBy.le hp) hhead hlast
    fun i ↦ h _ _ (s.step i)

end NormalSubgroup

end NilpotentChiefFactors

section SolvableChiefFactors

variable {G : Type*} [Group G]

/-- Every minimal normal subgroup of a solvable group has trivial commutator subgroup. -/
theorem Subgroup.IsMinimalNormal.commutator_eq_bot_of_isSolvable [Group.IsSolvable G]
    {N : _root_.Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    ⁅N, N⁆ = ⊥ := by
  have hnorm : N.Normal := hN.normal
  have hlt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hN.ne_bot
  exact (hN.eq_bot_or_eq_self inferInstance hlt.le).resolve_right hlt.ne

/-- Every minimal normal subgroup of a solvable group is commutative. -/
theorem Subgroup.IsMinimalNormal.isMulCommutative_of_isSolvable [Group.IsSolvable G]
    {N : _root_.Subgroup G} (hN : Subgroup.IsMinimalNormal N) :
    IsMulCommutative N :=
  _root_.Subgroup.commutator_self_eq_bot_iff.mp hN.commutator_eq_bot_of_isSolvable

namespace NormalSubgroup

/-- In a solvable group $G$, every chief step $M \lessdot N$ has abelian chief factor:
$[N, N] \le M$. -/
theorem commutator_le_of_isChiefStep_of_isSolvable [Group.IsSolvable G]
    {M N : NormalSubgroup G} (h : IsChiefStep M N) :
    ⁅N.toSubgroup, N.toSubgroup⁆ ≤ M.toSubgroup := by
  have hmin : Subgroup.IsMinimalNormal (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) :=
    (isChiefStep_iff_isMinimalNormal_map h.le).mp h
  exact TauCeti.commutator_le_iff_map_mk'_eq_bot.mpr hmin.commutator_eq_bot_of_isSolvable

/-- In a solvable group $G$, the chief factor $N / M$ of any chief step $M \lessdot N$ is
commutative. -/
theorem isMulCommutative_quotient_of_isChiefStep_of_isSolvable [Group.IsSolvable G]
    {M N : NormalSubgroup G} (h : IsChiefStep M N) :
    IsMulCommutative (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) := by
  rw [_root_.Subgroup.Normal.quotient_commutative_iff_commutator_le,
    ← _root_.Subgroup.map_subtype_le_map_subtype, _root_.Subgroup.map_subtype_commutator,
    _root_.Subgroup.subgroupOf_map_subtype]
  exact le_inf (commutator_le_of_isChiefStep_of_isSolvable h) N.toSubgroup.commutator_le_self

/-- If $G$ admits a finite chain of normal subgroups from $\bot$ to $\top$ with abelian steps
$[s_{i+1}, s_{i+1}] \le s_i$, then $G$ is solvable. -/
theorem isSolvable_of_commutator_relSeries
    (s : RelSeries {(M, N) : NormalSubgroup G × NormalSubgroup G | M ≤ N})
    (hhead : s.head = ⊥) (hlast : s.last = ⊤)
    (hcomm : ∀ i : Fin s.length,
      ⁅(s i.succ).toSubgroup, (s i.succ).toSubgroup⁆ ≤ (s i.castSucc).toSubgroup) :
    Group.IsSolvable G := by
  suffices hbound : ∀ k : ℕ, (h : k ≤ s.length) →
      _root_.Subgroup.derivedSeries G k ≤ (s ⟨s.length - k, by omega⟩).toSubgroup by
    refine ⟨⟨s.length, le_bot_iff.mp ?_⟩⟩
    have h0 := hbound s.length le_rfl
    have hfin0 : (⟨s.length - s.length, by omega⟩ : Fin (s.length + 1)) = 0 :=
      Fin.ext (Nat.sub_self s.length)
    rw [hfin0, RelSeries.apply_zero, hhead, toSubgroup_bot] at h0
    exact h0
  intro k hk
  induction k with
  | zero =>
    have hfin : (⟨s.length - 0, by omega⟩ : Fin (s.length + 1)) = Fin.last s.length :=
      Fin.ext (Nat.sub_zero s.length)
    rw [_root_.Subgroup.derivedSeries_zero, hfin]
    exact (congrArg toSubgroup hlast).symm.le
  | succ k ih =>
    have hk_lt : k < s.length := Nat.lt_of_succ_le hk
    have ih' := ih hk_lt.le
    rw [_root_.Subgroup.derivedSeries_succ]
    refine (_root_.Subgroup.commutator_mono ih' ih').trans ?_
    let j : Fin s.length := ⟨s.length - (k + 1), by omega⟩
    have hj_succ : j.succ = ⟨s.length - k, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hj_cast : j.castSucc = ⟨s.length - (k + 1), by omega⟩ := rfl
    rw [← hj_succ, ← hj_cast]
    exact hcomm j

/-- A finite group $G$ is solvable if and only if every chief step $M \lessdot N$ in
`NormalSubgroup G` satisfies $[N, N] \le M$. -/
theorem isSolvable_iff_forall_isChiefStep [Finite G] :
    Group.IsSolvable G ↔
      ∀ M N : NormalSubgroup G, IsChiefStep M N →
        ⁅N.toSubgroup, N.toSubgroup⁆ ≤ M.toSubgroup := by
  refine ⟨fun _ _ _ h ↦ commutator_le_of_isChiefStep_of_isSolvable h, fun h ↦ ?_⟩
  obtain ⟨s, hhead, hlast⟩ := exists_isChiefSeries G
  exact isSolvable_of_commutator_relSeries
    (s.ofLE fun p hp ↦ CovBy.le hp) hhead hlast
    fun i ↦ h _ _ (s.step i)

end NormalSubgroup

end SolvableChiefFactors

section ConcreteWitnesses

/-- In the symmetric group $\mathrm{Sym}(3)$, the alternating subgroup $A_3$ is a minimal normal
subgroup. -/
theorem Subgroup.isMinimalNormal_alternatingGroup_fin_three :
    Subgroup.IsMinimalNormal (alternatingGroup (Fin 3)) := by
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]
    simp [Nat.factorial]
  refine ⟨inferInstance, ?_, fun K _ hKA ↦ ?_⟩
  · intro hbot
    have h1 : Nat.card (alternatingGroup (Fin 3)) = 1 :=
      (_root_.Subgroup.eq_bot_iff_card _).mp hbot
    omega
  · have hdvd : Nat.card K ∣ 3 := by
      have hd := _root_.Subgroup.card_dvd_of_le hKA
      rwa [hcardA3] at hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact Or.inl ((_root_.Subgroup.eq_bot_iff_card K).mpr h1)
    · right
      exact _root_.Subgroup.eq_of_le_of_card_ge hKA (by omega)

/-- In $\mathrm{Sym}(3)$, the subgroup generated by the transposition $(0\ 1)$ is not a minimal
normal subgroup (as it fails normality). -/
theorem Subgroup.not_isMinimalNormal_zpowers_swap_fin_three :
    ¬ Subgroup.IsMinimalNormal (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  intro hmin
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hmem : τ * σ * τ⁻¹ ∈ _root_.Subgroup.zpowers σ :=
    hmin.normal.conj_mem σ (_root_.Subgroup.mem_zpowers σ) τ
  have hsq : σ ^ (2 : ℕ) = 1 := by
    ext x
    fin_cases x <;> decide
  have hcases : ∀ x ∈ _root_.Subgroup.zpowers σ, x = 1 ∨ x = σ := by
    intro x hx
    obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hx
    have hk : k = 2 * (k / 2) + k % 2 := by omega
    rw [hk, zpow_add, zpow_mul]
    have hsqz : σ ^ (2 : ℤ) = 1 := by exact_mod_cast hsq
    rw [hsqz, one_zpow, one_mul]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0, zpow_zero]
      exact Or.inl rfl
    · rw [h1, zpow_one]
      exact Or.inr rfl
  rcases hcases _ hmem with h1 | h2
  · have eval0 : (τ * σ * τ⁻¹) 0 = (1 : Equiv.Perm (Fin 3)) 0 := Equiv.ext_iff.mp h1 0
    revert eval0
    decide
  · have eval0 : (τ * σ * τ⁻¹) 0 = σ 0 := Equiv.ext_iff.mp h2 0
    revert eval0
    decide

/-- In $\mathrm{Sym}(3)$, $\bot \lessdot A_3$ is a chief step in `NormalSubgroup (Perm (Fin 3))`. -/
theorem NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three :
    NormalSubgroup.IsChiefStep (⊥ : NormalSubgroup (Equiv.Perm (Fin 3)))
      (NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3))) := by
  rw [NormalSubgroup.isChiefStep_iff, bot_covBy_iff, NormalSubgroup.isAtom_iff,
    NormalSubgroup.toSubgroup_ofSubgroup]
  exact Subgroup.isMinimalNormal_alternatingGroup_fin_three

/-- In $\mathrm{Sym}(3)$, $A_3 \lessdot \top$ is a chief step in `NormalSubgroup (Perm (Fin 3))`. -/
theorem NormalSubgroup.isChiefStep_alternatingGroup_fin_three_top :
    NormalSubgroup.IsChiefStep
      (NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3)))
      (⊤ : NormalSubgroup (Equiv.Perm (Fin 3))) := by
  rw [NormalSubgroup.isChiefStep_iff, covBy_top_iff,
    NormalSubgroup.isCoatom_iff_isSimpleGroup_quotient]
  exact isSimpleGroup_of_prime_card (hp := ⟨Nat.prime_two⟩) alternatingGroup.index_eq_two

/-- In $\mathrm{Sym}(3)$, $(\bot, \top)$ is not a chief step because the normal subgroup $A_3$
lies strictly between $\bot$ and $\top$. -/
theorem NormalSubgroup.not_isChiefStep_bot_top_perm_fin_three :
    ¬ NormalSubgroup.IsChiefStep (⊥ : NormalSubgroup (Equiv.Perm (Fin 3))) ⊤ := by
  intro h
  have hbot : (⊥ : NormalSubgroup (Equiv.Perm (Fin 3))) <
      NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3)) :=
    NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three.lt
  have htop : NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3)) <
      (⊤ : NormalSubgroup (Equiv.Perm (Fin 3))) :=
    NormalSubgroup.isChiefStep_alternatingGroup_fin_three_top.lt
  exact h.2 hbot htop

/-- The explicit length-$2$ chief series $\bot \lessdot A_3 \lessdot \top$ of $\mathrm{Sym}(3)$
in `NormalSubgroup (Perm (Fin 3))`. -/
@[expose]
def NormalSubgroup.chiefSeriesPermFinThree :
    CompositionSeries (NormalSubgroup (Equiv.Perm (Fin 3))) where
  length := 2
  toFun := ![⊥, NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3)), ⊤]
  step i := by
    fin_cases i
    · exact NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three
    · exact NormalSubgroup.isChiefStep_alternatingGroup_fin_three_top

/-- Explicit equational unfolding of `NormalSubgroup.chiefSeriesPermFinThree`. -/
theorem NormalSubgroup.chiefSeriesPermFinThree_def :
    NormalSubgroup.chiefSeriesPermFinThree =
      { length := 2
        toFun := ![⊥, NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3)), ⊤]
        step := fun i ↦ by
          fin_cases i
          · exact NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three
          · exact NormalSubgroup.isChiefStep_alternatingGroup_fin_three_top } :=
  rfl

/-- The explicit chief series `NormalSubgroup.chiefSeriesPermFinThree` of $\mathrm{Sym}(3)$ has
length `2`. -/
@[simp, grind =]
theorem NormalSubgroup.chiefSeriesPermFinThree_length :
    NormalSubgroup.chiefSeriesPermFinThree.length = 2 :=
  rfl

/-- The explicit chief series `NormalSubgroup.chiefSeriesPermFinThree` begins at `⊥`. -/
@[simp]
theorem NormalSubgroup.chiefSeriesPermFinThree_head :
    NormalSubgroup.chiefSeriesPermFinThree.head = ⊥ :=
  rfl

/-- The explicit chief series `NormalSubgroup.chiefSeriesPermFinThree` terminates at `⊤`. -/
@[simp]
theorem NormalSubgroup.chiefSeriesPermFinThree_last :
    NormalSubgroup.chiefSeriesPermFinThree.last = ⊤ :=
  rfl

/-- The explicit chain $\bot \lessdot A_3 \lessdot \top$ is a chief series of $\mathrm{Sym}(3)$. -/
theorem NormalSubgroup.isChiefSeries_chiefSeriesPermFinThree :
    NormalSubgroup.IsChiefSeries NormalSubgroup.chiefSeriesPermFinThree :=
  ⟨rfl, rfl⟩

/-- In the nontrivial group $\mathrm{Sym}(3)$, the length-$0$ composition series consisting solely
of $\bot$ is not a chief series because it does not terminate at $\top$. -/
theorem NormalSubgroup.not_isChiefSeries_singleton_bot_perm_fin_three :
    ¬ NormalSubgroup.IsChiefSeries
        (RelSeries.singleton _ (⊥ : NormalSubgroup (Equiv.Perm (Fin 3)))) := by
  intro h
  exact bot_ne_top h.2

/-- The chief factor $A_3 / \bot$ in $\mathrm{Sym}(3)$ is abelian: $[A_3, A_3] \le \bot$. -/
theorem NormalSubgroup.commutator_le_bot_alternatingGroup_fin_three :
    ⁅(alternatingGroup (Fin 3) : _root_.Subgroup (Equiv.Perm (Fin 3))),
      alternatingGroup (Fin 3)⁆ ≤ ⊥ := by
  have hcomm : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  rw [le_bot_iff, _root_.Subgroup.commutator_self_eq_bot_iff]
  exact hcomm

/-- The chief step $\bot \lessdot A_3$ in $\mathrm{Sym}(3)$ is *not* central:
$\neg ([A_3, \mathrm{Sym}(3)] \le \bot)$. -/
theorem NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_three :
    ¬ ⁅(alternatingGroup (Fin 3) : _root_.Subgroup (Equiv.Perm (Fin 3))),
      (⊤ : _root_.Subgroup (Equiv.Perm (Fin 3)))⁆ ≤ ⊥ := by
  intro hle
  let c : Equiv.Perm (Fin 3) := finRotate 3
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hc : c ∈ alternatingGroup (Fin 3) :=
    Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 1)
  have hmem : ⁅c, τ⁆ ∈ (⊥ : _root_.Subgroup (Equiv.Perm (Fin 3))) :=
    hle (_root_.Subgroup.commutator_mem_commutator hc (_root_.Subgroup.mem_top τ))
  rw [_root_.Subgroup.mem_bot] at hmem
  have eval0 : ⁅c, τ⁆ (0 : Fin 3) = 0 := Equiv.ext_iff.mp hmem 0
  revert eval0
  decide

/-- In $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, the top subgroup $\top$ is normal and
nontrivial ($\top \ne \bot$). -/
theorem Subgroup.normal_and_ne_bot_top_multiplicative_zmod_four :
    (⊤ : _root_.Subgroup (Multiplicative (ZMod 4))).Normal ∧
      (⊤ : _root_.Subgroup (Multiplicative (ZMod 4))) ≠ ⊥ := by
  refine ⟨inferInstance, ?_⟩
  have hnt : Nontrivial (Multiplicative (ZMod 4)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h01 : (0 : ZMod 4) = 1 := Multiplicative.ofAdd.injective h
      revert h01
      decide⟩
  exact top_ne_bot

/-- In $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, the top subgroup $\top$ is normal and
nontrivial yet *not* a minimal normal subgroup (it properly contains the order-$2$ subgroup
generated by $\overline{2}$). -/
theorem Subgroup.not_isMinimalNormal_top_multiplicative_zmod_four :
    ¬ Subgroup.IsMinimalNormal (⊤ : _root_.Subgroup (Multiplicative (ZMod 4))) := by
  intro hmin
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)
  let K : _root_.Subgroup (Multiplicative (ZMod 4)) := _root_.Subgroup.zpowers g
  rcases hmin.eq_bot_or_eq_self (_root_.Subgroup.normal_of_isMulCommutative K) le_top with
      hbot | htop
  · have hg : g = 1 := _root_.Subgroup.mem_bot.mp (hbot ▸ _root_.Subgroup.mem_zpowers g)
    have h2 : (2 : ZMod 4) = 0 := Multiplicative.ofAdd.injective hg
    revert h2
    decide
  · have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ K := htop.symm ▸ _root_.Subgroup.mem_top _
    obtain ⟨k, hk⟩ := _root_.Subgroup.mem_zpowers_iff.mp h1
    have hmod : k * (2 : ZMod 4) = 1 := by
      have hadd := Multiplicative.toAdd.congr_arg hk
      simpa [g, zsmul_eq_mul] using hadd
    have hval : ((k * 2 : ZMod 4)).val = (1 : ZMod 4).val := congrArg ZMod.val hmod
    rw [ZMod.val_mul] at hval
    change ((k : ZMod 4).val * (2 : ZMod 4).val) % 4 = 1 at hval
    have h2val : (2 : ZMod 4).val = 2 := rfl
    rw [h2val] at hval
    omega

/-- In the simple non-abelian group $A_5$, $\bot \lessdot \top$ is a chief step in
`NormalSubgroup (alternatingGroup (Fin 5))`. -/
theorem NormalSubgroup.isChiefStep_bot_top_alternatingGroup_fin_five :
    NormalSubgroup.IsChiefStep
      (⊥ : NormalSubgroup (alternatingGroup (Fin 5))) ⊤ := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rw [NormalSubgroup.isChiefStep_iff, bot_covBy_iff, NormalSubgroup.isAtom_iff,
    NormalSubgroup.toSubgroup_top]
  refine ⟨inferInstance, top_ne_bot, fun K hK _ ↦ ?_⟩
  exact hK.eq_bot_or_eq_top

/-- In $A_5$, the single chief step $\bot \lessdot \top$ is non-abelian:
$\neg ([\top, \top] \le \bot)$. -/
theorem NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_five :
    ¬ ⁅(⊤ : _root_.Subgroup (alternatingGroup (Fin 5))),
      (⊤ : _root_.Subgroup (alternatingGroup (Fin 5)))⁆ ≤ ⊥ := by
  intro hle
  have htop : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp)
  have hbot : commutator (alternatingGroup (Fin 5)) = ⊥ :=
    le_bot_iff.mp hle
  exact top_ne_bot (htop.symm.trans hbot)

end ConcreteWitnesses

end PaperLib

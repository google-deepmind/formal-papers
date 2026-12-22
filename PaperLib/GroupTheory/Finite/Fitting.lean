module

public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.IsSubnormal
public import TauCeti.GroupTheory.Solvable.Radical

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength

/-!
# Fitting's Theorem, the Fitting Subgroup, Prime Cores, and the Solvable Radical

This module develops Fitting's normal-join nilpotency theorem, the Fitting subgroup $F(G)$, the
prime $p$-cores $O_p(G)$, companion results for TauCeti's solvable radical $R(G)$, the
Baer–Wielandt subnormal characterization of $F(G)$, the Sylow normal-core decomposition of $F(G)$,
the elementary abelian structure of minimal normal subgroups of finite solvable groups, Fitting's
self-centralizer theorem $C_G(F(G)) \le F(G)$, and domain-authentic `[Nontrivial]` separation
witnesses on $\mathrm{Sym}(3)$, $A_5$, and $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$.

## Main declarations

- `Subgroup.isNilpotent_sup_of_normal`, `Subgroup.nilpotencyClass_sup_le`,
  `Subgroup.isNilpotent_biSup_of_normal`: Fitting's theorem that $M \sqcup N$ is nilpotent of class
  at most $c(M) + c(N)$ for normal nilpotent subgroups $M, N \trianglelefteq G$, plus finite-join
  closure.
- `Subgroup.fittingSubgroup`, `Subgroup.pCore`, `MulEquiv.map_fittingSubgroup`,
  `MulEquiv.map_pCore`: Fitting subgroup and prime $p$-core at arbitrary `[Group G]` generality,
  characteristic/normal instances, and isomorphism invariance.
- `Subgroup.instIsNilpotentFittingSubgroup`, `Subgroup.le_fittingSubgroup_iff_of_normal`,
  `Subgroup.fittingSubgroup_eq_top_iff`, `Subgroup.frattini_le_fittingSubgroup`,
  `Subgroup.le_fittingSubgroup_iff_isSubnormal_and_isNilpotent`: nilpotency of $F(G)$ in finite
  groups, Frattini containment $\Phi(G) \le F(G)$, and the Baer–Wielandt theorem.
- `Subgroup.isPGroup_pCore`, `Subgroup.pCore_eq_normalCore_sylow`,
  `Subgroup.pCore_eq_iInf_sylow`, `Subgroup.pCore_le_fittingSubgroup`,
  `Subgroup.fittingSubgroup_eq_iSup_pCore`: $p$-group structure and Sylow normal-core/intersection
  formulas for $O_p(G)$, and prime-core decomposition of $F(G)$.
- `Subgroup.isSolvable_biSup_of_normal`, `Subgroup.fittingSubgroup_le_solvableRadical`,
  `Subgroup.solvableRadical_bot_of_subsingleton`: finite-join solvability and $F(G) \le R(G)$
  over TauCeti's `Subgroup.solvableRadical`.
- `PaperLib.Subgroup.IsMinimalNormal.exists_prime_isPGroup_exponent_of_isSolvable`,
  `PaperLib.Subgroup.IsMinimalNormal.le_fittingSubgroup_of_isSolvable`,
  `Subgroup.fittingSubgroup_ne_bot_of_isSolvable`,
  `Subgroup.centralizer_fittingSubgroup_le_of_isSolvable`,
  `Group.IsSolvable.natCard_dvd_center_mul_mulAut_fittingSubgroup`: elementary abelian minimal
  normal subgroups, $C_G(F(G)) \le F(G)$, and $|G| \mid |Z(F(G))| \cdot |\mathrm{Aut}(F(G))|$.
- `Subgroup.fittingSubgroup_perm_fin_three`, `Subgroup.solvableRadical_perm_fin_three`,
  `Subgroup.fittingSubgroup_lt_solvableRadical_perm_fin_three`,
  `alternatingGroup.not_isSolvable_fin_five`,
  `Subgroup.solvableRadical_alternatingGroup_fin_five`,
  `Subgroup.fittingSubgroup_alternatingGroup_fin_five`,
  `Subgroup.not_centralizer_fittingSubgroup_le_alternatingGroup_fin_five`,
  `Subgroup.fittingSubgroup_multiplicative_zmod_four`: `[Nontrivial]` separation witnesses.
-/

@[expose] public section

open scoped commutatorElement Pointwise

/-! ### Fitting's theorem on joins of normal nilpotent subgroups -/

section FittingNormalJoin

variable {G : Type*} [Group G]

private def relLCS (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 => H.lowerCentralSeries k

private local instance instNormalRelLCS (N : Subgroup G) [N.Normal] (i : ℕ) :
    (relLCS N i).Normal := by
  cases i with
  | zero => exact Subgroup.normal_top
  | succ k => exact Subgroup.lowerCentralSeries_normal N k

private lemma commutator_relLCS_le (N : Subgroup G) [N.Normal] (i : ℕ) :
    ⁅relLCS N i, N⁆ ≤ relLCS N (i + 1) := by
  cases i with
  | zero => exact Subgroup.commutator_le_right ⊤ N
  | succ _ => exact le_rfl

private lemma commutator_finsetSup_left {ι : Type*} (s : Finset ι) (f : ι → Subgroup G)
    (N : Subgroup G) [N.Normal] :
    ⁅s.sup f, N⁆ = s.sup fun i ↦ ⁅f i, N⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Subgroup.commutator_sup_right, ih, Finset.sup_insert]

private lemma relLCS_sup_le (M N : Subgroup G) [M.Normal] [N.Normal] :
    ∀ m : ℕ, 1 ≤ m →
      relLCS (M ⊔ N) m ≤ (Finset.range (m + 1)).sup fun i ↦ relLCS M i ⊓ relLCS N (m - i)
  | 0, hm => by omega
  | 1, _ => by
    change M ⊔ N ≤ (Finset.range 2).sup fun i ↦ relLCS M i ⊓ relLCS N (1 - i)
    refine sup_le ?_ ?_
    · refine le_trans ?_ (Finset.le_sup (f := fun i ↦ relLCS M i ⊓ relLCS N (1 - i))
        (Finset.mem_range.mpr (by omega : 1 < 2)))
      simp [relLCS]
    · refine le_trans ?_ (Finset.le_sup (f := fun i ↦ relLCS M i ⊓ relLCS N (1 - i))
        (Finset.mem_range.mpr (by omega : 0 < 2)))
      simp [relLCS]
  | k + 2, _ => by
    have ih := relLCS_sup_le M N (k + 1) (by omega)
    let A : ℕ → Subgroup G := fun i ↦ relLCS M i ⊓ relLCS N (k + 1 - i)
    have : ((Finset.range (k + 2)).sup A).Normal := by
      rw [Finset.sup_eq_iSup]
      exact Subgroup.biSup_normal _ _ fun i _ ↦ Subgroup.normal_inf_normal _ _
    change ⁅relLCS (M ⊔ N) (k + 1), M ⊔ N⁆ ≤
      (Finset.range (k + 3)).sup fun j ↦ relLCS M j ⊓ relLCS N (k + 2 - j)
    refine (Subgroup.commutator_mono_left ih).trans ?_
    change ⁅(Finset.range (k + 2)).sup A, M ⊔ N⁆ ≤ _
    rw [Subgroup.commutator_sup_left]
    refine sup_le ?_ ?_
    · rw [commutator_finsetSup_left, Finset.sup_le_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      refine le_trans ?_ (Finset.le_sup
        (f := fun j ↦ relLCS M j ⊓ relLCS N (k + 2 - j))
        (Finset.mem_range.mpr (by omega : i + 1 < k + 3)))
      have heq : k + 2 - (i + 1) = k + 1 - i := by omega
      rw [heq]
      refine le_inf ((Subgroup.commutator_mono_left inf_le_left).trans (commutator_relLCS_le M i))
        ((Subgroup.commutator_mono_left inf_le_right).trans (Subgroup.commutator_le_left _ M))
    · rw [commutator_finsetSup_left, Finset.sup_le_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      refine le_trans ?_ (Finset.le_sup
        (f := fun j ↦ relLCS M j ⊓ relLCS N (k + 2 - j))
        (Finset.mem_range.mpr (by omega : i < k + 3)))
      have heq : k + 2 - i = (k + 1 - i) + 1 := by omega
      rw [heq]
      refine le_inf ((Subgroup.commutator_mono_left inf_le_left).trans
          (Subgroup.commutator_le_left _ N))
        ((Subgroup.commutator_mono_left inf_le_right).trans (commutator_relLCS_le N (k + 1 - i)))

private lemma lowerCentralSeries_sup_eq_bot_of_normal (M N : Subgroup G) [M.Normal] [N.Normal]
    [Group.IsNilpotent M] [Group.IsNilpotent N] :
    (M ⊔ N).lowerCentralSeries (Group.nilpotencyClass M + Group.nilpotencyClass N) = ⊥ := by
  let cM := Group.nilpotencyClass M
  let cN := Group.nilpotencyClass N
  rw [← le_bot_iff]
  have hle := relLCS_sup_le M N (cM + cN + 1) (by omega)
  change (M ⊔ N).lowerCentralSeries (cM + cN) ≤ _ at hle
  refine hle.trans (Finset.sup_le fun i _ ↦ ?_)
  by_cases hiM : cM + 1 ≤ i
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hiM
    have hi_eq : i = cM + d + 1 := by omega
    rw [hi_eq]
    change M.lowerCentralSeries (cM + d) ⊓ _ ≤ ⊥
    rw [Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le (by omega : cM ≤ cM + d),
      bot_inf_eq]
  · have hiN : cN + 1 ≤ cM + cN + 1 - i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hiN
    have hj_eq : cM + cN + 1 - i = cN + d + 1 := by omega
    rw [hj_eq]
    change _ ⊓ N.lowerCentralSeries (cN + d) ≤ ⊥
    rw [Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le (by omega : cN ≤ cN + d),
      inf_bot_eq]

/-- **Fitting's theorem**: in any group $G$, the join $M \sqcup N$ of two normal nilpotent
subgroups $M$ and $N$ is nilpotent. -/
theorem Subgroup.isNilpotent_sup_of_normal (M N : Subgroup G) [M.Normal] [N.Normal]
    [Group.IsNilpotent M] [Group.IsNilpotent N] :
    Group.IsNilpotent ↥(M ⊔ N) :=
  Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (lowerCentralSeries_sup_eq_bot_of_normal M N)

/-- **Fitting's nilpotency class bound**: for normal nilpotent subgroups $M, N \trianglelefteq G$,
the nilpotency class of $M \sqcup N$ is at most $c(M) + c(N)$. -/
theorem Subgroup.nilpotencyClass_sup_le (M N : Subgroup G) [M.Normal] [N.Normal]
    [Group.IsNilpotent M] [Group.IsNilpotent N] :
    Group.nilpotencyClass ↥(M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N := by
  have : Group.IsNilpotent ↥(M ⊔ N) := Subgroup.isNilpotent_sup_of_normal M N
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
    ← Subgroup.map_subtype_inj, Subgroup.map_bot, Subgroup.top_subtype_lowerCentralSeries]
  exact lowerCentralSeries_sup_eq_bot_of_normal M N

/-- Any finite supremum of normal nilpotent subgroups of a group $G$ is nilpotent. -/
theorem Subgroup.isNilpotent_biSup_of_normal {ι : Type*} (s : Finset ι) (f : ι → Subgroup G)
    (hnorm : ∀ i ∈ s, (f i).Normal) (hnil : ∀ i ∈ s, Group.IsNilpotent (f i)) :
    Group.IsNilpotent ↥(⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ by simp]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    have : (f a).Normal := hnorm a (Finset.mem_insert_self a s)
    have : Group.IsNilpotent (f a) := hnil a (Finset.mem_insert_self a s)
    have : (⨆ i ∈ s, f i).Normal :=
      Subgroup.biSup_normal _ _ fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi)
    have : Group.IsNilpotent ↥(⨆ i ∈ s, f i) :=
      ih (fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hnil i (Finset.mem_insert_of_mem hi))
    exact Subgroup.isNilpotent_sup_of_normal _ _

end FittingNormalJoin

/-! ### Definitions and characteristic properties of $F(G)$, $O_p(G)$, and $R(G)$ -/

section RadicalsAndCoresDefs

/-- The *Fitting subgroup* $F(G)$ of a group $G$, defined as the supremum of all normal nilpotent
subgroups of $G$. -/
def Subgroup.fittingSubgroup (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- Definitional expansion of `Subgroup.fittingSubgroup`. -/
theorem Subgroup.fittingSubgroup_def (G : Type*) [Group G] :
    Subgroup.fittingSubgroup G = sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N} :=
  rfl

/-- The *$p$-core* $O_p(G)$ of a group $G$ at a natural number $p$, defined as the supremum of all
normal $p$-subgroups of $G$. -/
def Subgroup.pCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

/-- Definitional expansion of `Subgroup.pCore`. -/
theorem Subgroup.pCore_def (p : ℕ) (G : Type*) [Group G] :
    Subgroup.pCore p G = sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N} :=
  rfl

variable {G G' : Type*} [Group G] [Group G']

/-- Every normal nilpotent subgroup of $G$ lies in `Subgroup.fittingSubgroup G`. -/
theorem Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent {N : Subgroup G}
    [N.Normal] [Group.IsNilpotent N] :
    N ≤ Subgroup.fittingSubgroup G :=
  le_sSup ⟨‹_›, ‹_›⟩

/-- In a trivial group, the Fitting subgroup is $\bot$. -/
@[simp, grind =]
theorem Subgroup.fittingSubgroup_bot_of_subsingleton [Subsingleton G] :
    Subgroup.fittingSubgroup G = ⊥ :=
  Subsingleton.elim _ _

/-- Group isomorphisms preserve the Fitting subgroup. -/
@[simp, grind =]
theorem MulEquiv.map_fittingSubgroup (e : G ≃* G') :
    (Subgroup.fittingSubgroup G).map (e : G →* G') = Subgroup.fittingSubgroup G' := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.fittingSubgroup_def, sSup_le_iff]
    rintro N ⟨hN, hNil⟩
    have : (N.map (e : G →* G')).Normal := e.normal_map_iff.mpr hN
    have : Group.IsNilpotent ↥(N.map (e : G →* G')) :=
      (Group.isNilpotent_congr (e.subgroupMap N)).mp hNil
    exact Subgroup.map_le_iff_le_comap.mp Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  · rw [Subgroup.fittingSubgroup_def, sSup_le_iff]
    rintro N' ⟨hN', hNil'⟩
    have : (N'.map (e.symm : G' →* G)).Normal := e.symm.normal_map_iff.mpr hN'
    have : Group.IsNilpotent ↥(N'.map (e.symm : G' →* G)) :=
      (Group.isNilpotent_congr (e.symm.subgroupMap N')).mp hNil'
    calc N' = (N'.map (e.symm : G' →* G)).map (e : G →* G') := by simp [Subgroup.map_map]
      _ ≤ (Subgroup.fittingSubgroup G).map (e : G →* G') :=
        Subgroup.map_mono Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

namespace Subgroup

/-- The Fitting subgroup $F(G)$ is a characteristic subgroup of $G$. -/
instance instCharacteristicFittingSubgroup :
    (fittingSubgroup G).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_fittingSubgroup

/-- The Fitting subgroup $F(G)$ is a normal subgroup of $G$. -/
instance instNormalFittingSubgroup :
    (fittingSubgroup G).Normal :=
  normal_of_characteristic _

end Subgroup

/-- Every normal $p$-subgroup of $G$ lies in `Subgroup.pCore p G`. -/
theorem Subgroup.le_pCore_of_normal_of_isPGroup {p : ℕ} {N : Subgroup G}
    [N.Normal] (hN : IsPGroup p N) :
    N ≤ Subgroup.pCore p G :=
  le_sSup ⟨‹_›, hN⟩

/-- In a trivial group, the $p$-core is $\bot$. -/
@[simp, grind =]
theorem Subgroup.pCore_bot_of_subsingleton (p : ℕ) [Subsingleton G] :
    Subgroup.pCore p G = ⊥ :=
  Subsingleton.elim _ _

/-- Group isomorphisms preserve the $p$-core $O_p(G)$. -/
@[simp, grind =]
theorem MulEquiv.map_pCore (p : ℕ) (e : G ≃* G') :
    (Subgroup.pCore p G).map (e : G →* G') = Subgroup.pCore p G' := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.pCore_def, sSup_le_iff]
    rintro N ⟨hN, hNP⟩
    have : (N.map (e : G →* G')).Normal := e.normal_map_iff.mpr hN
    exact Subgroup.map_le_iff_le_comap.mp
      (Subgroup.le_pCore_of_normal_of_isPGroup (hNP.of_equiv (e.subgroupMap N)))
  · rw [Subgroup.pCore_def, sSup_le_iff]
    rintro N' ⟨hN', hNP'⟩
    have : (N'.map (e.symm : G' →* G)).Normal := e.symm.normal_map_iff.mpr hN'
    have hle : N'.map (e.symm : G' →* G) ≤ Subgroup.pCore p G :=
      Subgroup.le_pCore_of_normal_of_isPGroup (hNP'.of_equiv (e.symm.subgroupMap N'))
    calc N' = (N'.map (e.symm : G' →* G)).map (e : G →* G') := by simp [Subgroup.map_map]
      _ ≤ (Subgroup.pCore p G).map (e : G →* G') := Subgroup.map_mono hle

namespace Subgroup

/-- The $p$-core $O_p(G)$ is a characteristic subgroup of $G$. -/
instance instCharacteristicPCore (p : ℕ) :
    (pCore p G).Characteristic :=
  characteristic_iff_map_eq.mpr fun ϕ ↦ ϕ.map_pCore p

/-- The $p$-core $O_p(G)$ is a normal subgroup of $G$. -/
instance instNormalPCore (p : ℕ) :
    (pCore p G).Normal :=
  normal_of_characteristic _

end Subgroup

/-- In a trivial group, the solvable radical is $\bot$. -/
@[simp, grind =]
theorem Subgroup.solvableRadical_bot_of_subsingleton [Subsingleton G] :
    Subgroup.solvableRadical G = ⊥ :=
  Subsingleton.elim _ _

end RadicalsAndCoresDefs

/-! ### Finite-group nilpotency of $F(G)$, Frattini containment, and Baer–Wielandt theorem -/

section FittingSubgroupFinite

variable {G : Type*} [Group G]

private noncomputable def mapSubtypeMulEquiv {H : Subgroup G} (K : Subgroup H) :
    K ≃* ↥(K.map H.subtype) :=
  (MonoidHom.ofInjective (f := H.subtype.comp K.subtype)
      (H.subtype_injective.comp K.subtype_injective)).trans
    (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp, Subgroup.range_subtype]))

private lemma isSubnormal_of_normalizerCondition [WellFoundedGT (Subgroup G)]
    (hnc : NormalizerCondition G) (H : Subgroup G) : H.IsSubnormal := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    rcases eq_or_lt_of_le (le_top : H ≤ ⊤) with rfl | hlt
    · exact Subgroup.IsSubnormal.top
    · exact Subgroup.IsSubnormal.step H (Subgroup.normalizer H) Subgroup.le_normalizer
        (ih _ (hnc H hlt)) Subgroup.normal_in_normalizer

section Finite

variable [Finite G]

namespace Subgroup

/-- In a finite group $G$, the Fitting subgroup $F(G)$ is nilpotent (hence the unique largest normal
nilpotent subgroup of $G$). -/
instance instIsNilpotentFittingSubgroup :
    Group.IsNilpotent (fittingSubgroup G) := by
  classical
  let S : Set (Subgroup G) := {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}
  have hfin : S.Finite := Set.toFinite S
  have heq : fittingSubgroup G = ⨆ N ∈ hfin.toFinset, N := by
    change sSup S = ⨆ N ∈ hfin.toFinset, N
    rw [sSup_eq_iSup]
    simp only [Set.Finite.mem_toFinset]
  rw [heq]
  exact isNilpotent_biSup_of_normal hfin.toFinset id
    (fun N hN ↦ (hfin.mem_toFinset.mp hN).1)
    (fun N hN ↦ (hfin.mem_toFinset.mp hN).2)

end Subgroup

/-- For a normal subgroup $N$ of a finite group $G$, $N \le F(G)$ if and only if $N$ is
nilpotent. -/
@[simp, grind =]
theorem Subgroup.le_fittingSubgroup_iff_of_normal {N : Subgroup G} [N.Normal] :
    N ≤ Subgroup.fittingSubgroup G ↔ Group.IsNilpotent N := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent⟩
  exact (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe h)).mp (Subgroup.isNilpotent _)

/-- For a finite group $G$, $F(G) = \top$ if and only if $G$ is nilpotent. -/
@[simp, grind =]
theorem Subgroup.fittingSubgroup_eq_top_iff :
    Subgroup.fittingSubgroup G = ⊤ ↔ Group.IsNilpotent G := by
  rw [← top_le_iff, Subgroup.le_fittingSubgroup_iff_of_normal, Group.isNilpotent_top]

/-- In any finite group $G$, the Frattini subgroup $\Phi(G)$ is contained in the Fitting subgroup
$F(G)$. -/
theorem Subgroup.frattini_le_fittingSubgroup :
    frattini G ≤ Subgroup.fittingSubgroup G := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

private lemma map_fittingSubgroup_subtype_le_of_isSubnormal {H : Subgroup G}
    (hsub : H.IsSubnormal) :
    (Subgroup.fittingSubgroup H).map H.subtype ≤ Subgroup.fittingSubgroup G := by
  induction hsub with
  | top =>
    exact (MulEquiv.toMonoidHom_eq_coe (Subgroup.topEquiv (G := G)) ▸
      (Subgroup.topEquiv (G := G)).map_fittingSubgroup).le
  | step A B h_le _ _ ih =>
    let e : A ≃* ↥(A.subgroupOf B) := (Subgroup.subgroupOfEquivOfLe h_le).symm
    let F_AB : Subgroup ↥(A.subgroupOf B) := Subgroup.fittingSubgroup ↥(A.subgroupOf B)
    let M : Subgroup B := F_AB.map (A.subgroupOf B).subtype
    have hM_norm : M.Normal := ConjAct.normal_of_characteristic_of_normal
    have hM_nil : Group.IsNilpotent M :=
      (Group.isNilpotent_congr (mapSubtypeMulEquiv F_AB)).mp inferInstance
    have hM_le : M ≤ Subgroup.fittingSubgroup B :=
      Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
    have hmap_eq : (Subgroup.fittingSubgroup A).map A.subtype = M.map B.subtype := by
      rw [show M = F_AB.map (A.subgroupOf B).subtype from rfl,
        show F_AB = Subgroup.fittingSubgroup ↥(A.subgroupOf B) from rfl,
        ← e.map_fittingSubgroup, ← MulEquiv.toMonoidHom_eq_coe, Subgroup.map_map, Subgroup.map_map]
      rfl
    rw [hmap_eq]
    exact (Subgroup.map_mono hM_le).trans ih

/-- **Baer–Wielandt theorem**: a subgroup $H$ of a finite group $G$ is contained in the Fitting
subgroup $F(G)$ if and only if $H$ is both subnormal in $G$ and nilpotent. -/
theorem Subgroup.le_fittingSubgroup_iff_isSubnormal_and_isNilpotent {H : Subgroup G} :
    H ≤ Subgroup.fittingSubgroup G ↔ H.IsSubnormal ∧ Group.IsNilpotent H := by
  refine ⟨fun hle ↦ ?_, fun ⟨hsub, hnil⟩ ↦ ?_⟩
  · have hnil : Group.IsNilpotent H :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hle)).mp (Subgroup.isNilpotent _)
    have hsubF : (H.subgroupOf (Subgroup.fittingSubgroup G)).IsSubnormal :=
      isSubnormal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent _
    exact ⟨hsubF.trans hle Subgroup.instNormalFittingSubgroup.isSubnormal, hnil⟩
  · have htop : Subgroup.fittingSubgroup H = ⊤ := Subgroup.fittingSubgroup_eq_top_iff.mpr hnil
    calc H = (⊤ : Subgroup H).map H.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
      _ = (Subgroup.fittingSubgroup H).map H.subtype := by rw [htop]
      _ ≤ Subgroup.fittingSubgroup G := map_fittingSubgroup_subtype_le_of_isSubnormal hsub

end Finite

end FittingSubgroupFinite

/-! ### Prime $p$-cores and Sylow decomposition of $F(G)$ -/

section PCoreAndSylow

/-- In any group $G$, the $p$-core $O_p(G)$ is a $p$-group (hence the unique largest normal
$p$-subgroup of $G$). -/
theorem Subgroup.isPGroup_pCore (p : ℕ) (G : Type*) [Group G] :
    IsPGroup p (Subgroup.pCore p G) :=
  Sylow.sSup_of_normal _ (fun _ h ↦ h.2) (fun _ h ↦ h.1)

variable {G : Type*} [Group G]

/-- For a normal subgroup $N$ of an arbitrary group $G$, $N \le O_p(G)$ if and only if $N$ is a
$p$-group. -/
@[simp, grind =]
theorem Subgroup.le_pCore_iff_of_normal {p : ℕ} {N : Subgroup G} [N.Normal] :
    N ≤ Subgroup.pCore p G ↔ IsPGroup p N :=
  ⟨fun h ↦ (Subgroup.isPGroup_pCore p G).to_le h,
    fun h ↦ Subgroup.le_pCore_of_normal_of_isPGroup h⟩

/-- For any group $G$, $O_p(G) = \top$ if and only if $G$ is a $p$-group. -/
@[simp, grind =]
theorem Subgroup.pCore_eq_top_iff {p : ℕ} :
    Subgroup.pCore p G = ⊤ ↔ IsPGroup p G := by
  rw [← top_le_iff, Subgroup.le_pCore_iff_of_normal]
  exact ⟨fun h ↦ h.of_equiv Subgroup.topEquiv, fun h ↦ h.to_subgroup ⊤⟩

/-- In any group $G$, the $p$-core $O_p(G)$ equals the normal core of every Sylow $p$-subgroup
$P$ of $G$. -/
theorem Subgroup.pCore_eq_normalCore_sylow {p : ℕ} (P : Sylow p G) :
    Subgroup.pCore p G = (P : Subgroup G).normalCore := by
  apply le_antisymm
  · rw [Subgroup.normal_le_normalCore, Subgroup.pCore_def, sSup_le_iff]
    rintro N ⟨hN, hNP⟩
    exact hNP.le_sylow_of_normal P
  · exact Subgroup.le_pCore_of_normal_of_isPGroup
      (P.isPGroup.to_le (P : Subgroup G).normalCore_le)

section FinitePrime

variable [Finite G] {p : ℕ} [Fact p.Prime]

/-- In a finite group $G$, the $p$-core $O_p(G)$ is the intersection of all Sylow $p$-subgroups of
$G$. -/
theorem Subgroup.pCore_eq_iInf_sylow :
    Subgroup.pCore p G = ⨅ P : Sylow p G, (P : Subgroup G) := by
  obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
  rw [Subgroup.pCore_eq_normalCore_sylow P₀, Subgroup.normalCore_eq_iInf_map_conj]
  apply le_antisymm
  · refine le_iInf fun Q ↦ ?_
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P₀ Q
    exact (iInf_le (fun g : G ↦ (P₀ : Subgroup G).map (MulAut.conj g).toMonoidHom) g).trans_eq rfl
  · refine le_iInf fun g ↦ ?_
    let Q : Sylow p G := g • P₀
    exact (iInf_le (fun P : Sylow p G ↦ (P : Subgroup G)) Q).trans_eq rfl

/-- For any prime $p$ and finite group $G$, the $p$-core $O_p(G)$ lies in the Fitting subgroup
$F(G)$. -/
theorem Subgroup.pCore_le_fittingSubgroup :
    Subgroup.pCore p G ≤ Subgroup.fittingSubgroup G := by
  have : Group.IsNilpotent (Subgroup.pCore p G) := (Subgroup.isPGroup_pCore p G).isNilpotent
  exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

end FinitePrime

/-- In any finite group $G$, the Fitting subgroup $F(G)$ is the join of the prime $p$-cores
$O_p(G)$ over all prime factors $p$ of $|G|$. -/
theorem Subgroup.fittingSubgroup_eq_iSup_pCore [Finite G] :
    Subgroup.fittingSubgroup G = ⨆ p ∈ (Nat.card G).primeFactors, Subgroup.pCore p G := by
  apply le_antisymm
  · let F := Subgroup.fittingSubgroup G
    let K : Subgroup G := ⨆ p ∈ (Nat.card G).primeFactors, Subgroup.pCore p G
    suffices hcard : Nat.card F ≤ Nat.card ↥(F ⊓ K) from
      inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left hcard)
    apply Nat.le_of_dvd Nat.card_pos
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
    intro p
    by_cases hfp : (Nat.card F).factorization p = 0
    · simp [hfp]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    have : Fact p.Prime := ⟨hp⟩
    have hpF : p ∣ Nat.card F := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    have hpG : p ∣ Nat.card G := hpF.trans (Subgroup.card_subgroup_dvd_card F)
    have hmem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpG, Nat.card_pos.ne'⟩
    obtain ⟨P⟩ : Nonempty (Sylow p F) := inferInstance
    have hPchar : (P : Subgroup F).Characteristic := P.characteristic_of_normal inferInstance
    have hmap_norm : ((P : Subgroup F).map F.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    have hmap_K : (P : Subgroup F).map F.subtype ≤ K :=
      (Subgroup.le_pCore_of_normal_of_isPGroup (P.isPGroup.map F.subtype)).trans
        (le_biSup (Subgroup.pCore · G) hmem)
    have hmap_FK : (P : Subgroup F).map F.subtype ≤ F ⊓ K :=
      le_inf (Subgroup.map_subtype_le _) hmap_K
    have hcardP : Nat.card ↥((P : Subgroup F).map F.subtype) = Nat.card P :=
      (Nat.card_congr (mapSubtypeMulEquiv (P : Subgroup F)).toEquiv).symm
    have hdvd : p ^ (Nat.card F).factorization p ∣ Nat.card ↥(F ⊓ K) := by
      rw [← P.card_eq_multiplicity, ← hcardP]
      exact Subgroup.card_dvd_of_le hmap_FK
    exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  · refine iSup₂_le fun p hp ↦ ?_
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact Subgroup.pCore_le_fittingSubgroup

/-- In any finite group $G$, the Fitting subgroup $F(G)$ equals the unrestricted join
$\bigvee_{p \text{ prime}} O_p(G)$ over `Nat.Primes`. -/
theorem Subgroup.fittingSubgroup_eq_iSup_primes_pCore [Finite G] :
    Subgroup.fittingSubgroup G = ⨆ p : Nat.Primes, Subgroup.pCore p G := by
  apply le_antisymm
  · rw [Subgroup.fittingSubgroup_eq_iSup_pCore]
    refine iSup₂_le fun p hp ↦ ?_
    exact le_iSup (fun q : Nat.Primes ↦ Subgroup.pCore q G)
      ⟨p, Nat.prime_of_mem_primeFactors hp⟩
  · refine iSup_le fun p ↦ ?_
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact Subgroup.pCore_le_fittingSubgroup

end PCoreAndSylow

/-! ### The solvable radical $R(G)$ -/

section SolvableRadical

variable {G : Type*} [Group G]

/-- Any finite supremum of normal solvable subgroups of a group $G$ is solvable. -/
theorem Subgroup.isSolvable_biSup_of_normal {ι : Type*} (s : Finset ι) (f : ι → Subgroup G)
    (hnorm : ∀ i ∈ s, (f i).Normal) (hsolv : ∀ i ∈ s, Group.IsSolvable (f i)) :
    Group.IsSolvable ↥(⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ by simp]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    have ha_norm : (f a).Normal := hnorm a (Finset.mem_insert_self a s)
    have ha_solv : Group.IsSolvable (f a) := hsolv a (Finset.mem_insert_self a s)
    have hs_norm : (⨆ i ∈ s, f i).Normal :=
      Subgroup.biSup_normal _ _ fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi)
    have hs_solv : Group.IsSolvable ↥(⨆ i ∈ s, f i) :=
      ih (fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hsolv i (Finset.mem_insert_of_mem hi))
    exact (Subgroup.supClosed_normal_isSolvable ⟨ha_norm, ha_solv⟩ ⟨hs_norm, hs_solv⟩).2

/-- In any group $G$, the Fitting subgroup $F(G)$ is contained in the solvable radical $R(G)$. -/
theorem Subgroup.fittingSubgroup_le_solvableRadical :
    Subgroup.fittingSubgroup G ≤ Subgroup.solvableRadical G := by
  rw [Subgroup.fittingSubgroup_def, sSup_le_iff]
  rintro N ⟨hN, hNil⟩
  exact Subgroup.le_solvableRadical N

end SolvableRadical

/-! ### Minimal normal subgroups and Fitting's self-centralizer theorem -/

section FittingSelfCentralizer

variable {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]

/-- Every minimal normal subgroup $N$ of a finite solvable group $G$ is an elementary abelian
$p$-group for some prime $p$: $N$ is commutative and is a $p$-group of exponent $p$
($x^p = 1$ for all $x \in N$). -/
theorem PaperLib.Subgroup.IsMinimalNormal.exists_prime_isPGroup_exponent_of_isSolvable
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p N ∧ ∀ x ∈ N, x ^ p = 1 := by
  have hnorm : N.Normal := hN.normal
  have hcomm : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
  have hcard : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hN.ne_bot
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime hcard.ne'
  have : Fact p.Prime := ⟨hp⟩
  let fpow : N →* N :=
    { toFun := fun x ↦ x ^ p
      map_one' := one_pow p
      map_mul' := fun a b ↦ Commute.mul_pow ((commute_iff_eq a b).mpr (mul_comm' a b)) p }
  let E : Subgroup N := fpow.ker
  have hEchar : E.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun ϕ x hx ↦ by
    change (ϕ x) ^ p = 1
    rw [← map_pow]
    exact (congrArg ϕ (MonoidHom.mem_ker.mp hx)).trans (map_one ϕ)
  have hEmap_norm : (E.map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hEne : E.map N.subtype ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
    have hxE : x ∈ E := by
      change x ^ p = 1
      rw [← hx, pow_orderOf_eq_one]
    intro hbot
    have hx1 : x = 1 :=
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem N.subtype hxE))
    exact hp.ne_one (hx.symm.trans (hx1 ▸ orderOf_one))
  have hEeq : E.map N.subtype = N :=
    (hN.eq_bot_or_eq_self hEmap_norm (Subgroup.map_subtype_le E)).resolve_left hEne
  have hexp : ∀ x ∈ N, x ^ p = 1 := by
    intro x hx
    obtain ⟨y, hyE, rfl⟩ := Subgroup.mem_map.mp (hEeq.symm ▸ hx)
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hyE)
  have hNP : IsPGroup p N := fun x ↦
    ⟨1, Subtype.ext (by simpa [pow_one] using hexp x.val x.property)⟩
  exact ⟨hcomm, p, hp, hNP, hexp⟩

/-- Every minimal normal subgroup of a finite solvable group $G$ lies in the Fitting subgroup
$F(G)$. -/
theorem PaperLib.Subgroup.IsMinimalNormal.le_fittingSubgroup_of_isSolvable
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    N ≤ Subgroup.fittingSubgroup G := by
  obtain ⟨-, p, hp, hNP, -⟩ := hN.exists_prime_isPGroup_exponent_of_isSolvable
  have : Fact p.Prime := ⟨hp⟩
  have : N.Normal := hN.normal
  have : Group.IsNilpotent N := hNP.isNilpotent
  exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

/-- In any nontrivial finite solvable group $G$, the Fitting subgroup $F(G)$ is nontrivial
($F(G) \ne \bot$). -/
theorem Subgroup.fittingSubgroup_ne_bot_of_isSolvable [Nontrivial G] :
    Subgroup.fittingSubgroup G ≠ ⊥ := by
  obtain ⟨M, hM, -⟩ :=
    (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
  have hmin : PaperLib.Subgroup.IsMinimalNormal M.toSubgroup :=
    (PaperLib.NormalSubgroup.isAtom_iff M).mp hM
  exact ne_bot_of_le_ne_bot hmin.ne_bot hmin.le_fittingSubgroup_of_isSolvable

/-- **Fitting's self-centralizer theorem**: in any finite solvable group $G$, the centralizer
$C_G(F(G))$ of the Fitting subgroup is contained in $F(G)$ (so $C_G(F(G)) = Z(F(G))$). -/
theorem Subgroup.centralizer_fittingSubgroup_le_of_isSolvable :
    Subgroup.centralizer (Subgroup.fittingSubgroup G : Set G) ≤ Subgroup.fittingSubgroup G := by
  let F := Subgroup.fittingSubgroup G
  let C := Subgroup.centralizer (F : Set G)
  by_contra hnotle
  have hlt : F < F ⊔ C := lt_of_le_of_ne le_sup_left fun h ↦ hnotle (le_sup_right.trans h.symm.le)
  let Qbar : PaperLib.NormalSubgroup (G ⧸ F) :=
    ⟨(F ⊔ C).map (QuotientGroup.mk' F), inferInstance⟩
  have hQne : Qbar ≠ ⊥ := fun hbot ↦ hlt.not_ge <|
    (QuotientGroup.ker_mk' F ▸ (Subgroup.map_eq_bot_iff _).mp)
      (congrArg PaperLib.NormalSubgroup.toSubgroup hbot)
  obtain ⟨Abar, hAtom, hAle⟩ := (eq_bot_or_exists_atom_le Qbar).resolve_left hQne
  have hAmin : PaperLib.Subgroup.IsMinimalNormal Abar.toSubgroup :=
    (PaperLib.NormalSubgroup.isAtom_iff Abar).mp hAtom
  have hAcomm : IsMulCommutative Abar.toSubgroup := hAmin.isMulCommutative_of_isSolvable
  let K : Subgroup G := Abar.toSubgroup.comap (QuotientGroup.mk' F)
  have hKnorm : K.Normal := Abar.isNormal'.comap _
  have hFK : F ≤ K := (QuotientGroup.ker_mk' F).symm.le.trans (MonoidHom.ker_le_comap _ _)
  have hKFC : K ≤ F ⊔ C := by
    have h1 : Abar.toSubgroup ≤ (F ⊔ C).map (QuotientGroup.mk' F) := hAle
    have h2 := Subgroup.comap_mono (f := QuotientGroup.mk' F) h1
    rwa [QuotientGroup.comap_map_mk', sup_of_le_right le_sup_left] at h2
  have hK_eq : K = F ⊔ (K ⊓ C) := by
    let F_ns : PaperLib.NormalSubgroup G := ⟨F, inferInstance⟩
    let C_ns : PaperLib.NormalSubgroup G := ⟨C, inferInstance⟩
    let K_ns : PaperLib.NormalSubgroup G := ⟨K, hKnorm⟩
    have hFK_ns : F_ns ≤ K_ns := hFK
    have hKFC_ns : K_ns ≤ F_ns ⊔ C_ns := hKFC
    have hmod_ns : K_ns = F_ns ⊔ (K_ns ⊓ C_ns) :=
      calc K_ns = (F_ns ⊔ C_ns) ⊓ K_ns := by rw [inf_comm, inf_of_le_left hKFC_ns]
        _ = F_ns ⊔ (K_ns ⊓ C_ns) := by rw [sup_inf_assoc_of_le C_ns hFK_ns, inf_comm C_ns K_ns]
    exact congrArg PaperLib.NormalSubgroup.toSubgroup hmod_ns
  have hKK_le_F : ⁅K, K⁆ ≤ F := by
    have hmap_K : K.map (QuotientGroup.mk' F) = Abar.toSubgroup :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective F) _
    rw [TauCeti.commutator_le_iff_map_mk'_eq_bot, hmap_K, Subgroup.commutator_self_eq_bot_iff]
    exact hAcomm
  have hlcs : ∀ m : ℕ, K.lowerCentralSeries (m + 1) ≤ F.lowerCentralSeries m := by
    intro m
    induction m with
    | zero => simpa using hKK_le_F
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      refine (Subgroup.commutator_mono_left ih).trans ?_
      have hcomm_bot : ⁅F.lowerCentralSeries m, K ⊓ C⁆ = ⊥ := by
        rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer]
        exact inf_le_right.trans (Set.centralizer_subset (F.lowerCentralSeries_le_self m))
      rw [hK_eq, Subgroup.commutator_sup_left, hcomm_bot, sup_bot_eq,
        ← Subgroup.lowerCentralSeries_succ]
  have hKnil : Group.IsNilpotent K := by
    refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot
      (n := Group.nilpotencyClass F + 1) ?_
    rw [← le_bot_iff]
    exact (hlcs (Group.nilpotencyClass F)).trans
      (Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl).le
  have hKF : K ≤ F := Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  refine hAtom.1 (PaperLib.NormalSubgroup.toSubgroup_injective ?_)
  rwa [PaperLib.NormalSubgroup.toSubgroup_bot,
    ← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective F) Abar.toSubgroup,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- In any finite solvable group $G$, the centralizer $C_G(F(G))$ equals the image of $Z(F(G))$ in
$G$ ($C_G(F(G)) = Z(F(G))$). -/
theorem Subgroup.centralizer_fittingSubgroup_eq_map_center_of_isSolvable :
    Subgroup.centralizer (Subgroup.fittingSubgroup G : Set G) =
      (Subgroup.center (Subgroup.fittingSubgroup G)).map (Subgroup.fittingSubgroup G).subtype := by
  have hsub :
      (Subgroup.centralizer (Subgroup.fittingSubgroup G : Set G)).subgroupOf
        (Subgroup.fittingSubgroup G) = Subgroup.center (Subgroup.fittingSubgroup G) := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
    exact ⟨fun hx y ↦ Subtype.ext (hx y.val y.property), fun hx y hy ↦ congrArg Subtype.val
        (hx ⟨y, hy⟩)⟩
  rw [← hsub,
    Subgroup.map_subgroupOf_eq_of_le Subgroup.centralizer_fittingSubgroup_le_of_isSolvable]

/-- In any finite solvable group $G$, the order $|G|$ divides
$|Z(F(G))| \cdot |\mathrm{Aut}(F(G))|$, via the conjugation representation
$G \to \mathrm{Aut}(F(G))$ whose kernel $C_G(F(G))$ lies inside $Z(F(G))$. -/
theorem Group.IsSolvable.natCard_dvd_center_mul_mulAut_fittingSubgroup :
    Nat.card G ∣
      Nat.card (Subgroup.center (Subgroup.fittingSubgroup G)) *
        Nat.card (MulAut (Subgroup.fittingSubgroup G)) := by
  let F := Subgroup.fittingSubgroup G
  let φ : G →* MulAut F := MulAut.conjNormal
  have hker_le_C : φ.ker ≤ Subgroup.centralizer (F : Set G) := fun g hg f hf ↦ by
    have hgf : ((φ g) ⟨f, hf⟩ : G) = f := by rw [MonoidHom.mem_ker.mp hg]; rfl
    exact eq_comm.mp (mul_inv_eq_iff_eq_mul.mp (MulAut.conjNormal_apply g ⟨f, hf⟩ ▸ hgf))
  have hker_le_F : φ.ker ≤ F :=
    hker_le_C.trans Subgroup.centralizer_fittingSubgroup_le_of_isSolvable
  have hker_sub_Z : φ.ker.subgroupOf F ≤ Subgroup.center F := fun ⟨_, _⟩ hgK ↦
    Subgroup.mem_center_iff.mpr fun x ↦
      Subtype.ext ((Subgroup.mem_centralizer_iff.mp (hker_le_C hgK)) x.val x.property)
  have hdvd_Z : Nat.card φ.ker ∣ Nat.card (Subgroup.center F) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le_F).toEquiv.symm]
    exact Subgroup.card_dvd_of_le hker_sub_Z
  have hdvd_Aut : Nat.card φ.range ∣ Nat.card (MulAut F) := Subgroup.card_subgroup_dvd_card φ.range
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, mul_comm,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  exact Nat.mul_dvd_mul hdvd_Z hdvd_Aut

end FittingSelfCentralizer

/-! ### Domain-authentic `[Nontrivial]` separation witnesses -/

section ConcreteWitnesses

/-- In the symmetric group $\mathrm{Sym}(3)$, the Fitting subgroup equals the alternating subgroup
$A_3$. -/
theorem Subgroup.fittingSubgroup_perm_fin_three :
    Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  let F := Subgroup.fittingSubgroup (Equiv.Perm (Fin 3))
  have hcommA3 : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hnilA3 : Group.IsNilpotent (alternatingGroup (Fin 3)) := CommGroup.isNilpotent
  have hA3_le_F : alternatingGroup (Fin 3) ≤ F :=
    Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  have hdvd : F.index ∣ (alternatingGroup (Fin 3)).index := Subgroup.index_dvd_of_le hA3_le_F
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso
    exact Equiv.Perm.not_isNilpotent_fin_three
      (Subgroup.fittingSubgroup_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
  · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2

/-- In $\mathrm{Sym}(3)$, the Fitting subgroup is strictly larger than $\bot$ ($\bot < A_3$). -/
theorem Subgroup.bot_lt_fittingSubgroup_perm_fin_three :
    ⊥ < Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) := by
  rw [Subgroup.fittingSubgroup_perm_fin_three, bot_lt_iff_ne_bot]
  intro hbot
  have hc : Nat.card ↥(alternatingGroup (Fin 3)) = 1 := by rw [hbot]; exact Subgroup.card_bot
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin 3)
  rw [hc, Nat.card_perm] at h2
  simp [Nat.factorial] at h2

/-- In the symmetric group $\mathrm{Sym}(3)$, the solvable radical is the full group $\top$. -/
theorem Subgroup.solvableRadical_perm_fin_three :
    Subgroup.solvableRadical (Equiv.Perm (Fin 3)) = ⊤ :=
  Subgroup.solvableRadical_eq_top_iff.mpr (Equiv.Perm.isSolvable (by simp))

/-- In $\mathrm{Sym}(3)$, `Subgroup.fittingSubgroup` is strictly contained in
`Subgroup.solvableRadical` ($A_3 < \top$). -/
theorem Subgroup.fittingSubgroup_lt_solvableRadical_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) <
        Subgroup.solvableRadical (Equiv.Perm (Fin 3)) := by
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_⟩
  rw [Subgroup.fittingSubgroup_perm_fin_three, Subgroup.solvableRadical_perm_fin_three,
    lt_top_iff_ne_top]
  intro htop
  have hidx := congrArg Subgroup.index htop
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx
  omega

/-- The alternating group `alternatingGroup (Fin 5)` is not solvable. -/
theorem alternatingGroup.not_isSolvable_fin_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsMulCommutative (alternatingGroup (Fin 5)) :=
    IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv)
  exact PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_five
    (commutator_eq_bot (G := alternatingGroup (Fin 5))).le

/-- In the simple non-abelian group $A_5$, the solvable radical is trivial ($\bot$). -/
theorem Subgroup.solvableRadical_alternatingGroup_fin_five :
    Subgroup.solvableRadical (alternatingGroup (Fin 5)) = ⊥ := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hnorm : (Subgroup.solvableRadical (alternatingGroup (Fin 5))).Normal := inferInstance
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · exact hbot
  · exact (alternatingGroup.not_isSolvable_fin_five
      (Subgroup.solvableRadical_eq_top_iff.mp htop)).elim

/-- In the simple non-abelian group $A_5$, the Fitting subgroup is trivial ($\bot$). -/
theorem Subgroup.fittingSubgroup_alternatingGroup_fin_five :
    Subgroup.fittingSubgroup (alternatingGroup (Fin 5)) = ⊥ := by
  rw [← le_bot_iff, ← Subgroup.solvableRadical_alternatingGroup_fin_five]
  exact Subgroup.fittingSubgroup_le_solvableRadical

/-- In $A_5$, the centralizer of $F(A_5) = \bot$ is the entire group $\top$. -/
theorem Subgroup.centralizer_fittingSubgroup_alternatingGroup_fin_five :
    Subgroup.centralizer
      (Subgroup.fittingSubgroup (alternatingGroup (Fin 5)) :
        Set (alternatingGroup (Fin 5))) = ⊤ := by
  rw [Subgroup.fittingSubgroup_alternatingGroup_fin_five, Subgroup.centralizer_eq_top_iff_subset,
    Subgroup.coe_bot, Set.singleton_subset_iff]
  exact Subgroup.one_mem _

/-- In $A_5$, Fitting's self-centralizer inclusion $C_G(F(G)) \le F(G)$ fails ($C_{A_5}(\bot) =
\top \ne \bot$), witnessing that `[Group.IsSolvable G]` is essential in
`Subgroup.centralizer_fittingSubgroup_le_of_isSolvable`. -/
theorem Subgroup.not_centralizer_fittingSubgroup_le_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      ¬ (Subgroup.centralizer
          (Subgroup.fittingSubgroup (alternatingGroup (Fin 5)) : Set (alternatingGroup (Fin 5))) ≤
        Subgroup.fittingSubgroup (alternatingGroup (Fin 5))) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  refine ⟨inferInstance, ?_⟩
  rw [Subgroup.fittingSubgroup_alternatingGroup_fin_five]
  intro hle
  refine top_ne_bot (le_bot_iff.mp (le_trans (fun _ _ x hx ↦ ?_) hle))
  rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
  simp [hx]

/-- In the abelian group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, the Fitting subgroup is
the full group $\top$. -/
theorem Subgroup.fittingSubgroup_multiplicative_zmod_four :
    Subgroup.fittingSubgroup (Multiplicative (ZMod 4)) = ⊤ :=
  Subgroup.fittingSubgroup_eq_top_iff.mpr CommGroup.isNilpotent

end ConcreteWitnesses

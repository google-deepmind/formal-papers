module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ThompsonNGroup
public import PaperLib.Meta.Megatheorem

/-!
# Thompson's Classification of Finite Nonabelian Simple $N$-Groups

This module states J. G. Thompson's classification of finite nonabelian simple $N$-groups
(1968–1974) as an isolated missing-pillar megatheorem on the canonical classification predicates
from `PaperLib.GroupTheory.FiniteSimpleGroup.ThompsonNGroup`, derives `@[megatheorem_corollary]`
consequences for `Group.ThompsonNGroupClassificationStatement`, minimal simple groups, and minimal
simple subquotients of finite non-solvable groups, and establishes unmarked base-case and
hypothesis-sharpness witnesses under standard Lean axioms.

## Main declarations

- **Thompson's $N$-group classification pillar and corollaries**:
  `PaperLib.Group.isThompsonNGroupFamily_of_isNGroup`,
  `PaperLib.Group.thompsonNGroupClassificationStatement`,
  `PaperLib.Group.isThompsonNGroupFamily_of_isMinimalSimple`,
  `PaperLib.Group.exists_isThompsonNGroupFamily_subquotient_of_not_isSolvable`.
- **Base case and hypothesis-sharpness witnesses under standard Lean axioms**:
  `PaperLib.Group.thompsonNGroup_baseCase_alternatingGroup_fin_five`,
  `PaperLib.Group.thompsonNGroup_sharpness_zmod_three`,
  `PaperLib.Group.thompsonNGroup_sharpness_alternatingGroup_fin_eight`.

## References

* Marius Tărnăuceanu, *Finite groups with many normalizers*, arXiv:2503.22966 (2025) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.Group

/-! ### 1. Thompson's $N$-Group Classification Pillar and Corollaries -/

section PillarAndCorollaries

/-- **Thompson's $N$-Group Classification Theorem**: every finite nonabelian simple $N$-group $G$
belongs to Thompson's seven-family list ($\mathrm{PSL}_2(q)$ for $q \ge 4$,
$\mathrm{Sz}(2^{2m+1})$ for $m \ge 1$, $\mathrm{PSL}_3(3)$, $\mathrm{PSU}_3(3)$, $A_7$,
${}^2 F_4(2)'$, or $M_{11}$).

References: J. G. Thompson, *Nonsolvable finite groups all of whose local subgroups are solvable*
(I–VI), *Bull. Amer. Math. Soc.* **74** (1968), 383–437; *Pacific J. Math.* **33** (1970),
451–536, **39** (1971), 483–534, **48** (1973), 511–592, **50** (1974), 215–297, **51** (1974),
573–630. -/
megatheorem isThompsonNGroupFamily_of_isNGroup {G : Type u} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] [Group.IsNGroup G] :
    Group.IsThompsonNGroupFamily G

/-- Bridge from `PaperLib.Group.isThompsonNGroupFamily_of_isNGroup` to the universe-parametrized
proposition `Group.ThompsonNGroupClassificationStatement.{u}`. -/
@[megatheorem_corollary]
theorem thompsonNGroupClassificationStatement :
    Group.ThompsonNGroupClassificationStatement.{u} :=
  Group.thompsonNGroupClassificationStatement_iff.mpr fun G _ _ _ _ ↦
    isThompsonNGroupFamily_of_isNGroup (G := G)

/-- Every minimal simple group belongs to Thompson's seven-family $N$-group list. -/
@[megatheorem_corollary]
theorem isThompsonNGroupFamily_of_isMinimalSimple {G : Type u} [Group G]
    [Group.IsMinimalSimple G] : Group.IsThompsonNGroupFamily G :=
  isThompsonNGroupFamily_of_isNGroup (G := G)

/-- Every finite non-solvable group possesses a composition subquotient $H / K$ belonging to
Thompson's seven-family $N$-group list. -/
@[megatheorem_corollary]
theorem exists_isThompsonNGroupFamily_subquotient_of_not_isSolvable {G : Type u}
    [Group G] [Finite G] (hnsolv : ¬ Group.IsSolvable G) :
    ∃ (K H : Subgroup G) (hKH : K.IsCompositionStep H),
      have := hKH.normal
      Group.IsThompsonNGroupFamily (↥H ⧸ K.subgroupOf H) := by
  obtain ⟨K, H, hKH, hmin⟩ := Group.exists_isMinimalSimple_subquotient_of_not_isSolvable hnsolv
  have := hKH.normal
  exact ⟨K, H, hKH, @isThompsonNGroupFamily_of_isMinimalSimple _ _ hmin⟩

end PillarAndCorollaries

/-! ### 2. Unconditional Base Case and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Under standard Lean axioms, the alternating group $A_5$ satisfies all hypotheses of
`PaperLib.Group.isThompsonNGroupFamily_of_isNGroup` (finiteness, nonabelian simplicity, and the
$N$-group property) and belongs to `Group.IsThompsonNGroupFamily`. -/
theorem thompsonNGroup_baseCase_alternatingGroup_fin_five :
    Finite (alternatingGroup (Fin 5)) ∧
      Group.IsNonabelianSimple (alternatingGroup (Fin 5)) ∧
      Group.IsNGroup (alternatingGroup (Fin 5)) ∧
      Group.IsThompsonNGroupFamily (alternatingGroup (Fin 5)) := by
  obtain ⟨hfin, hmin, hng, _, hfam⟩ :=
    Group.isMinimalSimple_and_isThompsonMinimalSimpleFamily_alternatingGroup_fin_five
  exact ⟨hfin, hmin.toIsNonabelianSimple, hng, hfam⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness for dropping `IsNonabelianSimple` to
`IsSimpleGroup` in `PaperLib.Group.isThompsonNGroupFamily_of_isNGroup`: the cyclic group
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ is finite, simple, and an $N$-group, is not
nonabelian simple, and does not belong to `Group.IsThompsonNGroupFamily`. -/
theorem thompsonNGroup_sharpness_zmod_three :
    Finite (Multiplicative (ZMod 3)) ∧
      IsSimpleGroup (Multiplicative (ZMod 3)) ∧
      Group.IsNGroup (Multiplicative (ZMod 3)) ∧
      ¬ Group.IsNonabelianSimple (Multiplicative (ZMod 3)) ∧
      ¬ Group.IsThompsonNGroupFamily (Multiplicative (ZMod 3)) := by
  have hcyc : Group.IsPrimeCyclicSimple (Multiplicative (ZMod 3)) :=
    TauCeti.CFSGIndex.isPrimeCyclicSimple_cyclic 3 Nat.prime_three
  exact ⟨inferInstance, hcyc.isSimpleGroup, Group.IsNGroup.of_isSolvable _,
    fun hns ↦ Group.not_isPrimeCyclicSimple_and_isNonabelianSimple _ ⟨hcyc, hns⟩,
    fun hfam ↦ hfam.not_isPrimeCyclicSimple hcyc⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness for dropping `IsNGroup` in
`PaperLib.Group.isThompsonNGroupFamily_of_isNGroup`: the alternating group $A_8$ is finite and
nonabelian simple, is not an $N$-group, and has cardinality $20{,}160$ distinct from the expected
order of every index in `TauCeti.CFSGIndex.IsThompsonNGroupIndex`. -/
theorem thompsonNGroup_sharpness_alternatingGroup_fin_eight :
    Finite (alternatingGroup (Fin 8)) ∧
      Group.IsNonabelianSimple (alternatingGroup (Fin 8)) ∧
      ¬ Group.IsNGroup (alternatingGroup (Fin 8)) ∧
      ∀ i : TauCeti.CFSGIndex, i.IsThompsonNGroupIndex →
        i.expectedOrder ≠ Nat.card (alternatingGroup (Fin 8)) :=
  alternatingGroup.not_isNGroup_and_expectedOrder_ne_fin_eight

end Witnesses

end PaperLib.Group

end

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Irredundant Finite Subgroup Covers and B. H. Neumann's Intersection Lemma

If an infinite group `G` is covered as a set by finitely many subgroups `H_1, ..., H_n`
(`G = ⋃ i, H_i`) irredundantly—meaning no proper subfamily covers `G`—then the common intersection
`⋂ i, H_i` is infinite. Both multiplicative (`Subgroup`) and additive (`AddSubgroup`) forms are
provided via `@[to_additive]`, together with minimal irredundant subcover extraction from an
arbitrary finite subgroup cover.

The proof (B. H. Neumann's lemma) proceeds by finite induction on `k ≤ n`, showing that some `k`
subgroups from the cover have infinite intersection: in the inductive step from `k` to `k + 1`,
irredundancy yields an element `b` outside the union of the chosen `k` subgroups `H_{i_1}, ...,
H_{i_k}`, so every right translate `a * b` (`a ∈ ⋂_{r ≤ k} H_{i_r}`) falls into one of the remaining
subgroups; pigeonhole on the infinite intersection selects a new index `i_{k+1}` with infinitely
many elements `a` satisfying `a * b ∈ H_{i_{k+1}}`, whose pairwise quotients `a * a_0⁻¹` lie in
`⋂_{r ≤ k+1} H_{i_r}`.

## Main declarations

* `Subgroup.exists_subset_irredundant_cover_of_biUnion_eq_univ`,
  `AddSubgroup.exists_subset_irredundant_cover_of_biUnion_eq_univ`: extracting a minimal
  irredundant subcover from any `Finset`-indexed subgroup cover of a group.
* `Subgroup.infinite_iInter_of_biUnion_eq_univ_of_irredundant`,
  `AddSubgroup.infinite_iInter_of_biUnion_eq_univ_of_irredundant`,
  `Subgroup.infinite_iInf_of_biUnion_eq_univ_of_irredundant`,
  `AddSubgroup.infinite_iInf_of_biUnion_eq_univ_of_irredundant`: B. H. Neumann's lemma for
  `Finset`-indexed irredundant covers of infinite groups.
* `Subgroup.infinite_iInter_of_iUnion_eq_univ_of_irredundant`,
  `AddSubgroup.infinite_iInter_of_iUnion_eq_univ_of_irredundant`,
  `Subgroup.infinite_iInf_of_iUnion_eq_univ_of_irredundant`,
  `AddSubgroup.infinite_iInf_of_iUnion_eq_univ_of_irredundant`: `[Finite ι]`-indexed forms.
* `AddSubgroup.exists_irredundant_proper_cover_zmod_two_prod_int`: non-vacuity witness on the
  infinite group `(ZMod 2 × ZMod 2) × ℤ` covered irredundantly by three proper subgroups with
  infinite intersection.
* `AddSubgroup.not_infinite_iInf_redundant_cover_int`,
  `AddSubgroup.not_infinite_iInf_irredundant_cover_zmod_two_prod`: sharpness witnesses demonstrating
  the necessity of irredundancy and of `[Infinite G]`.

## References

* Martin Brandenburg, *A simple proof of the fundamental theorem of Galois theory*,
  arXiv:2211.07508 (2022) (source licensed under CC BY 4.0).
-/

public section

section MinimalSubcover

private lemma exists_subset_irredundant_biUnion_eq_univ {ι α : Type*} [DecidableEq ι]
    (U : ι → Set α) :
    ∀ n : ℕ, ∀ s : Finset ι, s.card ≤ n → (⋃ i ∈ s, U i) = Set.univ →
      ∃ t ⊆ s, (⋃ i ∈ t, U i) = Set.univ ∧ ∀ j ∈ t, (⋃ i ∈ t.erase j, U i) ≠ Set.univ
  | 0, s, hcard, hcov => by
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact ⟨s, Finset.Subset.refl s, hcov, fun j hj ↦ by simp [hs] at hj⟩
  | n + 1, s, hcard, hcov => by
    by_cases hirr : ∀ j ∈ s, (⋃ i ∈ s.erase j, U i) ≠ Set.univ
    · exact ⟨s, Finset.Subset.refl s, hcov, hirr⟩
    · push Not at hirr
      obtain ⟨j, hj, hcov'⟩ := hirr
      have hsub_card : (s.erase j).card ≤ n := by
        have hlt : (s.erase j).card < s.card := Finset.card_erase_lt_of_mem hj
        omega
      obtain ⟨t, ht_sub, ht_cov, ht_irr⟩ :=
        exists_subset_irredundant_biUnion_eq_univ U n (s.erase j) hsub_card hcov'
      exact ⟨t, ht_sub.trans (Finset.erase_subset j s), ht_cov, ht_irr⟩

end MinimalSubcover

namespace Subgroup

section IrredundantCover

variable {G : Type*} [Group G]

/-- Any `Finset`-indexed family of subgroups covering `G` admits a minimal irredundant subcover.
-/
@[to_additive /-- Any `Finset`-indexed family of additive subgroups covering `G` admits a minimal
irredundant subcover. -/]
theorem exists_subset_irredundant_cover_of_biUnion_eq_univ {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (H : ι → Subgroup G) (hcov : (⋃ i ∈ s, (H i : Set G)) = Set.univ) :
    ∃ t ⊆ s, (⋃ i ∈ t, (H i : Set G)) = Set.univ ∧
      ∀ j ∈ t, (⋃ i ∈ t.erase j, (H i : Set G)) ≠ Set.univ :=
  exists_subset_irredundant_biUnion_eq_univ (fun i ↦ (H i : Set G)) s.card s le_rfl hcov

variable [Infinite G]

@[to_additive]
private lemma exists_subset_card_infinite_iInter {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (H : ι → Subgroup G) (hcov : (⋃ i ∈ s, (H i : Set G)) = Set.univ)
    (hirr : ∀ j ∈ s, (⋃ i ∈ s.erase j, (H i : Set G)) ≠ Set.univ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ s.card →
      ∃ t ⊆ s, t.card = k ∧ (⋂ i ∈ t, (H i : Set G)).Infinite
  | 0, hk1, _ => by omega
  | 1, _, hk_le => by
    have hinf_univ : (Set.univ : Set G).Infinite := Set.infinite_univ
    have hex : ∃ i ∈ s, (H i : Set G).Infinite := by
      by_contra! hfin
      have hcov_fin : (⋃ i ∈ s, (H i : Set G)).Finite :=
        s.finite_toSet.biUnion fun i hi ↦ hfin i hi
      rw [hcov] at hcov_fin
      exact hinf_univ hcov_fin
    obtain ⟨i, hi, hi_inf⟩ := hex
    refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.card_singleton i, ?_⟩
    simpa [Set.biInter_singleton] using hi_inf
  | k + 2, _, hk_le => by
    obtain ⟨t, hts, htc, htinf⟩ :=
      exists_subset_card_infinite_iInter s H hcov hirr (k + 1) (Nat.succ_pos k)
        (Nat.le_of_succ_le hk_le)
    have hsdiff_ne : (s \ t).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hst : s ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard_le : s.card ≤ t.card := Finset.card_le_card hst
      omega
    obtain ⟨j, hj_sdiff⟩ := hsdiff_ne
    have hj_mem : j ∈ s := (Finset.mem_sdiff.mp hj_sdiff).1
    have hj_not : j ∉ t := (Finset.mem_sdiff.mp hj_sdiff).2
    have ht_erase : t ⊆ s.erase j := Finset.subset_erase.mpr ⟨hts, hj_not⟩
    have hsub_union : (⋃ i ∈ t, (H i : Set G)) ⊆ ⋃ i ∈ s.erase j, (H i : Set G) :=
      Set.biUnion_subset_biUnion_left ht_erase
    have hne_univ_t : (⋃ i ∈ t, (H i : Set G)) ≠ Set.univ := fun heq ↦
      hirr j hj_mem (Set.eq_univ_of_univ_subset (heq ▸ hsub_union))
    obtain ⟨b, hb_not⟩ : ∃ b : G, b ∉ ⋃ i ∈ t, (H i : Set G) := by
      by_contra! hall
      exact hne_univ_t (Set.eq_univ_iff_forall.mpr hall)
    have hb_not_each : ∀ i ∈ t, b ∉ H i := fun i hi hbi ↦
      hb_not (Set.mem_biUnion hi hbi)
    let K : Set G := ⋂ i ∈ t, (H i : Set G)
    have hK_mul_not_t : ∀ a ∈ K, ∀ i ∈ t, a * b ∉ H i := by
      intro a ha i hi hab
      have ha_mem : a ∈ H i := Set.mem_iInter₂.mp ha i hi
      have hb_mem : b ∈ H i := by
        simpa [inv_mul_cancel_left] using (H i).mul_mem ((H i).inv_mem ha_mem) hab
      exact hb_not_each i hi hb_mem
    have hK_subset_union : K ⊆ ⋃ i ∈ s \ t, {a ∈ K | a * b ∈ H i} := by
      intro a ha
      have hab_cov : a * b ∈ ⋃ i ∈ s, (H i : Set G) := hcov ▸ Set.mem_univ (a * b)
      rcases Set.mem_iUnion₂.mp hab_cov with ⟨i, his, habi⟩
      have hi_not_t : i ∉ t := fun hit ↦ hK_mul_not_t a ha i hit habi
      exact Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨his, hi_not_t⟩) ⟨ha, habi⟩
    have hex_i₀ : ∃ i₀ ∈ s \ t, {a ∈ K | a * b ∈ H i₀}.Infinite := by
      by_contra! hfin_fib
      have hK_fin : K.Finite :=
        ((s \ t).finite_toSet.biUnion fun i hi ↦ hfin_fib i hi).subset hK_subset_union
      exact htinf hK_fin
    obtain ⟨i₀, hi₀_sdiff, hS_inf⟩ := hex_i₀
    have hi₀_s : i₀ ∈ s := (Finset.mem_sdiff.mp hi₀_sdiff).1
    have hi₀_not_t : i₀ ∉ t := (Finset.mem_sdiff.mp hi₀_sdiff).2
    let S : Set G := {a ∈ K | a * b ∈ H i₀}
    obtain ⟨a₀, ha₀_S⟩ := hS_inf.nonempty
    have himg_inf : ((fun a ↦ a * a₀⁻¹) '' S).Infinite :=
      hS_inf.image (mul_left_injective a₀⁻¹).injOn
    have himg_sub : (fun a ↦ a * a₀⁻¹) '' S ⊆ ⋂ i ∈ insert i₀ t, (H i : Set G) := by
      rintro _ ⟨a, ha_S, rfl⟩
      rw [Set.mem_iInter₂]
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · have hab : a * b ∈ H i := ha_S.2
        have ha₀b : a₀ * b ∈ H i := ha₀_S.2
        have hdiff : (a * b) * (a₀ * b)⁻¹ ∈ H i := (H i).mul_mem hab ((H i).inv_mem ha₀b)
        simpa [mul_inv_rev, mul_assoc] using hdiff
      · have ha_mem : a ∈ H i := Set.mem_iInter₂.mp ha_S.1 i hit
        have ha₀_mem : a₀ ∈ H i := Set.mem_iInter₂.mp ha₀_S.1 i hit
        exact (H i).mul_mem ha_mem ((H i).inv_mem ha₀_mem)
    refine ⟨insert i₀ t, Finset.insert_subset_iff.mpr ⟨hi₀_s, hts⟩, ?_, himg_inf.mono himg_sub⟩
    rw [Finset.card_insert_of_notMem hi₀_not_t, htc]

/-- **B. H. Neumann's intersection lemma (`Finset`-indexed set intersection form)**: if an infinite
group `G` is covered irredundantly by finitely many subgroups `H i` (`i ∈ s`), then the
intersection `⋂ i ∈ s, (H i : Set G)` is infinite. -/
@[to_additive /-- **B. H. Neumann's intersection lemma (`Finset`-indexed set intersection form)**:
if an infinite additive group `G` is covered irredundantly by finitely many additive subgroups
`H i` (`i ∈ s`), then the intersection `⋂ i ∈ s, (H i : Set G)` is infinite. -/]
theorem infinite_iInter_of_biUnion_eq_univ_of_irredundant {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (H : ι → Subgroup G) (hcov : (⋃ i ∈ s, (H i : Set G)) = Set.univ)
    (hirr : ∀ j ∈ s, (⋃ i ∈ s.erase j, (H i : Set G)) ≠ Set.univ) :
    (⋂ i ∈ s, (H i : Set G)).Infinite := by
  have hs_pos : 1 ≤ s.card := by
    by_contra hlt
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have h1 : (1 : G) ∈ ⋃ i ∈ s, (H i : Set G) := hcov ▸ Set.mem_univ 1
    simp [hs0] at h1
  obtain ⟨t, hts, htc, htinf⟩ :=
    exists_subset_card_infinite_iInter s H hcov hirr s.card hs_pos le_rfl
  have hteq : t = s := Finset.eq_of_subset_of_card_le hts htc.ge
  rwa [← hteq]

/-- **B. H. Neumann's intersection lemma (`Finset`-indexed `iInf` subgroup form)**: if an infinite
group `G` is covered irredundantly by finitely many subgroups `H i` (`i ∈ s`), then `⨅ i ∈ s, H i`
is infinite. -/
@[to_additive /-- **B. H. Neumann's intersection lemma (`Finset`-indexed `iInf` additive subgroup
form)**: if an infinite additive group `G` is covered irredundantly by finitely many additive
subgroups `H i` (`i ∈ s`), then `⨅ i ∈ s, H i` is infinite. -/]
theorem infinite_iInf_of_biUnion_eq_univ_of_irredundant {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (H : ι → Subgroup G) (hcov : (⋃ i ∈ s, (H i : Set G)) = Set.univ)
    (hirr : ∀ j ∈ s, (⋃ i ∈ s.erase j, (H i : Set G)) ≠ Set.univ) :
    Infinite ↥(⨅ i ∈ s, H i) := by
  have hinf : ((⨅ i ∈ s, H i : Subgroup G) : Set G).Infinite := by
    simpa [coe_iInf] using infinite_iInter_of_biUnion_eq_univ_of_irredundant s H hcov hirr
  exact Set.infinite_coe_iff.mpr hinf

/-- **B. H. Neumann's intersection lemma (`Finite`-indexed set intersection form)**: if an infinite
group `G` is covered irredundantly by a finite family of subgroups `H : ι → Subgroup G`, then
`⋂ i, (H i : Set G)` is infinite. -/
@[to_additive /-- **B. H. Neumann's intersection lemma (`Finite`-indexed set intersection form)**:
if an infinite additive group `G` is covered irredundantly by a finite family of additive subgroups
`H : ι → AddSubgroup G`, then `⋂ i, (H i : Set G)` is infinite. -/]
theorem infinite_iInter_of_iUnion_eq_univ_of_irredundant {ι : Type*} [Finite ι]
    (H : ι → Subgroup G) (hcov : (⋃ i, (H i : Set G)) = Set.univ)
    (hirr : ∀ j, (⋃ (i) (_ : i ≠ j), (H i : Set G)) ≠ Set.univ) :
    (⋂ i, (H i : Set G)).Infinite := by
  classical
  cases nonempty_fintype ι
  have hcov' : (⋃ i ∈ (Finset.univ : Finset ι), (H i : Set G)) = Set.univ := by
    simpa using hcov
  have hirr' : ∀ j ∈ (Finset.univ : Finset ι),
      (⋃ i ∈ (Finset.univ : Finset ι).erase j, (H i : Set G)) ≠ Set.univ := by
    intro j _
    simpa [Finset.mem_erase] using hirr j
  simpa using infinite_iInter_of_biUnion_eq_univ_of_irredundant Finset.univ H hcov' hirr'

/-- **B. H. Neumann's intersection lemma (`Finite`-indexed `iInf` subgroup form)**: if an infinite
group `G` is covered irredundantly by a finite family of subgroups `H : ι → Subgroup G`, then
`⨅ i, H i` is infinite. -/
@[to_additive /-- **B. H. Neumann's intersection lemma (`Finite`-indexed `iInf` additive subgroup
form)**: if an infinite additive group `G` is covered irredundantly by a finite family of additive
subgroups `H : ι → AddSubgroup G`, then `⨅ i, H i` is infinite. -/]
theorem infinite_iInf_of_iUnion_eq_univ_of_irredundant {ι : Type*} [Finite ι]
    (H : ι → Subgroup G) (hcov : (⋃ i, (H i : Set G)) = Set.univ)
    (hirr : ∀ j, (⋃ (i) (_ : i ≠ j), (H i : Set G)) ≠ Set.univ) :
    Infinite ↥(⨅ i, H i) := by
  have hinf : ((⨅ i, H i : Subgroup G) : Set G).Infinite := by
    simpa [coe_iInf] using infinite_iInter_of_iUnion_eq_univ_of_irredundant H hcov hirr
  exact Set.infinite_coe_iff.mpr hinf

end IrredundantCover

end Subgroup

namespace AddSubgroup

section Witnesses

private def zmodTwoSubgroup (c : Fin 3) : AddSubgroup (ZMod 2 × ZMod 2) :=
  if c = 0 then (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker
  else if c = 1 then (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker
  else (AddMonoidHom.fst (ZMod 2) (ZMod 2) - AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker

private lemma zmodTwoSubgroup_cover :
    (⋃ i : Fin 3, (zmodTwoSubgroup i : Set (ZMod 2 × ZMod 2))) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ Set.mem_iUnion.mpr ?_
  fin_cases x <;> fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, show (1 : ZMod 2) - 1 = 0 from sub_self 1⟩

private lemma zmodTwoSubgroup_irred (j : Fin 3) :
    (⋃ (i : Fin 3) (_ : i ≠ j), (zmodTwoSubgroup i : Set (ZMod 2 × ZMod 2))) ≠ Set.univ := by
  intro heq
  fin_cases j
  · have hmem : ((0, 1) : ZMod 2 × ZMod 2) ∈
        ⋃ (i : Fin 3) (_ : i ≠ 0), (zmodTwoSubgroup i : Set (ZMod 2 × ZMod 2)) :=
      heq ▸ Set.mem_univ (0, 1)
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hij, hi⟩
    fin_cases i
    · exact hij rfl
    · simp [zmodTwoSubgroup, mem_prod] at hi
    · simp [zmodTwoSubgroup] at hi
  · have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈
        ⋃ (i : Fin 3) (_ : i ≠ 1), (zmodTwoSubgroup i : Set (ZMod 2 × ZMod 2)) :=
      heq ▸ Set.mem_univ (1, 0)
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hij, hi⟩
    fin_cases i
    · simp [zmodTwoSubgroup, mem_prod] at hi
    · exact hij rfl
    · simp [zmodTwoSubgroup] at hi
  · have hmem : ((1, 1) : ZMod 2 × ZMod 2) ∈
        ⋃ (i : Fin 3) (_ : i ≠ 2), (zmodTwoSubgroup i : Set (ZMod 2 × ZMod 2)) :=
      heq ▸ Set.mem_univ (1, 1)
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hij, hi⟩
    fin_cases i
    · simp [zmodTwoSubgroup, mem_prod] at hi
    · simp [zmodTwoSubgroup, mem_prod] at hi
    · exact hij rfl

/-- Positive non-trivial witness on the infinite group `(ZMod 2 × ZMod 2) × ℤ`: there exist three
proper additive subgroups forming an irredundant cover whose common intersection is infinite. -/
theorem exists_irredundant_proper_cover_zmod_two_prod_int :
    ∃ H : Fin 3 → AddSubgroup ((ZMod 2 × ZMod 2) × ℤ),
      (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set ((ZMod 2 × ZMod 2) × ℤ))) = Set.univ ∧
        (∀ j, (⋃ (i) (_ : i ≠ j), (H i : Set ((ZMod 2 × ZMod 2) × ℤ))) ≠ Set.univ) ∧
        Infinite ↥(⨅ i, H i) := by
  let H : Fin 3 → AddSubgroup ((ZMod 2 × ZMod 2) × ℤ) := fun i ↦ (zmodTwoSubgroup i).prod ⊤
  have hproper : ∀ i, H i ≠ ⊤ := by
    intro i htop
    have hmem : ∀ p : ZMod 2 × ZMod 2, p ∈ zmodTwoSubgroup i := fun p ↦ by
      have hp : (p, (0 : ℤ)) ∈ H i := htop ▸ AddSubgroup.mem_top _
      exact hp.1
    fin_cases i
    · exact one_ne_zero (hmem (1, 0))
    · exact one_ne_zero (hmem (0, 1))
    · have h10 : (1 : ZMod 2) - 0 = 0 := hmem (1, 0)
      rw [sub_zero] at h10
      exact one_ne_zero h10
  have hcov : (⋃ i, (H i : Set ((ZMod 2 × ZMod 2) × ℤ))) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun ⟨p, n⟩ ↦ ?_
    have hp : p ∈ ⋃ i : Fin 3, (zmodTwoSubgroup i : Set (ZMod 2 × ZMod 2)) :=
      zmodTwoSubgroup_cover ▸ Set.mem_univ p
    rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨hi, trivial⟩⟩
  have hirr : ∀ j, (⋃ (i) (_ : i ≠ j), (H i : Set ((ZMod 2 × ZMod 2) × ℤ))) ≠ Set.univ := by
    intro j heq
    apply zmodTwoSubgroup_irred j
    refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    have hp : (p, (0 : ℤ)) ∈
        ⋃ (i : Fin 3) (_ : i ≠ j), (H i : Set ((ZMod 2 × ZMod 2) × ℤ)) :=
      heq ▸ Set.mem_univ (p, 0)
    rcases Set.mem_iUnion₂.mp hp with ⟨i, hij, hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hij, hi.1⟩
  exact ⟨H, hproper, hcov, hirr, infinite_iInf_of_iUnion_eq_univ_of_irredundant H hcov hirr⟩

/-- Sharpness witness against dropping irredundancy: in the infinite group `ℤ`, the redundant
two-subgroup cover `H 0 = ⊤`, `H 1 = ⊥` covers `ℤ`, yet `⊤ ⊓ ⊥ = ⊥` is finite. -/
theorem not_infinite_iInf_redundant_cover_int :
    let H : Bool → AddSubgroup ℤ := fun b ↦ cond b ⊤ ⊥
    (⋃ b, (H b : Set ℤ)) = Set.univ ∧ ¬ Infinite ↥(⨅ b, H b) := by
  let H : Bool → AddSubgroup ℤ := fun b ↦ cond b ⊤ ⊥
  refine ⟨Set.eq_univ_iff_forall.mpr fun n ↦ Set.mem_iUnion.mpr ⟨true, trivial⟩, fun hinf ↦ ?_⟩
  have hbot : (⨅ b, H b) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact (mem_iInf.mp hx) false
  have hsub : Subsingleton ↥(⨅ b, H b) := hbot ▸ inferInstance
  exact False.elim (not_finite (↥(⨅ b, H b)))

/-- Sharpness witness against dropping `[Infinite G]`: in the finite group `ZMod 2 × ZMod 2`,
there exist three proper additive subgroups covering `ZMod 2 × ZMod 2` irredundantly whose
intersection is not infinite. -/
theorem not_infinite_iInf_irredundant_cover_zmod_two_prod :
    ∃ H : Fin 3 → AddSubgroup (ZMod 2 × ZMod 2),
      (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set (ZMod 2 × ZMod 2))) = Set.univ ∧
        (∀ j, (⋃ (i) (_ : i ≠ j), (H i : Set (ZMod 2 × ZMod 2))) ≠ Set.univ) ∧
        ¬ Infinite ↥(⨅ i, H i) := by
  refine ⟨zmodTwoSubgroup, fun i htop ↦ ?_, zmodTwoSubgroup_cover, zmodTwoSubgroup_irred,
    fun _ ↦ ?_⟩
  · fin_cases i
    · have h : ((1, 0) : ZMod 2 × ZMod 2) ∈ zmodTwoSubgroup 0 := htop ▸ mem_top _
      exact one_ne_zero h
    · have h : ((0, 1) : ZMod 2 × ZMod 2) ∈ zmodTwoSubgroup 1 := htop ▸ mem_top _
      exact one_ne_zero h
    · have h : ((1, 0) : ZMod 2 × ZMod 2) ∈ zmodTwoSubgroup 2 := htop ▸ mem_top _
      change (1 : ZMod 2) - 0 = 0 at h
      rw [sub_zero] at h
      exact one_ne_zero h
  · exact not_finite ↥(⨅ i : Fin 3, zmodTwoSubgroup i)

end Witnesses

end AddSubgroup

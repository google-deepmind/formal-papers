module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

import Mathlib.Analysis.Real.Cardinality

/-!
# Biorthogonal Clique Posets and Shanin–Knaster Support-Disjoint Posets

This module develops finite biorthogonal clique posets (`Module.BiorthogonalPoset`,
`NormedSpace.BiorthogonalPoset`) and finite support-disjoint posets (`Order.SupportDisjointPoset`)
ordered by reverse inclusion without decidable-equality assumptions, establishes the Zorn maximal
strong antichain refinement lemma and transfinite $\mathsf{MA}(\aleph_1)$ extraction principle
for `ccc` finite-set forcing preorders, proves `MA(ℵ₁)` extraction of `ℵ₁`-sized biorthogonal
systems from `ccc` clique posets, and proves via Shanin's uncountable $\Delta$-system lemma that
support-disjoint posets satisfy Knaster's condition (`Order.HasKnasterCondition`) whenever diagonal
footprint overlaps are point-countable:

1. **Zorn antichain refinement and transfinite `MA(ℵ₁)` subset extraction**:
   `Order.exists_countable_isForcingAntichain_subset_and_isDenseSet` refines any downward-dense set
   in a `ccc` preorder to the downward cone of a countable strong antichain, and
   `Order.exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom` extracts under `MA(ℵ₁)` an
   `ℵ₁`-sized subset of the union of a generic filter whenever every condition admits uncountably
   many one-point extensions.
2. **Algebraic and continuous finite biorthogonal clique posets**:
   `Module.BiorthogonalPoset` and `NormedSpace.BiorthogonalPoset` (related by the order isomorphism
   `NormedSpace.BiorthogonalPoset.toModuleOrderIso`) characterize compatibility by union closure,
   convert filters into biorthogonal subfamilies on their union, and extract `ℵ₁`-sized biorthogonal
   subsystems under `MA(ℵ₁)`.
3. **Support-disjoint posets and Shanin–Knaster theorem**:
   `Order.SupportDisjointPoset S F` satisfies `Order.HasKnasterCondition` and
   `Order.HasCountableChainCondition` whenever all footprints `S i, F i : Set Γ` are finite and
   every diagonal overlap fiber `{i : ι | γ ∈ F i ∩ S i}` is countable, paired with a `[Nontrivial]`
   sharpness counterexample when point-countable diagonal overlap is omitted.

## Main declarations

- `Order.exists_countable_isForcingAntichain_subset_and_isDenseSet`,
  `Order.exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom`
- `Module.BiorthogonalPoset`, `Module.compatible_biorthogonalPoset_iff`,
  `Module.BiorthogonalPoset.pfilterUnion`, `Module.BiorthogonalPoset.isBiorthogonal_pfilterUnion`,
  `Module.BiorthogonalPoset.exists_mk_eq_aleph_one_isBiorthogonal_of_martinsAxiom`
- `NormedSpace.BiorthogonalPoset`, `NormedSpace.BiorthogonalPoset.toModuleOrderIso`,
  `NormedSpace.compatible_biorthogonalPoset_iff`,
  `NormedSpace.BiorthogonalPoset.pfilterUnion`,
  `NormedSpace.BiorthogonalPoset.isBiorthogonal_pfilterUnion`,
  `NormedSpace.BiorthogonalPoset.exists_mk_eq_aleph_one_isBiorthogonal_of_martinsAxiom`
- `Order.SupportDisjointPoset`, `Order.compatible_supportDisjointPoset_iff`,
  `Order.SupportDisjointPoset.hasKnasterCondition`,
  `Order.SupportDisjointPoset.hasCountableChainCondition`,
  `Order.exists_nontrivial_supportDisjointPoset_not_ccc`
-/

public section

open Filter Set

universe u v w

/-! ### Zorn antichain refinement and transfinite `MA(ℵ₁)` subset extraction -/

private lemma mk_omega_one_toType :
    Cardinal.mk (Ordinal.omega 1 : Ordinal.{u}).ToType = Cardinal.aleph 1 := by
  simp

private lemma not_countable_omega_one_toType :
    ¬ Countable (Ordinal.omega 1 : Ordinal.{u}).ToType := by
  intro hcnt
  have hle : Cardinal.mk (Ordinal.omega 1 : Ordinal.{u}).ToType ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0
  rw [mk_omega_one_toType] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

namespace Order

/-- In any preorder `P` satisfying the countable chain condition, every downward-dense set
`D : Set P` contains a countable forcing antichain `A ⊆ D` whose downward cone
`{q : P | ∃ a ∈ A, q ≤ a}` is downward dense in `P`. -/
theorem exists_countable_isForcingAntichain_subset_and_isDenseSet {P : Type u} [Preorder P]
    [hccc : HasCountableChainCondition P] {D : Set P} (hD : IsDenseSet D) :
    ∃ A : Set P, A ⊆ D ∧ A.Countable ∧ IsForcingAntichain A ∧
      IsDenseSet {q : P | ∃ a ∈ A, q ≤ a} := by
  let 𝒜 : Set (Set P) := {A : Set P | A ⊆ D ∧ IsForcingAntichain A}
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      obtain ⟨s, hsc, hxs⟩ := Set.mem_sUnion.mp hx
      exact (hc hsc).1 hxs
    · rw [isForcingAntichain_iff]
      intro x hx y hy hxy
      obtain ⟨s₁, hs₁, hxs₁⟩ := Set.mem_sUnion.mp hx
      obtain ⟨s₂, hs₂, hys₂⟩ := Set.mem_sUnion.mp hy
      rcases eq_or_ne s₁ s₂ with rfl | hne
      · exact (isForcingAntichain_iff.mp (hc hs₁).2) hxs₁ hys₂ hxy
      · rcases hch hs₁ hs₂ hne with hsub | hsub
        · exact (isForcingAntichain_iff.mp (hc hs₂).2) (hsub hxs₁) hys₂ hxy
        · exact (isForcingAntichain_iff.mp (hc hs₁).2) hxs₁ (hsub hys₂) hxy
  obtain ⟨A, ⟨hAD, hA_anti⟩, hA_max⟩ := zorn_subset 𝒜 hchain
  refine ⟨A, hAD, hccc.countable_of_isForcingAntichain hA_anti, hA_anti,
    isDenseSet_iff.mpr fun p ↦ ?_⟩
  obtain ⟨p', hp'D, hp'p⟩ := isDenseSet_iff.mp hD p
  have hcompat : ∃ a ∈ A, Compatible p' a := by
    by_contra hall
    push Not at hall
    have hp'_notMem : p' ∉ A := fun hp'A ↦ hall p' hp'A (Compatible.refl p')
    have hins_mem : insert p' A ∈ 𝒜 := by
      refine ⟨Set.insert_subset hp'D hAD, isForcingAntichain_iff.mpr ?_⟩
      exact Set.pairwise_insert.mpr ⟨isForcingAntichain_iff.mp hA_anti, fun a ha _ ↦
        ⟨incompatible_iff.mpr (hall a ha), (incompatible_iff.mpr (hall a ha)).symm⟩⟩
    exact hp'_notMem (hA_max hins_mem (Set.subset_insert p' A) (Set.mem_insert p' A))
  obtain ⟨a, haA, hcompat_a⟩ := hcompat
  obtain ⟨q, hqp', hqa⟩ := compatible_iff.mp hcompat_a
  exact ⟨q, ⟨a, haA, hqa⟩, hqp'.trans hp'p⟩

/-- **Transfinite `MA(ℵ₁)` extraction on finite-carrier `ccc` preorders**: if `P : Type u` is a
nonempty `ccc` preorder equipped with finite index footprints `carrier : P → Set ι` such that for
every `s : P` uncountably many indices `i : ι` belong to `carrier t` for some extension `t ≤ s`,
then under `MA(ℵ₁)` there exist an order filter `G : Order.PFilter P` and a subset `J : Set ι` of
exact cardinality `ℵ₁` contained in `⋃ s ∈ G, carrier s`. -/
theorem exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom {P ι : Type u}
    [Preorder P] [Nonempty P] [HasCountableChainCondition P]
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (carrier : P → Set ι) (hfin : ∀ s : P, (carrier s).Finite)
    (hext : ∀ s : P, ¬ {i : ι | ∃ t : P, t ≤ s ∧ i ∈ carrier t}.Countable) :
    ∃ (G : Order.PFilter P) (J : Set ι),
      J ⊆ (⋃ s ∈ (G : Set P), carrier s) ∧
        Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable := by
  let Ω : Type u := (Ordinal.omega 1 : Ordinal.{u}).ToType
  have hD_dense : ∀ {C : Set ι}, C.Countable →
      IsDenseSet {t : P | (carrier t \ C).Nonempty} := by
    intro C hC
    refine isDenseSet_iff.mpr fun s ↦ ?_
    have hdiff_ne : ({i : ι | ∃ t : P, t ≤ s ∧ i ∈ carrier t} \ C).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro hemp
      exact hext s (hC.mono (Set.sdiff_eq_empty.mp hemp))
    obtain ⟨i, ⟨t, hts, hit⟩, hiC⟩ := hdiff_ne
    exact ⟨t, ⟨i, hit, hiC⟩, hts⟩
  let C_of : ∀ (ξ : Ω), (∀ η : Ω, η < ξ → {A : Set P // A.Countable}) → Set ι :=
    fun ξ ih ↦ ⋃ p : {η : Ω // η < ξ}, ⋃ t ∈ (ih p.val p.property).val, carrier t
  have hC_cnt : ∀ (ξ : Ω) (ih : ∀ η : Ω, η < ξ → {A : Set P // A.Countable}),
      (C_of ξ ih).Countable := by
    intro ξ ih
    let ξo := Ordinal.ToType.toOrd ξ
    have : Countable (Set.Iio ξo.val) :=
        (Cardinal.countable_Iio_of_lt_omega_one ξo.property).to_subtype
    have hinj : Function.Injective (fun p : {η : Ω // η < ξ} ↦
        (⟨(Ordinal.ToType.toOrd p.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr p.property⟩ :
          Set.Iio ξo.val)) := by
      intro p q hpq
      have hval : (Ordinal.ToType.toOrd p.val).val = (Ordinal.ToType.toOrd q.val).val :=
        congrArg (Subtype.val : Set.Iio ξo.val → _) hpq
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext hval))
    have : Countable {η : Ω // η < ξ} := hinj.countable
    exact Set.countable_iUnion fun p ↦ (ih p.val p.property).property.biUnion fun t _ ↦
        (hfin t).countable
  let step : ∀ (ξ : Ω), (∀ η : Ω, η < ξ → {A : Set P // A.Countable}) →
      {A : Set P // A.Countable} := fun ξ ih ↦
    let hex := exists_countable_isForcingAntichain_subset_and_isDenseSet
      (hD_dense (hC_cnt ξ ih))
    ⟨hex.choose, hex.choose_spec.2.1⟩
  let A_pack : Ω → {A : Set P // A.Countable} := WellFounded.fix wellFounded_lt step
  have hA_spec : ∀ ξ : Ω,
      (A_pack ξ).val ⊆ {t : P | (carrier t \ C_of ξ (fun η _ ↦ A_pack η)).Nonempty} ∧
        IsDenseSet {q : P | ∃ a ∈ (A_pack ξ).val, q ≤ a} := by
    intro ξ
    have hfix : A_pack ξ = step ξ (fun η _ ↦ A_pack η) :=
      WellFounded.fix_eq wellFounded_lt step ξ
    have hex_spec :=
      (exists_countable_isForcingAntichain_subset_and_isDenseSet
        (hD_dense (hC_cnt ξ (fun η _ ↦ A_pack η)))).choose_spec
    have hval : (A_pack ξ).val = (step ξ (fun η _ ↦ A_pack η)).val := congrArg Subtype.val hfix
    dsimp only [step] at hval
    rw [← hval] at hex_spec
    exact ⟨hex_spec.1, hex_spec.2.2.2⟩
  let Dtilde : Ω → Set P := fun ξ ↦ {q : P | ∃ a ∈ (A_pack ξ).val, q ≤ a}
  let 𝒟 : Set (Set P) := Set.range Dtilde
  have h𝒟_dense : ∀ D ∈ 𝒟, IsDenseSet D := by
    rintro _ ⟨ξ, rfl⟩
    exact (hA_spec ξ).2
  have h𝒟_mk : Cardinal.mk 𝒟 ≤ (Cardinal.aleph 1 : Cardinal.{u}) :=
    Cardinal.mk_range_le.trans (mk_omega_one_toType.{u}).le
  obtain ⟨G, hG⟩ := (Cardinal.martinsAxiom_iff.mp hma) P inferInstance 𝒟 h𝒟_dense h𝒟_mk
  have hex_idx : ∀ ξ : Ω, ∃ i : ι,
      (∃ a ∈ (A_pack ξ).val, a ∈ G ∧ i ∈ carrier a) ∧
        i ∉ C_of ξ (fun η _ ↦ A_pack η) := by
    intro ξ
    obtain ⟨q, ⟨a, haA, hqa⟩, hqG⟩ := PFilter.isGeneric_iff.mp hG (Dtilde ξ) ⟨ξ, rfl⟩
    have haG : a ∈ G := G.mem_of_le hqa hqG
    obtain ⟨i, hia, hiC⟩ := (hA_spec ξ).1 haA
    exact ⟨i, ⟨a, haA, haG, hia⟩, hiC⟩
  choose idx hidx_mem hidx_notMem using hex_idx
  have hidx_lt_ne : ∀ {η ξ : Ω}, η < ξ → idx η ≠ idx ξ := by
    intro η ξ hlt heq
    obtain ⟨a, haA, -, hia⟩ := hidx_mem η
    have hmemC : idx η ∈ C_of ξ (fun ζ _ ↦ A_pack ζ) :=
      Set.mem_iUnion.mpr ⟨⟨η, hlt⟩, Set.mem_biUnion haA hia⟩
    exact hidx_notMem ξ (heq ▸ hmemC)
  have hidx_inj : Function.Injective idx := by
    intro η ξ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hidx_lt_ne hlt heq
    · exact hidx_lt_ne hgt heq.symm
  refine ⟨G, Set.range idx, ?_, ?_, ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨a, -, haG, hia⟩ := hidx_mem ξ
    exact Set.mem_biUnion haG hia
  · rw [← (Equiv.ofInjective idx hidx_inj).cardinal_eq, mk_omega_one_toType.{u}]
  · intro hcnt
    have : Countable (Set.range idx) := hcnt.to_subtype
    have : Countable Ω := (Set.rangeFactorization_injective.mpr hidx_inj).countable
    exact not_countable_omega_one_toType.{u} inferInstance

end Order

/-! ### Finite biorthogonal clique posets (`Module` and `NormedSpace`) -/

namespace Module

section BiorthogonalPoset

variable {R : Type v} {M : Type w} {ι : Type u} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Algebraic finite biorthogonal clique poset** `P(x, f)`: finite subsets `s : Set ι` on which
off-diagonal evaluations `f i (x j)` vanish (`i ≠ j`), ordered by reverse inclusion `t ≤ s ↔ s ⊆ t`
without requiring `[DecidableEq ι]`. -/
@[ext]
structure BiorthogonalPoset (x : ι → M) (f : ι → Module.Dual R M) : Type u where
  /-- Underlying finite set of indices. -/
  carrier : Set ι
  /-- Finiteness of the index condition. -/
  finite_carrier : carrier.Finite
  /-- Off-diagonal vanishing `f i (x j) = 0` for distinct `i, j ∈ carrier`. -/
  apply_eq_zero : carrier.Pairwise fun i j ↦ f i (x j) = 0

namespace BiorthogonalPoset

variable {x : ι → M} {f : ι → Module.Dual R M}

/-- `SetLike` membership of indices in a condition `s : Module.BiorthogonalPoset x f`. -/
instance instSetLike : SetLike (BiorthogonalPoset x f) ι where
  coe := carrier
  coe_injective _ _ h := BiorthogonalPoset.ext h

@[simp, grind =]
theorem coe_mk (s : Set ι) (hfin : s.Finite) (hpw : s.Pairwise fun i j ↦ f i (x j) = 0) :
    ((⟨s, hfin, hpw⟩ : BiorthogonalPoset x f) : Set ι) = s := by
  rfl

@[grind =]
theorem mem_carrier_iff {s : BiorthogonalPoset x f} {i : ι} : i ∈ s.carrier ↔ i ∈ s := by
  rfl

@[simp]
theorem carrier_eq_coe (s : BiorthogonalPoset x f) : s.carrier = (s : Set ι) := by
  rfl

/-- Reverse-inclusion partial order on `Module.BiorthogonalPoset x f`
(`t ≤ s ↔ (s : Set ι) ⊆ t`). -/
instance instPartialOrder : PartialOrder (BiorthogonalPoset x f) where
  le t s := (s : Set ι) ⊆ (t : Set ι)
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := SetLike.ext' (Subset.antisymm h₂ h₁)

@[simp, grind =]
theorem le_iff {t s : BiorthogonalPoset x f} : t ≤ s ↔ (s : Set ι) ⊆ (t : Set ι) := by
  rfl

/-- The empty condition `∅` in `Module.BiorthogonalPoset x f`. -/
def empty : BiorthogonalPoset x f where
  carrier := ∅
  finite_carrier := Set.finite_empty
  apply_eq_zero := Set.pairwise_empty _

theorem empty_def :
    (empty : BiorthogonalPoset x f) = ⟨∅, Set.finite_empty, Set.pairwise_empty _⟩ := by
  rfl

@[simp, grind =]
theorem coe_empty : ((empty : BiorthogonalPoset x f) : Set ι) = ∅ := by
  rfl

@[simp]
theorem notMem_empty (i : ι) : i ∉ (empty : BiorthogonalPoset x f) := by
  change i ∉ ((empty : BiorthogonalPoset x f) : Set ι)
  rw [coe_empty]
  exact Set.notMem_empty i

/-- `empty` is the top (weakest) condition of `Module.BiorthogonalPoset x f`. -/
instance instOrderTop : OrderTop (BiorthogonalPoset x f) where
  top := empty
  le_top s := by
    rw [le_iff, coe_empty]
    exact Set.empty_subset (s : Set ι)

@[simp]
theorem top_eq_empty : (⊤ : BiorthogonalPoset x f) = empty := by
  rfl

/-- `Module.BiorthogonalPoset x f` is always inhabited by `empty`. -/
instance instInhabited : Inhabited (BiorthogonalPoset x f) :=
  ⟨empty⟩

/-- Singleton condition `{i}` in `Module.BiorthogonalPoset x f`. -/
def singleton (i : ι) : BiorthogonalPoset x f where
  carrier := {i}
  finite_carrier := Set.finite_singleton i
  apply_eq_zero := Set.pairwise_singleton i _

theorem singleton_def (i : ι) :
    (singleton i : BiorthogonalPoset x f) =
      ⟨{i}, Set.finite_singleton i, Set.pairwise_singleton i _⟩ := by
  rfl

@[simp, grind =]
theorem coe_singleton (i : ι) : ((singleton i : BiorthogonalPoset x f) : Set ι) = {i} := by
  rfl

@[simp, grind =]
theorem mem_singleton_iff {i j : ι} : j ∈ (singleton i : BiorthogonalPoset x f) ↔ j = i := by
  change j ∈ ((singleton i : BiorthogonalPoset x f) : Set ι) ↔ j = i
  rw [coe_singleton, Set.mem_singleton_iff]

/-- Over any nonempty index type `ι`, `Module.BiorthogonalPoset x f` is nontrivial (`∅ ≠ {i}`). -/
instance instNontrivial [Nonempty ι] : Nontrivial (BiorthogonalPoset x f) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨empty, singleton i, fun h ↦ ?_⟩
  have heq : ((empty : BiorthogonalPoset x f) : Set ι) = (singleton i : Set ι) :=
    congrArg SetLike.coe h
  rw [coe_empty, coe_singleton] at heq
  exact (Set.singleton_nonempty i).ne_empty heq.symm

/-- Union of all conditions in an order filter `G : Order.PFilter (BiorthogonalPoset x f)`. -/
def pfilterUnion (G : Order.PFilter (BiorthogonalPoset x f)) : Set ι :=
  ⋃ s ∈ (G : Set (BiorthogonalPoset x f)), (s : Set ι)

theorem pfilterUnion_def (G : Order.PFilter (BiorthogonalPoset x f)) :
    pfilterUnion G = ⋃ s ∈ (G : Set (BiorthogonalPoset x f)), (s : Set ι) := by
  rfl

@[simp, grind =]
theorem mem_pfilterUnion_iff {G : Order.PFilter (BiorthogonalPoset x f)} {i : ι} :
    i ∈ pfilterUnion G ↔ ∃ s ∈ G, i ∈ s := by
  simp [pfilterUnion_def]

/-- For every filter `G` on `Module.BiorthogonalPoset x f`, if `f i (x i) = 1` on `ι`, then the
restricted family `(x, f)` on `pfilterUnion G` is algebraically biorthogonal. -/
theorem isBiorthogonal_pfilterUnion (hdiag : ∀ i, f i (x i) = 1)
    (G : Order.PFilter (BiorthogonalPoset x f)) :
    Module.IsBiorthogonal (fun i : pfilterUnion G ↦ x i.val)
        (fun i : pfilterUnion G ↦ f i.val) := by
  refine Module.isBiorthogonal_iff.mpr ⟨fun i ↦ hdiag i.val, fun i j hij ↦ ?_⟩
  obtain ⟨s, hsG, his⟩ := mem_pfilterUnion_iff.mp i.property
  obtain ⟨t, htG, hjt⟩ := mem_pfilterUnion_iff.mp j.property
  obtain ⟨r, -, hrs, hrt⟩ := G.directed s hsG t htG
  exact r.apply_eq_zero (le_iff.mp hrs his) (le_iff.mp hrt hjt) (Subtype.coe_ne_coe.mpr hij)

/-- **Forcing `ℵ₁`-sized algebraic biorthogonal systems from `ccc` clique posets**: if
`f i (x i) = 1` for all `i : ι`, `Module.BiorthogonalPoset x f` satisfies `ccc`, and every condition
`s` admits uncountably many admissible one-point clique extensions `insert i s`, then under
`MA(ℵ₁)` there exists a subset `J : Set ι` of exact cardinality `ℵ₁` on which `(x, f)` is
biorthogonal. -/
theorem exists_mk_eq_aleph_one_isBiorthogonal_of_martinsAxiom
    [Order.HasCountableChainCondition (BiorthogonalPoset x f)]
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hdiag : ∀ i, f i (x i) = 1)
    (hext : ∀ s : BiorthogonalPoset x f,
      ¬ {i : ι | (insert i (s : Set ι)).Pairwise fun a b ↦ f a (x b) = 0}.Countable) :
    ∃ J : Set ι, Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable ∧
      Module.IsBiorthogonal (fun i : J ↦ x i.val) (fun i : J ↦ f i.val) := by
  have hext' : ∀ s : BiorthogonalPoset x f,
      ¬ {i : ι | ∃ t : BiorthogonalPoset x f, t ≤ s ∧ i ∈ (t : Set ι)}.Countable := by
    intro s hcnt
    refine hext s (hcnt.mono fun i hpw ↦ ?_)
    let t : BiorthogonalPoset x f := ⟨insert i (s : Set ι), s.finite_carrier.insert i, hpw⟩
    exact ⟨t, le_iff.mpr (Set.subset_insert i (s : Set ι)), Set.mem_insert i (s : Set ι)⟩
  obtain ⟨G, J, hJ_sub, hJ_mk, hJ_unc⟩ :=
    Order.exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom hma
      (fun s : BiorthogonalPoset x f ↦ (s : Set ι)) (fun s ↦ s.finite_carrier) hext'
  have hbiG := isBiorthogonal_pfilterUnion hdiag G
  exact ⟨J, hJ_mk, hJ_unc,
    hbiG.comp_injective (g := Set.inclusion hJ_sub) (Set.inclusion_injective hJ_sub)⟩

end BiorthogonalPoset

/-- Two conditions `s, t : Module.BiorthogonalPoset x f` are compatible in the reverse-inclusion
order if and only if `(s : Set ι) ∪ t` satisfies off-diagonal vanishing. -/
@[simp high, grind =]
theorem compatible_biorthogonalPoset_iff {x : ι → M} {f : ι → Module.Dual R M}
    {s t : BiorthogonalPoset x f} :
    Order.Compatible s t ↔ ((s : Set ι) ∪ (t : Set ι)).Pairwise fun i j ↦ f i (x j) = 0 := by
  rw [Order.compatible_iff]
  refine ⟨fun ⟨r, hrs, hrt⟩ ↦ r.apply_eq_zero.mono (Set.union_subset hrs hrt), fun hpw ↦ ?_⟩
  exact ⟨⟨(s : Set ι) ∪ (t : Set ι), s.finite_carrier.union t.finite_carrier, hpw⟩,
    Set.subset_union_left, Set.subset_union_right⟩

end BiorthogonalPoset

end Module

namespace NormedSpace

section BiorthogonalPoset

variable {𝕜 : Type v} {E : Type w} {ι : Type u} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Continuous finite biorthogonal clique poset** `P(x, f)`: finite subsets `s : Set ι` on which
off-diagonal continuous dual evaluations `f i (x j)` vanish (`i ≠ j`), ordered by reverse inclusion
`t ≤ s ↔ s ⊆ t` without `[DecidableEq ι]`. -/
@[ext]
structure BiorthogonalPoset (x : ι → E) (f : ι → StrongDual 𝕜 E) : Type u where
  /-- Underlying finite set of indices. -/
  carrier : Set ι
  /-- Finiteness of the index condition. -/
  finite_carrier : carrier.Finite
  /-- Off-diagonal vanishing `f i (x j) = 0` for distinct `i, j ∈ carrier`. -/
  apply_eq_zero : carrier.Pairwise fun i j ↦ f i (x j) = 0

namespace BiorthogonalPoset

variable {x : ι → E} {f : ι → StrongDual 𝕜 E}

/-- `SetLike` membership of indices in a condition `s : NormedSpace.BiorthogonalPoset x f`. -/
instance instSetLike : SetLike (BiorthogonalPoset x f) ι where
  coe := carrier
  coe_injective _ _ h := BiorthogonalPoset.ext h

@[simp, grind =]
theorem coe_mk (s : Set ι) (hfin : s.Finite) (hpw : s.Pairwise fun i j ↦ f i (x j) = 0) :
    ((⟨s, hfin, hpw⟩ : BiorthogonalPoset x f) : Set ι) = s := by
  rfl

@[grind =]
theorem mem_carrier_iff {s : BiorthogonalPoset x f} {i : ι} : i ∈ s.carrier ↔ i ∈ s := by
  rfl

@[simp]
theorem carrier_eq_coe (s : BiorthogonalPoset x f) : s.carrier = (s : Set ι) := by
  rfl

/-- Reverse-inclusion partial order on `NormedSpace.BiorthogonalPoset x f`
(`t ≤ s ↔ (s : Set ι) ⊆ t`). -/
instance instPartialOrder : PartialOrder (BiorthogonalPoset x f) where
  le t s := (s : Set ι) ⊆ (t : Set ι)
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := SetLike.ext' (Subset.antisymm h₂ h₁)

@[simp, grind =]
theorem le_iff {t s : BiorthogonalPoset x f} : t ≤ s ↔ (s : Set ι) ⊆ (t : Set ι) := by
  rfl

/-- Order isomorphism identifying `NormedSpace.BiorthogonalPoset x f` with the underlying algebraic
clique poset `Module.BiorthogonalPoset x (fun i ↦ (f i : E →ₗ[𝕜] 𝕜))`. -/
def toModuleOrderIso (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    BiorthogonalPoset x f ≃o Module.BiorthogonalPoset x (fun i ↦ (f i : E →ₗ[𝕜] 𝕜)) where
  toFun s := ⟨s.carrier, s.finite_carrier, s.apply_eq_zero⟩
  invFun s := ⟨s.carrier, s.finite_carrier, s.apply_eq_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem toModuleOrderIso_def (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    toModuleOrderIso x f =
      ⟨⟨fun s ↦ ⟨s.carrier, s.finite_carrier, s.apply_eq_zero⟩,
        fun s ↦ ⟨s.carrier, s.finite_carrier, s.apply_eq_zero⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ := by
  rfl

@[simp, grind =]
theorem coe_toModuleOrderIso_apply (s : BiorthogonalPoset x f) :
    ((toModuleOrderIso x f s : Module.BiorthogonalPoset x (fun i ↦ (f i : E →ₗ[𝕜] 𝕜))) : Set ι) =
      (s : Set ι) := by
  rfl

@[simp, grind =]
theorem coe_toModuleOrderIso_symm_apply
    (s : Module.BiorthogonalPoset x (fun i ↦ (f i : E →ₗ[𝕜] 𝕜))) :
    (((toModuleOrderIso x f).symm s : BiorthogonalPoset x f) : Set ι) = (s : Set ι) := by
  rfl

/-- The empty condition `∅` in `NormedSpace.BiorthogonalPoset x f`. -/
def empty : BiorthogonalPoset x f where
  carrier := ∅
  finite_carrier := Set.finite_empty
  apply_eq_zero := Set.pairwise_empty _

theorem empty_def :
    (empty : BiorthogonalPoset x f) = ⟨∅, Set.finite_empty, Set.pairwise_empty _⟩ := by
  rfl

@[simp, grind =]
theorem coe_empty : ((empty : BiorthogonalPoset x f) : Set ι) = ∅ := by
  rfl

/-- `empty` is the top (weakest) condition of `NormedSpace.BiorthogonalPoset x f`. -/
instance instOrderTop : OrderTop (BiorthogonalPoset x f) where
  top := empty
  le_top s := by
    rw [le_iff, coe_empty]
    exact Set.empty_subset (s : Set ι)

@[simp]
theorem top_eq_empty : (⊤ : BiorthogonalPoset x f) = empty := by
  rfl

/-- `NormedSpace.BiorthogonalPoset x f` is always inhabited by `empty`. -/
instance instInhabited : Inhabited (BiorthogonalPoset x f) :=
  ⟨empty⟩

/-- Singleton condition `{i}` in `NormedSpace.BiorthogonalPoset x f`. -/
def singleton (i : ι) : BiorthogonalPoset x f where
  carrier := {i}
  finite_carrier := Set.finite_singleton i
  apply_eq_zero := Set.pairwise_singleton i _

theorem singleton_def (i : ι) :
    (singleton i : BiorthogonalPoset x f) =
      ⟨{i}, Set.finite_singleton i, Set.pairwise_singleton i _⟩ := by
  rfl

@[simp, grind =]
theorem coe_singleton (i : ι) : ((singleton i : BiorthogonalPoset x f) : Set ι) = {i} := by
  rfl

/-- Over any nonempty index type `ι`, `NormedSpace.BiorthogonalPoset x f` is nontrivial. -/
instance instNontrivial [Nonempty ι] : Nontrivial (BiorthogonalPoset x f) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨empty, singleton i, fun h ↦ ?_⟩
  have heq : ((empty : BiorthogonalPoset x f) : Set ι) = (singleton i : Set ι) :=
    congrArg SetLike.coe h
  rw [coe_empty, coe_singleton] at heq
  exact (Set.singleton_nonempty i).ne_empty heq.symm

/-- Union of all conditions in an order filter `G : Order.PFilter (BiorthogonalPoset x f)`. -/
def pfilterUnion (G : Order.PFilter (BiorthogonalPoset x f)) : Set ι :=
  ⋃ s ∈ (G : Set (BiorthogonalPoset x f)), (s : Set ι)

theorem pfilterUnion_def (G : Order.PFilter (BiorthogonalPoset x f)) :
    pfilterUnion G = ⋃ s ∈ (G : Set (BiorthogonalPoset x f)), (s : Set ι) := by
  rfl

@[simp, grind =]
theorem mem_pfilterUnion_iff {G : Order.PFilter (BiorthogonalPoset x f)} {i : ι} :
    i ∈ pfilterUnion G ↔ ∃ s ∈ G, i ∈ s := by
  simp [pfilterUnion_def]

/-- For every filter `G` on `NormedSpace.BiorthogonalPoset x f`, if `f i (x i) = 1` on `ι`, then the
restricted family `(x, f)` on `pfilterUnion G` is a continuous biorthogonal system. -/
theorem isBiorthogonal_pfilterUnion (hdiag : ∀ i, f i (x i) = 1)
    (G : Order.PFilter (BiorthogonalPoset x f)) :
    NormedSpace.IsBiorthogonal (fun i : pfilterUnion G ↦ x i.val)
      (fun i : pfilterUnion G ↦ f i.val) := by
  refine NormedSpace.isBiorthogonal_iff.mpr ⟨fun i ↦ hdiag i.val, fun i j hij ↦ ?_⟩
  obtain ⟨s, hsG, his⟩ := mem_pfilterUnion_iff.mp i.property
  obtain ⟨t, htG, hjt⟩ := mem_pfilterUnion_iff.mp j.property
  obtain ⟨r, -, hrs, hrt⟩ := G.directed s hsG t htG
  exact r.apply_eq_zero (le_iff.mp hrs his) (le_iff.mp hrt hjt) (Subtype.coe_ne_coe.mpr hij)

/-- **Forcing `ℵ₁`-sized continuous biorthogonal systems from `ccc` clique posets**: if
`f i (x i) = 1` for all `i : ι`, `NormedSpace.BiorthogonalPoset x f` satisfies `ccc`, and every
condition `s` admits uncountably many admissible one-point clique extensions `insert i s`, then
under `MA(ℵ₁)` there exists a subset `J : Set ι` of exact cardinality `ℵ₁` on which `(x, f)` is a
continuous biorthogonal system. -/
theorem exists_mk_eq_aleph_one_isBiorthogonal_of_martinsAxiom
    [Order.HasCountableChainCondition (BiorthogonalPoset x f)]
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hdiag : ∀ i, f i (x i) = 1)
    (hext : ∀ s : BiorthogonalPoset x f,
      ¬ {i : ι | (insert i (s : Set ι)).Pairwise fun a b ↦ f a (x b) = 0}.Countable) :
    ∃ J : Set ι, Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable ∧
      NormedSpace.IsBiorthogonal (fun i : J ↦ x i.val) (fun i : J ↦ f i.val) := by
  have hext' : ∀ s : BiorthogonalPoset x f,
      ¬ {i : ι | ∃ t : BiorthogonalPoset x f, t ≤ s ∧ i ∈ (t : Set ι)}.Countable := by
    intro s hcnt
    refine hext s (hcnt.mono fun i hpw ↦ ?_)
    let t : BiorthogonalPoset x f := ⟨insert i (s : Set ι), s.finite_carrier.insert i, hpw⟩
    exact ⟨t, le_iff.mpr (Set.subset_insert i (s : Set ι)), Set.mem_insert i (s : Set ι)⟩
  obtain ⟨G, J, hJ_sub, hJ_mk, hJ_unc⟩ :=
    Order.exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom hma
      (fun s : BiorthogonalPoset x f ↦ (s : Set ι)) (fun s ↦ s.finite_carrier) hext'
  have hbiG := isBiorthogonal_pfilterUnion hdiag G
  exact ⟨J, hJ_mk, hJ_unc,
    hbiG.comp_injective (g := Set.inclusion hJ_sub) (Set.inclusion_injective hJ_sub)⟩

end BiorthogonalPoset

/-- Two conditions `s, t : NormedSpace.BiorthogonalPoset x f` are compatible in the
reverse-inclusion order if and only if `(s : Set ι) ∪ t` satisfies off-diagonal vanishing. -/
@[simp high, grind =]
theorem compatible_biorthogonalPoset_iff {x : ι → E} {f : ι → StrongDual 𝕜 E}
    {s t : BiorthogonalPoset x f} :
    Order.Compatible s t ↔ ((s : Set ι) ∪ (t : Set ι)).Pairwise fun i j ↦ f i (x j) = 0 := by
  rw [Order.compatible_iff]
  refine ⟨fun ⟨r, hrs, hrt⟩ ↦ r.apply_eq_zero.mono (Set.union_subset hrs hrt), fun hpw ↦ ?_⟩
  exact ⟨⟨(s : Set ι) ∪ (t : Set ι), s.finite_carrier.union t.finite_carrier, hpw⟩,
    Set.subset_union_left, Set.subset_union_right⟩

end BiorthogonalPoset

end NormedSpace

/-! ### Support-disjoint posets and Shanin–Knaster property -/

namespace Order

section SupportDisjointPoset

variable {ι : Type u} {Γ : Type v}

/-- **Support-disjoint poset** `P_supp(S, F)`: finite subsets `s : Set ι` such that `F i` and `S j`
are disjoint for all distinct `i, j ∈ s`, ordered by reverse inclusion `t ≤ s ↔ s ⊆ t` without
requiring `[DecidableEq ι]` or `[DecidableEq Γ]`. -/
@[ext]
structure SupportDisjointPoset (S F : ι → Set Γ) : Type u where
  /-- Underlying finite set of indices. -/
  carrier : Set ι
  /-- Finiteness of the index condition. -/
  finite_carrier : carrier.Finite
  /-- Off-diagonal disjointness `Disjoint (F i) (S j)` for distinct `i, j ∈ carrier`. -/
  disjoint_offDiag : carrier.Pairwise fun i j ↦ Disjoint (F i) (S j)

namespace SupportDisjointPoset

variable {S F : ι → Set Γ}

/-- `SetLike` membership of indices in a condition `s : Order.SupportDisjointPoset S F`. -/
instance instSetLike : SetLike (SupportDisjointPoset S F) ι where
  coe := carrier
  coe_injective _ _ h := SupportDisjointPoset.ext h

@[simp, grind =]
theorem coe_mk (s : Set ι) (hfin : s.Finite) (hpw : s.Pairwise fun i j ↦ Disjoint (F i) (S j)) :
    ((⟨s, hfin, hpw⟩ : SupportDisjointPoset S F) : Set ι) = s := by
  rfl

@[grind =]
theorem mem_carrier_iff {s : SupportDisjointPoset S F} {i : ι} : i ∈ s.carrier ↔ i ∈ s := by
  rfl

@[simp]
theorem carrier_eq_coe (s : SupportDisjointPoset S F) : s.carrier = (s : Set ι) := by
  rfl

/-- Reverse-inclusion partial order on `Order.SupportDisjointPoset S F`
(`t ≤ s ↔ (s : Set ι) ⊆ t`). -/
instance instPartialOrder : PartialOrder (SupportDisjointPoset S F) where
  le t s := (s : Set ι) ⊆ (t : Set ι)
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := SetLike.ext' (Subset.antisymm h₂ h₁)

@[simp, grind =]
theorem le_iff {t s : SupportDisjointPoset S F} : t ≤ s ↔ (s : Set ι) ⊆ (t : Set ι) := by
  rfl

/-- The empty condition `∅` in `Order.SupportDisjointPoset S F`. -/
def empty : SupportDisjointPoset S F where
  carrier := ∅
  finite_carrier := Set.finite_empty
  disjoint_offDiag := Set.pairwise_empty _

theorem empty_def :
    (empty : SupportDisjointPoset S F) = ⟨∅, Set.finite_empty, Set.pairwise_empty _⟩ := by
  rfl

@[simp, grind =]
theorem coe_empty : ((empty : SupportDisjointPoset S F) : Set ι) = ∅ := by
  rfl

/-- `empty` is the top (weakest) condition of `Order.SupportDisjointPoset S F`. -/
instance instOrderTop : OrderTop (SupportDisjointPoset S F) where
  top := empty
  le_top s := by
    rw [le_iff, coe_empty]
    exact Set.empty_subset (s : Set ι)

@[simp]
theorem top_eq_empty : (⊤ : SupportDisjointPoset S F) = empty := by
  rfl

/-- `Order.SupportDisjointPoset S F` is always inhabited by `empty`. -/
instance instInhabited : Inhabited (SupportDisjointPoset S F) :=
  ⟨empty⟩

/-- Singleton condition `{i}` in `Order.SupportDisjointPoset S F`. -/
def singleton (i : ι) : SupportDisjointPoset S F where
  carrier := {i}
  finite_carrier := Set.finite_singleton i
  disjoint_offDiag := Set.pairwise_singleton i _

theorem singleton_def (i : ι) :
    (singleton i : SupportDisjointPoset S F) =
      ⟨{i}, Set.finite_singleton i, Set.pairwise_singleton i _⟩ := by
  rfl

@[simp, grind =]
theorem coe_singleton (i : ι) : ((singleton i : SupportDisjointPoset S F) : Set ι) = {i} := by
  rfl

/-- Over any nonempty index type `ι`, `Order.SupportDisjointPoset S F` is nontrivial. -/
instance instNontrivial [Nonempty ι] : Nontrivial (SupportDisjointPoset S F) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨empty, singleton i, fun h ↦ ?_⟩
  have heq : ((empty : SupportDisjointPoset S F) : Set ι) = (singleton i : Set ι) :=
    congrArg SetLike.coe h
  rw [coe_empty, coe_singleton] at heq
  exact (Set.singleton_nonempty i).ne_empty heq.symm

/-- Union of all conditions in an order filter `G : Order.PFilter (SupportDisjointPoset S F)`. -/
def pfilterUnion (G : Order.PFilter (SupportDisjointPoset S F)) : Set ι :=
  ⋃ s ∈ (G : Set (SupportDisjointPoset S F)), (s : Set ι)

theorem pfilterUnion_def (G : Order.PFilter (SupportDisjointPoset S F)) :
    pfilterUnion G = ⋃ s ∈ (G : Set (SupportDisjointPoset S F)), (s : Set ι) := by
  rfl

@[simp, grind =]
theorem mem_pfilterUnion_iff {G : Order.PFilter (SupportDisjointPoset S F)} {i : ι} :
    i ∈ pfilterUnion G ↔ ∃ s ∈ G, i ∈ s := by
  simp [pfilterUnion_def]

/-- Any two distinct indices in `pfilterUnion G` have disjoint dual/primal footprints. -/
theorem pairwise_disjoint_pfilterUnion (G : Order.PFilter (SupportDisjointPoset S F)) :
    (pfilterUnion G).Pairwise fun i j ↦ Disjoint (F i) (S j) := by
  intro i hi j hj hij
  obtain ⟨s, hsG, his⟩ := mem_pfilterUnion_iff.mp hi
  obtain ⟨t, htG, hjt⟩ := mem_pfilterUnion_iff.mp hj
  obtain ⟨r, -, hrs, hrt⟩ := G.directed s hsG t htG
  exact r.disjoint_offDiag (le_iff.mp hrs his) (le_iff.mp hrt hjt) hij

end SupportDisjointPoset

/-- Two conditions `s, t : Order.SupportDisjointPoset S F` are compatible in the reverse-inclusion
order if and only if `(s : Set ι) ∪ t` satisfies off-diagonal footprint disjointness. -/
@[simp high, grind =]
theorem compatible_supportDisjointPoset_iff {S F : ι → Set Γ}
    {s t : SupportDisjointPoset S F} :
    Compatible s t ↔ ((s : Set ι) ∪ (t : Set ι)).Pairwise fun i j ↦ Disjoint (F i) (S j) := by
  rw [compatible_iff]
  refine ⟨fun ⟨r, hrs, hrt⟩ ↦ r.disjoint_offDiag.mono (Set.union_subset hrs hrt), fun hpw ↦ ?_⟩
  exact ⟨⟨(s : Set ι) ∪ (t : Set ι), s.finite_carrier.union t.finite_carrier, hpw⟩,
    Set.subset_union_left, Set.subset_union_right⟩

/-- **Knaster Property of Support-Disjoint Posets**: if `S, F : ι → Set Γ` assign finite coordinate
footprints with point-countable diagonal overlap (`{i : ι | γ ∈ F i ∩ S i}.Countable` for every
`γ : Γ`), then `Order.SupportDisjointPoset S F` satisfies `Order.HasKnasterCondition`. -/
theorem SupportDisjointPoset.hasKnasterCondition {S F : ι → Set Γ}
    (hS : ∀ i, (S i).Finite) (hF : ∀ i, (F i).Finite)
    (hoverlap : ∀ γ : Γ, {i : ι | γ ∈ F i ∩ S i}.Countable) :
    HasKnasterCondition (SupportDisjointPoset S F) where
  exists_uncountable_pairwise_compatible U hU := by
    obtain ⟨rI, U₁, _, hU₁_sub, hU₁_unc, hU₁_pw⟩ :=
      Set.exists_uncountable_pairwise_inter_eq_of_finite hU
        (F := fun s : SupportDisjointPoset S F ↦ (s : Set ι)) fun s _ ↦ s.finite_carrier
    let out : SupportDisjointPoset S F → Set ι := fun s ↦ (s : Set ι) \ rI
    let A : SupportDisjointPoset S F → Set Γ := fun s ↦ ⋃ i ∈ out s, F i
    let B : SupportDisjointPoset S F → Set Γ := fun s ↦ ⋃ i ∈ out s, S i
    let H : SupportDisjointPoset S F → Set Γ := fun s ↦ A s ∪ B s
    have hH_fin : ∀ s ∈ U₁, (H s).Finite := fun s _ ↦
      ((s.finite_carrier.sdiff).biUnion fun i _ ↦ hF i).union
        ((s.finite_carrier.sdiff).biUnion fun i _ ↦ hS i)
    have hAB_diag : ∀ (s : SupportDisjointPoset S F) {γ : Γ},
        γ ∈ A s ∩ B s → ∃ i ∈ out s, γ ∈ F i ∩ S i := by
      intro s γ ⟨hγA, hγB⟩
      obtain ⟨i, hi, hγFi⟩ := Set.mem_iUnion₂.mp hγA
      obtain ⟨j, hj, hγSj⟩ := Set.mem_iUnion₂.mp hγB
      rcases eq_or_ne i j with rfl | hij
      · exact ⟨i, hi, hγFi, hγSj⟩
      · exact False.elim (Set.disjoint_left.mp (s.disjoint_offDiag hi.1 hj.1 hij) hγFi hγSj)
    obtain ⟨rΓ, U₂, hrΓ_fin, hU₂_sub, hU₂_unc, hU₂_pw⟩ :=
      Set.exists_uncountable_pairwise_inter_eq_of_finite hU₁_unc (F := H) hH_fin
    let Zγ : Γ → Set (SupportDisjointPoset S F) := fun γ ↦ {s ∈ U₂ | γ ∈ A s ∩ B s}
    have hZγ_cnt : ∀ γ ∈ rΓ, (Zγ γ).Countable := by
      intro γ _
      have hex : ∀ s : Zγ γ, ∃ i : {i : ι | γ ∈ F i ∩ S i}, i.val ∈ out s.val := by
        intro s
        obtain ⟨i, hi_out, hi_ov⟩ := hAB_diag s.val s.property.2
        exact ⟨⟨i, hi_ov⟩, hi_out⟩
      choose pick hpick using hex
      have hpick_inj : Function.Injective pick := by
        intro s₁ s₂ heq
        by_contra hne
        have hne_val : s₁.val ≠ s₂.val := fun h ↦ hne (Subtype.ext h)
        have hinter : (s₁.val : Set ι) ∩ (s₂.val : Set ι) = rI :=
          hU₁_pw (hU₂_sub s₁.property.1) (hU₂_sub s₂.property.1) hne_val
        have hi₁ : (pick s₁).val ∈ out s₁.val := hpick s₁
        have hi₂ : (pick s₁).val ∈ out s₂.val := heq ▸ hpick s₂
        have hmem_rI : (pick s₁).val ∈ rI := hinter ▸ ⟨hi₁.1, hi₂.1⟩
        exact hi₁.2 hmem_rI
      have : Countable {i : ι | γ ∈ F i ∩ S i} := (hoverlap γ).to_subtype
      have : Countable (Zγ γ) := hpick_inj.countable
      exact Set.countable_coe_iff.mp inferInstance
    let Z : Set (SupportDisjointPoset S F) := ⋃ γ ∈ rΓ, Zγ γ
    have hZ_cnt : Z.Countable := hrΓ_fin.countable.biUnion hZγ_cnt
    let U₃ : Set (SupportDisjointPoset S F) := U₂ \ Z
    have hU₃_unc : ¬ U₃.Countable := fun hcnt ↦
      hU₂_unc ((hcnt.union hZ_cnt).mono fun s hs ↦ by
        by_cases hsZ : s ∈ Z
        · exact Or.inr hsZ
        · exact Or.inl ⟨hs, hsZ⟩)
    have : Finite rΓ := hrΓ_fin.to_subtype
    let trace : SupportDisjointPoset S F → Set rΓ × Set rΓ := fun s ↦
      ((Subtype.val : rΓ → Γ) ⁻¹' A s, (Subtype.val : rΓ → Γ) ⁻¹' B s)
    obtain ⟨⟨Astar, Bstar⟩, hV_unc⟩ := Set.exists_uncountable_fiber_of_finite hU₃_unc trace
    let V : Set (SupportDisjointPoset S F) := {s ∈ U₃ | trace s = (Astar, Bstar)}
    refine ⟨V, (Set.sep_subset _ _).trans (Set.sdiff_subset.trans (hU₂_sub.trans hU₁_sub)),
      hV_unc, fun s hs t ht hst ↦ ?_⟩
    have hsU₂ : s ∈ U₂ := hs.1.1
    have htU₂ : t ∈ U₂ := ht.1.1
    have hinter_I : (s : Set ι) ∩ (t : Set ι) = rI := hU₁_pw (hU₂_sub hsU₂) (hU₂_sub htU₂) hst
    have hdisj_star : Disjoint Astar Bstar := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      have hfst : (Subtype.val : rΓ → Γ) ⁻¹' A s = Astar := congrArg Prod.fst hs.2
      have hsnd : (Subtype.val : rΓ → Γ) ⁻¹' B s = Bstar := congrArg Prod.snd hs.2
      have hxA' : x.val ∈ A s := by
        rw [← hfst] at hxA
        exact hxA
      have hxB' : x.val ∈ B s := by
        rw [← hsnd] at hxB
        exact hxB
      exact hs.1.2 (Set.mem_biUnion x.property ⟨hsU₂, hxA', hxB'⟩)
    have hcross : ∀ {p₁ p₂ : SupportDisjointPoset S F}, p₁ ∈ V → p₂ ∈ V → p₁ ≠ p₂ →
        ∀ i ∈ out p₁, ∀ j ∈ out p₂, Disjoint (F i) (S j) := by
      intro p₁ p₂ hp₁ hp₂ hp₁₂ i hi j hj
      rw [Set.disjoint_left]
      intro γ hγFi hγSj
      have hγAu : γ ∈ A p₁ := Set.mem_biUnion hi hγFi
      have hγBv : γ ∈ B p₂ := Set.mem_biUnion hj hγSj
      have hγ_rΓ : γ ∈ rΓ :=
        (hU₂_pw hp₁.1.1 hp₂.1.1 hp₁₂) ▸ ⟨Or.inl hγAu, Or.inr hγBv⟩
      have hfst_u : (Subtype.val : rΓ → Γ) ⁻¹' A p₁ = Astar := congrArg Prod.fst hp₁.2
      have hsnd_v : (Subtype.val : rΓ → Γ) ⁻¹' B p₂ = Bstar := congrArg Prod.snd hp₂.2
      have hmemA : (⟨γ, hγ_rΓ⟩ : rΓ) ∈ Astar := by
        rw [← hfst_u]
        exact hγAu
      have hmemB : (⟨γ, hγ_rΓ⟩ : rΓ) ∈ Bstar := by
        rw [← hsnd_v]
        exact hγBv
      exact Set.disjoint_left.mp hdisj_star hmemA hmemB
    rw [compatible_supportDisjointPoset_iff]
    intro i hi j hj hij
    rcases hi with his | hit
    · rcases hj with hjs | hjt
      · exact s.disjoint_offDiag his hjs hij
      · by_cases hit' : i ∈ (t : Set ι)
        · exact t.disjoint_offDiag hit' hjt hij
        · by_cases hjs' : j ∈ (s : Set ι)
          · exact s.disjoint_offDiag his hjs' hij
          · have hi_out : i ∈ out s := ⟨his, fun hir ↦ hit' (hinter_I.symm ▸ hir).2⟩
            have hj_out : j ∈ out t := ⟨hjt, fun hjr ↦ hjs' (hinter_I.symm ▸ hjr).1⟩
            exact hcross hs ht hst i hi_out j hj_out
    · rcases hj with hjs | hjt
      · by_cases his' : i ∈ (s : Set ι)
        · exact s.disjoint_offDiag his' hjs hij
        · by_cases hjt' : j ∈ (t : Set ι)
          · exact t.disjoint_offDiag hit hjt' hij
          · have hi_out : i ∈ out t := ⟨hit, fun hir ↦ his' (hinter_I.symm ▸ hir).1⟩
            have hj_out : j ∈ out s := ⟨hjs, fun hjr ↦ hjt' (hinter_I.symm ▸ hjr).2⟩
            exact hcross ht hs hst.symm i hi_out j hj_out
      · exact t.disjoint_offDiag hit hjt hij

/-- Under finite footprints with point-countable diagonal overlap, `Order.SupportDisjointPoset S F`
satisfies the countable chain condition. -/
theorem SupportDisjointPoset.hasCountableChainCondition {S F : ι → Set Γ}
    (hS : ∀ i, (S i).Finite) (hF : ∀ i, (F i).Finite)
    (hoverlap : ∀ γ : Γ, {i : ι | γ ∈ F i ∩ S i}.Countable) :
    HasCountableChainCondition (SupportDisjointPoset S F) :=
  (SupportDisjointPoset.hasKnasterCondition hS hF hoverlap).hasCountableChainCondition

/-- Sharpness witness for `SupportDisjointPoset.hasKnasterCondition`: without point-countable
diagonal overlap, setting `S i = {0}` and `F i = {0}` on `Fin 2` over `ℝ` produces a nontrivial
uncountable `SupportDisjointPoset` that fails both `HasCountableChainCondition` and
`HasKnasterCondition`. -/
theorem exists_nontrivial_supportDisjointPoset_not_ccc :
    ∃ (S F : ℝ → Set (Fin 2)),
      (∀ i, (S i).Finite) ∧ (∀ i, (F i).Finite) ∧
        Nontrivial (SupportDisjointPoset S F) ∧
        ¬ HasCountableChainCondition (SupportDisjointPoset S F) ∧
        ¬ HasKnasterCondition (SupportDisjointPoset S F) := by
  let S : ℝ → Set (Fin 2) := fun _ ↦ {(0 : Fin 2)}
  let F : ℝ → Set (Fin 2) := fun _ ↦ {(0 : Fin 2)}
  have hnot_ccc : ¬ HasCountableChainCondition (SupportDisjointPoset S F) := by
    intro hccc
    let A : Set (SupportDisjointPoset S F) := Set.range SupportDisjointPoset.singleton
    have hA_anti : IsForcingAntichain A := by
      rw [isForcingAntichain_iff]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      refine incompatible_iff.mpr fun hcompat ↦ ?_
      have hij : i ≠ j := fun h ↦ hne (congrArg SupportDisjointPoset.singleton h)
      rw [compatible_supportDisjointPoset_iff, SupportDisjointPoset.coe_singleton,
        SupportDisjointPoset.coe_singleton] at hcompat
      have hdisj := hcompat (Or.inl (Set.mem_singleton i)) (Or.inr (Set.mem_singleton j)) hij
      exact Set.disjoint_left.mp hdisj (Set.mem_singleton 0) (Set.mem_singleton 0)
    have hA_cnt : A.Countable := hccc.countable_of_isForcingAntichain hA_anti
    have hsing_inj : Function.Injective (SupportDisjointPoset.singleton (S := S) (F := F)) := by
      intro i j h
      have heq : ((SupportDisjointPoset.singleton i : SupportDisjointPoset S F) : Set ℝ) =
          (SupportDisjointPoset.singleton j : Set ℝ) := congrArg SetLike.coe h
      rw [SupportDisjointPoset.coe_singleton, SupportDisjointPoset.coe_singleton] at heq
      exact Set.singleton_injective heq
    have : Countable A := hA_cnt.to_subtype
    have hR_cnt : Countable ℝ := (Set.rangeFactorization_injective.mpr hsing_inj).countable
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR_cnt)
  exact ⟨S, F, fun _ ↦ Set.finite_singleton 0, fun _ ↦ Set.finite_singleton 0,
    inferInstance, hnot_ccc, fun hK ↦ hnot_ccc hK.hasCountableChainCondition⟩

end SupportDisjointPoset

end Order

end

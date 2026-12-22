module

public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom

import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.Cardinal.UlamMatrix

/-!
# Moore Mapping Reflection Poset on $\omega_3$

Construction and properness proof (under standard Lean axioms) for the Mapping Reflection forcing
`Forcing.MappingReflection.MrpCond r` on $\omega_3$, parametrized by a real `r : ℕ → Bool`,
using a canonical ladder system on countable limit ordinals and a countable stationary
partition of $\omega_1$ extracted from the canonical Ulam matrix.

## Main declarations

- `Forcing.MappingReflection.Ω₁`, `Forcing.MappingReflection.Ω₂`,
  `Forcing.MappingReflection.Ω₃`, `Forcing.MappingReflection.emb13`,
  `Forcing.MappingReflection.emb23`, `Forcing.MappingReflection.emb12`:
  ordinal carriers $\omega_1, \omega_2, \omega_3$ and initial-segment embeddings.
- `Forcing.MappingReflection.canonLadder`, `Forcing.MappingReflection.canonStat`,
  `Forcing.MappingReflection.statIdx`: canonical ladders and stationary partition of $\omega_1$.
- `Forcing.MappingReflection.otOfCountable`, `Forcing.MappingReflection.collapseOfCountable`,
  `Forcing.MappingReflection.ot1`, `Forcing.MappingReflection.ot2`,
  `Forcing.MappingReflection.ot3`:
  Mostowski collapse of countable subsets of $\omega_3$ into $\omega_1$ and trace order types.
- `Forcing.MappingReflection.Sigma0`, `Forcing.MappingReflection.Sigma1`,
  `Forcing.MappingReflection.SigmaR`: open-stationary reflection targets.
- `Forcing.MappingReflection.MrpCond`, `Forcing.MappingReflection.singletonCond`,
  `Forcing.MappingReflection.oneStepExt`: the Mapping Reflection forcing poset and basic
  conditions/extensions.
- `Forcing.MappingReflection.exists_club_strong_master`: strong master-condition club lemma.
- `Forcing.MappingReflection.isProper_mrpCond`: properness of `MrpCond r`.
-/

open scoped Cardinal Ordinal

universe u

namespace Forcing

namespace MappingReflection

/-! ### 1. Ordinal Carriers $\omega_1 \subseteq \omega_2 \subseteq \omega_3$ and Regularity -/

@[expose] public section

/-- Canonical well-ordered carrier of order type $\omega_1$ in `Type u`. -/
abbrev Ω₁ : Type u := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType

/-- Canonical well-ordered carrier of order type $\omega_2$ in `Type u`. -/
abbrev Ω₂ : Type u := (Cardinal.aleph 2 : Cardinal.{u}).ord.ToType

/-- Canonical well-ordered carrier of order type $\omega_3$ in `Type u`. -/
abbrev Ω₃ : Type u := (Cardinal.aleph 3 : Cardinal.{u}).ord.ToType

end

private lemma aleph_succ_nat (n : ℕ) :
    Order.succ (Cardinal.aleph (n : Ordinal.{u})) =
      Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u}) := by
  rw [Cardinal.succ_aleph]
  norm_cast

private lemma isRegular_aleph_nat (n : ℕ) :
    (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).IsRegular := by
  rw [← aleph_succ_nat n]
  exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph (n : Ordinal.{u}))

@[expose] public section

/-- Strict inequality $\aleph_1 < \aleph_2$. -/
lemma aleph1_lt_aleph2 : (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.aleph 2 := by
  have h : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph]; norm_num
  rw [← h]
  exact Order.lt_succ _

/-- Strict inequality $\aleph_2 < \aleph_3$. -/
lemma aleph2_lt_aleph3 : (Cardinal.aleph 2 : Cardinal.{u}) < Cardinal.aleph 3 := by
  have h : Order.succ (Cardinal.aleph 2 : Cardinal.{u}) = Cardinal.aleph 3 := by
    rw [Cardinal.succ_aleph]; norm_num
  rw [← h]
  exact Order.lt_succ _

end

private lemma isRegular_aleph1 : (Cardinal.aleph 1 : Cardinal.{u}).IsRegular := by
  simpa using isRegular_aleph_nat.{u} 0

private lemma isRegular_aleph2 : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular := by
  simpa using isRegular_aleph_nat.{u} 1

private lemma isRegular_aleph3 : (Cardinal.aleph 3 : Cardinal.{u}).IsRegular := by
  simpa using isRegular_aleph_nat.{u} 2

private lemma aleph1_lt_aleph3 : (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.aleph 3 :=
  aleph1_lt_aleph2.trans aleph2_lt_aleph3

private lemma cof_toType_of_isRegular {κ : Cardinal.{u}} (hreg : κ.IsRegular) :
    Order.cof κ.ord.ToType = κ := by
  rw [← Ordinal.cof_type κ.ord.ToType, Ordinal.type_toType, hreg.cof_ord]

private noncomputable def toTypeEmb {a b : Ordinal.{u}} (hab : a ≤ b) : a.ToType ↪o b.ToType :=
  let ea : Set.Iio a ≃o a.ToType := Ordinal.ToType.mk
  let eb : Set.Iio b ≃o b.ToType := Ordinal.ToType.mk
  { toFun := fun x ↦ eb ⟨(ea.symm x).val, lt_of_lt_of_le (ea.symm x).property hab⟩
    inj' := fun x y hxy ↦ by
      have h1 : (⟨(ea.symm x).val, lt_of_lt_of_le (ea.symm x).property hab⟩ : Set.Iio b) =
          ⟨(ea.symm y).val, lt_of_lt_of_le (ea.symm y).property hab⟩ := eb.injective hxy
      have h2 : (ea.symm x).val = (ea.symm y).val :=
        congrArg (Subtype.val : Set.Iio b → Ordinal.{u}) h1
      exact ea.symm.injective (Subtype.ext h2)
    map_rel_iff' := fun {x y} ↦ by
      change eb ⟨(ea.symm x).val, _⟩ ≤ eb ⟨(ea.symm y).val, _⟩ ↔ x ≤ y
      rw [eb.le_iff_le]
      change (ea.symm x).val ≤ (ea.symm y).val ↔ x ≤ y
      exact ea.symm.le_iff_le }

private lemma toTypeEmb_apply {a b : Ordinal.{u}} (hab : a ≤ b) (x : a.ToType) :
    toTypeEmb hab x =
      Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x).val,
        lt_of_lt_of_le (Ordinal.ToType.mk.symm x).property hab⟩ := rfl

private lemma toTypeEmb_initial {a b : Ordinal.{u}} (hab : a ≤ b)
    {x : a.ToType} {y : b.ToType} (hy : y < toTypeEmb hab x) :
    ∃ z : a.ToType, toTypeEmb hab z = y := by
  have h1 : Ordinal.ToType.mk.symm y < Ordinal.ToType.mk.symm (toTypeEmb hab x) :=
    Ordinal.ToType.mk.symm.strictMono hy
  rw [toTypeEmb_apply, OrderIso.symm_apply_apply] at h1
  have hlt : (Ordinal.ToType.mk.symm y).val < (Ordinal.ToType.mk.symm x).val := h1
  refine ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).val,
    hlt.trans (Ordinal.ToType.mk.symm x).property⟩, ?_⟩
  rw [toTypeEmb_apply]
  simp only [OrderIso.symm_apply_apply, Subtype.coe_eta, OrderIso.apply_symm_apply]

public section

/-- Initial-segment order embedding $\omega_1 \hookrightarrow \omega_3$. -/
noncomputable def emb13 : Ω₁.{u} ↪o Ω₃.{u} :=
  toTypeEmb (Cardinal.ord_le_ord.mpr aleph1_lt_aleph3.le)

/-- Initial-segment order embedding $\omega_2 \hookrightarrow \omega_3$. -/
noncomputable def emb23 : Ω₂.{u} ↪o Ω₃.{u} :=
  toTypeEmb (Cardinal.ord_le_ord.mpr aleph2_lt_aleph3.le)

/-- Initial-segment order embedding $\omega_1 \hookrightarrow \omega_2$. -/
noncomputable def emb12 : Ω₁.{u} ↪o Ω₂.{u} :=
  toTypeEmb (Cardinal.ord_le_ord.mpr aleph1_lt_aleph2.le)

/-- Compatibility `emb23 (emb12 x) = emb13 x`. -/
@[simp] lemma emb23_emb12 (x : Ω₁.{u}) : emb23 (emb12 x) = emb13 x := by
  simp only [emb23, emb12, emb13, toTypeEmb_apply, OrderIso.symm_apply_apply]

/-- Every subset of $\kappa$ of cardinality $< \kappa$ (for regular $\kappa$) is strictly bounded
above in $\kappa$. -/
lemma exists_gt_of_card_lt_cof {κ : Cardinal.{u}} (hreg : κ.IsRegular)
    {A : Set κ.ord.ToType} (hA : #A < κ) : ∃ x : κ.ord.ToType, ∀ a ∈ A, a < x := by
  have hcof : Order.cof κ.ord.ToType = κ := cof_toType_of_isRegular hreg
  have hnot : ¬ IsCofinal A := by
    intro hc
    have hle : Order.cof κ.ord.ToType ≤ #A := Order.cof_le hc
    rw [hcof] at hle
    exact not_lt_of_ge hle hA
  exact not_isCofinal_iff.mp hnot

/-- Every countable subset of $\omega_1$ is strictly bounded above. -/
lemma exists_gt_of_countable_Ω₁ {A : Set Ω₁.{u}} (hA : A.Countable) :
    ∃ x : Ω₁.{u}, ∀ a ∈ A, a < x :=
  exists_gt_of_card_lt_cof isRegular_aleph1
    ((Cardinal.le_aleph0_iff_set_countable.mpr hA).trans_lt Cardinal.aleph0_lt_aleph_one)

/-- Every countable subset of $\omega_2$ is strictly bounded above. -/
lemma exists_gt_of_countable_Ω₂ {A : Set Ω₂.{u}} (hA : A.Countable) :
    ∃ x : Ω₂.{u}, ∀ a ∈ A, a < x :=
  exists_gt_of_card_lt_cof isRegular_aleph2
    ((Cardinal.le_aleph0_iff_set_countable.mpr hA).trans_lt
      (Cardinal.aleph0_lt_aleph_one.trans aleph1_lt_aleph2))

/-- Every countable subset of $\omega_3$ is strictly bounded above. -/
lemma exists_gt_of_countable_Ω₃ {A : Set Ω₃.{u}} (hA : A.Countable) :
    ∃ x : Ω₃.{u}, ∀ a ∈ A, a < x :=
  exists_gt_of_card_lt_cof isRegular_aleph3
    ((Cardinal.le_aleph0_iff_set_countable.mpr hA).trans_lt
      (Cardinal.aleph0_lt_aleph_one.trans aleph1_lt_aleph3))

end

private lemma exists_bound_Ω₂_to_Ω₃ (g : Ω₂.{u} → Ω₃.{u}) :
    ∃ γ : Ω₃.{u}, ∀ x : Ω₂.{u}, g x ≤ γ := by
  have hlt : #(Set.range g) < Cardinal.aleph 3 :=
    (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType _)).trans_lt aleph2_lt_aleph3
  obtain ⟨γ, hγ⟩ := exists_gt_of_card_lt_cof isRegular_aleph3 hlt
  exact ⟨γ, fun x ↦ (hγ (g x) ⟨x, rfl⟩).le⟩

private lemma exists_fiber_cofinal_Ω₃_to_Ω₂ (h : Ω₃.{u} → Ω₂.{u}) :
    ∃ γ : Ω₂.{u}, ∀ β : Ω₃.{u}, ∃ y : Ω₃.{u}, β ≤ y ∧ h y = γ := by
  by_contra hnone
  push Not at hnone
  choose bound hbound using hnone
  obtain ⟨y, hy⟩ := exists_bound_Ω₂_to_Ω₃ bound
  exact hbound (h y) y (hy (h y)) rfl

private lemma noMaxOrder_toType_of_isRegular {κ : Cardinal.{u}} (hreg : κ.IsRegular) :
    NoMaxOrder κ.ord.ToType := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : #({x} : Set κ.ord.ToType) < κ := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  obtain ⟨y, hy⟩ := exists_gt_of_card_lt_cof hreg h1
  exact ⟨y, hy x rfl⟩

/-! ### 2. Ladders on Countable Limit Ordinals and Stationary Partition of $\omega_1$ -/

private lemma exists_ladder_Ω₁ (α : Ω₁.{u}) (hα : Order.IsSuccLimit α) :
    ∃ f : ℕ → Ω₁.{u}, StrictMono f ∧ (∀ n, f n < α) ∧ ∀ β < α, ∃ n, β < f n := by
  have hlim : Order.IsLimitElement α := Order.isLimitElement_iff_isSuccLimit.mpr hα
  have hne : (Set.Iio α).Nonempty := hlim.1
  have hcnt : (Set.Iio α).Countable := Set.countable_Iio_aleph_one_toType α
  have : Nonempty (Set.Iio α) := hne.to_subtype
  have : Countable (Set.Iio α) := hcnt.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α)
  have hstep : ∀ x : Set.Iio α, ∃ y : Set.Iio α, x.val < y.val := fun x ↦ by
    obtain ⟨y, hxy, hyα⟩ := hlim.2 x.val x.property
    exact ⟨⟨y, hyα⟩, hxy⟩
  choose nxt hnxt using hstep
  let g : ℕ → Set.Iio α := Nat.rec (e 0) fun n acc ↦
    nxt ⟨max acc.val (e (n + 1)).val, Set.mem_Iio.mpr (max_lt acc.property (e (n + 1)).property)⟩
  refine ⟨fun n ↦ (g n).val, ?_, fun n ↦ (g n).property, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    exact lt_of_le_of_lt (le_max_left (g n).val (e (n + 1)).val) (hnxt _)
  · intro β hβ
    obtain ⟨n, hn⟩ := he ⟨β, hβ⟩
    refine ⟨n + 1, ?_⟩
    have h1 : β ≤ (e n).val := by rw [hn]
    have h2 : (e n).val ≤ (g n).val := by
      cases n with
      | zero => exact le_rfl
      | succ k => exact (le_max_right (g k).val (e (k + 1)).val).trans (hnxt _).le
    exact (h1.trans h2).trans_lt
      (lt_of_le_of_lt (le_max_left (g n).val (e (n + 1)).val) (hnxt _))

public section

/-- Canonical strictly increasing cofinal $\omega$-sequence into a limit ordinal `α : Ω₁`. -/
noncomputable def canonLadder (α : Ω₁.{u}) (hα : Order.IsSuccLimit α) : ℕ → Ω₁.{u} :=
  (exists_ladder_Ω₁ α hα).choose

/-- `canonLadder α hα` is strictly increasing. -/
lemma canonLadder_strictMono (α : Ω₁.{u}) (hα : Order.IsSuccLimit α) :
    StrictMono (canonLadder α hα) :=
  (exists_ladder_Ω₁ α hα).choose_spec.1

/-- Every value of `canonLadder α hα` is strictly below `α`. -/
lemma canonLadder_lt (α : Ω₁.{u}) (hα : Order.IsSuccLimit α) (n : ℕ) :
    canonLadder α hα n < α :=
  (exists_ladder_Ω₁ α hα).choose_spec.2.1 n

/-- `canonLadder α hα` is cofinal below `α`. -/
lemma canonLadder_cofinal (α : Ω₁.{u}) (hα : Order.IsSuccLimit α) {β : Ω₁.{u}}
    (hβ : β < α) : ∃ n : ℕ, β < canonLadder α hα n :=
  (exists_ladder_Ω₁ α hα).choose_spec.2.2 β hβ

end

private lemma exists_nat_isStationary_ulamMatrix (α : Ω₁.{u}) :
    ∃ n : ℕ, IsStationary (Set.ulamMatrixAlephOne.{u} n α) := by
  have hne : Order.cof Ω₁.{u} ≠ ℵ₀ := Order.cof_aleph_one_ord_toType_ne_aleph0.{u}
  by_contra hnot
  push Not at hnot
  have hmem : ∀ n : ℕ, (Set.ulamMatrixAlephOne.{u} n α)ᶜ ∈ Order.clubFilter Ω₁.{u} hne :=
    fun n ↦ Classical.not_not.mp
      ((Order.isStationary_iff_compl_notMem_clubFilter hne).not.mp (hnot n))
  let 𝒮 : Set (Set Ω₁.{u}) := Set.range fun n : ℕ ↦ (Set.ulamMatrixAlephOne.{u} n α)ᶜ
  have hcard : #𝒮 < Order.cof Ω₁.{u} := by
    rw [cof_toType_of_isRegular isRegular_aleph1]
    have hle : #𝒮 ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)
    exact hle.trans_lt Cardinal.aleph0_lt_aleph_one
  have hsInter : ⋂₀ 𝒮 ∈ Order.clubFilter Ω₁.{u} hne :=
    Order.sInter_mem_clubFilter hne hcard (by rintro _ ⟨n, rfl⟩; exact hmem n)
  have heq : ⋂₀ 𝒮 = {β : Ω₁.{u} | β ≤ α} := by
    rw [Set.sInter_range, ← Set.compl_iUnion, Set.compl_iUnion_ulamMatrixAlephOne]
  rw [heq] at hsInter
  obtain ⟨γ, hγ⟩ := (noMaxOrder_toType_of_isRegular isRegular_aleph1).exists_gt α
  have hIci : Set.Ici γ ∈ Order.clubFilter Ω₁.{u} hne := Order.Ici_mem_clubFilter hne γ
  have hemp : ({β : Ω₁.{u} | β ≤ α} ∩ Set.Ici γ) = ∅ := by
    ext β
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hβα hγβ
    exact not_lt_of_ge (hγβ.trans hβα) hγ
  have hbot : (∅ : Set Ω₁.{u}) ∈ Order.clubFilter Ω₁.{u} hne := by
    rw [← hemp]
    exact Filter.inter_mem hsInter hIci
  have : Nonempty Ω₁.{u} := ⟨α⟩
  exact (Order.clubFilter_neBot hne).ne (Filter.empty_mem_iff_bot.mp hbot)

private lemma exists_stationary_partition_Ω₁ :
    ∃ S : ℕ → Set Ω₁.{u},
      Pairwise (Function.onFun Disjoint S) ∧
      (⋃ n : ℕ, S n) = Set.univ ∧
      ∀ n : ℕ, IsStationary (S n) := by
  choose row hrow using exists_nat_isStationary_ulamMatrix.{u}
  have hex : ∃ n₀ : ℕ, (row ⁻¹' {n₀}).Infinite := by
    by_contra hall
    push Not at hall
    have hcnt : (Set.univ : Set Ω₁.{u}).Countable := by
      have huniv : (Set.univ : Set Ω₁.{u}) = ⋃ n : ℕ, row ⁻¹' {n} := by
        ext α; simp
      rw [huniv]
      exact Set.countable_iUnion fun n ↦ (hall n).countable
    have hle : #Ω₁.{u} ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [Cardinal.mk_ord_toType] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  obtain ⟨n₀, hinf⟩ := hex
  let T : Set Ω₁.{u} := row ⁻¹' {n₀}
  have : Infinite T := hinf.to_subtype
  let e : ℕ ↪ T := Infinite.natEmbedding T
  let A : ℕ → Set Ω₁.{u} := fun k ↦ Set.ulamMatrixAlephOne.{u} n₀ (e k).val
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
    Set.pairwise_disjoint_ulamMatrixAlephOne n₀
      (fun heq ↦ hij (e.injective (Subtype.ext heq)))
  have hstat : ∀ k, IsStationary (A k) := fun k ↦ by
    have hk : row (e k).val = n₀ := (e k).property
    simpa [A, hk] using hrow (e k).val
  let R : Set Ω₁.{u} := (⋃ k : ℕ, A k)ᶜ
  let S : ℕ → Set Ω₁.{u} := fun k ↦ if k = 0 then A 0 ∪ R else A k
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := hij.symm
      simp only [S, ↓reduceIte, hj] at hxi hxj
      rcases hxi with hx0 | hxR
      · exact Set.disjoint_left.mp (hdisj hij) hx0 hxj
      · exact hxR (Set.mem_iUnion.mpr ⟨j, hxj⟩)
    · by_cases hj : j = 0
      · subst hj
        simp only [S, ↓reduceIte, hi] at hxi hxj
        rcases hxj with hx0 | hxR
        · exact Set.disjoint_left.mp (hdisj hij) hxi hx0
        · exact hxR (Set.mem_iUnion.mpr ⟨i, hxi⟩)
      · simp only [S, hi, hj, ↓reduceIte] at hxi hxj
        exact Set.disjoint_left.mp (hdisj hij) hxi hxj
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ k : ℕ, A k
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      refine ⟨k, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; simp [S, hk]
      · simp [S, hk0, hk]
    · exact ⟨0, by simp only [S, ↓reduceIte, Set.mem_union]; exact Or.inr hx⟩
  · intro k
    by_cases hk0 : k = 0
    · subst hk0
      intro C hC
      obtain ⟨x, hxA, hxC⟩ := hstat 0 hC
      exact ⟨x, Or.inl hxA, hxC⟩
    · simpa [S, hk0] using hstat k

/-! ### 3. Well-Order Collapse of Countable Subsets of $\omega_3$ -/

private lemma type_lt_aleph_one_ord_of_countable {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (hS : S.Countable) :
    Ordinal.type ((· < ·) : S → S → Prop) < (Cardinal.aleph 1 : Cardinal.{u}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_type]
  exact (Cardinal.le_aleph0_iff_set_countable.mpr hS).trans_lt Cardinal.aleph0_lt_aleph_one

public section

/-- Order type of a countable subset `S` of $\omega_3$, realized as an element of $\omega_1$. -/
noncomputable def otOfCountable {S : Set Ω₃.{u}} (hS : S.Countable) : Ω₁.{u} :=
  Ordinal.ToType.mk
    ⟨Ordinal.type ((· < ·) : S → S → Prop), type_lt_aleph_one_ord_of_countable hS⟩

/-- Unique order isomorphism collapsing a countable subset `S ⊆ ω₃` onto
`Set.Iio (otOfCountable hS)`. -/
noncomputable def collapseOfCountable {S : Set Ω₃.{u}} (hS : S.Countable) :
    S ≃o Set.Iio (otOfCountable hS) :=
  let e₁ : S ≃o Set.Iio (Ordinal.type ((· < ·) : S → S → Prop)) :=
    (OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : S → S → Prop))).symm
  let eω : Set.Iio (Cardinal.aleph 1 : Cardinal.{u}).ord ≃o Ω₁.{u} := Ordinal.ToType.mk
  { toFun := fun x ↦
      ⟨eω ⟨(e₁ x).val, Set.mem_Iio.mpr
          ((Set.mem_Iio.mp (e₁ x).property).trans (type_lt_aleph_one_ord_of_countable hS))⟩, by
        change eω ⟨(e₁ x).val, _⟩ < eω ⟨Ordinal.type _, _⟩
        rw [eω.lt_iff_lt]
        exact (e₁ x).property⟩
    invFun := fun y ↦
      e₁.symm ⟨(eω.symm y.val).val, by
        have hlt : eω.symm y.val < eω.symm (otOfCountable hS) := eω.symm.strictMono y.property
        have hlt' : eω.symm y.val < ⟨Ordinal.type ((· < ·) : S → S → Prop),
            type_lt_aleph_one_ord_of_countable hS⟩ := by
          simpa [otOfCountable, eω] using hlt
        exact hlt'⟩
    left_inv := fun x ↦ by
      simp [eω, e₁]
    right_inv := fun y ↦ by
      apply Subtype.ext
      simp [eω, e₁]
    map_rel_iff' := fun {x y} ↦ by
      change eω ⟨(e₁ x).val, _⟩ ≤ eω ⟨(e₁ y).val, _⟩ ↔ x ≤ y
      rw [eω.le_iff_le]
      change (e₁ x).val ≤ (e₁ y).val ↔ x ≤ y
      exact e₁.le_iff_le }

/-- A nonempty countable subset of $\omega_3$ with no maximum element collapses to a limit
ordinal in $\omega_1$. -/
lemma isSuccLimit_otOfCountable {S : Set Ω₃.{u}} (hS : S.Countable)
    (hne : S.Nonempty) (hnoMax : ∀ x ∈ S, ∃ y ∈ S, x < y) :
    Order.IsSuccLimit (otOfCountable hS) := by
  rw [← Order.isLimitElement_iff_isSuccLimit]
  let e := collapseOfCountable hS
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property⟩
  · intro β hβ
    let x : S := e.symm ⟨β, hβ⟩
    obtain ⟨y, hyS, hxy⟩ := hnoMax x.val x.property
    refine ⟨(e ⟨y, hyS⟩).val, ?_, (e ⟨y, hyS⟩).property⟩
    have hxy' : x < ⟨y, hyS⟩ := hxy
    have hlt : e x < e ⟨y, hyS⟩ := e.strictMono hxy'
    have hβeq : (e x).val = β := congrArg Subtype.val (e.apply_symm_apply ⟨β, hβ⟩)
    rw [← hβeq]
    exact hlt

/-- Any order isomorphism `iso : S ≃o S'` between countable subsets of $\omega_3$ equates their
order types and intertwines their Mostowski collapses. -/
lemma collapse_eq_of_orderIso {S S' : Set Ω₃.{u}} (hS : S.Countable) (hS' : S'.Countable)
    (iso : S ≃o S') :
    otOfCountable hS = otOfCountable hS' ∧
      ∀ x : S, (collapseOfCountable hS x).val = (collapseOfCountable hS' (iso x)).val := by
  have htype : Ordinal.type ((· < ·) : S → S → Prop) =
      Ordinal.type ((· < ·) : S' → S' → Prop) :=
    Ordinal.type_eq.mpr ⟨iso.toRelIsoLT⟩
  have hot : otOfCountable hS = otOfCountable hS' := by
    unfold otOfCountable
    congr 1
    exact Subtype.ext htype
  refine ⟨hot, fun x ↦ ?_⟩
  let e₁ : Set.Iio (otOfCountable hS) ≃o Set.Iio (otOfCountable hS') :=
    (collapseOfCountable hS).symm.trans (iso.trans (collapseOfCountable hS'))
  let e₂ : Set.Iio (otOfCountable hS') ≃o Set.Iio (otOfCountable hS) :=
    Set.orderIsoOfEq (Set.Iio (otOfCountable hS')) (Set.Iio (otOfCountable hS)) (by rw [hot])
  let auto : Set.Iio (otOfCountable hS) ≃o Set.Iio (otOfCountable hS) := e₁.trans e₂
  have huniq : auto = OrderIso.refl _ := Subsingleton.elim auto (OrderIso.refl _)
  have hval := congrArg (fun f ↦ (f (collapseOfCountable hS x)).val) huniq
  simpa [auto, e₁, e₂] using hval.symm

/-- If `M ∩ range emb13 = emb13 '' Iio ξ`, then the order type of `M ∩ range emb13` is `ξ`. -/
lemma otOfCountable_eq_of_image_Iio {M : Set Ω₃.{u}}
    (hM : (M ∩ Set.range emb13.{u}).Countable) {ξ : Ω₁.{u}}
    (heq : M ∩ Set.range emb13.{u} = emb13 '' Set.Iio ξ) :
    otOfCountable hM = ξ := by
  let e₁ : Set.Iio ξ ≃o ↥(M ∩ Set.range emb13.{u}) :=
    { toFun := fun y ↦ ⟨emb13 y.val, by rw [heq]; exact ⟨y.val, y.property, rfl⟩⟩
      invFun := fun z ↦
        have hz : z.val ∈ emb13 '' Set.Iio ξ := heq ▸ z.property
        ⟨hz.choose, hz.choose_spec.1⟩
      left_inv := fun y ↦ by
        apply Subtype.ext
        have hz : emb13 y.val ∈ emb13 '' Set.Iio ξ := ⟨y.val, y.property, rfl⟩
        exact emb13.injective hz.choose_spec.2
      right_inv := fun z ↦ by
        apply Subtype.ext
        have hz : z.val ∈ emb13 '' Set.Iio ξ := heq ▸ z.property
        exact hz.choose_spec.2
      map_rel_iff' := fun {a b} ↦ emb13.le_iff_le }
  let e₂ : Set.Iio ξ ≃o Set.Iio (otOfCountable hM) := e₁.trans (collapseOfCountable hM)
  have htype : Ordinal.type ((· < ·) : Set.Iio ξ → Set.Iio ξ → Prop) =
      Ordinal.type ((· < ·) : Set.Iio (otOfCountable hM) → Set.Iio (otOfCountable hM) → Prop) :=
    Ordinal.type_eq.mpr ⟨e₂.toRelIsoLT⟩
  have h1 : Ordinal.typein ((· < ·) : Ω₁.{u} → Ω₁.{u} → Prop) ξ =
      Ordinal.typein ((· < ·) : Ω₁.{u} → Ω₁.{u} → Prop) (otOfCountable hM) := by
    simpa [Ordinal.type_Iio_lt] using htype
  exact ((Ordinal.typein_inj ((· < ·) : Ω₁.{u} → Ω₁.{u} → Prop)).mp h1).symm

end

/-! ### 4. Open-Stationary Reflection Targets and the Proper Poset `MrpCond` -/

public section

/-- Canonical partition of $\omega_1$ into countably many pairwise disjoint stationary sets. -/
noncomputable def canonStat : ℕ → Set Ω₁.{u} :=
  exists_stationary_partition_Ω₁.{u}.choose

/-- Each piece of `canonStat` is stationary in $\omega_1$. -/
lemma canonStat_isStationary (n : ℕ) : IsStationary (canonStat.{u} n) :=
  exists_stationary_partition_Ω₁.{u}.choose_spec.2.2 n

end

private lemma canonStat_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint canonStat.{u}) :=
  exists_stationary_partition_Ω₁.{u}.choose_spec.1

private lemma canonStat_iUnion : (⋃ n : ℕ, canonStat.{u} n) = Set.univ :=
  exists_stationary_partition_Ω₁.{u}.choose_spec.2.1

private lemma exists_mem_canonStat (δ : Ω₁.{u}) : ∃ n : ℕ, δ ∈ canonStat.{u} n := by
  have h : δ ∈ ⋃ n : ℕ, canonStat.{u} n := by rw [canonStat_iUnion]; trivial
  exact Set.mem_iUnion.mp h

public section

/-- Unique partition index `n` such that `δ ∈ canonStat n`. -/
noncomputable def statIdx (δ : Ω₁.{u}) : ℕ :=
  (exists_mem_canonStat δ).choose

/-- If `δ ∈ canonStat n`, then `statIdx δ = n`. -/
lemma statIdx_eq_of_mem {δ : Ω₁.{u}} {n : ℕ} (h : δ ∈ canonStat.{u} n) :
    statIdx δ = n := by
  by_contra hne
  exact Set.disjoint_left.mp (canonStat_pairwise_disjoint hne)
    (exists_mem_canonStat δ).choose_spec h

/-- `M ∩ range emb13` is countable for every `M : Set.CountableSubset Ω₃`. -/
lemma countable_inter_range1 (M : Set.CountableSubset Ω₃.{u}) :
    ((M : Set Ω₃.{u}) ∩ Set.range emb13.{u}).Countable :=
  M.countable_coe.mono Set.inter_subset_left

/-- `M ∩ range emb23` is countable for every `M : Set.CountableSubset Ω₃`. -/
lemma countable_inter_range2 (M : Set.CountableSubset Ω₃.{u}) :
    ((M : Set Ω₃.{u}) ∩ Set.range emb23.{u}).Countable :=
  M.countable_coe.mono Set.inter_subset_left

end

@[expose] public section

/-- Order type of `M ∩ range emb13` in $\omega_1$. -/
noncomputable def ot1 (M : Set.CountableSubset Ω₃.{u}) : Ω₁.{u} :=
  otOfCountable (countable_inter_range1 M)

/-- Order type of `M ∩ range emb23` in $\omega_1$. -/
noncomputable def ot2 (M : Set.CountableSubset Ω₃.{u}) : Ω₁.{u} :=
  otOfCountable (countable_inter_range2 M)

/-- Order type of `M` in $\omega_1$. -/
noncomputable def ot3 (M : Set.CountableSubset Ω₃.{u}) : Ω₁.{u} :=
  otOfCountable M.countable_coe

/-- Bit-`0` reflection target on countable submodels of `M`: bounded in `ot2 M` below the `k`-th
ladder point while surpassing the `k`-th ladder point in `ot3 M`. -/
def Sigma0 (M : Set.CountableSubset Ω₃.{u})
    (h2 : Order.IsSuccLimit (ot2 M)) (h3 : Order.IsSuccLimit (ot3 M)) :
    Set (Set.CountableSubset Ω₃.{u}) :=
  {Z | ∃ hle : Z ≤ M, ∃ k : ℕ,
    (∀ x, ∀ hx : x ∈ (Z : Set Ω₃.{u}) ∩ Set.range emb23.{u},
      (collapseOfCountable (countable_inter_range2 M)
        ⟨x, ⟨le_iff_mem_imp_mem.mp hle hx.1, hx.2⟩⟩).val < canonLadder (ot2 M) h2 k) ∧
    (∃ y, ∃ hy : y ∈ (Z : Set Ω₃.{u}),
      canonLadder (ot3 M) h3 k ≤
        (collapseOfCountable M.countable_coe ⟨y, le_iff_mem_imp_mem.mp hle hy⟩).val)}

/-- Bit-`1` reflection target on countable submodels of `M`: bounded in `ot3 M` below the `k`-th
ladder point while surpassing the `k`-th ladder point in `ot2 M`. -/
def Sigma1 (M : Set.CountableSubset Ω₃.{u})
    (h2 : Order.IsSuccLimit (ot2 M)) (h3 : Order.IsSuccLimit (ot3 M)) :
    Set (Set.CountableSubset Ω₃.{u}) :=
  {Z | ∃ hle : Z ≤ M, ∃ k : ℕ,
    (∀ y, ∀ hy : y ∈ (Z : Set Ω₃.{u}),
      (collapseOfCountable M.countable_coe ⟨y, le_iff_mem_imp_mem.mp hle hy⟩).val <
        canonLadder (ot3 M) h3 k) ∧
    (∃ x, ∃ hx : x ∈ (Z : Set Ω₃.{u}) ∩ Set.range emb23.{u},
      canonLadder (ot2 M) h2 k ≤
        (collapseOfCountable (countable_inter_range2 M)
          ⟨x, ⟨le_iff_mem_imp_mem.mp hle hx.1, hx.2⟩⟩).val)}

/-- Real-parametrized reflection target selecting `Sigma0` when `r (statIdx (ot1 M)) = false` and
`Sigma1` when `r (statIdx (ot1 M)) = true` (whenever `ot2 M` and `ot3 M` are limits). -/
def SigmaR (r : ℕ → Bool) (M : Set.CountableSubset Ω₃.{u}) :
    Set (Set.CountableSubset Ω₃.{u}) :=
  {Z | ∀ (h2 : Order.IsSuccLimit (ot2 M)) (h3 : Order.IsSuccLimit (ot3 M)),
    (r (statIdx (ot1 M)) = false → Z ∈ Sigma0 M h2 h3) ∧
    (r (statIdx (ot1 M)) = true → Z ∈ Sigma1 M h2 h3)}

/-- Elimination lemma extracting `Sigma0` membership from `SigmaR` when the bit is `false`. -/
lemma mem_Sigma0_of_mem_SigmaR {r : ℕ → Bool} {M Z : Set.CountableSubset Ω₃.{u}}
    (hZ : Z ∈ SigmaR r M) (h2 : Order.IsSuccLimit (ot2 M)) (h3 : Order.IsSuccLimit (ot3 M))
    (hr : r (statIdx (ot1 M)) = false) :
    Z ∈ Sigma0 M h2 h3 :=
  (hZ h2 h3).1 hr

/-- Elimination lemma extracting `Sigma1` membership from `SigmaR` when the bit is `true`. -/
lemma mem_Sigma1_of_mem_SigmaR {r : ℕ → Bool} {M Z : Set.CountableSubset Ω₃.{u}}
    (hZ : Z ∈ SigmaR r M) (h2 : Order.IsSuccLimit (ot2 M)) (h3 : Order.IsSuccLimit (ot3 M))
    (hr : r (statIdx (ot1 M)) = true) :
    Z ∈ Sigma1 M h2 h3 :=
  (hZ h2 h3).2 hr

/-- Least element $0 \in \omega_1$. -/
noncomputable def zeroΩ₁ : Ω₁.{u} :=
  Ordinal.ToType.mk
    ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)⟩

/-- Least element $0 \in \omega_3$ (image of `zeroΩ₁` under `emb13`). -/
noncomputable def zeroΩ₃ : Ω₃.{u} := emb13 zeroΩ₁

/-- `zeroΩ₁` is below every element of $\omega_1$. -/
lemma zeroΩ₁_le (ξ : Ω₁.{u}) : zeroΩ₁ ≤ ξ := by
  have h0 : (⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)⟩ :
      Set.Iio (Cardinal.aleph 1 : Cardinal.{u}).ord) ≤ Ordinal.ToType.mk.symm ξ :=
    Subtype.mk_le_mk.mpr zero_le
  simpa [zeroΩ₁] using Ordinal.ToType.mk.le_iff_le.mpr h0

/-- Conditions of Moore's Mapping Reflection forcing `MrpCond r`: continuous strictly growing
countable chains in $[\omega_3]^{\aleph_0}$ of countable length `top + 1`, reflecting into
`SigmaR r` on a final segment of every limit stage `≤ top`. -/
structure MrpCond (r : ℕ → Bool) : Type u where
  /-- Top ordinal index of the finite/countable chain. -/
  top : Ω₁.{u}
  /-- Continuous chain of countable subsets of $\omega_3$, constant above `top`. -/
  chain : Ω₁.{u} → Set.CountableSubset Ω₃.{u}
  /-- Constancy above `top`. -/
  const_above : ∀ ξ, top < ξ → chain ξ = chain top
  /-- Monotonicity along $\omega_1$. -/
  mono : ∀ ξ η, ξ ≤ η → chain ξ ≤ chain η
  /-- Strict growth in $\omega_1 \subseteq \omega_3$ at each successor step below `top`. -/
  step_grow₁ : ∀ ξ < top, ∃ x ∈ (chain (Order.succ ξ) : Set Ω₃.{u}),
    x ∈ Set.range emb13.{u} ∧ ∀ y ∈ (chain ξ : Set Ω₃.{u}), y ∈ Set.range emb13.{u} → y < x
  /-- Strict growth in $\omega_2 \subseteq \omega_3$ at each successor step below `top`. -/
  step_grow₂ : ∀ ξ < top, ∃ x ∈ (chain (Order.succ ξ) : Set Ω₃.{u}),
    x ∈ Set.range emb23.{u} ∧ ∀ y ∈ (chain ξ : Set Ω₃.{u}), y ∈ Set.range emb23.{u} → y < x
  /-- Strict growth in $\omega_3$ at each successor step below `top`. -/
  step_grow₃ : ∀ ξ < top, ∃ x ∈ (chain (Order.succ ξ) : Set Ω₃.{u}),
    ∀ y ∈ (chain ξ : Set Ω₃.{u}), y < x
  /-- Continuity at every limit ordinal `ξ ≤ top`. -/
  cont : ∀ ξ ≤ top, Order.IsSuccLimit ξ →
    (chain ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (chain η : Set Ω₃.{u})
  /-- Reflection into `SigmaR r (chain ξ)` on a tail `(ν₀, ξ)` of every limit `ξ ≤ top`. -/
  refl : ∀ ξ ≤ top, Order.IsSuccLimit ξ →
    ∃ ν₀ < ξ, ∀ ν, ν₀ < ν → ν < ξ → chain ν ∈ SigmaR r (chain ξ)

/-- End-extension preorder on `MrpCond r`: `q ≤ p` means `q` end-extends `p`. -/
instance instPreorderMrpCond (r : ℕ → Bool) : Preorder (MrpCond.{u} r) where
  le q p := p.top ≤ q.top ∧ ∀ ξ ≤ p.top, q.chain ξ = p.chain ξ
  le_refl p := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans q p o hqp hpo :=
    ⟨hpo.1.trans hqp.1, fun ξ hξ ↦ (hqp.2 ξ (hξ.trans hpo.1)).trans (hpo.2 ξ hξ)⟩

/-- Length-1 condition placing `{x}` at stage `zeroΩ₁`. -/
noncomputable def singletonCond (r : ℕ → Bool) (x : Ω₃.{u}) : MrpCond.{u} r where
  top := zeroΩ₁
  chain _ := Set.CountableSubset.singleton x
  const_above _ _ := rfl
  mono _ _ _ := le_rfl
  step_grow₁ ξ hξ := (not_lt_of_ge (zeroΩ₁_le ξ) hξ).elim
  step_grow₂ ξ hξ := (not_lt_of_ge (zeroΩ₁_le ξ) hξ).elim
  step_grow₃ ξ hξ := (not_lt_of_ge (zeroΩ₁_le ξ) hξ).elim
  cont ξ hξ hlim := by
    have heq : ξ = zeroΩ₁ := le_antisymm hξ (zeroΩ₁_le ξ)
    subst heq
    obtain ⟨β, hβ⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).1
    exact (not_lt_of_ge (zeroΩ₁_le β) hβ).elim
  refl ξ hξ hlim := by
    have heq : ξ = zeroΩ₁ := le_antisymm hξ (zeroΩ₁_le ξ)
    subst heq
    obtain ⟨β, hβ⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).1
    exact (not_lt_of_ge (zeroΩ₁_le β) hβ).elim

/-- `MrpCond r` is nonempty. -/
instance instNonemptyMrpCond (r : ℕ → Bool) : Nonempty (MrpCond.{u} r) :=
  ⟨singletonCond r zeroΩ₃⟩

/-- Strict successor inequality in $\omega_1$. -/
lemma lt_succ_Ω₁ (α : Ω₁.{u}) : α < Order.succ α :=
  Order.lt_succ_of_not_isMax (fun h ↦
    let ⟨_, hy⟩ := (noMaxOrder_toType_of_isRegular isRegular_aleph1).exists_gt α
    not_lt_of_ge (h hy.le) hy)

end

private lemma not_isSuccLimit_succ_Ω₁ (α : Ω₁.{u}) : ¬ Order.IsSuccLimit (Order.succ α) := by
  intro hlim
  obtain ⟨y, hy1, hy2⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).2 α (lt_succ_Ω₁ α)
  exact not_lt_of_ge (Order.succ_le_of_lt hy1) hy2

private noncomputable def nextAbove₁ (A : Set.CountableSubset Ω₃.{u}) : Ω₁.{u} :=
  (exists_gt_of_countable_Ω₁ (A.countable_coe.preimage emb13.injective)).choose

private lemma lt_emb13_nextAbove₁ {A : Set.CountableSubset Ω₃.{u}} {y : Ω₃.{u}}
    (hyA : y ∈ (A : Set Ω₃.{u})) (hy1 : y ∈ Set.range emb13.{u}) :
    y < emb13 (nextAbove₁ A) := by
  obtain ⟨a, rfl⟩ := hy1
  exact emb13.strictMono
    ((exists_gt_of_countable_Ω₁ (A.countable_coe.preimage emb13.injective)).choose_spec a hyA)

private noncomputable def nextAbove₂ (A : Set.CountableSubset Ω₃.{u}) : Ω₂.{u} :=
  (exists_gt_of_countable_Ω₂ (A.countable_coe.preimage emb23.injective)).choose

private lemma lt_emb23_nextAbove₂ {A : Set.CountableSubset Ω₃.{u}} {y : Ω₃.{u}}
    (hyA : y ∈ (A : Set Ω₃.{u})) (hy2 : y ∈ Set.range emb23.{u}) :
    y < emb23 (nextAbove₂ A) := by
  obtain ⟨a, rfl⟩ := hy2
  exact emb23.strictMono
    ((exists_gt_of_countable_Ω₂ (A.countable_coe.preimage emb23.injective)).choose_spec a hyA)

private noncomputable def nextAbove₃ (A : Set.CountableSubset Ω₃.{u}) : Ω₃.{u} :=
  (exists_gt_of_countable_Ω₃ A.countable_coe).choose

private lemma lt_nextAbove₃ {A : Set.CountableSubset Ω₃.{u}} {y : Ω₃.{u}}
    (hyA : y ∈ (A : Set Ω₃.{u})) : y < nextAbove₃ A :=
  (exists_gt_of_countable_Ω₃ A.countable_coe).choose_spec y hyA

private lemma mem_of_singleton_le {α : Type u} {x : α} {B : Set.CountableSubset α}
    (h : Set.CountableSubset.singleton x ≤ B) : x ∈ (B : Set α) :=
  le_iff_mem_imp_mem.mp h rfl

public section

/-- One-step successor extension of `p : MrpCond r` adjoining a countable set `extra` together
with strictly larger witnesses in $\omega_1$, $\omega_2$, and $\omega_3$. -/
noncomputable def oneStepExt {r : ℕ → Bool} (p : MrpCond.{u} r)
    (extra : Set.CountableSubset Ω₃.{u}) : MrpCond.{u} r :=
  let topSet : Set.CountableSubset Ω₃.{u} :=
    p.chain p.top ⊔ extra ⊔
      Set.CountableSubset.singleton (emb13 (nextAbove₁ (p.chain p.top))) ⊔
      Set.CountableSubset.singleton (emb23 (nextAbove₂ (p.chain p.top))) ⊔
      Set.CountableSubset.singleton (nextAbove₃ (p.chain p.top))
  have hle_top : p.chain p.top ≤ topSet :=
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hsub₁ : Set.CountableSubset.singleton (emb13 (nextAbove₁ (p.chain p.top))) ≤ topSet :=
    le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hsub₂ : Set.CountableSubset.singleton (emb23 (nextAbove₂ (p.chain p.top))) ≤ topSet :=
    le_sup_right.trans le_sup_left
  have hsub₃ : Set.CountableSubset.singleton (nextAbove₃ (p.chain p.top)) ≤ topSet :=
    le_sup_right
  { top := Order.succ p.top
    chain := fun ξ ↦ if ξ ≤ p.top then p.chain ξ else topSet
    const_above := fun ξ hξ ↦ by
      have h1 : ¬ ξ ≤ p.top := not_le.mpr ((lt_succ_Ω₁ p.top).trans hξ)
      have h2 : ¬ Order.succ p.top ≤ p.top := not_le.mpr (lt_succ_Ω₁ p.top)
      simp [h1, h2]
    mono := fun ξ η hξη ↦ by
      by_cases hη : η ≤ p.top
      · have hξ : ξ ≤ p.top := hξη.trans hη
        simp only [hξ, hη, ↓reduceIte]
        exact p.mono ξ η hξη
      · by_cases hξ : ξ ≤ p.top
        · simp only [hξ, hη, ↓reduceIte]
          exact (p.mono ξ p.top hξ).trans hle_top
        · simp only [hξ, hη, ↓reduceIte, le_rfl]
    step_grow₁ := fun ξ hξ ↦ by
      rcases lt_or_eq_of_le (Order.le_of_lt_succ hξ) with hlt | rfl
      · simp only [hlt.le, Order.succ_le_of_lt hlt, ↓reduceIte]
        exact p.step_grow₁ ξ hlt
      · have h2 : ¬ Order.succ p.top ≤ p.top := not_le.mpr (lt_succ_Ω₁ p.top)
        simp only [le_rfl, h2, ↓reduceIte]
        exact ⟨emb13 (nextAbove₁ (p.chain p.top)), mem_of_singleton_le hsub₁,
          ⟨_, rfl⟩, fun y hy hy1 ↦ lt_emb13_nextAbove₁ hy hy1⟩
    step_grow₂ := fun ξ hξ ↦ by
      rcases lt_or_eq_of_le (Order.le_of_lt_succ hξ) with hlt | rfl
      · simp only [hlt.le, Order.succ_le_of_lt hlt, ↓reduceIte]
        exact p.step_grow₂ ξ hlt
      · have h2 : ¬ Order.succ p.top ≤ p.top := not_le.mpr (lt_succ_Ω₁ p.top)
        simp only [le_rfl, h2, ↓reduceIte]
        exact ⟨emb23 (nextAbove₂ (p.chain p.top)), mem_of_singleton_le hsub₂,
          ⟨_, rfl⟩, fun y hy hy2 ↦ lt_emb23_nextAbove₂ hy hy2⟩
    step_grow₃ := fun ξ hξ ↦ by
      rcases lt_or_eq_of_le (Order.le_of_lt_succ hξ) with hlt | rfl
      · simp only [hlt.le, Order.succ_le_of_lt hlt, ↓reduceIte]
        exact p.step_grow₃ ξ hlt
      · have h2 : ¬ Order.succ p.top ≤ p.top := not_le.mpr (lt_succ_Ω₁ p.top)
        simp only [le_rfl, h2, ↓reduceIte]
        exact ⟨nextAbove₃ (p.chain p.top), mem_of_singleton_le hsub₃,
          fun y hy ↦ lt_nextAbove₃ hy⟩
    cont := fun ξ hξ hlim ↦ by
      have hξle : ξ ≤ p.top := Order.le_of_lt_succ
        (lt_of_le_of_ne hξ fun heq ↦ not_isSuccLimit_succ_Ω₁ p.top (heq ▸ hlim))
      simp only [hξle, ↓reduceIte]
      rw [p.cont ξ hξle hlim]
      ext x
      simp only [Set.mem_iUnion]
      refine exists_congr fun η ↦ exists_congr fun hη ↦ ?_
      simp [hη.le.trans hξle]
    refl := fun ξ hξ hlim ↦ by
      have hξle : ξ ≤ p.top := Order.le_of_lt_succ
        (lt_of_le_of_ne hξ fun heq ↦ not_isSuccLimit_succ_Ω₁ p.top (heq ▸ hlim))
      simp only [hξle, ↓reduceIte]
      obtain ⟨ν₀, hν₀, hrefl⟩ := p.refl ξ hξle hlim
      refine ⟨ν₀, hν₀, fun ν hν1 hν2 ↦ ?_⟩
      simp only [hν2.le.trans hξle, ↓reduceIte]
      exact hrefl ν hν1 hν2 }

/-- `oneStepExt p extra` end-extends `p`. -/
lemma oneStepExt_le {r : ℕ → Bool} (p : MrpCond.{u} r)
    (extra : Set.CountableSubset Ω₃.{u}) : oneStepExt p extra ≤ p := by
  refine ⟨(lt_succ_Ω₁ p.top).le, fun ξ hξ ↦ ?_⟩
  simp [oneStepExt, hξ]

/-- The top index of `oneStepExt p extra` is `Order.succ p.top`. -/
@[simp] lemma oneStepExt_top {r : ℕ → Bool} (p : MrpCond.{u} r)
    (extra : Set.CountableSubset Ω₃.{u}) : (oneStepExt p extra).top = Order.succ p.top := by rfl

/-- `extra` is contained in the top chain level of `oneStepExt p extra`. -/
lemma extra_le_oneStepExt_chain {r : ℕ → Bool} (p : MrpCond.{u} r)
    (extra : Set.CountableSubset Ω₃.{u}) :
    extra ≤ (oneStepExt p extra).chain (Order.succ p.top) := by
  have hnot : ¬ Order.succ p.top ≤ p.top := not_le.mpr (lt_succ_Ω₁ p.top)
  change extra ≤ if Order.succ p.top ≤ p.top then _ else _
  simp only [hnot, ↓reduceIte]
  exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))

end

/-! ### 5. Properness of `MrpCond r` -/

private lemma limitTop_nonempty {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r) :
    {x : Ω₁.{u} | ∀ n : ℕ, (p n).top ≤ x}.Nonempty := by
  obtain ⟨B, hB⟩ := exists_gt_of_countable_Ω₁ (Set.countable_range fun n ↦ (p n).top)
  exact ⟨B, fun n ↦ (hB _ ⟨n, rfl⟩).le⟩

private noncomputable def limitTop {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r)
    (_ : ∀ n, (p n).top < (p (n + 1)).top) : Ω₁.{u} :=
  WellFounded.min wellFounded_lt {x : Ω₁.{u} | ∀ n : ℕ, (p n).top ≤ x} (limitTop_nonempty p)

private lemma le_limitTop {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r)
    (hinc : ∀ n, (p n).top < (p (n + 1)).top) (n : ℕ) :
    (p n).top ≤ limitTop p hinc :=
  WellFounded.min_mem wellFounded_lt {x : Ω₁.{u} | ∀ k : ℕ, (p k).top ≤ x}
    (limitTop_nonempty p) n

private lemma lt_limitTop {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r)
    (hinc : ∀ n, (p n).top < (p (n + 1)).top) (n : ℕ) :
    (p n).top < limitTop p hinc :=
  (hinc n).trans_le (le_limitTop p hinc (n + 1))

private lemma exists_lt_top_of_lt_limitTop {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r)
    (hinc : ∀ n, (p n).top < (p (n + 1)).top) {β : Ω₁.{u}} (hβ : β < limitTop p hinc) :
    ∃ n : ℕ, β < (p n).top := by
  by_contra hnot
  push Not at hnot
  have hmem : β ∈ {x : Ω₁.{u} | ∀ n : ℕ, (p n).top ≤ x} := hnot
  exact WellFounded.not_lt_min wellFounded_lt {x : Ω₁.{u} | ∀ n : ℕ, (p n).top ≤ x} hmem hβ

private lemma chain_antitone_eq {r : ℕ → Bool} {p : ℕ → MrpCond.{u} r}
    (hdec : ∀ n, p (n + 1) ≤ p n) :
    ∀ {m n : ℕ}, m ≤ n → p n ≤ p m := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (hdec _).trans ih

private noncomputable def limitCond {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r)
    (hdec : ∀ n, p (n + 1) ≤ p n)
    (hinc : ∀ n, (p n).top < (p (n + 1)).top)
    (M : Set.CountableSubset Ω₃.{u})
    (hM : (M : Set Ω₃.{u}) = ⋃ n : ℕ, ((p n).chain (p n).top : Set Ω₃.{u}))
    (hrefl : ∀ n : ℕ, ∀ ξ, (p n).top < ξ → ξ ≤ (p (n + 1)).top →
      (p (n + 1)).chain ξ ∈ SigmaR r M) :
    MrpCond.{u} r :=
  let δ := limitTop p hinc
  let ch : Ω₁.{u} → Set.CountableSubset Ω₃.{u} := fun ξ ↦
    @dite _ (∃ n : ℕ, ξ ≤ (p n).top) (Classical.propDecidable _)
      (fun h ↦ (p h.choose).chain ξ) (fun _ ↦ M)
  have hch_eq : ∀ (n : ℕ) (ξ : Ω₁.{u}), ξ ≤ (p n).top → ch ξ = (p n).chain ξ := by
    intro n ξ hξ
    have hex : ∃ k : ℕ, ξ ≤ (p k).top := ⟨n, hξ⟩
    have hch : ch ξ = (p hex.choose).chain ξ := by simp only [ch, hex, ↓reduceDIte]
    rw [hch]
    rcases le_total hex.choose n with hle | hle
    · exact ((chain_antitone_eq hdec hle).2 ξ hex.choose_spec).symm
    · exact (chain_antitone_eq hdec hle).2 ξ hξ
  have hch_top : ∀ ξ, δ ≤ ξ → ch ξ = M := by
    intro ξ hξ
    have hnot : ¬ ∃ n : ℕ, ξ ≤ (p n).top := by
      rintro ⟨n, hn⟩
      exact not_lt_of_ge (hξ.trans hn) (lt_limitTop p hinc n)
    simp only [ch, hnot, ↓reduceDIte]
  have hsub_M : ∀ n : ℕ, (p n).chain (p n).top ≤ M := fun n x hx ↦ by
    change x ∈ (M : Set Ω₃.{u})
    rw [hM]
    exact Set.mem_iUnion.mpr ⟨n, hx⟩
  { top := δ
    chain := ch
    const_above := fun ξ hξ ↦ by
      rw [hch_top ξ hξ.le, hch_top δ le_rfl]
    mono := fun ξ η hξη ↦ by
      by_cases hη : ∃ n : ℕ, η ≤ (p n).top
      · obtain ⟨n, hn⟩ := hη
        rw [hch_eq n ξ (hξη.trans hn), hch_eq n η hn]
        exact (p n).mono ξ η hξη
      · have hδ : δ ≤ η := by
          by_contra hlt
          obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc (lt_of_not_ge hlt)
          exact hη ⟨n, hn.le⟩
        rw [hch_top η hδ]
        by_cases hξ : ∃ n : ℕ, ξ ≤ (p n).top
        · obtain ⟨n, hn⟩ := hξ
          rw [hch_eq n ξ hn]
          exact ((p n).mono ξ (p n).top hn).trans (hsub_M n)
        · have hδξ : δ ≤ ξ := by
            by_contra hlt
            obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc (lt_of_not_ge hlt)
            exact hξ ⟨n, hn.le⟩
          rw [hch_top ξ hδξ]
    step_grow₁ := fun ξ hξ ↦ by
      obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc hξ
      rw [hch_eq n ξ hn.le, hch_eq n (Order.succ ξ) (Order.succ_le_of_lt hn)]
      exact (p n).step_grow₁ ξ hn
    step_grow₂ := fun ξ hξ ↦ by
      obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc hξ
      rw [hch_eq n ξ hn.le, hch_eq n (Order.succ ξ) (Order.succ_le_of_lt hn)]
      exact (p n).step_grow₂ ξ hn
    step_grow₃ := fun ξ hξ ↦ by
      obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc hξ
      rw [hch_eq n ξ hn.le, hch_eq n (Order.succ ξ) (Order.succ_le_of_lt hn)]
      exact (p n).step_grow₃ ξ hn
    cont := fun ξ hξ hlim ↦ by
      rcases lt_or_eq_of_le hξ with hlt | rfl
      · obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc hlt
        rw [hch_eq n ξ hn.le, (p n).cont ξ hn.le hlim]
        ext x
        simp only [Set.mem_iUnion]
        refine exists_congr fun η ↦ exists_congr fun hη ↦ ?_
        rw [hch_eq n η (hη.le.trans hn.le)]
      · rw [hch_top δ le_rfl, hM]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨n, hx⟩
          refine ⟨(p n).top, lt_limitTop p hinc n, ?_⟩
          rwa [hch_eq n (p n).top le_rfl]
        · rintro ⟨η, hη, hx⟩
          obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc hη
          rw [hch_eq n η hn.le] at hx
          exact ⟨n, (p n).mono η (p n).top hn.le hx⟩
    refl := fun ξ hξ hlim ↦ by
      rcases lt_or_eq_of_le hξ with hlt | rfl
      · obtain ⟨n, hn⟩ := exists_lt_top_of_lt_limitTop p hinc hlt
        rw [hch_eq n ξ hn.le]
        obtain ⟨ν₀, hν₀, hrf⟩ := (p n).refl ξ hn.le hlim
        refine ⟨ν₀, hν₀, fun ν hν1 hν2 ↦ ?_⟩
        rw [hch_eq n ν (hν2.le.trans hn.le)]
        exact hrf ν hν1 hν2
      · rw [hch_top δ le_rfl]
        refine ⟨(p 0).top, lt_limitTop p hinc 0, fun ν hν0 hνδ ↦ ?_⟩
        have hex : ∃ n : ℕ, ν ≤ (p (n + 1)).top := by
          obtain ⟨k, hk⟩ := exists_lt_top_of_lt_limitTop p hinc hνδ
          exact ⟨k, hk.le.trans (hinc k).le⟩
        classical
        have hn_le : ν ≤ (p (Nat.find hex + 1)).top := Nat.find_spec hex
        have hn_gt : (p (Nat.find hex)).top < ν := by
          cases hn : Nat.find hex with
          | zero => exact hν0
          | succ k =>
            have hmin : ¬ ν ≤ (p (k + 1)).top :=
              Nat.find_min hex (hn ▸ Nat.lt_succ_self k)
            exact lt_of_not_ge hmin
        rw [hch_eq (Nat.find hex + 1) ν hn_le]
        exact hrefl (Nat.find hex) ν hn_gt hn_le }

private lemma limitCond_le {r : ℕ → Bool} (p : ℕ → MrpCond.{u} r)
    (hdec : ∀ n, p (n + 1) ≤ p n)
    (hinc : ∀ n, (p n).top < (p (n + 1)).top)
    (M : Set.CountableSubset Ω₃.{u})
    (hM : (M : Set Ω₃.{u}) = ⋃ n : ℕ, ((p n).chain (p n).top : Set Ω₃.{u}))
    (hrefl : ∀ n : ℕ, ∀ ξ, (p n).top < ξ → ξ ≤ (p (n + 1)).top →
      (p (n + 1)).chain ξ ∈ SigmaR r M)
    (n : ℕ) :
    limitCond p hdec hinc M hM hrefl ≤ p n := by
  refine ⟨le_limitTop p hinc n, fun ξ hξ ↦ ?_⟩
  have hex : ∃ k : ℕ, ξ ≤ (p k).top := ⟨n, hξ⟩
  have hch : (limitCond p hdec hinc M hM hrefl).chain ξ = (p hex.choose).chain ξ := by
    change (@dite _ (∃ k : ℕ, ξ ≤ (p k).top) (Classical.propDecidable _)
      (fun h ↦ (p h.choose).chain ξ) (fun _ ↦ M)) = _
    simp only [hex, ↓reduceDIte]
  rw [hch]
  rcases le_total hex.choose n with hle | hle
  · exact ((chain_antitone_eq hdec hle).2 ξ hex.choose_spec).symm
  · exact (chain_antitone_eq hdec hle).2 ξ hξ

private lemma mem_ext_chain_of_le_oneStep {r : ℕ → Bool} {p q : MrpCond.{u} r}
    {extra : Set.CountableSubset Ω₃.{u}} {x : Ω₃.{u}} {ξ : Ω₁.{u}}
    (hq_ext : q ≤ oneStepExt p extra) (hx : x ∈ (extra : Set Ω₃.{u}))
    (hξ1 : p.top < ξ) :
    x ∈ (q.chain ξ : Set Ω₃.{u}) := by
  have hx1 : x ∈ ((oneStepExt p extra).chain (Order.succ p.top) : Set Ω₃.{u}) :=
    le_iff_mem_imp_mem.mp (extra_le_oneStepExt_chain p extra) hx
  have h2 : (oneStepExt p extra).chain (Order.succ p.top) = q.chain (Order.succ p.top) :=
    (hq_ext.2 (Order.succ p.top) le_rfl).symm
  exact le_iff_mem_imp_mem.mp (q.mono (Order.succ p.top) ξ (Order.succ_le_of_lt hξ1)) (h2 ▸ hx1)

public section

/-- Strong master-condition club lemma for `MrpCond r`: for every family of dense sets
`D : I → Set (MrpCond r)`, there is a club of countable subsets `W ⊆ I ⊕ MrpCond r` such that
every `p₀ ∈ W` has an extension `q ≤ p₀` that lies below some `s ∈ D i ∩ W` simultaneously for
every `i ∈ W`. -/
lemma exists_club_strong_master (r : ℕ → Bool) {I : Type u} (D : I → Set (MrpCond.{u} r))
    (hD_dense : ∀ i, IsDense (D i)) :
    ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ MrpCond.{u} r)),
      Set.CountableSubset.IsClub 𝒞 ∧
      ∀ W ∈ 𝒞, ∀ p₀ : MrpCond.{u} r, Sum.inr p₀ ∈ W →
        ∃ q : MrpCond.{u} r, q ≤ p₀ ∧
          ∀ i : I, Sum.inl i ∈ W → ∃ s ∈ D i, Sum.inr s ∈ W ∧ q ≤ s := by
  let P := MrpCond.{u} r
  choose extCond hext_le hext_mem using fun (p : P) (i : I) ↦ isDense_iff.mp (hD_dense i) p
  let stepCond : P → I → Ω₃.{u} → Ω₃.{u} → P := fun p i m y ↦
    extCond
      (oneStepExt p (Set.CountableSubset.singleton m ⊔ Set.CountableSubset.singleton y)) i
  let ub2 : P → I → Ω₃.{u} → Ω₃.{u} → Ω₂.{u} := fun p i m y ↦
    nextAbove₂ ((stepCond p i m y).chain (stepCond p i m y).top)
  let ub3 : P → I → Ω₃.{u} → Ω₂.{u} → Ω₃.{u} := fun p i m x ↦
    nextAbove₃ ((stepCond p i m (emb23 x)).chain (stepCond p i m (emb23 x)).top)
  choose gamma0 hgamma0 using fun (p : P) (i : I) (m : Ω₃.{u}) ↦
    exists_fiber_cofinal_Ω₃_to_Ω₂ (ub2 p i m)
  choose choose0 hchoose0_ge hchoose0_eq using fun (p : P) (i : I) (m : Ω₃.{u}) (β : Ω₃.{u}) ↦
    hgamma0 p i m β
  choose gamma1 hgamma1 using fun (p : P) (i : I) (m : Ω₃.{u}) ↦
    exists_bound_Ω₂_to_Ω₃ (ub3 p i m)
  let sC : Ω₃.{u} → I ⊕ P := fun x ↦ Sum.inr (singletonCond r x)
  let C1 : Set (Set.CountableSubset (I ⊕ P)) :=
    Set.Ici (Set.CountableSubset.singleton (sC zeroΩ₃))
  have hC1 : Set.CountableSubset.IsClub C1 := Set.CountableSubset.isClub_Ici _
  let g2 : I ⊕ P → Set.CountableSubset (I ⊕ P) := fun z ↦
    match z with
    | Sum.inl _ => ⊥
    | Sum.inr p =>
      ⟨sC '' (p.chain p.top : Set Ω₃.{u}), (p.chain p.top).countable_coe.image sC⟩
  let C2 : Set (Set.CountableSubset (I ⊕ P)) := {W | ∀ z ∈ W, g2 z ≤ W}
  have hC2 : Set.CountableSubset.IsClub C2 := Set.CountableSubset.isClub_forall_mem g2
  let h3 : List (I ⊕ P) → Set.CountableSubset (I ⊕ P) := fun l ↦
    match l with
    | [Sum.inr p] =>
      let topA := p.chain p.top
      Set.CountableSubset.singleton (sC (emb13 (nextAbove₁ topA))) ⊔
      Set.CountableSubset.singleton (sC (emb23 (nextAbove₂ topA))) ⊔
      Set.CountableSubset.singleton (sC (nextAbove₃ topA))
    | _ => ⊥
  let C3 : Set (Set.CountableSubset (I ⊕ P)) := Set.CountableSubset.skolemClosedSet h3
  have hC3 : Set.CountableSubset.IsClub C3 := Set.CountableSubset.isClub_skolemClosedSet h3
  let h4 : List (I ⊕ P) → Set.CountableSubset (I ⊕ P) := fun l ↦
    match l with
    | [Sum.inr p, Sum.inl i, Sum.inr q] =>
      ⟨sC '' (Set.image (fun m ↦ emb23 (gamma0 p i m)) (q.chain q.top : Set Ω₃.{u}) ∪
        Set.image (fun m ↦ gamma1 p i m) (q.chain q.top : Set Ω₃.{u})),
        ((q.chain q.top).countable_coe.image _).union ((q.chain q.top).countable_coe.image _)
          |>.image sC⟩
    | _ => ⊥
  let C4 : Set (Set.CountableSubset (I ⊕ P)) := Set.CountableSubset.skolemClosedSet h4
  have hC4 : Set.CountableSubset.IsClub C4 := Set.CountableSubset.isClub_skolemClosedSet h4
  let h5 : List (I ⊕ P) → Set.CountableSubset (I ⊕ P) := fun l ↦
    match l with
    | [Sum.inr p, Sum.inl i, Sum.inr q₁, Sum.inr q₂] =>
      let S1 : Set Ω₃.{u} := (q₁.chain q₁.top : Set Ω₃.{u})
      let S2 : Set Ω₃.{u} := (q₂.chain q₂.top : Set Ω₃.{u})
      let prodCnt : (S1 ×ˢ S2).Countable :=
        (q₁.chain q₁.top).countable_coe.prod (q₂.chain q₂.top).countable_coe
      ⟨(fun xy : Ω₃.{u} × Ω₃.{u} ↦
          Sum.inr (stepCond p i xy.1 (choose0 p i xy.1 xy.2))) '' (S1 ×ˢ S2) ∪
        (fun xy : Ω₃.{u} × Ω₃.{u} ↦ Sum.inr (stepCond p i xy.1 xy.2)) '' (S1 ×ˢ S2),
        (prodCnt.image _).union (prodCnt.image _)⟩
    | _ => ⊥
  let C5 : Set (Set.CountableSubset (I ⊕ P)) := Set.CountableSubset.skolemClosedSet h5
  have hC5 : Set.CountableSubset.IsClub C5 := Set.CountableSubset.isClub_skolemClosedSet h5
  let 𝒞 := C1 ∩ C2 ∩ C3 ∩ C4 ∩ C5
  have h𝒞 : Set.CountableSubset.IsClub 𝒞 :=
    (((hC1.inter hC2).inter hC3).inter hC4).inter hC5
  refine ⟨𝒞, h𝒞, fun W hW p₀ hp₀W ↦ ?_⟩
  rcases hW with ⟨⟨⟨⟨hW1, hW2⟩, hW3⟩, hW4⟩, hW5⟩
  by_cases hWI : (Sum.inl ⁻¹' (W : Set (I ⊕ P))).Nonempty
  swap
  · exact ⟨p₀, le_rfl, fun i hiW ↦ (hWI ⟨i, hiW⟩).elim⟩
  let Mset : Set Ω₃.{u} := {x : Ω₃.{u} | sC x ∈ W}
  have hM_cnt : Mset.Countable := W.countable_coe.preimage (fun a b h ↦ by
    have h1 : singletonCond r a = singletonCond r b := Sum.inr.inj h
    have h2 : (singletonCond r a).chain zeroΩ₁ = (singletonCond r b).chain zeroΩ₁ := by rw [h1]
    have ha : a ∈ (singletonCond r a).chain zeroΩ₁ := rfl
    rw [h2] at ha
    exact ha)
  let M : Set.CountableSubset Ω₃.{u} := ⟨Mset, hM_cnt⟩
  have hmem_M_of_W : ∀ p : P, Sum.inr p ∈ W → p.chain p.top ≤ M := fun p hpW x hx ↦
    hW2 (Sum.inr p) hpW ⟨x, hx, rfl⟩
  have hzero_M : zeroΩ₃ ∈ (M : Set Ω₃.{u}) :=
    show sC zeroΩ₃ ∈ (W : Set (I ⊕ P)) from mem_of_singleton_le hW1
  have hM2_ne : ((M : Set Ω₃.{u}) ∩ Set.range emb23.{u}).Nonempty :=
    ⟨zeroΩ₃, hzero_M, emb12 zeroΩ₁, emb23_emb12 zeroΩ₁⟩
  have hM2_noMax : ∀ x ∈ (M : Set Ω₃.{u}) ∩ Set.range emb23.{u},
      ∃ y ∈ (M : Set Ω₃.{u}) ∩ Set.range emb23.{u}, x < y := by
    rintro x ⟨hxM, hx2⟩
    have hcl : h3 [sC x] ≤ W :=
      hW3 [sC x] (by intro z hz; rw [List.mem_singleton.mp hz]; exact hxM)
    have hyW : sC (emb23 (nextAbove₂ ((singletonCond r x).chain zeroΩ₁))) ∈ W :=
      le_iff_mem_imp_mem.mp hcl (mem_of_singleton_le (le_sup_right.trans le_sup_left))
    refine ⟨emb23 (nextAbove₂ ((singletonCond r x).chain zeroΩ₁)), ⟨hyW, ⟨_, rfl⟩⟩, ?_⟩
    exact lt_emb23_nextAbove₂ (show x ∈ ((singletonCond r x).chain zeroΩ₁ : Set Ω₃.{u}) from rfl)
      hx2
  have hM3_ne : (M : Set Ω₃.{u}).Nonempty := ⟨zeroΩ₃, hzero_M⟩
  have hM3_noMax : ∀ x ∈ (M : Set Ω₃.{u}), ∃ y ∈ (M : Set Ω₃.{u}), x < y := by
    rintro x hxM
    have hcl : h3 [sC x] ≤ W :=
      hW3 [sC x] (by intro z hz; rw [List.mem_singleton.mp hz]; exact hxM)
    have hyW : sC (nextAbove₃ ((singletonCond r x).chain zeroΩ₁)) ∈ W :=
      le_iff_mem_imp_mem.mp hcl (mem_of_singleton_le le_sup_right)
    exact ⟨nextAbove₃ ((singletonCond r x).chain zeroΩ₁), hyW,
      lt_nextAbove₃ (show x ∈ ((singletonCond r x).chain zeroΩ₁ : Set Ω₃.{u}) from rfl)⟩
  have hot2_lim : Order.IsSuccLimit (ot2 M) :=
    isSuccLimit_otOfCountable (countable_inter_range2 M) hM2_ne hM2_noMax
  have hot3_lim : Order.IsSuccLimit (ot3 M) :=
    isSuccLimit_otOfCountable M.countable_coe hM3_ne hM3_noMax
  have : Nonempty ↥(Sum.inl ⁻¹' (W : Set (I ⊕ P))) := hWI.to_subtype
  have : Countable ↥(Sum.inl ⁻¹' (W : Set (I ⊕ P))) :=
    (W.countable_coe.preimage Sum.inl_injective).to_subtype
  obtain ⟨enumI, henumI⟩ := exists_surjective_nat ↥(Sum.inl ⁻¹' (W : Set (I ⊕ P)))
  have : Nonempty ↥(M : Set Ω₃.{u}) := hM3_ne.to_subtype
  have : Countable ↥(M : Set Ω₃.{u}) := M.countable_coe.to_subtype
  obtain ⟨enumM, henumM⟩ := exists_surjective_nat ↥(M : Set Ω₃.{u})
  have hstep : ∀ (n : ℕ) (p : P), Sum.inr p ∈ W →
      ∃ q : P, Sum.inr q ∈ W ∧ q ≤ p ∧ p.top < q.top ∧ q ∈ D (enumI n).val ∧
        (enumM n).val ∈ (q.chain q.top : Set Ω₃.{u}) ∧
        ∀ ξ, p.top < ξ → ξ ≤ q.top → q.chain ξ ∈ SigmaR r M := by
    intro n p hpW
    let i : I := (enumI n).val
    have hiW : Sum.inl i ∈ W := (enumI n).property
    let m : Ω₃.{u} := (enumM n).val
    have hmM : m ∈ (M : Set Ω₃.{u}) := (enumM n).property
    have hmW : sC m ∈ W := hmM
    have hcl4 : h4 [Sum.inr p, Sum.inl i, sC m] ≤ W :=
      hW4 [Sum.inr p, Sum.inl i, sC m] (by simp [hpW, hiW, hmW])
    have hgm_mem : m ∈ ((singletonCond r m).chain (singletonCond r m).top : Set Ω₃.{u}) := rfl
    by_cases hbit : r (statIdx (ot1 M)) = false
    · have hgam0W : sC (emb23 (gamma0 p i m)) ∈ W :=
        le_iff_mem_imp_mem.mp hcl4 ⟨emb23 (gamma0 p i m), Or.inl ⟨m, hgm_mem, rfl⟩, rfl⟩
      have hgam0M : emb23 (gamma0 p i m) ∈ (M : Set Ω₃.{u}) ∩ Set.range emb23.{u} :=
        ⟨hgam0W, ⟨_, rfl⟩⟩
      let e2 := collapseOfCountable (countable_inter_range2 M)
      let e3 := collapseOfCountable M.countable_coe
      obtain ⟨k, hk⟩ := canonLadder_cofinal (ot2 M) hot2_lim
        (e2 ⟨emb23 (gamma0 p i m), hgam0M⟩).property
      let βsub : ↥(M : Set Ω₃.{u}) :=
        e3.symm ⟨canonLadder (ot3 M) hot3_lim k, canonLadder_lt (ot3 M) hot3_lim k⟩
      let β : Ω₃.{u} := βsub.val
      have hβW : sC β ∈ W := βsub.property
      let y : Ω₃.{u} := choose0 p i m β
      let q : P := stepCond p i m y
      have hqW : Sum.inr q ∈ W := by
        have hcl5 : h5 [Sum.inr p, Sum.inl i, sC m, sC β] ≤ W :=
          hW5 [Sum.inr p, Sum.inl i, sC m, sC β] (by simp [hpW, hiW, hmW, hβW])
        exact le_iff_mem_imp_mem.mp hcl5 (Or.inl ⟨(m, β), ⟨hgm_mem,
          show β ∈ ((singletonCond r β).chain zeroΩ₁ : Set Ω₃.{u}) from rfl⟩, rfl⟩)
      have hq_ext : q ≤ oneStepExt p
          (Set.CountableSubset.singleton m ⊔ Set.CountableSubset.singleton y) := hext_le _ i
      have hq_top : p.top < q.top := (lt_succ_Ω₁ p.top).trans_le hq_ext.1
      have hm_in_q : m ∈ (q.chain q.top : Set Ω₃.{u}) :=
        mem_ext_chain_of_le_oneStep hq_ext (mem_of_singleton_le le_sup_left) hq_top
      refine ⟨q, hqW, hq_ext.trans (oneStepExt_le p _), hq_top, hext_mem _ i, hm_in_q,
        fun ξ hξ1 hξ2 _ _ ↦ ?_⟩
      refine ⟨fun _ ↦ ?_, fun htrue ↦ (Bool.false_ne_true (hbit.symm.trans htrue)).elim⟩
      have hξM : q.chain ξ ≤ M := (q.mono ξ q.top hξ2).trans (hmem_M_of_W q hqW)
      simp only [Sigma0, Set.mem_ofPred_eq]
      refine ⟨hξM, k, ?_, ?_⟩
      · rintro x ⟨hxξ, hx2⟩
        have hxtop : x ∈ (q.chain q.top : Set Ω₃.{u}) := q.mono ξ q.top hξ2 hxξ
        have hlt_gam : x < emb23 (gamma0 p i m) := by
          have h1 := lt_emb23_nextAbove₂ hxtop hx2
          change x < emb23 (ub2 p i m y) at h1
          rwa [hchoose0_eq p i m β] at h1
        exact lt_trans (e2.strictMono (show (⟨x, ⟨le_iff_mem_imp_mem.mp hξM hxξ, hx2⟩⟩ :
          ↥((M : Set Ω₃.{u}) ∩ Set.range emb23.{u})) < ⟨emb23 (gamma0 p i m), hgam0M⟩ from hlt_gam))
          hk
      · have hy_in_ξ : y ∈ (q.chain ξ : Set Ω₃.{u}) :=
          mem_ext_chain_of_le_oneStep hq_ext (mem_of_singleton_le le_sup_right) hξ1
        refine ⟨y, hy_in_ξ, ?_⟩
        have hβy : βsub ≤ ⟨y, le_iff_mem_imp_mem.mp hξM hy_in_ξ⟩ := hchoose0_ge p i m β
        have he3_le : (e3 βsub).val ≤ (e3 ⟨y, le_iff_mem_imp_mem.mp hξM hy_in_ξ⟩).val :=
          e3.monotone hβy
        have hβval : (e3 βsub).val = canonLadder (ot3 M) hot3_lim k :=
          congrArg Subtype.val (e3.apply_symm_apply _)
        rwa [hβval] at he3_le
    · have hgam1W : sC (gamma1 p i m) ∈ W :=
        le_iff_mem_imp_mem.mp hcl4 ⟨gamma1 p i m, Or.inr ⟨m, hgm_mem, rfl⟩, rfl⟩
      have hgam1M : gamma1 p i m ∈ (M : Set Ω₃.{u}) := hgam1W
      let e2 := collapseOfCountable (countable_inter_range2 M)
      let e3 := collapseOfCountable M.countable_coe
      obtain ⟨k, hk⟩ := canonLadder_cofinal (ot3 M) hot3_lim (e3 ⟨gamma1 p i m, hgam1M⟩).property
      let xsub : ↥((M : Set Ω₃.{u}) ∩ Set.range emb23.{u}) :=
        e2.symm ⟨canonLadder (ot2 M) hot2_lim k, canonLadder_lt (ot2 M) hot2_lim k⟩
      let x : Ω₃.{u} := xsub.val
      have hxW : sC x ∈ W := xsub.property.1
      obtain ⟨x₂, hx₂eq⟩ := xsub.property.2
      let q : P := stepCond p i m x
      have hqW : Sum.inr q ∈ W := by
        have hcl5 : h5 [Sum.inr p, Sum.inl i, sC m, sC x] ≤ W :=
          hW5 [Sum.inr p, Sum.inl i, sC m, sC x] (by simp [hpW, hiW, hmW, hxW])
        exact le_iff_mem_imp_mem.mp hcl5 (Or.inr ⟨(m, x), ⟨hgm_mem,
          show x ∈ ((singletonCond r x).chain zeroΩ₁ : Set Ω₃.{u}) from rfl⟩, rfl⟩)
      have hq_ext : q ≤ oneStepExt p
          (Set.CountableSubset.singleton m ⊔ Set.CountableSubset.singleton x) := hext_le _ i
      have hq_top : p.top < q.top := (lt_succ_Ω₁ p.top).trans_le hq_ext.1
      have hm_in_q : m ∈ (q.chain q.top : Set Ω₃.{u}) :=
        mem_ext_chain_of_le_oneStep hq_ext (mem_of_singleton_le le_sup_left) hq_top
      refine ⟨q, hqW, hq_ext.trans (oneStepExt_le p _), hq_top, hext_mem _ i, hm_in_q,
        fun ξ hξ1 hξ2 _ _ ↦ ?_⟩
      refine ⟨fun hfalse ↦ (hbit hfalse).elim, fun _ ↦ ?_⟩
      have hξM : q.chain ξ ≤ M := (q.mono ξ q.top hξ2).trans (hmem_M_of_W q hqW)
      simp only [Sigma1, Set.mem_ofPred_eq]
      refine ⟨hξM, k, ?_, ?_⟩
      · intro y hyξ
        have hytop : y ∈ (q.chain q.top : Set Ω₃.{u}) := q.mono ξ q.top hξ2 hyξ
        have hlt_gam : y < gamma1 p i m := by
          have h1 : y < nextAbove₃ (q.chain q.top) := lt_nextAbove₃ hytop
          have h2 : nextAbove₃ (q.chain q.top) = ub3 p i m x₂ := by simp only [ub3, q, x, hx₂eq]
          rw [h2] at h1
          exact h1.trans_le (hgamma1 p i m x₂)
        exact lt_trans (e3.strictMono (show (⟨y, le_iff_mem_imp_mem.mp hξM hyξ⟩ :
          ↥(M : Set Ω₃.{u})) < ⟨gamma1 p i m, hgam1M⟩ from hlt_gam)) hk
      · have hx_in_ξ : x ∈ (q.chain ξ : Set Ω₃.{u}) :=
          mem_ext_chain_of_le_oneStep hq_ext (mem_of_singleton_le le_sup_right) hξ1
        refine ⟨x, ⟨hx_in_ξ, xsub.property.2⟩, ?_⟩
        have hxval : (e2 xsub).val = canonLadder (ot2 M) hot2_lim k :=
          congrArg Subtype.val (e2.apply_symm_apply _)
        exact hxval.symm.le
  let stepFn : (n : ℕ) → {p : P // Sum.inr p ∈ W} → {p : P // Sum.inr p ∈ W} := fun n acc ↦
    ⟨(hstep n acc.val acc.property).choose, (hstep n acc.val acc.property).choose_spec.1⟩
  let seq : ℕ → {p : P // Sum.inr p ∈ W} := Nat.rec ⟨p₀, hp₀W⟩ stepFn
  let pseq : ℕ → P := fun n ↦ (seq n).val
  have hdec : ∀ n, pseq (n + 1) ≤ pseq n := fun n ↦
    (hstep n (seq n).val (seq n).property).choose_spec.2.1
  have hinc : ∀ n, (pseq n).top < (pseq (n + 1)).top := fun n ↦
    (hstep n (seq n).val (seq n).property).choose_spec.2.2.1
  have hmemD : ∀ n, pseq (n + 1) ∈ D (enumI n).val := fun n ↦
    (hstep n (seq n).val (seq n).property).choose_spec.2.2.2.1
  have hmemM : ∀ n, (enumM n).val ∈ ((pseq (n + 1)).chain (pseq (n + 1)).top : Set Ω₃.{u}) :=
    fun n ↦ (hstep n (seq n).val (seq n).property).choose_spec.2.2.2.2.1
  have hrefl_seq : ∀ n ξ, (pseq n).top < ξ → ξ ≤ (pseq (n + 1)).top →
      (pseq (n + 1)).chain ξ ∈ SigmaR r M := fun n ↦
    (hstep n (seq n).val (seq n).property).choose_spec.2.2.2.2.2
  have hM_union : (M : Set Ω₃.{u}) = ⋃ n : ℕ, ((pseq n).chain (pseq n).top : Set Ω₃.{u}) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hxM
      obtain ⟨n, hn⟩ := henumM ⟨x, hxM⟩
      exact ⟨n + 1, by simpa [hn] using hmemM n⟩
    · rintro ⟨n, hx⟩
      exact hmem_M_of_W (pseq n) (seq n).property hx
  let q_lim : P := limitCond pseq hdec hinc M hM_union hrefl_seq
  refine ⟨q_lim, limitCond_le pseq hdec hinc M hM_union hrefl_seq 0, fun i hiW ↦ ?_⟩
  obtain ⟨n, hn⟩ := henumI ⟨i, hiW⟩
  have heq : (enumI n).val = i := congrArg Subtype.val hn
  exact ⟨pseq (n + 1), heq ▸ hmemD n, (seq (n + 1)).property,
    limitCond_le pseq hdec hinc M hM_union hrefl_seq (n + 1)⟩

/-- Moore's Mapping Reflection forcing `MrpCond r` is proper. -/
theorem isProper_mrpCond (r : ℕ → Bool) : IsProper (MrpCond.{u} r) := by
  rw [isProper_iff]
  intro I D hD_dense _
  obtain ⟨𝒞, h𝒞, hmaster⟩ := exists_club_strong_master r D hD_dense
  refine ⟨𝒞, h𝒞, fun W hW p₀ hp₀W ↦ ?_⟩
  obtain ⟨q, hq_le, hq_strong⟩ := hmaster W hW p₀ hp₀W
  refine ⟨q, hq_le, ?_⟩
  rintro _ ⟨i, hiW, rfl⟩ u hu
  obtain ⟨s, hsD, hsW, hqs⟩ := hq_strong i hiW
  exact ⟨s, ⟨hsD, hsW⟩, compat_iff.mpr ⟨u, le_rfl, hu.trans hqs⟩⟩

end

end MappingReflection

end Forcing

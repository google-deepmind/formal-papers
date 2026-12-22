module

public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import PaperLib.SetTheory.IteratedProperForcing.IdealSaturation
public import PaperLib.SetTheory.IteratedProperForcing.SilverSCH

/-!
# Solovay Splitting and the Strong Reflection Principle (`SRP`) from Martin's Maximum

This module develops two ingredients (under standard Lean axioms) needed for
Foreman–Magidor–Shelah's and
Veličković's regular-cardinal $\aleph_0$-power theorem under `Forcing.MartinsMaximum`:

1. **Solovay splitting of $E_\omega^\theta$**: for every regular uncountable cardinal $\theta$,
   the stationary set `Forcing.cofinalOmegaSet θ` ($E_\omega^\theta$) of ordinals of countable
   cofinality in `θ.ord.ToType` splits into $\theta$-many pairwise disjoint stationary sets
   (`Forcing.exists_pairwise_disjoint_stationary_cofinalOmegaSet`), yielding in particular a
   partition of $\omega_1$ into $\omega$-many pairwise disjoint stationary sets
   (`Forcing.exists_partition_aleph_one_stationary_nat`).
2. **Strong Reflection Principle (`SRP`) from `MM`**: for every projective stationary family
   `S : Set (Set.CountableSubset X)` (`Forcing.IsProjectiveStationary`) relative to an injection
   `ι : (ℵ₁).ord.ToType → X`, the forcing poset `Forcing.SRPPoset S` of continuous monotone
   sequences in `S` preserves stationary subsets of $\omega_1$
   (`Forcing.preservesStationaryOmegaOne_srpPoset`), so `Forcing.MartinsMaximum` yields a
   continuous monotone $\omega_1$-chain in `S` covering `Set.range ι`
   (`Forcing.strongReflectionPrinciple_of_martinsMaximum`).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal Set

namespace Forcing

/-! ### 1. Solovay Splitting of $E_\omega^\theta$ for Regular Uncountable $\theta$ -/

section SolovaySplitting

private lemma isRegularCardinalOrder_toType {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    IsRegularCardinalOrder θ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type θ.ord.ToType, Ordinal.type_toType, hθ.cof_ord]⟩

private lemma cof_toType_ne_aleph0 {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hgt : ℵ₀ < θ) :
    Order.cof θ.ord.ToType ≠ ℵ₀ := by
  have := isRegularCardinalOrder_toType hθ
  rw [Order.cof_eq_cardinalMk, mk_ord_toType]
  exact hgt.ne'

private lemma nonempty_toType_of_regular {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    Nonempty θ.ord.ToType :=
  mk_ne_zero_iff.mp ((mk_ord_toType θ).symm ▸ hθ.pos.ne')

/-- Every subset of `θ.ord.ToType` of cardinality `< θ` (for regular `θ`) is strictly bounded
above in `θ.ord.ToType`. -/
theorem exists_gt_of_mk_lt_regular {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    {U : Set θ.ord.ToType} (hU : #U < θ) :
    ∃ b : θ.ord.ToType, ∀ a ∈ U, a < b := by
  have hlt : #U < Order.cof θ.ord.ToType := by
    rw [Ordinal.cof_toType, hθ.cof_ord]
    exact hU
  have hnc : ¬ IsCofinal U := fun hc ↦ hlt.not_ge (Order.cof_le hc)
  rw [IsCofinal] at hnc
  push Not at hnc
  exact hnc

/-- Every countable subset of `θ.ord.ToType` (for regular uncountable `θ`) is strictly bounded
above in `θ.ord.ToType`. -/
theorem exists_gt_of_countable_regular {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (hgt : ℵ₀ < θ) {U : Set θ.ord.ToType} (hU : U.Countable) :
    ∃ b : θ.ord.ToType, ∀ a ∈ U, a < b :=
  exists_gt_of_mk_lt_regular hθ ((Cardinal.le_aleph0_iff_set_countable.mpr hU).trans_lt hgt)

/-- Every proper initial segment `Set.Iio a` of `θ.ord.ToType` has cardinality `< θ`. -/
theorem mk_Iio_toType_lt {θ : Cardinal.{u}} (a : θ.ord.ToType) :
    #(Set.Iio a) < θ := by
  have h := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h

private noncomputable def zeroToType {θ : Cardinal.{u}} (hθ : θ.IsRegular) : θ.ord.ToType :=
  Ordinal.ToType.mk ⟨0, (isSuccLimit_ord hθ.aleph0_le).bot_lt⟩

private noncomputable def succToType {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (a : θ.ord.ToType) : θ.ord.ToType :=
  let o := ((Ordinal.ToType.mk (o := θ.ord)).symm a).val
  have ho : o < θ.ord := ((Ordinal.ToType.mk (o := θ.ord)).symm a).property
  Ordinal.ToType.mk ⟨o + 1, (isSuccLimit_ord hθ.aleph0_le).add_one_lt ho⟩

private lemma lt_succToType {θ : Cardinal.{u}} (hθ : θ.IsRegular) (a : θ.ord.ToType) :
    a < succToType hθ a := by
  rw [← (Ordinal.ToType.mk (o := θ.ord)).symm.lt_iff_lt]
  dsimp only [succToType]
  rw [OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.mpr (Order.lt_succ _)

private lemma le_of_lt_succToType {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    {x a : θ.ord.ToType} (h : x < succToType hθ a) : x ≤ a := by
  rw [← (Ordinal.ToType.mk (o := θ.ord)).symm.lt_iff_lt] at h
  dsimp only [succToType] at h
  rw [OrderIso.symm_apply_apply] at h
  rw [← (Ordinal.ToType.mk (o := θ.ord)).symm.le_iff_le]
  let o : Ordinal.{u} := ((Ordinal.ToType.mk (o := θ.ord)).symm a).val
  exact Subtype.mk_le_mk.mpr
    (Order.lt_succ_iff.mp (Order.succ_eq_add_one o ▸ Subtype.mk_lt_mk.mp h))

private noncomputable def lubOfBounded {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {U : Set α} (hU : ∃ b : α, ∀ a ∈ U, a ≤ b) : α :=
  WellFounded.min wellFounded_lt {b | ∀ a ∈ U, a ≤ b} hU

private lemma isLUB_lubOfBounded {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {U : Set α} (hU : ∃ b : α, ∀ a ∈ U, a ≤ b) :
    IsLUB U (lubOfBounded hU) :=
  ⟨WellFounded.min_mem wellFounded_lt {b | ∀ a ∈ U, a ≤ b} hU,
   fun _ hu ↦ not_lt.mp fun hlt ↦ WellFounded.not_lt_min wellFounded_lt {b | ∀ a ∈ U, a ≤ b} hu hlt⟩

/-- The least upper bound of a strictly increasing `ℕ`-sequence in a linear order is a limit
element. -/
theorem isLimitElement_of_isLUB_strictMono {α : Type u} [LinearOrder α]
    {f : ℕ → α} (hf : StrictMono f) {δ : α} (hδ : IsLUB (Set.range f) δ) :
    Order.IsLimitElement δ := by
  refine ⟨⟨f 0, (hf Nat.zero_lt_one).trans_le (hδ.1 ⟨1, rfl⟩)⟩, fun z hz ↦ ?_⟩
  have hnot : ¬ ∀ y ∈ Set.range f, y ≤ z := fun hub ↦ hz.not_ge (hδ.2 hub)
  push Not at hnot
  obtain ⟨_, ⟨n, rfl⟩, hzn⟩ := hnot
  exact ⟨f n, hzn, (hf (Nat.lt_succ_self n)).trans_le (hδ.1 ⟨n + 1, rfl⟩)⟩

/-- The set $E_\omega^\theta \subseteq \theta$ of limit points of countable cofinality: elements
that are least upper bounds of strictly increasing $\omega$-sequences in `θ.ord.ToType`. -/
def cofinalOmegaSet (θ : Cardinal.{u}) : Set θ.ord.ToType :=
  {α | ∃ f : ℕ → θ.ord.ToType, StrictMono f ∧ IsLUB (Set.range f) α}

@[simp]
theorem mem_cofinalOmegaSet_iff {θ : Cardinal.{u}} {α : θ.ord.ToType} :
    α ∈ cofinalOmegaSet θ ↔ ∃ f : ℕ → θ.ord.ToType, StrictMono f ∧ IsLUB (Set.range f) α :=
  Iff.rfl

/-- For every regular uncountable cardinal $\theta$, $E_\omega^\theta$ is stationary in
`θ.ord.ToType`. -/
theorem isStationary_cofinalOmegaSet {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hgt : ℵ₀ < θ) :
    IsStationary (cofinalOmegaSet θ) := by
  intro C hC
  choose pick hpickC hpick_le using fun a : θ.ord.ToType ↦ hC.isCofinal a
  let f : ℕ → θ.ord.ToType := Nat.rec (pick (zeroToType hθ)) fun _ cur ↦ pick (succToType hθ cur)
  have hfC : ∀ n, f n ∈ C := fun n ↦ by cases n <;> exact hpickC _
  have hf_strict : StrictMono f :=
    strictMono_nat_of_lt_succ fun n ↦ (lt_succToType hθ (f n)).trans_le (hpick_le _)
  obtain ⟨u, hu⟩ := exists_gt_of_countable_regular hθ hgt (Set.countable_range f)
  have hbd : ∃ b : θ.ord.ToType, ∀ a ∈ Set.range f, a ≤ b := ⟨u, fun a ha ↦ (hu a ha).le⟩
  let α : θ.ord.ToType := lubOfBounded hbd
  have hαlub : IsLUB (Set.range f) α := isLUB_lubOfBounded hbd
  have hαC : α ∈ C :=
    (dirSupClosed_iff_of_linearOrder.mp hC.dirSupClosed)
      (by rintro _ ⟨n, rfl⟩; exact hfC n) (Set.range_nonempty f) hαlub
  exact ⟨α, ⟨f, hf_strict, hαlub⟩, hαC⟩

/-- **Solovay Splitting of $E_\omega^\theta$**: for every regular uncountable cardinal $\theta$,
there exists a family of $\theta$-many pairwise disjoint stationary subsets of $E_\omega^\theta$. -/
theorem exists_pairwise_disjoint_stationary_cofinalOmegaSet {θ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hgt : ℵ₀ < θ) :
    ∃ E : θ.ord.ToType → Set θ.ord.ToType,
      (∀ ξ, E ξ ⊆ cofinalOmegaSet θ) ∧
      (∀ ξ, IsStationary (E ξ)) ∧
      Pairwise fun ξ₁ ξ₂ ↦ Disjoint (E ξ₁) (E ξ₂) := by
  classical
  have hreg := isRegularCardinalOrder_toType hθ
  have hne := nonempty_toType_of_regular hθ
  have hcof := cof_toType_ne_aleph0 hθ hgt
  let fα (α : θ.ord.ToType) : ℕ → θ.ord.ToType :=
    if h : α ∈ cofinalOmegaSet θ then h.choose else fun _ ↦ zeroToType hθ
  have hfα_spec : ∀ α ∈ cofinalOmegaSet θ,
      StrictMono (fα α) ∧ IsLUB (Set.range (fα α)) α := fun α hα ↦ by
    dsimp only [fα]
    simp only [hα, ↓reduceDIte]
    exact hα.choose_spec
  have hfα_lt : ∀ α ∈ cofinalOmegaSet θ, ∀ n : ℕ, fα α n < α := fun α hα n ↦
    ((hfα_spec α hα).1 (Nat.lt_succ_self n)).trans_le ((hfα_spec α hα).2.1 ⟨n + 1, rfl⟩)
  have hex_n : ∃ n : ℕ, ∀ γ : θ.ord.ToType,
      IsStationary {α ∈ cofinalOmegaSet θ | γ ≤ fα α n} := by
    by_contra! hall
    choose γseq hγseq using hall
    have hmem : ∀ n : ℕ, {α ∈ cofinalOmegaSet θ | γseq n ≤ fα α n}ᶜ ∈
        Order.clubFilter θ.ord.ToType hcof := fun n ↦ by
      by_contra hnot
      exact hγseq n ((Order.isStationary_iff_compl_notMem_clubFilter hcof).mpr hnot)
    have hnat_lt : Cardinal.lift.{u, 0} (#ℕ) <
        Cardinal.lift.{0, u} (Order.cof θ.ord.ToType) := by
      rw [Ordinal.cof_toType, hθ.cof_ord, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
      exact hgt
    have hinter : (⋂ n : ℕ, {α ∈ cofinalOmegaSet θ | γseq n ≤ fα α n}ᶜ) ∈
        Order.clubFilter θ.ord.ToType hcof :=
      (Order.isFineNormal_clubFilter hcof).iInter_mem hnat_lt hmem
    obtain ⟨γ_top, hγ_top⟩ := exists_gt_of_countable_regular hθ hgt (Set.countable_range γseq)
    have hray : Set.Ici (succToType hθ γ_top) ∈ Order.clubFilter θ.ord.ToType hcof :=
      Order.Ici_mem_clubFilter hcof (succToType hθ γ_top)
    obtain ⟨C, hCW, hC⟩ := Filter.inter_mem hray hinter
    obtain ⟨α, hαE, hαC⟩ := isStationary_cofinalOmegaSet hθ hgt hC
    have hαW := hCW hαC
    have hgt_top : γ_top < α := (lt_succToType hθ γ_top).trans_le hαW.1
    have hub : γ_top ∈ upperBounds (Set.range (fα α)) := by
      rintro _ ⟨n, rfl⟩
      have hnot : α ∉ {a ∈ cofinalOmegaSet θ | γseq n ≤ fα a n} :=
        Set.mem_iInter.mp hαW.2 n
      have hlt_n : fα α n < γseq n := not_le.mp fun hle ↦ hnot ⟨hαE, hle⟩
      exact (hlt_n.trans (hγ_top (γseq n) ⟨n, rfl⟩)).le
    exact hgt_top.not_ge ((hfα_spec α hαE).2.2 hub)
  obtain ⟨n₀, hn₀⟩ := hex_n
  have hstep_ex : ∀ γ : θ.ord.ToType, ∃ y : θ.ord.ToType,
      γ ≤ y ∧ IsStationary {α ∈ cofinalOmegaSet θ | fα α n₀ = y} := fun γ ↦ by
    have hreg_on : Set.IsRegressiveOn (fun α ↦ fα α n₀)
        {α ∈ cofinalOmegaSet θ | γ ≤ fα α n₀} := fun α hα ↦ hfα_lt α hα.1 n₀
    obtain ⟨y, hy⟩ := Cardinal.exists_isStationary_fiber_of_isRegressiveOn_regular
      hθ hgt (hn₀ γ) hreg_on
    obtain ⟨α₀, ⟨⟨_, hγle⟩, hEq⟩, _⟩ := hy IsClub.univ
    refine ⟨y, hEq ▸ hγle, fun C hC ↦ ?_⟩
    obtain ⟨α, ⟨⟨hαE, _⟩, hαy⟩, hαC⟩ := hy hC
    exact ⟨α, ⟨hαE, hαy⟩, hαC⟩
  choose nextVal hnext_ge hnext_stat using hstep_ex
  let b : θ.ord.ToType → θ.ord.ToType :=
    WellFoundedLT.fix fun ξ rec ↦
      let U : Set θ.ord.ToType := Set.range fun ζ : Set.Iio ξ ↦ rec ζ.val ζ.property
      have hU : #U < θ := Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt ξ)
      nextVal (exists_gt_of_mk_lt_regular hθ hU).choose
  have hb_eq : ∀ ξ : θ.ord.ToType, ∃ u : θ.ord.ToType,
      (∀ ζ < ξ, b ζ < u) ∧ b ξ = nextVal u := fun ξ ↦ by
    have hfix : b ξ =
        nextVal (exists_gt_of_mk_lt_regular hθ
          (Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt ξ) :
            #(Set.range fun ζ : Set.Iio ξ ↦ b ζ.val) < θ)).choose := by
      dsimp only [b]
      rw [WellFoundedLT.fix_eq]
    let hU : #(Set.range fun ζ : Set.Iio ξ ↦ b ζ.val) < θ :=
      Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt ξ)
    refine ⟨(exists_gt_of_mk_lt_regular hθ hU).choose, fun ζ hζ ↦ ?_, hfix⟩
    exact (exists_gt_of_mk_lt_regular hθ hU).choose_spec (b ζ) ⟨⟨ζ, hζ⟩, rfl⟩
  have hb_strict : StrictMono b := fun ζ ξ hζξ ↦ by
    obtain ⟨u, hu, hbξ⟩ := hb_eq ξ
    exact hbξ ▸ (hu ζ hζξ).trans_le (hnext_ge u)
  refine ⟨fun ξ ↦ {α ∈ cofinalOmegaSet θ | fα α n₀ = b ξ},
    fun _ _ h ↦ h.1, fun ξ ↦ ?_, fun ξ₁ ξ₂ hne ↦ ?_⟩
  · obtain ⟨u, _, hbξ⟩ := hb_eq ξ
    dsimp only
    rw [hbξ]
    exact hnext_stat u
  · refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
    exact hb_strict.injective (h₁.2.symm.trans h₂.2)

/-- Partition of $\omega_1$ (`(ℵ₁).ord.ToType`) into $\omega$-many pairwise disjoint stationary
subsets. -/
theorem exists_partition_aleph_one_stationary_nat :
    ∃ S : ℕ → Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType,
      (∀ n, IsStationary (S n)) ∧
      Pairwise (fun m n ↦ Disjoint (S m) (S n)) ∧
      (⋃ n : ℕ, S n) = Set.univ := by
  obtain ⟨E, _, hE_stat, hE_disj⟩ := exists_pairwise_disjoint_stationary_cofinalOmegaSet
    Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one
  have hnat_lt : ∀ n : ℕ, (n : Ordinal.{u}) < (Cardinal.aleph 1 : Cardinal.{u}).ord := fun n ↦
    Cardinal.lt_ord.mpr (by
      rw [Ordinal.card_nat]
      exact (Cardinal.lt_aleph0.mpr ⟨n, rfl⟩).trans Cardinal.aleph0_lt_aleph_one)
  let emb (n : ℕ) : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
    Ordinal.ToType.mk ⟨(n : Ordinal.{u}), hnat_lt n⟩
  have hemb_inj : Function.Injective emb := fun m n h ↦ by
    have h1 := congrArg (fun x ↦ ((Ordinal.ToType.mk
      (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm x).val) h
    simp only [emb, OrderIso.symm_apply_apply] at h1
    exact Nat.cast_injective h1
  let U (n : ℕ) : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := E (emb n)
  let S : ℕ → Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
    | 0 => (⋃ k : ℕ, U (k + 1))ᶜ
    | n + 1 => U (n + 1)
  have hU0_sub : U 0 ⊆ S 0 := fun α hα0 hmem ↦ by
    obtain ⟨k, hαk⟩ := Set.mem_iUnion.mp hmem
    exact Set.disjoint_left.mp (hE_disj (fun h ↦ Nat.zero_ne_add_one k (hemb_inj h))) hα0 hαk
  refine ⟨S, fun n ↦ ?_, fun m n hmn ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      intro C hC
      obtain ⟨α, hαU, hαC⟩ := hE_stat (emb 0) hC
      exact ⟨α, hU0_sub hαU, hαC⟩
    | succ k => exact hE_stat (emb (k + 1))
  · cases m with
    | zero =>
      cases n with
      | zero => exact False.elim (hmn rfl)
      | succ k =>
        exact Set.disjoint_left.mpr fun α hα0 hαk ↦ hα0 (Set.mem_iUnion.mpr ⟨k, hαk⟩)
    | succ j =>
      cases n with
      | zero =>
        exact Set.disjoint_right.mpr fun α hα0 hαj ↦ hα0 (Set.mem_iUnion.mpr ⟨j, hαj⟩)
      | succ k =>
        exact hE_disj fun h ↦ hmn (hemb_inj h)
  · ext α
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h : ∃ k : ℕ, α ∈ U (k + 1)
    · obtain ⟨k, hk⟩ := h
      exact ⟨k + 1, hk⟩
    · exact ⟨0, fun hmem ↦ h (Set.mem_iUnion.mp hmem)⟩

end SolovaySplitting

/-! ### 2. The Strong Reflection Principle (`SRP`) from Martin's Maximum -/

section StrongReflectionPrinciple

private abbrev Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType

private noncomputable def zeroΩ₁ : Ω₁.{u} := zeroToType Cardinal.isRegular_aleph_one

private noncomputable def succΩ₁ (a : Ω₁.{u}) : Ω₁.{u} := succToType Cardinal.isRegular_aleph_one a

private lemma lt_succΩ₁ (a : Ω₁.{u}) : a < succΩ₁ a := lt_succToType Cardinal.isRegular_aleph_one a

private lemma le_of_lt_succΩ₁ {x a : Ω₁.{u}} (h : x < succΩ₁ a) : x ≤ a :=
  le_of_lt_succToType Cardinal.isRegular_aleph_one h

private lemma omegaOneEquivIio_val (a : Ω₁.{u}) :
    (omegaOneEquivIio a).val =
      ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).val := rfl

private lemma omegaOneEquivIio_zero : (omegaOneEquivIio (zeroΩ₁.{u})).val = 0 := by
  rw [omegaOneEquivIio_val]
  dsimp only [zeroΩ₁, zeroToType]
  rw [OrderIso.symm_apply_apply]

private lemma omegaOneEquivIio_succ (z : Ω₁.{u}) :
    (omegaOneEquivIio (succΩ₁ z)).val = (omegaOneEquivIio z).val + 1 := by
  rw [omegaOneEquivIio_val, omegaOneEquivIio_val]
  dsimp only [succΩ₁, succToType]
  rw [OrderIso.symm_apply_apply]

private lemma countable_Iio_aleph_one (a : Ω₁.{u}) : (Set.Iio a : Set Ω₁.{u}).Countable :=
  Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp (mk_Iio_toType_lt a))

private lemma countable_Iic_aleph_one (a : Ω₁.{u}) : (Set.Iic a : Set Ω₁.{u}).Countable := by
  have hEq : (Set.Iic a : Set Ω₁.{u}) = insert a (Set.Iio a) := by ext x; simp [le_iff_eq_or_lt]
  exact hEq ▸ (countable_Iio_aleph_one a).insert a

/-- An element `δ` of `(ℵ₁).ord.ToType` is a limit element iff its image in `Set.Iio ω₁` is a
successor-limit ordinal. -/
theorem isLimitElement_iff_isSuccLimit (δ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    Order.IsLimitElement δ ↔ Order.IsSuccLimit (omegaOneEquivIio δ).val := by
  let e := omegaOneEquivIio.{u}
  constructor
  · rintro ⟨⟨y₀, hy₀⟩, hstep⟩
    refine ⟨not_isMin_of_lt (Subtype.coe_lt_coe.mpr (e.strictMono hy₀)),
      Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγδ ↦ ?_⟩
    let z : Ω₁.{u} := e.symm ⟨γ, hγδ.trans (e δ).property⟩
    have hzδ : z < δ := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact Subtype.mk_lt_mk.mpr hγδ
    obtain ⟨w, hzw, hwδ⟩ := hstep z hzδ
    have hγw : γ < (e w).val := by
      have h1 := e.strictMono hzw
      rw [e.apply_symm_apply] at h1
      exact h1
    exact (Order.succ_le_of_lt hγw).trans_lt (Subtype.coe_lt_coe.mpr (e.strictMono hwδ))
  · intro hlim
    refine ⟨⟨zeroΩ₁, ?_⟩, fun z hzδ ↦ ⟨succΩ₁ z, lt_succΩ₁ z, ?_⟩⟩
    · rw [← e.lt_iff_lt]
      exact Subtype.coe_lt_coe.mp (omegaOneEquivIio_zero.symm ▸ hlim.bot_lt)
    · rw [← e.lt_iff_lt]
      exact Subtype.coe_lt_coe.mp
        ((omegaOneEquivIio_succ z).symm ▸
          hlim.add_one_lt (Subtype.coe_lt_coe.mpr (e.strictMono hzδ)))

private lemma exists_strictMono_cofinal_Iio {α ptop : Ω₁.{u}}
    (hlim : Order.IsLimitElement α) (hptop : ptop < α) :
    ∃ seq : ℕ → Ω₁.{u}, StrictMono seq ∧ ptop < seq 0 ∧ (∀ n, seq n < α) ∧
      ∀ γ < α, ∃ n, γ ≤ seq n := by
  have hsucc_lt : ∀ x < α, succΩ₁ x < α := fun x hx ↦ by
    obtain ⟨w, hxw, hwα⟩ := hlim.2 x hx
    exact (not_lt.mp fun hlt ↦ hxw.not_ge (le_of_lt_succΩ₁ hlt)).trans_lt hwα
  have hne : (Set.Iio α : Set Ω₁.{u}).Nonempty := ⟨ptop, hptop⟩
  obtain ⟨enum, henum⟩ := (countable_Iio_aleph_one α).exists_eq_range hne
  have henum_lt : ∀ n : ℕ, enum n < α := fun n ↦
    show enum n ∈ Set.Iio α from henum.symm ▸ Set.mem_range_self n
  let seq : ℕ → Ω₁.{u} :=
    Nat.rec (succΩ₁ ptop) fun n cur ↦ succΩ₁ (max cur (enum n))
  have hstrict : StrictMono seq :=
    strictMono_nat_of_lt_succ fun n ↦ (le_max_left _ _).trans_lt (lt_succΩ₁ _)
  have hlt : ∀ n : ℕ, seq n < α := fun n ↦ by
    induction n with
    | zero => exact hsucc_lt ptop hptop
    | succ n ih => exact hsucc_lt _ (max_lt ih (henum_lt n))
  refine ⟨seq, hstrict, lt_succΩ₁ ptop, hlt, fun γ hγ ↦ ?_⟩
  obtain ⟨n, hn⟩ : γ ∈ Set.range enum := henum ▸ hγ
  exact ⟨n + 1, hn ▸ (le_max_right (seq n) (enum n)).trans (lt_succΩ₁ _).le⟩

/-- A family `S ⊆ [X]^{≤ω}` is **projective stationary** relative to an injection
`ι : (ℵ₁).ord.ToType → X` if for every stationary `T ⊆ (ℵ₁).ord.ToType`, the subfamily
`{x ∈ S | ∃ δ ∈ T, ι⁻¹(x) = Iio δ}` is stationary in `CountableSubset X`. -/
def IsProjectiveStationary {X : Type u}
    (ι : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X)
    (S : Set (CountableSubset X)) : Prop :=
  ∀ T : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, IsStationary T →
    CountableSubset.IsStationary {x ∈ S | ∃ δ ∈ T, ι ⁻¹' (x : Set X) = Set.Iio δ}

@[simp]
theorem isProjectiveStationary_iff {X : Type u}
    {ι : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X}
    {S : Set (CountableSubset X)} :
    IsProjectiveStationary ι S ↔
      ∀ T : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, IsStationary T →
        CountableSubset.IsStationary {x ∈ S | ∃ δ ∈ T, ι ⁻¹' (x : Set X) = Set.Iio δ} :=
  Iff.rfl

private lemma isStationary_of_isProjectiveStationary {X : Type u} {ι : Ω₁.{u} → X}
    {S : Set (CountableSubset X)} (hS : IsProjectiveStationary ι S) :
    CountableSubset.IsStationary S := by
  have : Nonempty Ω₁.{u} := ⟨zeroΩ₁⟩
  exact (hS Set.univ (IsClub.univ.isStationary Order.cof_aleph_one_ord_toType_ne_aleph0)).mono
    fun _ hx ↦ hx.1

/-- Conditions of the Strong Reflection Principle forcing `SRPPoset S`: continuous monotone
sequences `seq : [0, top] → S` in `CountableSubset X`. -/
structure SRPPoset {X : Type u} (S : Set (CountableSubset X)) where
  /-- Upper endpoint of the sequence domain `[0, top] ⊆ (ℵ₁).ord.ToType`. -/
  top : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  /-- Sequence of countable subsets of `X`, meaningful on `Set.Iic top`. -/
  seq : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → CountableSubset X
  /-- Monotonicity on `Set.Iic top`. -/
  mono : ∀ α β, α ≤ β → β ≤ top → seq α ≤ seq β
  /-- Continuity at limit elements `δ ≤ top`. -/
  cont : ∀ δ ≤ top, Order.IsLimitElement δ → ∀ a : X, a ∈ seq δ ↔ ∃ α < δ, a ∈ seq α
  /-- Membership of every stage `α ≤ top` in `S`. -/
  mem : ∀ α ≤ top, seq α ∈ S

/-- Forcing preorder on `SRPPoset S`: `q ≤ p` iff `q` end-extends `p` above `p.top`. -/
instance SRPPoset.instPreorder {X : Type u} (S : Set (CountableSubset X)) :
    Preorder (SRPPoset S) where
  le q p := p.top ≤ q.top ∧ ∀ α ≤ p.top, q.seq α = p.seq α
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hrq hqp :=
    ⟨hqp.1.trans hrq.1, fun α hα ↦ (hrq.2 α (hα.trans hqp.1)).trans (hqp.2 α hα)⟩

@[simp]
theorem SRPPoset.le_iff {X : Type u} {S : Set (CountableSubset X)} {q p : SRPPoset S} :
    q ≤ p ↔ p.top ≤ q.top ∧ ∀ α ≤ p.top, q.seq α = p.seq α :=
  Iff.rfl

private lemma srpPoset_nonempty {X : Type u} {S : Set (CountableSubset X)}
    (hS : CountableSubset.IsStationary S) : Nonempty (SRPPoset S) := by
  obtain ⟨x₀, hx₀, _⟩ := hS.isCofinal ⊥
  refine ⟨⟨zeroΩ₁, fun _ ↦ x₀, fun _ _ _ _ ↦ le_rfl, fun δ hδ hlim ↦ ?_, fun _ _ ↦ hx₀⟩⟩
  obtain ⟨y, hy⟩ := hlim.1
  have hy0 : y < zeroΩ₁ := hy.trans_le hδ
  rw [← (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.lt_iff_lt] at hy0
  dsimp only [zeroΩ₁, zeroToType] at hy0
  rw [OrderIso.symm_apply_apply] at hy0
  exact False.elim (not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ _) (Subtype.mk_lt_mk.mp hy0))

/-- Common limit-condition builder for a decreasing `ℕ`-chain in `SRPPoset S` whose tops climb
cofinally to a limit element `δ` and whose top sets exhaust `M_X ∈ S`. -/
private noncomputable def srpChainLimit {X : Type u} {S : Set (CountableSubset X)}
    (pseq : ℕ → SRPPoset S) (hanti : ∀ m n, m ≤ n → pseq n ≤ pseq m)
    {δ : Ω₁.{u}} (hδlim : Order.IsLimitElement δ)
    {M_X : CountableSubset X} (hMX_S : M_X ∈ S)
    (htop_lt : ∀ n, (pseq n).top < δ)
    (htop_cof : ∀ γ < δ, ∃ n, γ ≤ (pseq n).top)
    (hseq_le : ∀ n, (pseq n).seq (pseq n).top ≤ M_X)
    (hMX_cov : ∀ a ∈ M_X, ∃ n, a ∈ (pseq n).seq (pseq n).top) :
    {q : SRPPoset S // q.top = δ ∧ q.seq δ = M_X ∧ ∀ n, q ≤ pseq n} := by
  classical
  let seqQ (γ : Ω₁.{u}) : CountableSubset X :=
    if h : γ < δ then (pseq (htop_cof γ h).choose).seq γ else M_X
  have hseqQ_eq : ∀ n, ∀ γ ≤ (pseq n).top, seqQ γ = (pseq n).seq γ := fun n γ hγ ↦ by
    have hγδ : γ < δ := hγ.trans_lt (htop_lt n)
    dsimp only [seqQ]
    simp only [hγδ, ↓reduceDIte]
    let m := (htop_cof γ hγδ).choose
    have hm : γ ≤ (pseq m).top := (htop_cof γ hγδ).choose_spec
    rcases le_total m n with hmn | hnm
    · exact ((hanti m n hmn).2 γ hm).symm
    · exact (hanti n m hnm).2 γ hγ
  have hseqQ_top : seqQ δ = M_X := by simp [seqQ]
  have hmono : ∀ α β, α ≤ β → β ≤ δ → seqQ α ≤ seqQ β := by
    intro α β hαβ hβδ
    rcases hβδ.eq_or_lt with rfl | hβlt
    · rcases hαβ.eq_or_lt with rfl | hαlt
      · exact le_rfl
      · obtain ⟨n, hn⟩ := htop_cof α hαlt
        rw [hseqQ_eq n α hn, hseqQ_top]
        exact ((pseq n).mono α (pseq n).top hn le_rfl).trans (hseq_le n)
    · obtain ⟨n, hn⟩ := htop_cof β hβlt
      rw [hseqQ_eq n α (hαβ.trans hn), hseqQ_eq n β hn]
      exact (pseq n).mono α β hαβ hn
  have hcont : ∀ η ≤ δ, Order.IsLimitElement η → ∀ a : X, a ∈ seqQ η ↔ ∃ α < η, a ∈ seqQ α := by
    intro η hηδ hηlim a
    rcases hηδ.eq_or_lt with rfl | hηlt
    · rw [hseqQ_top]
      refine ⟨fun ha ↦ ?_, fun ⟨α, hαη, ha⟩ ↦ hseqQ_top ▸ hmono α η hαη.le le_rfl ha⟩
      obtain ⟨n, hn⟩ := hMX_cov a ha
      refine ⟨(pseq n).top, htop_lt n, ?_⟩
      rwa [hseqQ_eq n (pseq n).top le_rfl]
    · obtain ⟨n, hn⟩ := htop_cof η hηlt
      rw [hseqQ_eq n η hn, (pseq n).cont η hn hηlim a]
      refine ⟨fun ⟨α, hαη, ha⟩ ↦ ⟨α, hαη, ?_⟩, fun ⟨α, hαη, ha⟩ ↦ ⟨α, hαη, ?_⟩⟩
      · rwa [hseqQ_eq n α (hαη.le.trans hn)]
      · rwa [hseqQ_eq n α (hαη.le.trans hn)] at ha
  have hmem : ∀ γ ≤ δ, seqQ γ ∈ S := by
    intro γ hγδ
    rcases hγδ.eq_or_lt with rfl | hγlt
    · exact hseqQ_top ▸ hMX_S
    · obtain ⟨n, hn⟩ := htop_cof γ hγlt
      rw [hseqQ_eq n γ hn]
      exact (pseq n).mem γ hn
  let _ := hδlim
  let q : SRPPoset S := ⟨δ, seqQ, hmono, hcont, hmem⟩
  exact ⟨q, rfl, hseqQ_top, fun n ↦ ⟨(htop_lt n).le, fun γ hγ ↦ hseqQ_eq n γ hγ⟩⟩

/-- Every condition `p : SRPPoset S` with `p.top < α` can be extended to a condition `q ≤ p` with
`q.top = α` and any prescribed element `a : X` in `q.seq α`. -/
private theorem srp_extend_dense {X : Type u} {S : Set (CountableSubset X)}
    (hS : CountableSubset.IsStationary S) :
    ∀ α : Ω₁.{u}, ∀ p : SRPPoset S, p.top < α → ∀ a : X,
      ∃ q : SRPPoset S, q ≤ p ∧ q.top = α ∧ a ∈ q.seq α := by
  classical
  intro α
  induction α using WellFoundedLT.induction with | ind α IH =>
  intro p hptop a
  by_cases hlim : Order.IsLimitElement α
  · obtain ⟨αseq, hα_strict, hptop_lt0, hα_lt, hα_cof⟩ :=
      exists_strictMono_cofinal_Iio hlim hptop
    have hext_ex : ∀ (n : ℕ) (r : SRPPoset S), r.top < αseq n → ∀ x : X,
        ∃ r' : SRPPoset S, r' ≤ r ∧ r'.top = αseq n ∧ x ∈ r'.seq (αseq n) :=
      fun n r hr x ↦ IH (αseq n) (hα_lt n) r hr x
    let stepP (n : ℕ) (r : SRPPoset S) (x : X) : SRPPoset S :=
      if hr : r.top < αseq n then (hext_ex n r hr x).choose else r
    have hstepP_spec : ∀ (n : ℕ) (r : SRPPoset S) (hr : r.top < αseq n) (x : X),
        stepP n r x ≤ r ∧ (stepP n r x).top = αseq n ∧ x ∈ (stepP n r x).seq (αseq n) := by
      intro n r hr x
      dsimp only [stepP]
      simp only [hr, ↓reduceDIte]
      exact (hext_ex n r hr x).choose_spec
    let H := X ⊕ SRPPoset S
    have hS_H : CountableSubset.IsStationary
        (CountableSubset.comap (Sum.inl : X → H) Sum.inl_injective ⁻¹' S) :=
      (CountableSubset.isStationary_preimage_comap_iff Sum.inl_injective).mpr hS
    let 𝒞₁ : Set (CountableSubset H) :=
      Set.Ici (CountableSubset.ofList [Sum.inl a, Sum.inr p])
    have h𝒞₁ : CountableSubset.IsClub 𝒞₁ :=
      CountableSubset.isClub_Ici (CountableSubset.ofList [Sum.inl a, Sum.inr p])
    let g₁ : H → CountableSubset H
      | Sum.inl _ => ⊥
      | Sum.inr r => CountableSubset.map Sum.inl (r.seq r.top)
    have h𝒞₂ : CountableSubset.IsClub {M : CountableSubset H | ∀ y ∈ M, g₁ y ≤ M} :=
      CountableSubset.isClub_forall_mem g₁
    let h_sk (n : ℕ) : List H → CountableSubset H
      | [Sum.inr r, Sum.inl x] => CountableSubset.singleton (Sum.inr (stepP n r x))
      | _ => ⊥
    have h𝒞₃ : CountableSubset.IsClub (⋂ n : ℕ, CountableSubset.skolemClosedSet (h_sk n)) :=
      CountableSubset.IsClub.iInter_nat fun n ↦ CountableSubset.isClub_skolemClosedSet (h_sk n)
    obtain ⟨M, hMS, ⟨⟨hM₁, hM₂⟩, hM₃⟩⟩ := hS_H _ ((h𝒞₁.inter h𝒞₂).inter h𝒞₃)
    let M_X : CountableSubset X := CountableSubset.comap Sum.inl Sum.inl_injective M
    have hMX_S : M_X ∈ S := hMS
    have haM : Sum.inl a ∈ M := hM₁ (by simp)
    have hpM : Sum.inr p ∈ M := hM₁ (by simp)
    have haMX : a ∈ M_X := haM
    obtain ⟨enumX, henumX⟩ := (CountableSubset.countable_coe M_X).exists_eq_range ⟨a, haMX⟩
    have henumX_M : ∀ n, Sum.inl (enumX n) ∈ M := fun n ↦
      show enumX n ∈ (M_X : Set X) from henumX.symm ▸ Set.mem_range_self n
    have hM_step : ∀ n r x, Sum.inr r ∈ M → Sum.inl x ∈ M → Sum.inr (stepP n r x) ∈ M := by
      intro n r x hrM hxM
      have hcl : h_sk n [Sum.inr r, Sum.inl x] ≤ M :=
        (Set.mem_iInter.mp hM₃ n) [Sum.inr r, Sum.inl x] (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hrM
          · rcases List.mem_cons.mp hy' with rfl | hy''
            · exact hxM
            · simp at hy'')
      exact hcl (CountableSubset.mem_singleton_iff.mpr rfl)
    let pseq : ℕ → SRPPoset S :=
      Nat.rec (stepP 0 p (enumX 0)) fun n cur ↦ stepP (n + 1) cur (enumX (n + 1))
    have hpseq_prop : ∀ n, pseq n ≤ p ∧ (pseq n).top = αseq n ∧
        enumX n ∈ (pseq n).seq (αseq n) ∧ Sum.inr (pseq n) ∈ M := by
      intro n
      induction n with
      | zero =>
        have h0 := hstepP_spec 0 p hptop_lt0 (enumX 0)
        exact ⟨h0.1, h0.2.1, h0.2.2, hM_step 0 p (enumX 0) hpM (henumX_M 0)⟩
      | succ n ih =>
        have hlt : (pseq n).top < αseq (n + 1) := ih.2.1 ▸ hα_strict (Nat.lt_succ_self n)
        have hstep := hstepP_spec (n + 1) (pseq n) hlt (enumX (n + 1))
        exact ⟨hstep.1.trans ih.1, hstep.2.1, hstep.2.2,
          hM_step (n + 1) (pseq n) (enumX (n + 1)) ih.2.2.2 (henumX_M (n + 1))⟩
    have hanti : ∀ m n, m ≤ n → pseq n ≤ pseq m := by
      intro m n hmn
      induction hmn with
      | refl => exact le_rfl
      | @step k _ ih =>
        have hlt : (pseq k).top < αseq (k + 1) :=
          (hpseq_prop k).2.1 ▸ hα_strict (Nat.lt_succ_self k)
        exact (hstepP_spec (k + 1) (pseq k) hlt (enumX (k + 1))).1.trans ih
    have hseq_le : ∀ n, (pseq n).seq (pseq n).top ≤ M_X := fun n x hx ↦
      hM₂ (Sum.inr (pseq n)) (hpseq_prop n).2.2.2 (CountableSubset.mem_map_iff.mpr ⟨x, hx, rfl⟩)
    have hMX_cov : ∀ x ∈ M_X, ∃ n, x ∈ (pseq n).seq (pseq n).top := fun x hx ↦ by
      obtain ⟨n, rfl⟩ : x ∈ Set.range enumX := henumX ▸ hx
      exact ⟨n, (hpseq_prop n).2.1.symm ▸ (hpseq_prop n).2.2.1⟩
    let lim := srpChainLimit pseq hanti hlim hMX_S
      (fun n ↦ (hpseq_prop n).2.1 ▸ hα_lt n)
      (fun γ hγ ↦ let ⟨n, hn⟩ := hα_cof γ hγ; ⟨n, (hpseq_prop n).2.1 ▸ hn⟩)
      hseq_le hMX_cov
    exact ⟨lim.val, (lim.property.2.2 0).trans
        (hpseq_prop 0).1, lim.property.1, by rw [lim.property.2.1]; exact haMX⟩
  · have hpred : ∃ β < α, ∀ w < α, w ≤ β := by
      by_contra! hall
      exact hlim ⟨⟨p.top, hptop⟩, fun z hz ↦
        let ⟨w, hwα, hzw⟩ := hall z hz; ⟨w, hzw, hwα⟩⟩
    obtain ⟨β, hβα, hβmax⟩ := hpred
    have hpβ : p.top ≤ β := hβmax p.top hptop
    have hr_ex : ∃ r : SRPPoset S, r ≤ p ∧ r.top = β := by
      rcases hpβ.eq_or_lt with rfl | hlt
      · exact ⟨p, le_rfl, rfl⟩
      · obtain ⟨r, hrp, hrtop, _⟩ := IH β hβα p hlt a
        exact ⟨r, hrp, hrtop⟩
    obtain ⟨r, hrp, hrtop⟩ := hr_ex
    obtain ⟨y, hyS, hyge⟩ := hS.isCofinal (r.seq β ⊔ CountableSubset.singleton a)
    let seqQ (γ : Ω₁.{u}) : CountableSubset X := if γ = α then y else r.seq γ
    have hmono : ∀ γ₁ γ₂, γ₁ ≤ γ₂ → γ₂ ≤ α → seqQ γ₁ ≤ seqQ γ₂ := by
      intro γ₁ γ₂ h12 h2α
      rcases h2α.eq_or_lt with rfl | h2lt
      · dsimp only [seqQ]
        by_cases h1 : γ₁ = γ₂
        · simp [h1]
        · have h1β : γ₁ ≤ r.top := hrtop.symm ▸ hβmax γ₁ (lt_of_le_of_ne h12 h1)
          simp only [h1, ↓reduceIte]
          exact ((r.mono γ₁ r.top h1β le_rfl).trans (hrtop ▸ le_sup_left)).trans hyge
      · have h2ne : γ₂ ≠ α := h2lt.ne
        have h1ne : γ₁ ≠ α := (h12.trans_lt h2lt).ne
        dsimp only [seqQ]
        simp only [h1ne, h2ne, ↓reduceIte]
        exact r.mono γ₁ γ₂ h12 (hrtop.symm ▸ hβmax γ₂ h2lt)
    have hcont : ∀ δ ≤ α, Order.IsLimitElement δ → ∀ x : X,
        x ∈ seqQ δ ↔ ∃ γ < δ, x ∈ seqQ γ := by
      intro δ hδα hδlim x
      have hδlt : δ < α := lt_of_le_of_ne hδα fun h ↦ hlim (h ▸ hδlim)
      have hδβ : δ ≤ r.top := hrtop.symm ▸ hβmax δ hδlt
      have hδne : δ ≠ α := hδlt.ne
      dsimp only [seqQ]
      simp only [hδne, ↓reduceIte]
      rw [r.cont δ hδβ hδlim x]
      refine ⟨fun ⟨γ, hγδ, hx⟩ ↦ ⟨γ, hγδ, ?_⟩, fun ⟨γ, hγδ, hx⟩ ↦ ⟨γ, hγδ, ?_⟩⟩
      · simp only [(hγδ.trans hδlt).ne, ↓reduceIte]; exact hx
      · simp only [(hγδ.trans hδlt).ne, ↓reduceIte] at hx; exact hx
    have hmem : ∀ γ ≤ α, seqQ γ ∈ S := by
      intro γ hγα
      rcases hγα.eq_or_lt with rfl | hγlt
      · simp [seqQ, hyS]
      · dsimp only [seqQ]
        simp only [hγlt.ne, ↓reduceIte]
        exact r.mem γ (hrtop.symm ▸ hβmax γ hγlt)
    let q : SRPPoset S := ⟨α, seqQ, hmono, hcont, hmem⟩
    have hqr : q ≤ r := by
      refine ⟨hrtop.symm ▸ hβα.le, fun γ hγ ↦ ?_⟩
      have hγne : γ ≠ α := ((hrtop ▸ hγ).trans_lt hβα).ne
      simp only [q, seqQ, hγne, ↓reduceIte]
    exact ⟨q, hqr.trans hrp, rfl, by
      change a ∈ seqQ α
      simp only [seqQ, ↓reduceIte]
      exact hyge
        (CountableSubset.mem_sup_iff.mpr (Or.inr (CountableSubset.mem_singleton_iff.mpr rfl)))⟩

/-- Every forcing poset `SRPPoset S` associated to a projective stationary family `S` preserves
stationary subsets of $\omega_1$. -/
theorem preservesStationaryOmegaOne_srpPoset {X : Type u}
    {ι : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X}
    (hι : Function.Injective ι) {S : Set (CountableSubset X)}
    (hS : IsProjectiveStationary ι S) :
    PreservesStationaryOmegaOne (SRPPoset S) := by
  classical
  refine preservesStationaryOmegaOne_iff.mpr fun T' hT' C hC p₀ ↦ ?_
  let e := omegaOneEquivIio.{u}
  let T : Set Ω₁.{u} := e ⁻¹' T'
  have hT : IsStationary T := isStationary_preimage_omegaOneEquivIio hT'
  have hS_stat : CountableSubset.IsStationary S := isStationary_of_isProjectiveStationary hS
  let S_T : Set (CountableSubset X) := {x ∈ S | ∃ δ ∈ T, ι ⁻¹' (x : Set X) = Set.Iio δ}
  have hST : CountableSubset.IsStationary S_T := hS T hT
  let H := X ⊕ SRPPoset S ⊕ Ω₁.{u}
  have hST_H : CountableSubset.IsStationary
      (CountableSubset.comap (Sum.inl : X → H) Sum.inl_injective ⁻¹' S_T) :=
    (CountableSubset.isStationary_preimage_comap_iff Sum.inl_injective).mpr hST
  have hC_step : ∀ (r : SRPPoset S) (α : Ω₁.{u}),
      ∃ r' : SRPPoset S, r' ≤ r ∧ ∃ β : Ω₁.{u}, α ≤ β ∧ r' ∈ C (e β) := fun r α ↦ by
    obtain ⟨r', hr', hmem⟩ := isDense_iff.mp (hC.2.1 (e α)) r
    obtain ⟨β', hαβ', hr'C⟩ := Set.mem_iUnion₂.mp hmem
    refine ⟨r', hr', e.symm β', ?_, by simpa [e.apply_symm_apply] using hr'C⟩
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact hαβ'
  let clubExt (r : SRPPoset S) (α : Ω₁.{u}) : SRPPoset S × Ω₁.{u} :=
    ((hC_step r α).choose, (hC_step r α).choose_spec.2.choose)
  have hclubExt_spec : ∀ r α, (clubExt r α).1 ≤ r ∧ α ≤ (clubExt r α).2 ∧
      (clubExt r α).1 ∈ C (e (clubExt r α).2) := fun r α ↦
    ⟨(hC_step r α).choose_spec.1, (hC_step r α).choose_spec.2.choose_spec.1,
     (hC_step r α).choose_spec.2.choose_spec.2⟩
  let denseExt (r : SRPPoset S) (α : Ω₁.{u}) (x : X) : SRPPoset S :=
    if hr : r.top < α then (srp_extend_dense hS_stat α r hr x).choose else r
  have hdenseExt_spec : ∀ r α (hr : r.top < α) x,
      denseExt r α x ≤ r ∧ (denseExt r α x).top = α ∧ x ∈ (denseExt r α x).seq α := by
    intro r α hr x
    dsimp only [denseExt]
    simp only [hr, ↓reduceDIte]
    exact (srp_extend_dense hS_stat α r hr x).choose_spec
  let 𝒞₁ : Set (CountableSubset H) :=
    Set.Ici (CountableSubset.ofList [Sum.inr (Sum.inl p₀), Sum.inr (Sum.inr zeroΩ₁)])
  have h𝒞₁ : CountableSubset.IsClub 𝒞₁ :=
    CountableSubset.isClub_Ici
      (CountableSubset.ofList [Sum.inr (Sum.inl p₀), Sum.inr (Sum.inr zeroΩ₁)])
  let g_unary : H → CountableSubset H
    | Sum.inl x =>
      if h : ∃ α : Ω₁.{u}, ι α = x then
        CountableSubset.singleton (Sum.inr (Sum.inr h.choose))
      else ⊥
    | Sum.inr (Sum.inl r) =>
      CountableSubset.map Sum.inl (r.seq r.top) ⊔
        CountableSubset.singleton (Sum.inr (Sum.inr r.top))
    | Sum.inr (Sum.inr α) =>
      CountableSubset.ofList [Sum.inl (ι α), Sum.inr (Sum.inr (succΩ₁ α))]
  have h𝒞₂ : CountableSubset.IsClub {M : CountableSubset H | ∀ y ∈ M, g_unary y ≤ M} :=
    CountableSubset.isClub_forall_mem g_unary
  let h_sk : List H → CountableSubset H
    | [Sum.inr (Sum.inl r), Sum.inr (Sum.inr α)] =>
      CountableSubset.ofList
        [Sum.inr (Sum.inl (clubExt r α).1), Sum.inr (Sum.inr (clubExt r α).2)]
    | [Sum.inr (Sum.inl r), Sum.inr (Sum.inr α), Sum.inl x] =>
      CountableSubset.singleton (Sum.inr (Sum.inl (denseExt r α x)))
    | _ => ⊥
  have h𝒞₃ : CountableSubset.IsClub (CountableSubset.skolemClosedSet h_sk) :=
    CountableSubset.isClub_skolemClosedSet h_sk
  obtain ⟨M, hMST, ⟨⟨hM₁, hM₂⟩, hM₃⟩⟩ := hST_H _ ((h𝒞₁.inter h𝒞₂).inter h𝒞₃)
  let M_X : CountableSubset X := CountableSubset.comap Sum.inl Sum.inl_injective M
  obtain ⟨hMX_S, δ, hδT, hδ_pre⟩ := hMST
  have hp₀M : Sum.inr (Sum.inl p₀) ∈ M := hM₁ (by simp)
  have h0M : Sum.inr (Sum.inr zeroΩ₁) ∈ M := hM₁ (by simp)
  have hΩ_iff : ∀ α : Ω₁.{u}, Sum.inr (Sum.inr α) ∈ M ↔ α < δ := fun α ↦ by
    have h1 : Sum.inr (Sum.inr α) ∈ M ↔ Sum.inl (ι α) ∈ M := by
      refine ⟨fun hαM ↦ hM₂ _ hαM (by simp [g_unary]), fun hxM ↦ ?_⟩
      have hex : ∃ β : Ω₁.{u}, ι β = ι α := ⟨α, rfl⟩
      have hEq : hex.choose = α := hι hex.choose_spec
      have hsub := hM₂ (Sum.inl (ι α)) hxM
      dsimp only [g_unary] at hsub
      simp only [hex, ↓reduceDIte] at hsub
      exact hEq ▸ hsub (CountableSubset.mem_singleton_iff.mpr rfl)
    rw [h1]
    change α ∈ ι ⁻¹' (M_X : Set X) ↔ α < δ
    rw [hδ_pre, Set.mem_Iio]
  have h0δ : zeroΩ₁ < δ := (hΩ_iff zeroΩ₁).mp h0M
  have hsucc_lt_δ : ∀ α < δ, succΩ₁ α < δ := fun α hα ↦
    (hΩ_iff (succΩ₁ α)).mp (hM₂ _ ((hΩ_iff α).mpr hα) (by simp [g_unary]))
  have hδlim : Order.IsLimitElement δ :=
    ⟨⟨zeroΩ₁, h0δ⟩, fun z hz ↦ ⟨succΩ₁ z, lt_succΩ₁ z, hsucc_lt_δ z hz⟩⟩
  have hδsuccLim : Order.IsSuccLimit (e δ).val := (isLimitElement_iff_isSuccLimit δ).mp hδlim
  have htop_lt_δ : ∀ r : SRPPoset S, Sum.inr (Sum.inl r) ∈ M → r.top < δ := fun r hrM ↦
    (hΩ_iff r.top).mp
      (hM₂ _ hrM
        (CountableSubset.mem_sup_iff.mpr (Or.inr (CountableSubset.mem_singleton_iff.mpr rfl))))
  have hseq_le_MX : ∀ r : SRPPoset S, Sum.inr (Sum.inl r) ∈ M → r.seq r.top ≤ M_X :=
    fun r hrM x hx ↦
      hM₂ _ hrM
        (CountableSubset.mem_sup_iff.mpr (Or.inl (CountableSubset.mem_map_iff.mpr ⟨x, hx, rfl⟩)))
  have hclub_M : ∀ r α, Sum.inr (Sum.inl r) ∈ M → α < δ →
      Sum.inr (Sum.inl (clubExt r α).1) ∈ M ∧ (clubExt r α).2 < δ := fun r α hrM hαδ ↦ by
    have hcl := hM₃ [Sum.inr (Sum.inl r), Sum.inr (Sum.inr α)] (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hrM
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact (hΩ_iff α).mpr hαδ
        · simp at hy'')
    exact ⟨hcl (by simp [h_sk]), (hΩ_iff _).mp (hcl (by simp [h_sk]))⟩
  have hdense_M : ∀ r α x, Sum.inr (Sum.inl r) ∈ M → α < δ → x ∈ M_X →
      Sum.inr (Sum.inl (denseExt r α x)) ∈ M := fun r α x hrM hαδ hxMX ↦ by
    have hcl := hM₃ [Sum.inr (Sum.inl r), Sum.inr (Sum.inr α), Sum.inl x] (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hrM
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact (hΩ_iff α).mpr hαδ
        · rcases List.mem_cons.mp hy'' with rfl | hy'''
          · exact hxMX
          · simp at hy''')
    exact hcl (by simp [h_sk])
  have hMX_ne : (M_X : Set X).Nonempty := ⟨ι zeroΩ₁, show zeroΩ₁ ∈ ι ⁻¹' (M_X : Set X) by
    rw [hδ_pre]; exact h0δ⟩
  obtain ⟨enumX, henumX⟩ := (CountableSubset.countable_coe M_X).exists_eq_range hMX_ne
  obtain ⟨enumO, henumO⟩ := (countable_Iio_aleph_one δ).exists_eq_range ⟨zeroΩ₁, h0δ⟩
  have henumX_mem : ∀ n, enumX n ∈ M_X := fun n ↦
    show enumX n ∈ (M_X : Set X) from henumX.symm ▸ Set.mem_range_self n
  have henumO_lt : ∀ n, enumO n < δ := fun n ↦
    show enumO n ∈ Set.Iio δ from henumO.symm ▸ Set.mem_range_self n
  let nextStep (r : SRPPoset S) (β : Ω₁.{u}) (x : X) : SRPPoset S × Ω₁.{u} :=
    let γ₁ := max (succΩ₁ r.top) β
    let res₁ := clubExt r γ₁
    let γ₂ := succΩ₁ (max res₁.1.top res₁.2)
    (denseExt res₁.1 γ₂ x, res₁.2)
  have hnext_props : ∀ r β x, Sum.inr (Sum.inl r) ∈ M → β < δ → x ∈ M_X →
      let res := nextStep r β x
      res.1 ≤ r ∧ Sum.inr (Sum.inl res.1) ∈ M ∧ β ≤ res.2 ∧ res.2 < res.1.top ∧
      res.1.top < δ ∧ res.1 ∈ C (e res.2) ∧ x ∈ res.1.seq res.1.top := by
    intro r β x hrM hβδ hxMX
    dsimp only [nextStep]
    let γ₁ := max (succΩ₁ r.top) β
    have hγ₁δ : γ₁ < δ := max_lt (hsucc_lt_δ r.top (htop_lt_δ r hrM)) hβδ
    have h1 := hclubExt_spec r γ₁
    have h1M := hclub_M r γ₁ hrM hγ₁δ
    let γ₂ := succΩ₁ (max (clubExt r γ₁).1.top (clubExt r γ₁).2)
    have hγ₂δ : γ₂ < δ := hsucc_lt_δ _ (max_lt (htop_lt_δ _ h1M.1) h1M.2)
    have hlt_γ₂ : (clubExt r γ₁).1.top < γ₂ := (le_max_left _ _).trans_lt (lt_succΩ₁ _)
    have h2 := hdenseExt_spec (clubExt r γ₁).1 γ₂ hlt_γ₂ x
    have h2M := hdense_M (clubExt r γ₁).1 γ₂ x h1M.1 hγ₂δ hxMX
    refine ⟨h2.1.trans h1.1, h2M, (le_max_right _ _).trans h1.2.1,
      h2.2.1.symm ▸ (le_max_right _ _).trans_lt (lt_succΩ₁ _),
      h2.2.1.symm ▸ hγ₂δ, hC.1 _ h2.1 h1.2.2, h2.2.1.symm ▸ h2.2.2⟩
  let seqPair : ℕ → SRPPoset S × Ω₁.{u} :=
    Nat.rec (nextStep p₀ (enumO 0) (enumX 0)) fun n cur ↦
      nextStep cur.1 (enumO (n + 1)) (enumX (n + 1))
  have hseq_prop : ∀ n, (seqPair n).1 ≤ p₀ ∧ Sum.inr (Sum.inl (seqPair n).1) ∈ M ∧
      enumO n ≤ (seqPair n).2 ∧ (seqPair n).2 < (seqPair n).1.top ∧
      (seqPair n).1.top < δ ∧ (seqPair n).1 ∈ C (e (seqPair n).2) ∧
      enumX n ∈ (seqPair n).1.seq (seqPair n).1.top := by
    intro n
    induction n with
    | zero => exact hnext_props p₀ (enumO 0) (enumX 0) hp₀M (henumO_lt 0) (henumX_mem 0)
    | succ n ih =>
      have h := hnext_props (seqPair n).1 (enumO (n + 1)) (enumX (n + 1))
        ih.2.1 (henumO_lt (n + 1)) (henumX_mem (n + 1))
      exact ⟨h.1.trans ih.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hanti : ∀ m n, m ≤ n → (seqPair n).1 ≤ (seqPair m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact (hnext_props (seqPair k).1 (enumO (k + 1)) (enumX (k + 1))
        (hseq_prop k).2.1 (henumO_lt (k + 1)) (henumX_mem (k + 1))).1.trans ih
  have htop_cof : ∀ γ < δ, ∃ n, γ ≤ (seqPair n).1.top := fun γ hγ ↦ by
    obtain ⟨n, rfl⟩ : γ ∈ Set.range enumO := henumO ▸ hγ
    exact ⟨n, (hseq_prop n).2.2.1.trans (hseq_prop n).2.2.2.1.le⟩
  have hMX_cov : ∀ x ∈ M_X, ∃ n, x ∈ (seqPair n).1.seq (seqPair n).1.top := fun x hx ↦ by
    obtain ⟨n, rfl⟩ : x ∈ Set.range enumX := henumX ▸ hx
    exact ⟨n, (hseq_prop n).2.2.2.2.2.2⟩
  let lim := srpChainLimit (fun n ↦ (seqPair n).1) hanti hδlim hMX_S
    (fun n ↦ (hseq_prop n).2.2.2.2.1) htop_cof
    (fun n ↦ hseq_le_MX _ (hseq_prop n).2.1) hMX_cov
  have hdense_δ : IsDenseBelow lim.val (C (e δ)) := by
    refine hC.2.2 (e δ) hδsuccLim lim.val fun β' hβ'δ ↦ isDenseBelow_iff.mpr fun r hr ↦ ?_
    have hβδ : e.symm β' < δ := by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hβ'δ
    obtain ⟨n, hn⟩ : e.symm β' ∈ Set.range enumO := henumO ▸ hβδ
    have hβ_le : β' ≤ e (seqPair n).2 := by
      have h1 := e.monotone (hn ▸ (hseq_prop n).2.2.1)
      simpa using h1
    have hα_lt : e (seqPair n).2 < e δ :=
      e.strictMono ((hseq_prop n).2.2.2.1.trans (hseq_prop n).2.2.2.2.1)
    exact ⟨r, le_rfl, Set.mem_iUnion₂.mpr ⟨e (seqPair n).2, ⟨hβ_le, hα_lt⟩,
      hC.1 _ (hr.trans (lim.property.2.2 n)) (hseq_prop n).2.2.2.2.2.1⟩⟩
  obtain ⟨r, hr_lim, hrC⟩ := isDenseBelow_iff.mp hdense_δ lim.val le_rfl
  exact ⟨r, hr_lim.trans ((lim.property.2.2 0).trans (hseq_prop 0).1), e δ, hδT, hrC⟩

/-- **Strong Reflection Principle (`SRP`) from Martin's Maximum**: under `Forcing.MartinsMaximum`,
every projective stationary family `S ⊆ [X]^{≤ω}` relative to an injection
`ι : (ℵ₁).ord.ToType → X` admits a continuous monotone `ω₁`-chain in `S` covering `Set.range ι`. -/
theorem strongReflectionPrinciple_of_martinsMaximum (hmm : MartinsMaximum.{u})
    {X : Type u} {ι : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X}
    (hι : Function.Injective ι) {S : Set (CountableSubset X)}
    (hS : IsProjectiveStationary ι S) :
    ∃ x : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → CountableSubset X,
      Monotone x ∧
      (∀ δ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, Order.IsLimitElement δ →
        ∀ a : X, a ∈ x δ ↔ ∃ α < δ, a ∈ x α) ∧
      (∀ α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, x α ∈ S) ∧
      (∀ α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType,
        ∃ β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, ι α ∈ x β) := by
  have hS_stat : CountableSubset.IsStationary S := isStationary_of_isProjectiveStationary hS
  have : Nonempty (SRPPoset S) := srpPoset_nonempty hS_stat
  have : PreservesStationaryOmegaOne (SRPPoset S) := preservesStationaryOmegaOne_srpPoset hι hS
  let D (α : Ω₁.{u}) : Set (SRPPoset S) := {p | α ≤ p.top ∧ ι α ∈ p.seq p.top}
  let 𝒟 : Set (Set (SRPPoset S)) := Set.range D
  have hdense : ∀ E ∈ 𝒟, IsDense E := by
    rintro _ ⟨α, rfl⟩
    refine isDense_iff.mpr fun p ↦ ?_
    let β := succΩ₁ (max p.top α)
    have hlt : p.top < β := (le_max_left _ _).trans_lt (lt_succΩ₁ _)
    obtain ⟨q, hqp, hqtop, hqmem⟩ := srp_extend_dense hS_stat β p hlt (ι α)
    exact ⟨q, hqp, hqtop.symm ▸ (le_max_right _ _).trans (lt_succΩ₁ _).le, hqtop.symm ▸ hqmem⟩
  have hcard : #𝒟 ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType _)
  obtain ⟨G, hG⟩ := hmm (SRPPoset S) 𝒟 hdense hcard
  have hG_hit : ∀ α : Ω₁.{u}, ∃ p ∈ (G : Set (SRPPoset S)), α ≤ p.top ∧ ι α ∈ p.seq p.top :=
    fun α ↦ by
      obtain ⟨p, hpD, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (D α) ⟨α, rfl⟩
      exact ⟨p, hpG, hpD⟩
  let x (α : Ω₁.{u}) : CountableSubset X := (hG_hit α).choose.seq α
  have hx_eq : ∀ p ∈ (G : Set (SRPPoset S)), ∀ α ≤ p.top, x α = p.seq α := by
    intro p hpG α hαp
    let q := (hG_hit α).choose
    have hqG : q ∈ G := (hG_hit α).choose_spec.1
    have hαq : α ≤ q.top := (hG_hit α).choose_spec.2.1
    obtain ⟨r, _, hrp, hrq⟩ := G.directed p hpG q hqG
    exact (hrq.2 α hαq).symm.trans (hrp.2 α hαp)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro α β hαβ
    obtain ⟨p, hpG, hβp, _⟩ := hG_hit β
    rw [hx_eq p hpG α (hαβ.trans hβp), hx_eq p hpG β hβp]
    exact p.mono α β hαβ hβp
  · intro δ hδlim a
    obtain ⟨p, hpG, hδp, _⟩ := hG_hit δ
    rw [hx_eq p hpG δ hδp, p.cont δ hδp hδlim a]
    refine ⟨fun ⟨α, hαδ, ha⟩ ↦ ⟨α, hαδ, ?_⟩, fun ⟨α, hαδ, ha⟩ ↦ ⟨α, hαδ, ?_⟩⟩
    · rwa [hx_eq p hpG α (hαδ.le.trans hδp)]
    · rwa [hx_eq p hpG α (hαδ.le.trans hδp)] at ha
  · intro α
    obtain ⟨p, hpG, hαp, _⟩ := hG_hit α
    rw [hx_eq p hpG α hαp]
    exact p.mem α hαp
  · intro α
    obtain ⟨p, hpG, _, hmem⟩ := hG_hit α
    exact ⟨p.top, (hx_eq p hpG p.top le_rfl).symm ▸ hmem⟩

/-- For any continuous monotone `ω₁`-chain `x : (ℵ₁).ord.ToType → CountableSubset X` covering
`Set.range ι` (for injective `ι`), the set `{δ | ι⁻¹(x δ) = Iio δ}` is a club in
`(ℵ₁).ord.ToType`. -/
theorem isClub_preimage_eq_Iio_of_continuous_chain {X : Type u}
    {ι : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X} (hι : Function.Injective ι)
    {x : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → CountableSubset X} (hmono : Monotone x)
    (hcont : ∀ δ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, Order.IsLimitElement δ →
      ∀ a : X, a ∈ x δ ↔ ∃ α < δ, a ∈ x α)
    (hcov : ∀ α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType,
      ∃ β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, ι α ∈ x β) :
    IsClub {δ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType |
      ι ⁻¹' (x δ : Set X) = Set.Iio δ} := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {δ} hδlub ↦ ?_, fun α₀ ↦ ?_⟩
  · by_cases hδt : δ ∈ t
    · exact ht hδt
    · obtain ⟨y₀, hy₀⟩ := htne
      have hδlim : Order.IsLimitElement δ := by
        refine ⟨⟨y₀, lt_of_le_of_ne (hδlub.1 hy₀) fun h ↦ hδt (h ▸ hy₀)⟩, fun z hz ↦ ?_⟩
        have hnot : ¬ ∀ y ∈ t, y ≤ z := fun hub ↦ hz.not_ge (hδlub.2 hub)
        push Not at hnot
        obtain ⟨y, hyt, hzy⟩ := hnot
        exact ⟨y, hzy, lt_of_le_of_ne (hδlub.1 hyt) fun h ↦ hδt (h ▸ hyt)⟩
      ext ξ
      simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_Iio]
      constructor
      · intro hξ
        obtain ⟨α, hαδ, hξα⟩ := (hcont δ hδlim (ι ξ)).mp hξ
        have hnot : ¬ ∀ y ∈ t, y ≤ α := fun hub ↦ hαδ.not_ge (hδlub.2 hub)
        push Not at hnot
        obtain ⟨y, hyt, hαy⟩ := hnot
        have hξy : ξ ∈ ι ⁻¹' (x y : Set X) := hmono hαy.le hξα
        rw [ht hyt, Set.mem_Iio] at hξy
        exact hξy.trans_le (hδlub.1 hyt)
      · intro hξδ
        have hnot : ¬ ∀ y ∈ t, y ≤ ξ := fun hub ↦ hξδ.not_ge (hδlub.2 hub)
        push Not at hnot
        obtain ⟨y, hyt, hξy⟩ := hnot
        have hmem : ξ ∈ ι ⁻¹' (x y : Set X) := by rw [ht hyt]; exact hξy
        exact hmono (hδlub.1 hyt) hmem
  · have hu_ex : ∀ γ : Ω₁.{u}, ∃ u : Ω₁.{u}, ∀ ξ : Ω₁.{u}, ι ξ ∈ x γ → ξ < u := fun γ ↦
      exists_gt_of_countable_regular Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one
        ((CountableSubset.countable_coe (x γ)).preimage hι)
    choose u hu using hu_ex
    choose v hv using hcov
    have hw_ex : ∀ γ : Ω₁.{u}, ∃ w : Ω₁.{u}, ∀ ξ ≤ γ, v ξ < w := fun γ ↦
      exists_gt_of_countable_regular Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one
        ((countable_Iic_aleph_one γ).image v) |> fun ⟨w, hw⟩ ↦
          ⟨w, fun ξ hξ ↦ hw (v ξ) (Set.mem_image_of_mem v hξ)⟩
    choose w hw using hw_ex
    let step (γ : Ω₁.{u}) : Ω₁.{u} := succΩ₁ (max γ (max (u γ) (w γ)))
    have hstep_gt : ∀ γ, γ < step γ := fun γ ↦ (le_max_left _ _).trans_lt (lt_succΩ₁ _)
    let γseq : ℕ → Ω₁.{u} := Nat.rec α₀ fun _ cur ↦ step cur
    have hγ_strict : StrictMono γseq := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (γseq n)
    obtain ⟨ub, hub⟩ := exists_gt_of_countable_regular Cardinal.isRegular_aleph_one
      Cardinal.aleph0_lt_aleph_one (Set.countable_range γseq)
    have hbd : ∃ b : Ω₁.{u}, ∀ a ∈ Set.range γseq, a ≤ b := ⟨ub, fun a ha ↦ (hub a ha).le⟩
    let δ : Ω₁.{u} := lubOfBounded hbd
    have hδlub : IsLUB (Set.range γseq) δ := isLUB_lubOfBounded hbd
    have hδlim : Order.IsLimitElement δ := isLimitElement_of_isLUB_strictMono hγ_strict hδlub
    refine ⟨δ, ?_, hδlub.1 ⟨0, rfl⟩⟩
    ext ξ
    simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_Iio]
    constructor
    · intro hξ
      obtain ⟨α, hαδ, hξα⟩ := (hcont δ hδlim (ι ξ)).mp hξ
      have hnot : ¬ ∀ y ∈ Set.range γseq, y ≤ α := fun hb ↦ hαδ.not_ge (hδlub.2 hb)
      push Not at hnot
      obtain ⟨_, ⟨n, rfl⟩, hαn⟩ := hnot
      have hξu : ξ < u (γseq n) := hu (γseq n) ξ (hmono hαn.le hξα)
      have hun1 : u (γseq n) < γseq (n + 1) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_succΩ₁ _)
      exact (hξu.trans hun1).trans_le (hδlub.1 ⟨n + 1, rfl⟩)
    · intro hξδ
      have hnot : ¬ ∀ y ∈ Set.range γseq, y ≤ ξ := fun hb ↦ hξδ.not_ge (hδlub.2 hb)
      push Not at hnot
      obtain ⟨_, ⟨n, rfl⟩, hξn⟩ := hnot
      have hv_lt : v ξ < w (γseq n) := hw (γseq n) ξ hξn.le
      have hwn1 : w (γseq n) < γseq (n + 1) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_succΩ₁ _)
      exact hmono ((hv_lt.trans hwn1).le.trans (hδlub.1 ⟨n + 1, rfl⟩)) (hv ξ)

end StrongReflectionPrinciple

end Forcing

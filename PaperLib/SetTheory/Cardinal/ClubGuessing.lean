module

public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.SetTheory.Cardinal.ClubFilter

/-!
# Accumulation Points, Cofinality Stationary Sets, Shelah's Club Guessing, and Covering Numbers

This module develops four interconnected components of standard Lean axioms combinatorial set theory
on regular
cardinals and ideals on power sets (Shelah `[Sh:420, §2]` and `[Sh:1029]`):

1. **Accumulation and non-accumulation points (`Order.acc`, `Order.nacc`) and relative clubs
   (`Order.IsClubInIio`)**:
   For a subset `C ⊆ α` of a linear order `α`, `Order.acc C` consists of those `x ∈ C` such that
   `C ∩ (-∞, x)` is nonempty and unbounded strictly below `x`, and `Order.nacc C := C \ Order.acc C`
   is the set of non-accumulation points of `C`. Every `x ∈ Order.nacc C` has `C ∩ (-∞, x)` either
   empty or bounded strictly below `x` (`Order.exists_lt_forall_mem_lt_of_mem_nacc`). On any
   well-founded linear order of uncountable cofinality (`ℵ₀ < Order.cof α`), `Order.acc C` is a
   club whenever `C` is a club (`IsClub.acc`). When `C` is cofinal below `δ` in a well-founded
   linear order, `Order.nacc C` remains cofinal below `δ` (`Order.IsClubInIio.exists_mem_nacc_gt`).
2. **Regular cofinality subsets (`Order.cofSet`, `Cardinal.cofSet`)**:
   We define `Order.cofSet α κ` as the set of limit elements `a : α` whose strict initial segment
   `Set.Iio a` has cofinality `κ`, and specialize to `Cardinal.cofSet lam κ` on `lam.ord.ToType`.
   Whenever `κ < lam` are regular cardinals, `Cardinal.cofSet lam κ` is stationary in
   `lam.ord.ToType` (`Cardinal.isStationary_cofSet`), and every `δ ∈ Cardinal.cofSet lam κ` admits
   a strictly increasing, limit-continuous, cofinal sequence `κ.ord.ToType → lam.ord.ToType` below
   `δ` (`Cardinal.exists_strictMono_continuous_cofinal_of_mem_cofSet`).
3. **Shelah's club guessing theorem (`Cardinal.exists_clubGuessing_of_succ_lt`) and the
   club-guessing ideal (`Order.clubGuessingIdeal`)**:
   under standard Lean axioms without extra set-theoretic hypotheses, whenever `κ` and `lam` are
   regular cardinals
   satisfying `κ⁺ < lam` (`Order.succ κ < lam`) and `S ⊆ Cardinal.cofSet lam κ` is stationary, there
   exists a ladder system `C : lam.ord.ToType → Set lam.ord.ToType` such that for each `δ ∈ S`,
   `C δ` is a relative club in `Set.Iio δ` of order type `κ.ord` (with `#(C δ) = κ` and
   `#(Order.nacc (C δ)) = κ`), and for every club `E ⊆ lam.ord.ToType`, the tail-guessing set
   `{δ ∈ S | ∃ γ < δ, C δ \ E ⊆ Set.Iio γ}` is stationary. Consequently,
   `Order.clubGuessingIdeal` is a proper `< lam`-complete ideal on `Set S`.
4. **Shelah's ideal covering numbers (`Order.Ideal.coveringNumber`,
   `Order.Ideal.coveringNumberPow`)**:
   For an ideal `J` on `Set A` and a target type `B`, we define covering families
   `Order.Ideal.IsCoveringFamily`, the covering cardinal `Order.Ideal.coveringNumber J B`
   ($\mathbf{U}_J(B)$), its cardinal-indexed counterpart `Order.Ideal.coveringNumberCard`, and the
   $\theta$-tuple variant `Order.Ideal.coveringNumberPow J θ B` ($\mathbf{U}^\theta_J(B)$). We
   prove non-emptiness of covering families for proper ideals
   (`Order.Ideal.exists_isCoveringFamily_of_ne_top`), invariance under bijections, the collapse
   `J.coveringNumber B = 1` when `Nonempty B`, `Set.univ ∉ J`, and `#B ≤ #A`, and the upper bound
   `J.coveringNumberPow θ B ≤ J.coveringNumber (θ.ord.ToType → B)` when `ℵ₀ ≤ #A` and `θ ≤ #A`.
5. **Concrete witnesses and sharpness**:
   We instantiate club guessing at `(κ, lam) = (ℵ₀, ℵ_ 2)`
   (`Cardinal.exists_clubGuessing_aleph_two_aleph0`), compute
   `coveringNumber (finiteIdeal ℕ) ℕ = 1` (`Order.Ideal.coveringNumber_finiteIdeal_nat`), and prove
   sharpness at countable cofinality via `Order.acc_univ_nat_eq_empty` and
   `Cardinal.cofSet_aleph0_aleph0_eq_empty`.

## Main declarations

- `Order.acc`, `Order.nacc`, `Order.exists_lt_forall_mem_lt_of_mem_nacc`, `DirSupClosed.acc`,
  `IsClub.acc`, `Order.IsClubInIio`, `Order.IsClubInIio.exists_mem_nacc_gt`
- `Order.cofSet`, `Cardinal.cofSet`, `Cardinal.isStationary_cofSet`,
  `Cardinal.exists_strictMono_continuous_cofinal_of_mem_cofSet`
- `Cardinal.exists_clubGuessing_of_succ_lt`, `Cardinal.exists_nacc_clubGuessing_of_succ_lt`,
  `Order.clubGuessingIdeal`, `Order.univ_notMem_clubGuessingIdeal`,
  `Order.isProper_clubGuessingIdeal`, `Order.sUnion_mem_clubGuessingIdeal`
- `Order.Ideal.IsCoveringFamily`, `Order.Ideal.coveringNumber`, `Order.Ideal.coveringNumberCard`,
  `Order.Ideal.IsCoveringFamilyPow`, `Order.Ideal.coveringNumberPow`,
  `Order.Ideal.exists_isCoveringFamily_of_ne_top`, `Order.Ideal.coveringNumber_congr_equiv`,
  `Order.Ideal.coveringNumber_eq_one_of_mk_le`,
  `Order.Ideal.coveringNumberPow_le_coveringNumber_fun`
- `Cardinal.exists_clubGuessing_aleph_two_aleph0`, `Order.Ideal.coveringNumber_finiteIdeal_nat`,
  `Cardinal.cofSet_aleph0_aleph0_eq_empty`, `Order.acc_univ_nat_eq_empty`

## References

* Saharon Shelah, *No universal group in a cardinal*, arXiv:1311.4997 (2016) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Cardinal Function Order Ordinal Set

universe u

/-! ### 1. Accumulation points, non-accumulation points, and relative clubs -/

namespace Order

section AccAndNaccLinearOrder

variable {α : Type*} [LinearOrder α]

/-- The set of accumulation points of `C ⊆ α` in a linear order `α`, consisting of those `x ∈ C`
for which `C ∩ Set.Iio x` is nonempty and unbounded strictly below `x`. -/
def acc (C : Set α) : Set α :=
  {x ∈ C | (C ∩ Set.Iio x).Nonempty ∧ ∀ y < x, ∃ z ∈ C, y < z ∧ z < x}

theorem acc_def (C : Set α) :
    acc C = {x ∈ C | (C ∩ Set.Iio x).Nonempty ∧ ∀ y < x, ∃ z ∈ C, y < z ∧ z < x} := rfl

@[simp, grind =]
theorem mem_acc_iff {C : Set α} {x : α} :
    x ∈ acc C ↔ x ∈ C ∧ (C ∩ Set.Iio x).Nonempty ∧ ∀ y < x, ∃ z ∈ C, y < z ∧ z < x := Iff.rfl

/-- `Order.acc C` is a subset of `C`. -/
theorem acc_subset (C : Set α) : acc C ⊆ C := fun _ hx ↦ hx.1

/-- Monotonicity of `Order.acc` with respect to subset inclusion. -/
@[gcongr]
theorem acc_mono {C D : Set α} (hCD : C ⊆ D) : acc C ⊆ acc D := by
  rintro x ⟨hxC, hne, hdens⟩
  refine ⟨hCD hxC, hne.mono (Set.inter_subset_inter_left _ hCD), fun y hyx ↦ ?_⟩
  obtain ⟨z, hzC, hyz, hzx⟩ := hdens y hyx
  exact ⟨z, hCD hzC, hyz, hzx⟩

/-- Every element of `Order.acc C` is a successor-limit element (`Order.IsSuccLimit`). -/
theorem isSuccLimit_of_mem_acc {C : Set α} {x : α} (hx : x ∈ acc C) : IsSuccLimit x := by
  obtain ⟨_, ⟨z₀, _, hz₀x⟩, hdens⟩ := hx
  refine isLimitElement_iff_isSuccLimit.mp ⟨⟨z₀, hz₀x⟩, fun y hyx ↦ ?_⟩
  obtain ⟨z, _, hyz, hzx⟩ := hdens y hyx
  exact ⟨z, hyz, hzx⟩

/-- Least-upper-bound characterization of membership in `Order.acc C`. -/
theorem mem_acc_iff_isLUB {C : Set α} {x : α} :
    x ∈ acc C ↔ x ∈ C ∧ (C ∩ Set.Iio x).Nonempty ∧ IsLUB (C ∩ Set.Iio x) x := by
  refine ⟨fun ⟨hxC, hne, hdens⟩ ↦ ⟨hxC, hne, ⟨fun z hz ↦ hz.2.le, fun u hu ↦ ?_⟩⟩,
    fun ⟨hxC, hne, hlub⟩ ↦ ⟨hxC, hne, fun y hyx ↦ ?_⟩⟩
  · by_contra! hux
    obtain ⟨z, hzC, huz, hzx⟩ := hdens u hux
    exact huz.not_ge (hu ⟨hzC, hzx⟩)
  · obtain ⟨z, ⟨hzC, hzx⟩, hyz, -⟩ := hlub.exists_between hyx
    exact ⟨z, hzC, hyz, hzx⟩

/-- If `C ⊆ α` is closed under directed suprema, then so is `Order.acc C`. -/
theorem _root_.DirSupClosed.acc {C : Set α} (hC : DirSupClosed C) : DirSupClosed (acc C) := by
  rw [dirSupClosed_iff_of_linearOrder]
  intro t ht htne x hxlub
  by_cases hxt : x ∈ t
  · exact ht hxt
  · have hxC : x ∈ C := hC (ht.trans (acc_subset C)) htne (.of_linearOrder t) hxlub
    obtain ⟨a₀, ha₀t⟩ := htne
    have ha₀x : a₀ < x := lt_of_le_of_ne (hxlub.1 ha₀t) (fun h ↦ hxt (h ▸ ha₀t))
    refine ⟨hxC, ⟨a₀, acc_subset C (ht ha₀t), ha₀x⟩, fun y hyx ↦ ?_⟩
    obtain ⟨b, hbt, hyb, -⟩ := hxlub.exists_between hyx
    exact ⟨b, acc_subset C (ht hbt), hyb, lt_of_le_of_ne (hxlub.1 hbt) (fun h ↦ hxt (h ▸ hbt))⟩

/-- The set of non-accumulation points of `C ⊆ α` in a linear order `α`, defined as
`C \ Order.acc C`. -/
def nacc (C : Set α) : Set α := C \ acc C

theorem nacc_def (C : Set α) : nacc C = C \ acc C := rfl

@[simp, grind =]
theorem mem_nacc_iff {C : Set α} {x : α} : x ∈ nacc C ↔ x ∈ C ∧ x ∉ acc C := Iff.rfl

/-- `Order.nacc C` is a subset of `C`. -/
theorem nacc_subset (C : Set α) : nacc C ⊆ C := Set.sdiff_subset

/-- `Order.acc C` and `Order.nacc C` are disjoint. -/
theorem disjoint_acc_nacc (C : Set α) : Disjoint (acc C) (nacc C) := disjoint_sdiff_self_right

/-- `C` decomposes as the union `Order.acc C ∪ Order.nacc C`. -/
@[simp]
theorem acc_union_nacc (C : Set α) : acc C ∪ nacc C = C := Set.union_sdiff_cancel (acc_subset C)

/-- For every non-accumulation point `x ∈ Order.nacc C` in a linear order, `C ∩ Set.Iio x` is
either empty or bounded strictly below `x`. -/
theorem exists_lt_forall_mem_lt_of_mem_nacc {C : Set α} {x : α} (hx : x ∈ nacc C) :
    C ∩ Set.Iio x = ∅ ∨ ∃ y < x, ∀ z ∈ C, z < x → z ≤ y := by
  obtain ⟨hxC, hxnot⟩ := hx
  by_cases hne : (C ∩ Set.Iio x).Nonempty
  · right
    rw [mem_acc_iff] at hxnot
    push Not at hxnot
    obtain ⟨y, hyx, hy⟩ := hxnot hxC hne
    exact ⟨y, hyx, fun z hzC hzx ↦ le_of_not_gt fun hyz ↦ (hy z hzC hyz).not_gt hzx⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- A subset `C ⊆ α` is a relative club in the strict initial segment `Set.Iio δ` if
`C ⊆ Set.Iio δ`, `C` is cofinal strictly below `δ`, and `C` contains every least upper bound
`x < δ` of a nonempty subset `A ⊆ C`. -/
def IsClubInIio (C : Set α) (δ : α) : Prop :=
  C ⊆ Set.Iio δ ∧ (∀ y < δ, ∃ z ∈ C, y < z) ∧ ∀ A ⊆ C, A.Nonempty → ∀ x < δ, IsLUB A x → x ∈ C

theorem isClubInIio_def (C : Set α) (δ : α) :
    IsClubInIio C δ = (C ⊆ Set.Iio δ ∧ (∀ y < δ, ∃ z ∈ C, y < z) ∧
      ∀ A ⊆ C, A.Nonempty → ∀ x < δ, IsLUB A x → x ∈ C) := rfl

@[simp, grind =]
theorem isClubInIio_iff {C : Set α} {δ : α} :
    IsClubInIio C δ ↔ C ⊆ Set.Iio δ ∧ (∀ y < δ, ∃ z ∈ C, y < z) ∧
      ∀ A ⊆ C, A.Nonempty → ∀ x < δ, IsLUB A x → x ∈ C := Iff.rfl

/-- Every relative club `C` in `Set.Iio δ` is contained in `Set.Iio δ`. -/
theorem IsClubInIio.subset_Iio {C : Set α} {δ : α} (hC : IsClubInIio C δ) : C ⊆ Set.Iio δ := hC.1

/-- Every relative club `C` in `Set.Iio δ` is strictly cofinal below `δ`. -/
theorem IsClubInIio.exists_gt {C : Set α} {δ : α} (hC : IsClubInIio C δ) {y : α} (hy : y < δ) :
    ∃ z ∈ C, y < z := hC.2.1 y hy

/-- Relative closure of `C` inside `Set.Iio δ` under nonempty least upper bounds. -/
theorem IsClubInIio.isLUB_mem {C : Set α} {δ : α} (hC : IsClubInIio C δ) {A : Set α} (hAC : A ⊆ C)
    (hAne : A.Nonempty) {x : α} (hx : x < δ) (hlub : IsLUB A x) : x ∈ C :=
  hC.2.2 A hAC hAne x hx hlub

/-- For a relative club `C` in `Set.Iio δ`, `Order.nacc C` is contained in `Set.Iio δ`. -/
theorem IsClubInIio.nacc_subset_Iio {C : Set α} {δ : α} (hC : IsClubInIio C δ) :
    nacc C ⊆ Set.Iio δ := (nacc_subset C).trans hC.subset_Iio

/-- Monotonicity from tail-guessing for `C δ` to tail-guessing for `Order.nacc (C δ)`. -/
theorem isStationary_nacc_sdiff_subset_Iio_of_isStationary_sdiff {S E : Set α}
    {C : α → Set α} (h : IsStationary {δ ∈ S | ∃ γ < δ, C δ \ E ⊆ Set.Iio γ}) :
    IsStationary {δ ∈ S | ∃ γ < δ, nacc (C δ) \ E ⊆ Set.Iio γ} :=
  h.mono fun δ ⟨hδS, γ, hγδ, hsub⟩ ↦
    ⟨hδS, γ, hγδ, (Set.sdiff_subset_sdiff_left (nacc_subset (C δ))).trans hsub⟩

private lemma nonempty_of_aleph0_lt_cof (hα : ℵ₀ < Order.cof α) : Nonempty α :=
  cof_ne_zero_iff.mp (aleph0_pos.trans hα).ne'

private lemma noMaxOrder_of_aleph0_lt_cof (hα : ℵ₀ < Order.cof α) : NoMaxOrder α := by
  have : Nonempty α := nonempty_of_aleph0_lt_cof hα
  exact (noTopOrder_iff_noMaxOrder α).mp (one_lt_cof_iff.mp (one_lt_aleph0.trans hα))

end AccAndNaccLinearOrder

section AccAndNaccWellFounded

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- On a well-founded linear order `α` of uncountable cofinality (`ℵ₀ < Order.cof α`), the set of
accumulation points `Order.acc C` of any club `C` is again a club. -/
theorem _root_.IsClub.acc (hα : ℵ₀ < Order.cof α) {C : Set α} (hC : IsClub C) :
    IsClub (Order.acc C) := by
  have : Nonempty α := nonempty_of_aleph0_lt_cof hα
  have : NoMaxOrder α := noMaxOrder_of_aleph0_lt_cof hα
  let := WellFoundedLT.toOrderBot α
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot α
  refine ⟨hC.dirSupClosed.acc, fun a ↦ ?_⟩
  have hstep : ∀ x : α, ∃ y ∈ C, x < y := fun x ↦ by
    obtain ⟨x', hxx'⟩ := exists_gt x
    obtain ⟨y, hyC, hx'y⟩ := hC.isCofinal x'
    exact ⟨y, hyC, hxx'.trans_le hx'y⟩
  choose g hgC hg_gt using hstep
  let f : ℕ → α := fun n ↦ g^[n + 1] a
  have hf_strict : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    simp only [f, Function.iterate_succ_apply']
    exact hg_gt _
  have hf_mem : Set.range f ⊆ C := by
    rintro _ ⟨n, rfl⟩
    dsimp only [f]
    rw [← Nat.succ_eq_add_one n, Function.iterate_succ_apply']
    exact hgC _
  have hf_bdd : BddAbove (Set.range f) := by
    refine BddAbove.of_not_isCofinal fun hcof ↦ (Order.cof_le hcof).not_gt (hα.trans_le' ?_)
    simpa using Cardinal.mk_range_le_lift (f := f)
  have hflub : IsLUB (Set.range f) (sSup (Set.range f)) :=
    isLUB_csSup (Set.range_nonempty f) hf_bdd
  have hxC : sSup (Set.range f) ∈ C := hC.isLUB_mem hf_mem (Set.range_nonempty f) hflub
  have haf0 : a < f 0 := by
    dsimp only [f]
    rw [Nat.zero_add, Function.iterate_one]
    exact hg_gt a
  have hf0_lt : f 0 < sSup (Set.range f) :=
    (hf_strict Nat.zero_lt_one).trans_le (hflub.1 ⟨1, rfl⟩)
  refine ⟨sSup (Set.range f), ⟨hxC, ⟨f 0, hf_mem ⟨0, rfl⟩, hf0_lt⟩, fun y hy ↦ ?_⟩,
    haf0.le.trans hf0_lt.le⟩
  obtain ⟨_, ⟨n, rfl⟩, hyn, -⟩ := hflub.exists_between hy
  exact ⟨f n, hf_mem ⟨n, rfl⟩, hyn,
    (hf_strict (Nat.lt_succ_self n)).trans_le (hflub.1 ⟨n + 1, rfl⟩)⟩

/-- On a well-founded linear order without a maximum element and with `Order.cof α ≠ ℵ₀`,
`Order.acc C` is a club whenever `C` is a club. -/
theorem _root_.IsClub.acc_of_noMaxOrder [NoMaxOrder α] (hα : Order.cof α ≠ ℵ₀) {C : Set α}
    (hC : IsClub C) : IsClub (Order.acc C) := by
  cases isEmpty_or_nonempty α
  · exact IsClub.of_isEmpty
  · exact hC.acc (aleph0_le_cof.lt_of_ne' hα)

/-- In a well-founded linear order, the least element of `C` strictly above `y` belongs to
`Order.nacc C`. -/
theorem exists_mem_nacc_gt_of_exists_gt {C : Set α} {y : α} (h : ∃ z ∈ C, y < z) :
    ∃ x ∈ nacc C, y < x := by
  obtain ⟨z₀, hz₀C, hyz₀⟩ := h
  obtain ⟨x, ⟨hxC, hyx⟩, hmin⟩ := wellFounded_lt.has_min (C ∩ Set.Ioi y) ⟨z₀, hz₀C, hyz₀⟩
  refine ⟨x, ⟨hxC, fun hxacc ↦ ?_⟩, hyx⟩
  obtain ⟨z, hzC, hyz, hzx⟩ := hxacc.2.2 y hyx
  exact hmin z ⟨hzC, hyz⟩ hzx

/-- If `C` is a relative club in `Set.Iio δ` on a well-founded linear order, then `Order.nacc C`
is strictly cofinal below `δ`. -/
theorem IsClubInIio.exists_mem_nacc_gt {C : Set α} {δ : α} (hC : IsClubInIio C δ) {y : α}
    (hy : y < δ) : ∃ z ∈ nacc C, y < z :=
  exists_mem_nacc_gt_of_exists_gt (hC.exists_gt hy)

/-- If `C` is a relative club in `Set.Iio δ` on a well-founded linear order, then the preimage of
`Order.nacc C` in `Set.Iio δ` is cofinal in `Set.Iio δ`. -/
theorem IsClubInIio.isCofinal_preimage_nacc {C : Set α} {δ : α} (hC : IsClubInIio C δ) :
    IsCofinal (Subtype.val ⁻¹' nacc C : Set (Set.Iio δ)) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, hz, hyz⟩ := hC.exists_mem_nacc_gt hy
  exact ⟨⟨z, hC.nacc_subset_Iio hz⟩, hz, hyz.le⟩

private def preimageIioOrderIso {δ : α} {A : Set α} (hA : A ⊆ Set.Iio δ) :
    (Subtype.val ⁻¹' A : Set (Set.Iio δ)) ≃o A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, hA y.property⟩, y.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- If `C` is a relative club in `Set.Iio δ` of order type `κ.ord`, then `#C = κ`. -/
theorem IsClubInIio.cardinalMk_eq_of_type_eq_ord {C : Set α} {δ : α} (_ : IsClubInIio C δ)
    {κ : Cardinal.{u}} (htype : Ordinal.type ((· < ·) : C → C → Prop) = κ.ord) :
    #C = κ := by
  have hcard := congr_arg Ordinal.card htype
  rwa [Ordinal.card_type, Cardinal.card_ord] at hcard

/-- If `C` is a relative club in `Set.Iio δ` of order type `κ.ord` for a regular cardinal `κ`,
then `#(Order.nacc C) = κ`. -/
theorem IsClubInIio.cardinalMk_nacc_eq_of_type_eq_ord {C : Set α} {δ : α} (hC : IsClubInIio C δ)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (htype : Ordinal.type ((· < ·) : C → C → Prop) = κ.ord) :
    #(nacc C) = κ := by
  have hle : #(nacc C) ≤ κ :=
    (Cardinal.mk_le_mk_of_subset (nacc_subset C)).trans_eq
      (hC.cardinalMk_eq_of_type_eq_ord htype)
  have hcofC : IsCofinal (Subtype.val ⁻¹' C : Set (Set.Iio δ)) := by
    rintro ⟨y, hy⟩
    obtain ⟨z, hz, hyz⟩ := hC.exists_gt hy
    exact ⟨⟨z, hC.subset_Iio hz⟩, hz, hyz.le⟩
  have hcof_eq : Order.cof (Set.Iio δ) = κ := by
    rw [← Order.cof_eq_of_isCofinal hcofC, (preimageIioOrderIso hC.subset_Iio).cof_congr,
      ← Ordinal.cof_type C, htype, hκ.cof_ord]
  have hge : κ ≤ #(nacc C) := by
    rw [← hcof_eq, ← Cardinal.mk_congr (preimageIioOrderIso hC.nacc_subset_Iio).toEquiv]
    exact Order.cof_le hC.isCofinal_preimage_nacc
  exact le_antisymm hle hge

end AccAndNaccWellFounded

end Order

/-! ### 2. Regular cofinality subsets (`Order.cofSet`, `Cardinal.cofSet`) -/

namespace Order

section CofSet

variable {α β : Type u} [LinearOrder α] [LinearOrder β]

variable (α) in
/-- The subset of a linear order `α` consisting of successor-limit elements `a : α` whose strict
initial segment `Set.Iio a` has cofinality `κ`. -/
def cofSet (κ : Cardinal.{u}) : Set α :=
  {a : α | Order.IsSuccLimit a ∧ Order.cof (Set.Iio a) = κ}

variable (α) in
theorem cofSet_def (κ : Cardinal.{u}) :
    cofSet α κ = {a : α | Order.IsSuccLimit a ∧ Order.cof (Set.Iio a) = κ} := rfl

@[simp, grind =]
theorem mem_cofSet_iff {κ : Cardinal.{u}} {a : α} :
    a ∈ cofSet α κ ↔ Order.IsSuccLimit a ∧ Order.cof (Set.Iio a) = κ := Iff.rfl

/-- Every element of `Order.cofSet α κ` is a successor-limit element. -/
theorem isSuccLimit_of_mem_cofSet {κ : Cardinal.{u}} {a : α} (ha : a ∈ cofSet α κ) :
    Order.IsSuccLimit a := ha.1

/-- For `a ∈ Order.cofSet α κ`, the cofinality of `Set.Iio a` equals `κ`. -/
theorem cof_Iio_of_mem_cofSet {κ : Cardinal.{u}} {a : α} (ha : a ∈ cofSet α κ) :
    Order.cof (Set.Iio a) = κ := ha.2

/-- No minimal element belongs to `Order.cofSet α κ`. -/
theorem not_mem_cofSet_of_isMin {κ : Cardinal.{u}} {a : α} (ha : IsMin a) :
    a ∉ cofSet α κ := fun h ↦ h.1.not_isMin ha

private def orderIsoIio (e : α ≃o β) (a : α) : Set.Iio a ≃o Set.Iio (e a) where
  toFun x := ⟨e x.val, Set.mem_Iio.mpr (e.lt_iff_lt.mpr x.property)⟩
  invFun y := ⟨e.symm y.val, Set.mem_Iio.mpr
      (by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.le_iff_le

private lemma orderIso_mem_cofSet (e : α ≃o β) {κ : Cardinal.{u}} {a : α}
    (ha : a ∈ cofSet α κ) : e a ∈ cofSet β κ := by
  refine ⟨e.isNormal.map_isSuccLimit ha.1, ?_⟩
  rw [← (orderIsoIio e a).cof_congr]
  exact ha.2

/-- Order-isomorphism invariance of membership in `Order.cofSet`. -/
theorem _root_.OrderIso.mem_cofSet_iff (e : α ≃o β) {κ : Cardinal.{u}} {a : α} :
    e a ∈ cofSet β κ ↔ a ∈ cofSet α κ :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using orderIso_mem_cofSet e.symm h,
    orderIso_mem_cofSet e⟩

end CofSet

end Order

namespace Cardinal

section CofSet

private lemma isRegularCardinalOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

private lemma nonempty_ord_toType_of_pos {κ : Cardinal.{u}} (hκ : 0 < κ) :
    Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

/-- The subset of `lam.ord.ToType` consisting of limit elements `δ` with
`Order.cof (Set.Iio δ) = κ`. -/
noncomputable def cofSet (lam κ : Cardinal.{u}) : Set lam.ord.ToType :=
  Order.cofSet lam.ord.ToType κ

theorem cofSet_def (lam κ : Cardinal.{u}) :
    cofSet lam κ = {δ : lam.ord.ToType | Order.IsSuccLimit δ ∧ Order.cof (Set.Iio δ) = κ} := rfl

@[simp, grind =]
theorem mem_cofSet_iff {lam κ : Cardinal.{u}} {δ : lam.ord.ToType} :
    δ ∈ cofSet lam κ ↔ Order.IsSuccLimit δ ∧ Order.cof (Set.Iio δ) = κ := Iff.rfl

/-- Every element of `Cardinal.cofSet lam κ` is a successor-limit element. -/
theorem isSuccLimit_of_mem_cofSet {lam κ : Cardinal.{u}} {δ : lam.ord.ToType}
    (hδ : δ ∈ cofSet lam κ) : Order.IsSuccLimit δ := hδ.1

/-- For `δ ∈ Cardinal.cofSet lam κ`, `Order.cof (Set.Iio δ) = κ`. -/
theorem cof_Iio_of_mem_cofSet {lam κ : Cardinal.{u}} {δ : lam.ord.ToType}
    (hδ : δ ∈ cofSet lam κ) : Order.cof (Set.Iio δ) = κ := hδ.2

/-- Whenever `κ < lam` are regular cardinals, `Cardinal.cofSet lam κ` is stationary in
`lam.ord.ToType`. -/
theorem isStationary_cofSet {κ lam : Cardinal.{u}} (hκ : κ.IsRegular) (hlam : lam.IsRegular)
    (hlt : κ < lam) : IsStationary (cofSet lam κ) := by
  have : IsRegularCardinalOrder lam.ord.ToType := isRegularCardinalOrder_ord_toType hlam
  intro C hC
  let e : lam.ord.ToType ≃o C := Order.enum C hC.isCofinal
  let f : lam.ord.ToType → lam.ord.ToType := Subtype.val ∘ e
  have hf : Order.IsNormal f := hC.isNormal_enum
  have hord_lt : κ.ord < Ordinal.type ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) := by
    rw [Ordinal.type_toType, Cardinal.ord_lt_ord]
    exact hlt
  let a : lam.ord.ToType := Ordinal.enum (· < ·) ⟨κ.ord, hord_lt⟩
  have htypein : Ordinal.typein ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) a = κ.ord :=
    Ordinal.typein_enum _ _
  have ha_lim : Order.IsSuccLimit a := by
    have hlim_ord : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
    refine Order.isLimitElement_iff_isSuccLimit.mp ⟨?_, fun x hxa ↦ ?_⟩
    · have h0 : (0 : Ordinal.{u}) < κ.ord := hκ.ord_pos
      refine ⟨Ordinal.enum (· < ·) ⟨0, h0.trans hord_lt⟩, ?_⟩
      rw [← Ordinal.typein_lt_typein (· < ·), Ordinal.typein_enum, htypein]
      exact h0
    · have hx_ord :
          Ordinal.typein ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) x < κ.ord := by
        rw [← htypein]
        exact (Ordinal.typein_lt_typein (· < ·)).mpr hxa
      obtain ⟨o, hxo, hoκ⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim_ord).2 _ hx_ord
      let y : lam.ord.ToType := Ordinal.enum (· < ·) ⟨o, hoκ.trans hord_lt⟩
      have hty : Ordinal.typein ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) y = o :=
        Ordinal.typein_enum _ _
      refine ⟨y, ?_, ?_⟩
      · rwa [← Ordinal.typein_lt_typein (· < ·), hty]
      · rwa [← Ordinal.typein_lt_typein (· < ·), hty, htypein]
  have ha_cof : Order.cof (Set.Iio a) = κ := by
    rw [Order.cof_Iio, htypein, hκ.cof_ord]
  let g : Set.Iio a → Set.Iio (f a) := fun x ↦ ⟨f x.val, hf.strictMono x.property⟩
  have hg_mono : StrictMono g := fun _ _ hxy ↦ hf.strictMono hxy
  have hg_cof : IsCofinal (Set.range g) := by
    rintro ⟨b, hbfa⟩
    obtain ⟨x, hxa, hbx⟩ := (hf.lt_iff_exists_lt ha_lim).mp hbfa
    exact ⟨⟨f x, hf.strictMono hxa⟩, ⟨⟨x, hxa⟩, rfl⟩, hbx.le⟩
  have hfa_cof : Order.cof (Set.Iio (f a)) = κ := by
    rw [← Order.cof_congr_of_strictMono hg_mono hg_cof, ha_cof]
  exact ⟨f a, ⟨hf.map_isSuccLimit ha_lim, hfa_cof⟩, (e a).property⟩

/-- Every `δ ∈ Cardinal.cofSet lam κ` for a regular cardinal `κ` admits a strictly increasing,
limit-continuous sequence `f : κ.ord.ToType → lam.ord.ToType` strictly below `δ` with least upper
bound `δ`. -/
theorem exists_strictMono_continuous_cofinal_of_mem_cofSet {κ lam : Cardinal.{u}}
    (hκ : κ.IsRegular) {δ : lam.ord.ToType} (hδ : δ ∈ cofSet lam κ) :
    ∃ f : κ.ord.ToType → lam.ord.ToType,
      StrictMono f ∧ (∀ i, f i < δ) ∧ IsLUB (Set.range f) δ ∧
        ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j) := by
  classical
  obtain ⟨hδ_lim, hδ_cof⟩ := hδ
  have : Nonempty lam.ord.ToType := ⟨δ⟩
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_pos hκ.pos
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let := WellFoundedLT.toOrderBot lam.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot lam.ord.ToType
  obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq (Set.Iio δ)
  rw [hδ_cof] at hs_type
  have htype_eq : Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) =
      Ordinal.type ((· < ·) : s → s → Prop) := by
    rw [Ordinal.type_toType, hs_type]
  let e₀ : κ.ord.ToType ≃o s := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp htype_eq).some
  let g : κ.ord.ToType → lam.ord.ToType := fun i ↦ ((e₀ i).val : lam.ord.ToType)
  have hg_mono : StrictMono g :=
    (Subtype.val_strictMono _).comp ((Subtype.val_strictMono _).comp e₀.strictMono)
  have hg_lt : ∀ i, g i < δ := fun i ↦ (e₀ i).val.property
  have hg_cof : ∀ y < δ, ∃ i, y ≤ g i := fun y hy ↦ by
    obtain ⟨w, hws, hyw⟩ := hs_cof ⟨y, hy⟩
    have hyw' : y ≤ (w : lam.ord.ToType) := Subtype.coe_le_coe.mpr hyw
    exact ⟨e₀.symm ⟨w, hws⟩, by simpa only [g, e₀.apply_symm_apply] using hyw'⟩
  let f : κ.ord.ToType → lam.ord.ToType :=
    fun j ↦ if Order.IsSuccLimit j then sSup (g '' Set.Iio j) else g j
  have hbdd_g : ∀ j : κ.ord.ToType, BddAbove (g '' Set.Iio j) := fun j ↦
    ⟨g j, by rintro _ ⟨i, hij, rfl⟩; exact (hg_mono hij).le⟩
  have hf_le_g : ∀ j, f j ≤ g j := fun j ↦ by
    dsimp only [f]
    split_ifs with hj
    · exact csSup_le (hj.nonempty_Iio.image g) (by rintro _ ⟨i, hij, rfl⟩; exact (hg_mono hij).le)
    · exact le_rfl
  have hg_lt_f : ∀ {i j : κ.ord.ToType}, i < j → g i < f j := fun {i j} hij ↦ by
    dsimp only [f]
    split_ifs with hj
    · obtain ⟨k, hik, hkj⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hj).2 i hij
      exact (hg_mono hik).trans_le (le_csSup (hbdd_g j) ⟨k, hkj, rfl⟩)
    · exact hg_mono hij
  have hf_mono : StrictMono f := fun i j hij ↦ (hf_le_g i).trans_lt (hg_lt_f hij)
  have hf_lt : ∀ i, f i < δ := fun i ↦ (hf_le_g i).trans_lt (hg_lt i)
  have hf_cont : ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j) := fun j hj ↦ by
    refine ⟨by rintro _ ⟨i, hij, rfl⟩; exact (hf_mono hij).le, fun u hu ↦ ?_⟩
    simp only [f, hj, ↓reduceIte]
    refine csSup_le (hj.nonempty_Iio.image g) ?_
    rintro _ ⟨i, hij, rfl⟩
    obtain ⟨m, him, hmin⟩ := wellFounded_lt.has_min (Set.Ioi i) ⟨j, hij⟩
    obtain ⟨k, hik, hkj⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hj).2 i hij
    have hmj : m < j := (le_of_not_gt (hmin k hik)).trans_lt hkj
    have hnot_lim : ¬ Order.IsSuccLimit m := fun hmlim ↦ by
      obtain ⟨p, hip, hpm⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hmlim).2 i him
      exact hmin p hip hpm
    have hmu : f m ≤ u := hu ⟨m, hmj, rfl⟩
    simp only [f, hnot_lim, ↓reduceIte] at hmu
    exact (hg_mono him).le.trans hmu
  have hf_lub : IsLUB (Set.range f) δ := by
    refine ⟨by rintro _ ⟨i, rfl⟩; exact (hf_lt i).le, fun u hu ↦ ?_⟩
    by_contra! hu_lt
    obtain ⟨i, hgi⟩ := hg_cof u hu_lt
    obtain ⟨j, hij⟩ := exists_gt i
    exact (hgi.trans_lt (hg_lt_f hij)).not_ge (hu ⟨j, rfl⟩)
  exact ⟨f, hf_mono, hf_lt, hf_lub, hf_cont⟩

end CofSet

end Cardinal

/-! ### 3. Shelah's club guessing theorem (`[Sh:420, §2]`) and the club-guessing ideal -/

namespace Cardinal

section ClubGuessing

private lemma isNormal_of_strictMono_continuous {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf_mono : StrictMono f)
    (hf_cont : ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j)) :
    Order.IsNormal f :=
  Order.isNormal_iff.mpr ⟨hf_mono, fun j hj _ ha ↦
    (hf_cont j hj).2 (by rintro _ ⟨b, hbj, rfl⟩; exact ha b hbj)⟩

private def projClubSet {α ι : Type u} [LinearOrder α] (F : Set α) (a : ι → α) : Set α :=
  {x : α | ∃ i : ι, (F ∩ Set.Iio (a i)).Nonempty ∧ IsLUB (F ∩ Set.Iio (a i)) x}

private lemma isClubInIio_range_of_isNormal {κ lam : Cardinal.{u}} (hκ : κ.IsRegular)
    {δ : lam.ord.ToType} {a : κ.ord.ToType → lam.ord.ToType}
    (ha_norm : Order.IsNormal a) (ha_lt : ∀ i, a i < δ) (ha_lub : IsLUB (Set.range a) δ) :
    Order.IsClubInIio (Set.range a) δ ∧
      Ordinal.type ((· < ·) : Set.range a → Set.range a → Prop) = κ.ord := by
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_pos hκ.pos
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  refine ⟨⟨?_, fun y hy ↦ ?_, fun A hA hAne x hx hxlub ↦ ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ha_lt i
  · obtain ⟨_, ⟨i, rfl⟩, hyi, -⟩ := ha_lub.exists_between hy
    exact ⟨a i, ⟨i, rfl⟩, hyi⟩
  · obtain ⟨_, ⟨k, rfl⟩, hxk, -⟩ := ha_lub.exists_between hx
    let B : Set κ.ord.ToType := a ⁻¹' A
    have hB_img : a '' B = A := Set.image_preimage_eq_of_subset hA
    obtain ⟨y₀, hy₀A⟩ := hAne
    obtain ⟨i₀, rfl⟩ := hA hy₀A
    have hBne : B.Nonempty := ⟨i₀, hy₀A⟩
    have hBbdd : BddAbove B := ⟨k, fun i hi ↦
      (ha_norm.strictMono.lt_iff_lt.mp ((hxlub.1 hi).trans_lt hxk)).le⟩
    have hjlub : IsLUB B (sSup B) := isLUB_csSup hBne hBbdd
    have halub : IsLUB A (a (sSup B)) := hB_img ▸ ha_norm.leftOrdContinuous hBne hjlub
    exact hxlub.unique halub ▸ ⟨sSup B, rfl⟩
  · rw [← ha_norm.strictMono.orderIso.ordinalType_congr, Ordinal.type_toType]

private lemma isClubInIio_projClubSet {κ lam : Cardinal.{u}} (hκ : κ.IsRegular)
    {F : Set lam.ord.ToType} (hF : IsClub F) {δ : lam.ord.ToType} (hδ_cof : δ ∈ cofSet lam κ)
    (hδ_acc : δ ∈ Order.acc F) {a : κ.ord.ToType → lam.ord.ToType}
    (ha_norm : Order.IsNormal a) (ha_lt : ∀ i, a i < δ) (ha_lub : IsLUB (Set.range a) δ) :
    Order.IsClubInIio (projClubSet F a) δ ∧
      Ordinal.type ((· < ·) : projClubSet F a → projClubSet F a → Prop) = κ.ord := by
  have : Nonempty lam.ord.ToType := ⟨δ⟩
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_pos hκ.pos
  let := WellFoundedLT.toOrderBot lam.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot lam.ord.ToType
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  let D : Set lam.ord.ToType := projClubSet F a
  have hD_sub_F : D ⊆ F := fun _ ⟨_, hne, hxlub⟩ ↦ hF.isLUB_mem Set.inter_subset_left hne hxlub
  have hD_sub_Iio : D ⊆ Set.Iio δ := fun _ ⟨i, _, hxlub⟩ ↦
    (hxlub.2 fun _ hz ↦ hz.2.le).trans_lt (ha_lt i)
  have hD_cof : ∀ y < δ, ∃ z ∈ D, y < z := fun y hy ↦ by
    obtain ⟨w, hwF, hyw, hwδ⟩ := hδ_acc.2.2 y hy
    obtain ⟨_, ⟨i, rfl⟩, hwi, -⟩ := ha_lub.exists_between hwδ
    have hne : (F ∩ Set.Iio (a i)).Nonempty := ⟨w, hwF, hwi⟩
    have hlub : IsLUB (F ∩ Set.Iio (a i)) (sSup (F ∩ Set.Iio (a i))) :=
      isLUB_csSup hne ⟨a i, fun _ hz ↦ hz.2.le⟩
    exact ⟨sSup (F ∩ Set.Iio (a i)), ⟨i, hne, hlub⟩, hyw.trans_le (hlub.1 ⟨hwF, hwi⟩)⟩
  have hD_closed : ∀ A ⊆ D, A.Nonempty → ∀ x < δ, IsLUB A x → x ∈ D := by
    intro A hAD hAne x hxδ hxlub
    by_cases hxA : x ∈ A
    · exact hAD hxA
    have hxF : x ∈ F := hF.isLUB_mem (hAD.trans hD_sub_F) hAne hxlub
    have hA_lt_x : ∀ y ∈ A, y < x := fun y hyA ↦
      lt_of_le_of_ne (hxlub.1 hyA) (fun h ↦ hxA (h ▸ hyA))
    have hwit : ∀ y ∈ A, ∃ i : κ.ord.ToType,
        (F ∩ Set.Iio (a i)).Nonempty ∧ IsLUB (F ∩ Set.Iio (a i)) y ∧ a i < x := by
      intro y hyA
      obtain ⟨i, hne, hylub⟩ := hAD hyA
      refine ⟨i, hne, hylub, ?_⟩
      by_contra! hxa
      rcases hxa.eq_or_lt with hxeq | hxlt
      · subst hxeq
        have hsub : A ⊆ F ∩ Set.Iio (a i) := fun z hz ↦ ⟨hD_sub_F (hAD hz), hA_lt_x z hz⟩
        exact (hA_lt_x y hyA).not_ge (hxlub.2 fun z hz ↦ hylub.1 (hsub hz))
      · exact (hA_lt_x y hyA).not_ge (hylub.1 ⟨hxF, hxlt⟩)
    let Sx : Set κ.ord.ToType := {i : κ.ord.ToType | a i < x}
    obtain ⟨y₀, hy₀A⟩ := hAne
    obtain ⟨i₀, hne₀, _, hi₀x⟩ := hwit y₀ hy₀A
    have hSx_ne : Sx.Nonempty := ⟨i₀, hi₀x⟩
    obtain ⟨_, ⟨k, rfl⟩, hxk, -⟩ := ha_lub.exists_between hxδ
    have hSx_bdd : BddAbove Sx := ⟨k, fun _ hi ↦
      (ha_norm.strictMono.lt_iff_lt.mp (hi.trans hxk)).le⟩
    let j : κ.ord.ToType := sSup Sx
    have hj_lub : IsLUB Sx j := isLUB_csSup hSx_ne hSx_bdd
    have hj_notMem : j ∉ Sx := fun hjSx ↦ by
      have hub : ∀ y ∈ A, y ≤ a j := fun y hyA ↦ by
        obtain ⟨i, _, hylub, hix⟩ := hwit y hyA
        exact (hylub.2 fun _ hz ↦ hz.2.le).trans (ha_norm.monotone (hj_lub.1 hix))
      exact (hxlub.2 hub).not_gt hjSx
    have hj_lim : Order.IsSuccLimit j := hj_lub.isSuccLimit_of_notMem hSx_ne hj_notMem
    have hSx_iff : ∀ i : κ.ord.ToType, i ∈ Sx ↔ i < j := fun i ↦ by
      refine ⟨fun hi ↦ lt_of_le_of_ne (hj_lub.1 hi) (fun h ↦ hj_notMem (h ▸ hi)), fun hij ↦ ?_⟩
      obtain ⟨m, hmSx, him, -⟩ := hj_lub.exists_between hij
      exact (ha_norm.strictMono him).trans hmSx
    have haj_lub : IsLUB (a '' Set.Iio j) (a j) := ha_norm.isLUB_image_Iio_of_isSuccLimit hj_lim
    have haj_le_x : a j ≤ x := by
      refine haj_lub.2 ?_
      rintro _ ⟨i, hij, rfl⟩
      exact ((hSx_iff i).mpr hij).le
    have hx_le_aj : x ≤ a j := by
      refine hxlub.2 fun y hyA ↦ ?_
      obtain ⟨i, _, hylub, hix⟩ := hwit y hyA
      exact (hylub.2 fun _ hz ↦ hz.2.le).trans (haj_lub.1 ⟨i, (hSx_iff i).mp hix, rfl⟩)
    have haj_eq : a j = x := le_antisymm haj_le_x hx_le_aj
    have hi₀j : i₀ < j := (hSx_iff i₀).mp hi₀x
    have hne_j : (F ∩ Set.Iio (a j)).Nonempty :=
      hne₀.mono (Set.inter_subset_inter_right F (Set.Iio_subset_Iio (ha_norm.strictMono hi₀j).le))
    have hlub_j : IsLUB (F ∩ Set.Iio (a j)) x := by
      rw [haj_eq]
      exact ⟨fun _ hz ↦ hz.2.le, fun _ hu ↦ hxlub.2 fun y hyA ↦
        hu ⟨hD_sub_F (hAD hyA), hA_lt_x y hyA⟩⟩
    exact ⟨j, hne_j, hlub_j⟩
  have hD_club : Order.IsClubInIio D δ := ⟨hD_sub_Iio, hD_cof, hD_closed⟩
  refine ⟨hD_club, le_antisymm ?_ ?_⟩
  · let φ : D → κ.ord.ToType := fun d ↦
      (wellFounded_lt.has_min
        {i : κ.ord.ToType |
          (F ∩ Set.Iio (a i)).Nonempty ∧ IsLUB (F ∩ Set.Iio (a i)) d.val}
        d.property).choose
    have hφ_spec : ∀ d : D,
        (F ∩ Set.Iio (a (φ d))).Nonempty ∧ IsLUB (F ∩ Set.Iio (a (φ d))) d.val := fun d ↦
      (wellFounded_lt.has_min
        {i : κ.ord.ToType |
          (F ∩ Set.Iio (a i)).Nonempty ∧ IsLUB (F ∩ Set.Iio (a i)) d.val}
        d.property).choose_spec.1
    have hφ_mono : StrictMono φ := fun d₁ d₂ hd ↦ by
      by_contra! hle
      have hsub : F ∩ Set.Iio (a (φ d₂)) ⊆ F ∩ Set.Iio (a (φ d₁)) :=
        Set.inter_subset_inter_right F (Set.Iio_subset_Iio (ha_norm.monotone hle))
      exact hd.not_ge ((hφ_spec d₂).2.2 fun _ hz ↦ (hφ_spec d₁).2.1 (hsub hz))
    calc
      Ordinal.type ((· < ·) : D → D → Prop)
        ≤ Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) :=
          (RelEmbedding.ofMonotone φ hφ_mono).ordinal_type_le
      _ = κ.ord := Ordinal.type_toType κ.ord
  · have hcofD : IsCofinal (Subtype.val ⁻¹' D : Set (Set.Iio δ)) := by
      rintro ⟨y, hy⟩
      obtain ⟨z, hz, hyz⟩ := hD_cof y hy
      exact ⟨⟨z, hD_sub_Iio hz⟩, hz, hyz.le⟩
    have hcard_le : κ ≤ #D := by
      rw [← hδ_cof.2]
      calc
        Order.cof (Set.Iio δ) ≤ #(Subtype.val ⁻¹' D : Set (Set.Iio δ)) := Order.cof_le hcofD
        _ = #D := Cardinal.mk_congr
          { toFun := fun x ↦ ⟨x.val.val, x.property⟩
            invFun := fun y ↦ ⟨⟨y.val, hD_sub_Iio y.property⟩, y.property⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
    rwa [← Ordinal.card_type ((· < ·) : D → D → Prop), ← Cardinal.ord_le] at hcard_le

/-- **Shelah's club guessing theorem (`[Sh:420, §2]`)**: under standard Lean axioms, whenever `κ`
  and `lam` are
regular cardinals with `Order.succ κ < lam` and `S ⊆ Cardinal.cofSet lam κ` is stationary in
`lam.ord.ToType`, there exists `C : lam.ord.ToType → Set lam.ord.ToType` such that for every
`δ ∈ S`, `C δ` is a relative club in `Set.Iio δ` of order type `κ.ord` (with `#(C δ) = κ` and
`#(Order.nacc (C δ)) = κ`), and for every club `E`, `{δ ∈ S | ∃ γ < δ, C δ \ E ⊆ Set.Iio γ}` is
stationary. -/
theorem exists_clubGuessing_of_succ_lt {κ lam : Cardinal.{u}} (hκ : κ.IsRegular)
    (hlam : lam.IsRegular) (hlt : Order.succ κ < lam) {S : Set lam.ord.ToType}
    (hS_sub : S ⊆ cofSet lam κ) (hS_stat : IsStationary S) :
    ∃ C : lam.ord.ToType → Set lam.ord.ToType,
      (∀ δ ∈ S, Order.IsClubInIio (C δ) δ ∧
        Ordinal.type ((· < ·) : C δ → C δ → Prop) = κ.ord ∧
        #(C δ) = κ ∧ #(Order.nacc (C δ)) = κ) ∧
      ∀ E : Set lam.ord.ToType, IsClub E →
        IsStationary {δ ∈ S | ∃ γ < δ, C δ \ E ⊆ Set.Iio γ} := by
  classical
  have hsucc_reg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ.aleph0_le
  have hκ_lt_succ : κ < Order.succ κ := Order.lt_succ κ
  have hω_lt_lam : ℵ₀ < lam := hκ.aleph0_le.trans_lt (hκ_lt_succ.trans hlt)
  have : IsRegularCardinalOrder lam.ord.ToType := isRegularCardinalOrder_ord_toType hlam
  have : IsRegularCardinalOrder (Order.succ κ).ord.ToType :=
    isRegularCardinalOrder_ord_toType hsucc_reg
  have hcof_lam : Order.cof lam.ord.ToType = lam := by
    rw [Ordinal.cof_toType, hlam.cof_ord]
  have hω_lt_cof_lam : ℵ₀ < Order.cof lam.ord.ToType := by
    rw [hcof_lam]
    exact hω_lt_lam
  have hcof_lam_ne : Order.cof lam.ord.ToType ≠ ℵ₀ := hω_lt_cof_lam.ne'
  have : Nonempty lam.ord.ToType := nonempty_ord_toType_of_pos hlam.pos
  have : Nonempty (Order.succ κ).ord.ToType := nonempty_ord_toType_of_pos hsucc_reg.pos
  have : NoMaxOrder (Order.succ κ).ord.ToType := Cardinal.noMaxOrder hsucc_reg.aleph0_le
  let := WellFoundedLT.toOrderBot lam.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot lam.ord.ToType
  have hex_seq : ∀ δ : S, ∃ f : κ.ord.ToType → lam.ord.ToType,
      StrictMono f ∧ (∀ i, f i < δ.val) ∧ IsLUB (Set.range f) δ.val ∧
        ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j) :=
    fun δ ↦ exists_strictMono_continuous_cofinal_of_mem_cofSet hκ (hS_sub δ.property)
  choose aSeq ha_mono ha_lt ha_lub ha_cont using hex_seq
  have ha_norm : ∀ δ : S, Order.IsNormal (aSeq δ) :=
    fun δ ↦ isNormal_of_strictMono_continuous (ha_mono δ) (ha_cont δ)
  suffices hmain : ∃ C : lam.ord.ToType → Set lam.ord.ToType,
      (∀ δ ∈ S, Order.IsClubInIio (C δ) δ ∧
        Ordinal.type ((· < ·) : C δ → C δ → Prop) = κ.ord) ∧
      ∀ E : Set lam.ord.ToType, IsClub E →
        IsStationary {δ ∈ S | ∃ γ < δ, C δ \ E ⊆ Set.Iio γ} by
    obtain ⟨C, hC_club, hC_guess⟩ := hmain
    refine ⟨C, fun δ hδS ↦ ?_, hC_guess⟩
    obtain ⟨hclub, htype⟩ := hC_club δ hδS
    exact ⟨hclub, htype, hclub.cardinalMk_eq_of_type_eq_ord htype,
      hclub.cardinalMk_nacc_eq_of_type_eq_ord hκ htype⟩
  by_contra! hcontra
  let candOnS (F : Set lam.ord.ToType) (δ : S) : Set lam.ord.ToType :=
    if δ.val ∈ Order.acc F then projClubSet F (aSeq δ) else Set.range (aSeq δ)
  let cand (F : Set lam.ord.ToType) (δ : lam.ord.ToType) : Set lam.ord.ToType :=
    if hδ : δ ∈ S then candOnS F ⟨δ, hδ⟩ else ∅
  have hcand_eq : ∀ (F : Set lam.ord.ToType) {δ : lam.ord.ToType} (hδS : δ ∈ S),
      cand F δ = candOnS F ⟨δ, hδS⟩ := fun F _ hδS ↦ dite_eq_left hδS
  have hcand_valid : ∀ {F : Set lam.ord.ToType}, IsClub F →
      ∀ δ ∈ S, Order.IsClubInIio (cand F δ) δ ∧
        Ordinal.type ((· < ·) : cand F δ → cand F δ → Prop) = κ.ord := by
    intro F hF δ hδS
    suffices Order.IsClubInIio (candOnS F ⟨δ, hδS⟩) δ ∧
        Ordinal.type ((· < ·) : candOnS F ⟨δ, hδS⟩ → candOnS F ⟨δ, hδS⟩ → Prop) = κ.ord by
      rwa [hcand_eq F hδS]
    by_cases h1 : δ ∈ Order.acc F
    · have heq : candOnS F ⟨δ, hδS⟩ = projClubSet F (aSeq ⟨δ, hδS⟩) := ite_eq_left h1
      have hres := isClubInIio_projClubSet hκ hF (hS_sub hδS) h1 (ha_norm ⟨δ, hδS⟩)
        (ha_lt ⟨δ, hδS⟩) (ha_lub ⟨δ, hδS⟩)
      have hty : ∀ T : Set lam.ord.ToType, T = projClubSet F (aSeq ⟨δ, hδS⟩) →
          Ordinal.type ((· < ·) : T → T → Prop) = κ.ord := by
        rintro _ rfl; exact hres.2
      exact ⟨heq ▸ hres.1, hty _ heq⟩
    · have heq : candOnS F ⟨δ, hδS⟩ = Set.range (aSeq ⟨δ, hδS⟩) := ite_eq_right h1
      have hres := isClubInIio_range_of_isNormal hκ (ha_norm ⟨δ, hδS⟩)
        (ha_lt ⟨δ, hδS⟩) (ha_lub ⟨δ, hδS⟩)
      have hty : ∀ T : Set lam.ord.ToType, T = Set.range (aSeq ⟨δ, hδS⟩) →
          Ordinal.type ((· < ·) : T → T → Prop) = κ.ord := by
        rintro _ rfl; exact hres.2
      exact ⟨heq ▸ hres.1, hty _ heq⟩
  have hex_bad : ∀ F : {C : Set lam.ord.ToType // IsClub C},
      ∃ W : {C : Set lam.ord.ToType // IsClub C},
        W.val ⊆ F.val ∧ ∀ δ ∈ S, δ ∈ W.val → ¬ ∃ γ < δ, cand F.val δ \ W.val ⊆ Set.Iio γ := by
    intro F
    obtain ⟨G, hG_club, hG_not_stat⟩ := hcontra (cand F.val) (hcand_valid F.property)
    obtain ⟨H, hH_club, hH_disj⟩ := not_isStationary_iff.mp hG_not_stat
    let W : Set lam.ord.ToType := (F.val ∩ G) ∩ H
    have hW_club : IsClub W := (F.property.inter hcof_lam_ne hG_club).inter hcof_lam_ne hH_club
    refine ⟨⟨W, hW_club⟩, Set.inter_subset_left.trans Set.inter_subset_left,
      fun δ hδS hδW ⟨γ, hγδ, hsub⟩ ↦ ?_⟩
    have hsubG : cand F.val δ \ G ⊆ Set.Iio γ :=
      (Set.sdiff_subset_sdiff_right (Set.inter_subset_left.trans Set.inter_subset_right)).trans hsub
    exact Set.disjoint_left.mp hH_disj ⟨hδS, γ, hγδ, hsubG⟩ hδW.2
  choose nextClub hnext_sub hnext_unbdd using hex_bad
  have hIio_lt_succ : ∀ ζ : (Order.succ κ).ord.ToType, #(Set.Iio ζ) < Order.succ κ := fun ζ ↦ by
    have hlt_mk : #(Set.Iio ζ) < #((Order.succ κ).ord.ToType) :=
      Cardinal.mk_Iio_lt ζ (Cardinal.ord_cardinalMk (α := (Order.succ κ).ord.ToType))
    rwa [mk_ord_toType] at hlt_mk
  have hIio_lt_lam : ∀ ζ : (Order.succ κ).ord.ToType,
      #(Set.Iio ζ) < Order.cof lam.ord.ToType := fun ζ ↦ by
    rw [hcof_lam]
    exact (hIio_lt_succ ζ).trans hlt
  let E : (Order.succ κ).ord.ToType → {C : Set lam.ord.ToType // IsClub C} :=
    WellFoundedLT.fix fun ζ ih ↦
      nextClub ⟨⋂ ξ : Set.Iio ζ, (ih ξ.val ξ.property).val,
        IsClub.iInter hcof_lam_ne (by simpa using hIio_lt_lam ζ) fun ξ ↦
            (ih ξ.val ξ.property).property⟩
  let E₀ : (Order.succ κ).ord.ToType → {C : Set lam.ord.ToType // IsClub C} := fun ζ ↦
    ⟨⋂ ξ : Set.Iio ζ, (E ξ.val).val,
      IsClub.iInter hcof_lam_ne (by simpa using hIio_lt_lam ζ) fun ξ ↦ (E ξ.val).property⟩
  have hE_eq : ∀ ζ, E ζ = nextClub (E₀ ζ) := fun ζ ↦ by
    dsimp only [E, E₀]
    rw [WellFoundedLT.fix_eq]
  have hE_sub_E₀ : ∀ ζ, (E ζ).val ⊆ (E₀ ζ).val := fun ζ ↦ by
    rw [hE_eq ζ]
    exact hnext_sub (E₀ ζ)
  have hE₀_sub_E : ∀ {ζ₁ ζ₂ : (Order.succ κ).ord.ToType}, ζ₁ < ζ₂ → (E₀ ζ₂).val ⊆ (E ζ₁).val :=
    fun {ζ₁ _} hlt_ζ _ hx ↦ Set.mem_iInter.mp hx ⟨ζ₁, hlt_ζ⟩
  have hsucc_lt_cof : #((Order.succ κ).ord.ToType) < Order.cof lam.ord.ToType := by
    rwa [mk_ord_toType, hcof_lam]
  have hE_all_club : IsClub (⋂ ζ : (Order.succ κ).ord.ToType, (E ζ).val) :=
    IsClub.iInter hcof_lam_ne (by simpa using hsucc_lt_cof) fun ζ ↦ (E ζ).property
  obtain ⟨δ, hδS, hδ_acc_all⟩ := hS_stat (hE_all_club.acc hω_lt_cof_lam)
  obtain ⟨e₀, he₀_all, he₀_lt_δ⟩ := hδ_acc_all.2.1
  have he₀_mem_E : ∀ ζ, e₀ ∈ (E ζ).val := fun ζ ↦ Set.mem_iInter.mp he₀_all ζ
  have hδ_acc_E₀ : ∀ ζ, δ ∈ Order.acc (E₀ ζ).val := fun ζ ↦
    Order.acc_mono ((Set.iInter_subset _ ζ).trans (hE_sub_E₀ ζ)) hδ_acc_all
  have hδ_mem_E : ∀ ζ, δ ∈ (E ζ).val := fun ζ ↦
    Set.mem_iInter.mp (Order.acc_subset _ hδ_acc_all) ζ
  have hex_idx : ∀ ζ : (Order.succ κ).ord.ToType,
      ∃ i : κ.ord.ToType, ∃ x : lam.ord.ToType,
        e₀ < x ∧ x ∉ (E ζ).val ∧ ((E₀ ζ).val ∩ Set.Iio (aSeq ⟨δ, hδS⟩ i)).Nonempty ∧
          IsLUB ((E₀ ζ).val ∩ Set.Iio (aSeq ⟨δ, hδS⟩ i)) x := by
    intro ζ
    have hunbdd := hnext_unbdd (E₀ ζ) δ hδS (hE_eq ζ ▸ hδ_mem_E ζ)
    rw [← hE_eq ζ] at hunbdd
    obtain ⟨e₁, he₀₁, he₁δ⟩ :=
      (Order.isLimitElement_iff_isSuccLimit.mpr (hS_sub hδS).1).2 e₀ he₀_lt_δ
    have hnot_sub : ¬ cand (E₀ ζ).val δ \ (E ζ).val ⊆ Set.Iio e₁ :=
      fun hsub ↦ hunbdd ⟨e₁, he₁δ, hsub⟩
    obtain ⟨x, ⟨hx_cand, hx_notE⟩, hx_not_lt⟩ := Set.not_subset.mp hnot_sub
    have he₀x : e₀ < x := he₀₁.trans_le (le_of_not_gt hx_not_lt)
    simp only [cand, candOnS, hδS, hδ_acc_E₀ ζ, dite_eq_left, ite_true] at hx_cand
    obtain ⟨i, hne, hxlub⟩ := hx_cand
    exact ⟨i, x, he₀x, hx_notE, hne, hxlub⟩
  choose idx xVal he₀_lt_x hx_notMem_E _ hlub_idx using hex_idx
  have hstrict_dec : ∀ {ζ₁ ζ₂ : (Order.succ κ).ord.ToType},
      ζ₁ < ζ₂ → idx ζ₁ = idx ζ₂ → xVal ζ₂ < xVal ζ₁ := by
    intro ζ₁ ζ₂ hlt_ζ hidx_eq
    let a_i : lam.ord.ToType := aSeq ⟨δ, hδS⟩ (idx ζ₁)
    have he₀_lt_ai : e₀ < a_i :=
      (he₀_lt_x ζ₁).trans_le ((hlub_idx ζ₁).2 fun _ hz ↦ hz.2.le)
    let S₁ : Set lam.ord.ToType := (E ζ₁).val ∩ Set.Iio a_i
    have hS₁_ne : S₁.Nonempty := ⟨e₀, he₀_mem_E ζ₁, he₀_lt_ai⟩
    have hS₁_bdd : BddAbove S₁ := ⟨a_i, fun _ hz ↦ hz.2.le⟩
    have hS₁_mem : sSup S₁ ∈ (E ζ₁).val :=
      (E ζ₁).property.csSup_mem Set.inter_subset_left hS₁_ne hS₁_bdd
    have hS₁_le_x₁ : sSup S₁ ≤ xVal ζ₁ :=
      csSup_le hS₁_ne fun _ hz ↦ (hlub_idx ζ₁).1 ⟨hE_sub_E₀ ζ₁ hz.1, hz.2⟩
    have hS₁_lt_x₁ : sSup S₁ < xVal ζ₁ :=
      lt_of_le_of_ne hS₁_le_x₁ fun heq ↦ hx_notMem_E ζ₁ (heq ▸ hS₁_mem)
    have hx₂_le_S₁ : xVal ζ₂ ≤ sSup S₁ := by
      have hlub₂ : IsLUB ((E₀ ζ₂).val ∩ Set.Iio a_i) (xVal ζ₂) := by
        simpa only [a_i, hidx_eq] using hlub_idx ζ₂
      exact hlub₂.2 fun _ hz ↦ le_csSup hS₁_bdd ⟨hE₀_sub_E hlt_ζ hz.1, hz.2⟩
    exact hx₂_le_S₁.trans_lt hS₁_lt_x₁
  have hex_fiber : ∃ i₀ : κ.ord.ToType,
      Order.succ κ ≤ #{ζ : (Order.succ κ).ord.ToType | idx ζ = i₀} := by
    by_contra! hfib_lt
    have hκ_card : #(κ.ord.ToType) < Order.succ κ := by
      rw [mk_ord_toType]
      exact hκ_lt_succ
    have huniv_lt : #(⋃ i : κ.ord.ToType, {ζ : (Order.succ κ).ord.ToType | idx ζ = i}) <
        Order.succ κ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hsucc_reg hκ_card).mpr hfib_lt
    have huniv_eq : (⋃ i : κ.ord.ToType, {ζ : (Order.succ κ).ord.ToType | idx ζ = i}) =
        Set.univ := Set.ext fun ζ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨idx ζ, rfl⟩⟩
    rw [huniv_eq, Cardinal.mk_univ, mk_ord_toType] at huniv_lt
    exact lt_irrefl _ huniv_lt
  obtain ⟨i₀, hi₀_card⟩ := hex_fiber
  let T : Set (Order.succ κ).ord.ToType := {ζ : (Order.succ κ).ord.ToType | idx ζ = i₀}
  have hT_unbdd : ∀ ζ₀ : (Order.succ κ).ord.ToType, ∃ ζ₁ ∈ T, ζ₀ < ζ₁ := by
    intro ζ₀
    by_contra! hle
    obtain ⟨ζ', hζ₀'⟩ := exists_gt ζ₀
    have hT_sub : T ⊆ Set.Iio ζ' := fun ζ hζT ↦ (hle ζ hζT).trans_lt hζ₀'
    exact hi₀_card.not_gt ((Cardinal.mk_le_mk_of_subset hT_sub).trans_lt (hIio_lt_succ ζ'))
  obtain ⟨ζ_base⟩ := ‹Nonempty (Order.succ κ).ord.ToType›
  obtain ⟨ζ_init, hζ_init_T, -⟩ := hT_unbdd ζ_base
  have hT_ne : T.Nonempty := ⟨ζ_init, hζ_init_T⟩
  obtain ⟨_, ⟨ζ₀, hζ₀T, rfl⟩, hy_min⟩ := wellFounded_lt.has_min (xVal '' T) (hT_ne.image xVal)
  obtain ⟨ζ₁, hζ₁T, hζ₀₁⟩ := hT_unbdd ζ₀
  exact hy_min (xVal ζ₁) ⟨ζ₁, hζ₁T, rfl⟩ (hstrict_dec hζ₀₁ (hζ₀T.trans hζ₁T.symm))

end ClubGuessing

end Cardinal

namespace Order

section ClubGuessingConsequencesAndIdeal

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- If `nacc (C δ) \ E` is bounded strictly below `δ` stationarily often on `S` and each `δ ∈ S` is
a limit element with `IsClubInIio (C δ) δ`, then `nacc (C δ) ∩ E` is unbounded below `δ`
stationarily often on `S`. -/
theorem isStationary_forall_lt_exists_mem_nacc_inter_of_isStationary {S E : Set α}
    {C : α → Set α} (hS : ∀ δ ∈ S, IsSuccLimit δ ∧ IsClubInIio (C δ) δ)
    (h : IsStationary {δ ∈ S | ∃ γ < δ, nacc (C δ) \ E ⊆ Set.Iio γ}) :
    IsStationary {δ ∈ S | ∀ γ < δ, ∃ x ∈ nacc (C δ) ∩ E, γ < x} := by
  refine h.mono fun δ ⟨hδS, γ₀, hγ₀δ, hsub⟩ ↦ ⟨hδS, fun γ hγδ ↦ ?_⟩
  obtain ⟨x, hx_nacc, hmx⟩ := (hS δ hδS).2.exists_mem_nacc_gt (max_lt hγδ hγ₀δ)
  have hxE : x ∈ E := by
    by_contra hxnotE
    exact ((le_max_right γ γ₀).trans_lt hmx).not_gt (hsub ⟨hx_nacc, hxnotE⟩)
  exact ⟨x, ⟨hx_nacc, hxE⟩, (le_max_left γ γ₀).trans_lt hmx⟩

/-- The **club-guessing ideal** on `S ⊆ α` associated to a ladder system `C : α → Set α` on a
well-founded linear order `α` with `Order.cof α ≠ ℵ₀`, consisting of subsets `A ⊆ S` for which
some club `E ⊆ α` witnesses that `Order.nacc (C δ) \ E` is not bounded strictly below `δ` for all
`δ ∈ A`. -/
def clubGuessingIdeal (hα : Order.cof α ≠ ℵ₀) (S : Set α) (C : α → Set α) :
    Order.Ideal (Set S) where
  carrier := {A : Set S | ∃ E : Set α, IsClub E ∧
    ∀ δ : S, δ ∈ A → ¬ ∃ γ < δ.val, nacc (C δ.val) \ E ⊆ Set.Iio γ}
  lower' := fun {_ _} hAB ⟨E, hE, hB⟩ ↦ ⟨E, hE, fun δ hδA ↦ hB δ (hAB hδA)⟩
  nonempty' := ⟨∅, Set.univ, IsClub.univ, fun _ h ↦ h.elim⟩
  directed' := fun A₁ ⟨E₁, hE₁, h₁⟩ A₂ ⟨E₂, hE₂, h₂⟩ ↦
    ⟨A₁ ∪ A₂, ⟨E₁ ∩ E₂, hE₁.inter hα hE₂, fun δ hδ ⟨γ, hγδ, hsub⟩ ↦ by
      rcases hδ with hδ₁ | hδ₂
      · exact h₁ δ hδ₁ ⟨γ, hγδ,
          (Set.sdiff_subset_sdiff_right Set.inter_subset_left).trans hsub⟩
      · exact h₂ δ hδ₂ ⟨γ, hγδ,
          (Set.sdiff_subset_sdiff_right Set.inter_subset_right).trans hsub⟩⟩,
      Set.subset_union_left, Set.subset_union_right⟩

theorem clubGuessingIdeal_carrier (hα : Order.cof α ≠ ℵ₀) (S : Set α) (C : α → Set α) :
    (clubGuessingIdeal hα S C : Set (Set S)) =
      {A : Set S | ∃ E : Set α, IsClub E ∧
        ∀ δ : S, δ ∈ A → ¬ ∃ γ < δ.val, nacc (C δ.val) \ E ⊆ Set.Iio γ} := rfl

@[simp, grind =]
theorem mem_clubGuessingIdeal_iff {hα : Order.cof α ≠ ℵ₀} {S : Set α} {C : α → Set α}
    {A : Set S} :
    A ∈ clubGuessingIdeal hα S C ↔
      ∃ E : Set α, IsClub E ∧ ∀ δ : S, δ ∈ A → ¬ ∃ γ < δ.val, nacc (C δ.val) \ E ⊆ Set.Iio γ :=
  Iff.rfl

/-- Whenever `C` guesses every club on `Order.nacc (C δ)` stationarily often in `S`,
`Set.univ ∉ Order.clubGuessingIdeal hα S C`. -/
theorem univ_notMem_clubGuessingIdeal (hα : Order.cof α ≠ ℵ₀) {S : Set α} {C : α → Set α}
    (hguess : ∀ E : Set α, IsClub E → IsStationary {δ ∈ S | ∃ γ < δ, nacc (C δ) \ E ⊆ Set.Iio γ}) :
    Set.univ ∉ clubGuessingIdeal hα S C := by
  rintro ⟨E, hE, hall⟩
  obtain ⟨δ, hδS, γ, hγδ, hsub⟩ := (hguess E hE).nonempty
  exact hall ⟨δ, hδS⟩ (Set.mem_univ _) ⟨γ, hγδ, hsub⟩

/-- Whenever `C` guesses every club on `Order.nacc (C δ)` stationarily often in `S`,
`Order.clubGuessingIdeal hα S C` is a proper ideal (`Order.Ideal.IsProper`). -/
theorem isProper_clubGuessingIdeal (hα : Order.cof α ≠ ℵ₀) {S : Set α} {C : α → Set α}
    (hguess : ∀ E : Set α, IsClub E → IsStationary {δ ∈ S | ∃ γ < δ, nacc (C δ) \ E ⊆ Set.Iio γ}) :
    (clubGuessingIdeal hα S C).IsProper :=
  Order.Ideal.isProper_of_notMem (univ_notMem_clubGuessingIdeal hα hguess)

/-- `Order.clubGuessingIdeal hα S C` is `< Order.cof α`-complete: any union of `< Order.cof α`
sets in `Order.clubGuessingIdeal hα S C` belongs to `Order.clubGuessingIdeal hα S C`. -/
theorem sUnion_mem_clubGuessingIdeal (hα : Order.cof α ≠ ℵ₀) {S : Set α} {C : α → Set α}
    {𝒜 : Set (Set S)} (h𝒜 : #𝒜 < Order.cof α)
    (hmem : ∀ A ∈ 𝒜, A ∈ clubGuessingIdeal hα S C) :
    ⋃₀ 𝒜 ∈ clubGuessingIdeal hα S C := by
  choose E hE_club hE_spec using fun A (hA : A ∈ 𝒜) ↦ hmem A hA
  refine ⟨⋂ p : 𝒜, E p.val p.property, IsClub.iInter hα (by simpa using h𝒜)
      (fun p ↦ hE_club p.val p.property),
    fun δ hδ ⟨γ, hγδ, hsub⟩ ↦ ?_⟩
  obtain ⟨A, hA𝒜, hδA⟩ := Set.mem_sUnion.mp hδ
  have hsubA : nacc (C δ.val) \ E A hA𝒜 ⊆ Set.Iio γ :=
    (Set.sdiff_subset_sdiff_right (Set.iInter_subset _ ⟨A, hA𝒜⟩)).trans hsub
  exact hE_spec A hA𝒜 δ hδA ⟨γ, hγδ, hsubA⟩

end ClubGuessingConsequencesAndIdeal

end Order

namespace Cardinal

/-- Non-accumulation-point form of Shelah's club guessing theorem: for regular cardinals `κ`,
`lam` with `Order.succ κ < lam` and stationary `S ⊆ Cardinal.cofSet lam κ`, there exists a ladder
system `C` of relative clubs of order type `κ.ord` such that for every club `E`, both
`{δ ∈ S | ∃ γ < δ, Order.nacc (C δ) \ E ⊆ Set.Iio γ}` and
`{δ ∈ S | ∀ γ < δ, ∃ α ∈ Order.nacc (C δ) ∩ E, γ < α}` are stationary. -/
theorem exists_nacc_clubGuessing_of_succ_lt {κ lam : Cardinal.{u}} (hκ : κ.IsRegular)
    (hlam : lam.IsRegular) (hlt : Order.succ κ < lam) {S : Set lam.ord.ToType}
    (hS_sub : S ⊆ cofSet lam κ) (hS_stat : IsStationary S) :
    ∃ C : lam.ord.ToType → Set lam.ord.ToType,
      (∀ δ ∈ S, Order.IsClubInIio (C δ) δ ∧
        Ordinal.type ((· < ·) : C δ → C δ → Prop) = κ.ord ∧
        #(C δ) = κ ∧ #(Order.nacc (C δ)) = κ) ∧
      (∀ E : Set lam.ord.ToType, IsClub E →
        IsStationary {δ ∈ S | ∃ γ < δ, Order.nacc (C δ) \ E ⊆ Set.Iio γ}) ∧
      (∀ E : Set lam.ord.ToType, IsClub E →
        IsStationary {δ ∈ S | ∀ γ < δ, ∃ x ∈ Order.nacc (C δ) ∩ E, γ < x}) := by
  obtain ⟨C, hC_club, hC_guess⟩ := exists_clubGuessing_of_succ_lt hκ hlam hlt hS_sub hS_stat
  have hnacc : ∀ E : Set lam.ord.ToType, IsClub E →
      IsStationary {δ ∈ S | ∃ γ < δ, Order.nacc (C δ) \ E ⊆ Set.Iio γ} :=
    fun E hE ↦ Order.isStationary_nacc_sdiff_subset_Iio_of_isStationary_sdiff (hC_guess E hE)
  refine ⟨C, hC_club, hnacc, fun E hE ↦
    Order.isStationary_forall_lt_exists_mem_nacc_inter_of_isStationary
      (fun δ hδS ↦ ⟨(hS_sub hδS).1, (hC_club δ hδS).1⟩) (hnacc E hE)⟩

end Cardinal

/-! ### 4. Shelah's ideal covering numbers `coveringNumber` and `coveringNumberPow` -/

namespace Order.Ideal

section CoveringNumbers

variable {A : Type u}

/-- A family `P ⊆ Set B` is a `J`-covering family for functions `A → B` if every `u ∈ P` has
cardinality `#u ≤ #A` and every function `f : A → B` pulls back some `u ∈ P` to a `J`-positive
subset `f ⁻¹' u ∉ J`. -/
def IsCoveringFamily (J : Order.Ideal (Set A)) (B : Type u) (P : Set (Set B)) : Prop :=
  (∀ u ∈ P, #u ≤ #A) ∧ ∀ f : A → B, ∃ u ∈ P, f ⁻¹' u ∉ J

theorem isCoveringFamily_def (J : Order.Ideal (Set A)) (B : Type u) (P : Set (Set B)) :
    J.IsCoveringFamily B P = ((∀ u ∈ P, #u ≤ #A) ∧ ∀ f : A → B, ∃ u ∈ P, f ⁻¹' u ∉ J) := rfl

@[simp, grind =]
theorem isCoveringFamily_iff {J : Order.Ideal (Set A)} {B : Type u} {P : Set (Set B)} :
    J.IsCoveringFamily B P ↔ (∀ u ∈ P, #u ≤ #A) ∧ ∀ f : A → B, ∃ u ∈ P, f ⁻¹' u ∉ J := Iff.rfl

/-- Whenever `Set.univ ∉ J`, the family `{u : Set B | #u ≤ #A}` is a `J`-covering family on `B`. -/
theorem isCoveringFamily_setOf_mk_le {J : Order.Ideal (Set A)} (hJ : Set.univ ∉ J) (B : Type u) :
    J.IsCoveringFamily B {u : Set B | #u ≤ #A} := by
  refine ⟨fun _ hu ↦ hu, fun f ↦ ⟨Set.range f, Cardinal.mk_range_le, ?_⟩⟩
  rwa [Set.preimage_range]

/-- Every proper ideal `J ≠ ⊤` on `Set A` admits a `J`-covering family on every type `B`. -/
theorem exists_isCoveringFamily_of_ne_top {J : Order.Ideal (Set A)} (hJ : J ≠ ⊤) (B : Type u) :
    ∃ P : Set (Set B), J.IsCoveringFamily B P := by
  have huniv : Set.univ ∉ J := fun hmem ↦
    hJ (Order.Ideal.ext (Set.eq_univ_of_forall fun s ↦ J.lower (Set.subset_univ s) hmem))
  exact ⟨{u : Set B | #u ≤ #A}, isCoveringFamily_setOf_mk_le huniv B⟩

/-- Shelah's ideal covering cardinal $\mathbf{U}_J(B)$, defined as the minimum cardinality `#P` of
a `J`-covering family `P` of subsets of `B`. -/
noncomputable def coveringNumber (J : Order.Ideal (Set A)) (B : Type u) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ P : Set (Set B), #P = κ ∧ J.IsCoveringFamily B P}

theorem coveringNumber_def (J : Order.Ideal (Set A)) (B : Type u) :
    J.coveringNumber B =
      sInf {κ : Cardinal.{u} | ∃ P : Set (Set B), #P = κ ∧ J.IsCoveringFamily B P} := rfl

/-- Any `J`-covering family `P` on `B` bounds `J.coveringNumber B` from above by `#P`. -/
theorem coveringNumber_le_of_isCoveringFamily {J : Order.Ideal (Set A)} {B : Type u}
    {P : Set (Set B)} (hP : J.IsCoveringFamily B P) :
    J.coveringNumber B ≤ #P :=
  csInf_le' ⟨P, rfl, hP⟩

/-- When `Set.univ ∉ J`, there exists a `J`-covering family `P` on `B` attaining
`#P = J.coveringNumber B`. -/
theorem exists_isCoveringFamily_card_eq_coveringNumber {J : Order.Ideal (Set A)}
    (hJ : Set.univ ∉ J) (B : Type u) :
    ∃ P : Set (Set B), #P = J.coveringNumber B ∧ J.IsCoveringFamily B P := by
  let S : Set Cardinal.{u} :=
    {κ : Cardinal.{u} | ∃ P : Set (Set B), #P = κ ∧ J.IsCoveringFamily B P}
  exact csInf_mem (show S.Nonempty from
    ⟨#{u : Set B | #u ≤ #A}, {u : Set B | #u ≤ #A}, rfl, isCoveringFamily_setOf_mk_le hJ B⟩)

/-- When `Set.univ ∉ J` and `J.coveringNumber B < μ`, there exists a `J`-covering family `P` on
`B` with `#P < μ`. -/
theorem exists_isCoveringFamily_of_coveringNumber_lt {J : Order.Ideal (Set A)} (hJ : Set.univ ∉ J)
    {B : Type u} {μ : Cardinal.{u}} (hlt : J.coveringNumber B < μ) :
    ∃ P : Set (Set B), #P < μ ∧ J.IsCoveringFamily B P := by
  obtain ⟨P, hcard, hP⟩ := exists_isCoveringFamily_card_eq_coveringNumber hJ B
  exact ⟨P, hcard.trans_lt hlt, hP⟩

private lemma isCoveringFamily_image_equiv {J : Order.Ideal (Set A)} {B₁ B₂ : Type u}
    (e : B₁ ≃ B₂) {P : Set (Set B₁)} (hP : J.IsCoveringFamily B₁ P) :
    J.IsCoveringFamily B₂ ((fun u ↦ e '' u) '' P) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · rintro _ ⟨u, huP, rfl⟩
    exact Cardinal.mk_image_le.trans (hP.1 u huP)
  · obtain ⟨u, huP, hfu⟩ := hP.2 (e.symm ∘ f)
    refine ⟨e '' u, ⟨u, huP, rfl⟩, ?_⟩
    have hpre : f ⁻¹' (e '' u) = (e.symm ∘ f) ⁻¹' u := by
      ext a
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_image,
        ← Equiv.eq_symm_apply, exists_eq_right]
    rwa [hpre]

/-- Bijection invariance of `Order.Ideal.coveringNumber` in the target type `B`. -/
theorem coveringNumber_congr_equiv (J : Order.Ideal (Set A)) {B₁ B₂ : Type u} (e : B₁ ≃ B₂) :
    J.coveringNumber B₁ = J.coveringNumber B₂ := by
  have hle : ∀ {X Y : Type u} (e' : X ≃ Y), J.coveringNumber Y ≤ J.coveringNumber X := by
    intro X Y e'
    let S : Set Cardinal.{u} :=
      {κ : Cardinal.{u} | ∃ P : Set (Set X), #P = κ ∧ J.IsCoveringFamily X P}
    by_cases hne : S.Nonempty
    · obtain ⟨P, hP_card, hP⟩ := csInf_mem hne
      calc
        J.coveringNumber Y ≤ #((fun u ↦ e' '' u) '' P) :=
          coveringNumber_le_of_isCoveringFamily (isCoveringFamily_image_equiv e' hP)
        _ ≤ #P := Cardinal.mk_image_le
        _ = J.coveringNumber X := hP_card
    · have hempX : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hempY :
          {κ : Cardinal.{u} | ∃ P : Set (Set Y), #P = κ ∧ J.IsCoveringFamily Y P} = ∅ := by
        ext κ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨Q, rfl, hQ⟩
        exact hne ⟨_, _, rfl, isCoveringFamily_image_equiv e'.symm hQ⟩
      change sInf {κ : Cardinal.{u} | ∃ P : Set (Set Y), #P = κ ∧ J.IsCoveringFamily Y P} ≤ sInf S
      rw [hempX, hempY]
  exact le_antisymm (hle e.symm) (hle e)

/-- Cardinal-indexed ideal covering number $\mathbf{U}_J(\mu) := \mathbf{U}_J(\mu.\mathrm{ord})$. -/
noncomputable def coveringNumberCard (J : Order.Ideal (Set A)) (μ : Cardinal.{u}) : Cardinal.{u} :=
  J.coveringNumber μ.ord.ToType

theorem coveringNumberCard_def (J : Order.Ideal (Set A)) (μ : Cardinal.{u}) :
    J.coveringNumberCard μ = J.coveringNumber μ.ord.ToType := rfl

/-- `J.coveringNumber B` depends on `B` only through `#B`. -/
theorem coveringNumber_eq_coveringNumberCard (J : Order.Ideal (Set A)) (B : Type u) :
    J.coveringNumber B = J.coveringNumberCard #B := by
  have hmk : #B = #(#B).ord.ToType := (mk_ord_toType #B).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  exact coveringNumber_congr_equiv J e

/-- When `Set.univ ∉ J` and `B` is nonempty, `1 ≤ J.coveringNumber B`. -/
theorem one_le_coveringNumber {J : Order.Ideal (Set A)} {B : Type u} [Nonempty B]
    (hJ : Set.univ ∉ J) : 1 ≤ J.coveringNumber B := by
  obtain ⟨P, hcard, hP⟩ := exists_isCoveringFamily_card_eq_coveringNumber hJ B
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨u, huP, -⟩ := hP.2 (fun _ ↦ b₀)
  rw [← hcard, Cardinal.one_le_iff_ne_zero, Cardinal.mk_ne_zero_iff]
  exact ⟨⟨u, huP⟩⟩

/-- When `Set.univ ∉ J` and `#B ≤ #A`, `{Set.univ}` witnesses `J.coveringNumber B ≤ 1`. -/
theorem coveringNumber_le_one_of_mk_le {J : Order.Ideal (Set A)} {B : Type u} (hJ : Set.univ ∉ J)
    (hBA : #B ≤ #A) : J.coveringNumber B ≤ 1 := by
  have hcov : J.IsCoveringFamily B {Set.univ} := by
    refine ⟨?_, fun _ ↦ ⟨Set.univ, Set.mem_singleton _, by simpa using hJ⟩⟩
    rintro u rfl
    simpa only [Cardinal.mk_univ] using hBA
  exact (coveringNumber_le_of_isCoveringFamily hcov).trans_eq (Cardinal.mk_singleton Set.univ)

/-- When `B` is nonempty, `Set.univ ∉ J`, and `#B ≤ #A`, the covering number collapses to `1`. -/
theorem coveringNumber_eq_one_of_mk_le {J : Order.Ideal (Set A)} {B : Type u} [Nonempty B]
    (hJ : Set.univ ∉ J) (hBA : #B ≤ #A) : J.coveringNumber B = 1 :=
  le_antisymm (coveringNumber_le_one_of_mk_le hJ hBA) (one_le_coveringNumber hJ)

/-- When `A` is nonempty and `B` is empty, `A → B` is empty so `∅` is a covering family and
`J.coveringNumber B = 0`. -/
theorem coveringNumber_of_isEmpty (J : Order.Ideal (Set A)) [Nonempty A] (B : Type u) [IsEmpty B] :
    J.coveringNumber B = 0 := by
  have hcov : J.IsCoveringFamily B ∅ :=
    ⟨fun _ h ↦ h.elim, fun f ↦ isEmptyElim (f (Classical.arbitrary A))⟩
  exact le_antisymm ((coveringNumber_le_of_isCoveringFamily hcov).trans_eq (Cardinal.mk_eq_zero _))
    zero_le

/-- A family `P ⊆ Set B` is a `(J, θ)`-tuple covering family on `B` if every `u ∈ P` has
`#u ≤ #A` and for every `f : A → θ.ord.ToType → B`, some `u ∈ P` satisfies
`{a : A | Set.range (f a) ⊆ u} ∉ J`. -/
def IsCoveringFamilyPow (J : Order.Ideal (Set A)) (θ : Cardinal.{u}) (B : Type u)
    (P : Set (Set B)) : Prop :=
  (∀ u ∈ P, #u ≤ #A) ∧
    ∀ f : A → θ.ord.ToType → B, ∃ u ∈ P, {a : A | Set.range (f a) ⊆ u} ∉ J

theorem isCoveringFamilyPow_def (J : Order.Ideal (Set A)) (θ : Cardinal.{u}) (B : Type u)
    (P : Set (Set B)) :
    J.IsCoveringFamilyPow θ B P =
      ((∀ u ∈ P, #u ≤ #A) ∧
        ∀ f : A → θ.ord.ToType → B, ∃ u ∈ P, {a : A | Set.range (f a) ⊆ u} ∉ J) := rfl

@[simp, grind =]
theorem isCoveringFamilyPow_iff {J : Order.Ideal (Set A)} {θ : Cardinal.{u}} {B : Type u}
    {P : Set (Set B)} :
    J.IsCoveringFamilyPow θ B P ↔
      (∀ u ∈ P, #u ≤ #A) ∧
        ∀ f : A → θ.ord.ToType → B, ∃ u ∈ P, {a : A | Set.range (f a) ⊆ u} ∉ J := Iff.rfl

/-- Shelah's $\theta$-tuple ideal covering cardinal $\mathbf{U}^\theta_J(B)$, defined as the
minimum cardinality `#P` of a `(J, θ)`-tuple covering family `P ⊆ Set B`. -/
noncomputable def coveringNumberPow (J : Order.Ideal (Set A)) (θ : Cardinal.{u}) (B : Type u) :
    Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ P : Set (Set B), #P = κ ∧ J.IsCoveringFamilyPow θ B P}

theorem coveringNumberPow_def (J : Order.Ideal (Set A)) (θ : Cardinal.{u}) (B : Type u) :
    J.coveringNumberPow θ B =
      sInf {κ : Cardinal.{u} | ∃ P : Set (Set B), #P = κ ∧ J.IsCoveringFamilyPow θ B P} := rfl

/-- Any `(J, θ)`-tuple covering family `P` bounds `J.coveringNumberPow θ B` from above by `#P`. -/
theorem coveringNumberPow_le_of_isCoveringFamilyPow {J : Order.Ideal (Set A)} {θ : Cardinal.{u}}
    {B : Type u} {P : Set (Set B)} (hP : J.IsCoveringFamilyPow θ B P) :
    J.coveringNumberPow θ B ≤ #P :=
  csInf_le' ⟨P, rfl, hP⟩

private lemma isCoveringFamilyPow_image_equiv {J : Order.Ideal (Set A)} {θ : Cardinal.{u}}
    {B₁ B₂ : Type u} (e : B₁ ≃ B₂) {P : Set (Set B₁)} (hP : J.IsCoveringFamilyPow θ B₁ P) :
    J.IsCoveringFamilyPow θ B₂ ((fun u ↦ e '' u) '' P) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · rintro _ ⟨u, huP, rfl⟩
    exact Cardinal.mk_image_le.trans (hP.1 u huP)
  · obtain ⟨u, huP, hfu⟩ := hP.2 (fun a i ↦ e.symm (f a i))
    refine ⟨e '' u, ⟨u, huP, rfl⟩, ?_⟩
    have hset : {a : A | Set.range (f a) ⊆ e '' u} =
        {a : A | Set.range (fun i ↦ e.symm (f a i)) ⊆ u} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.range_subset_iff, Set.mem_image,
        ← Equiv.eq_symm_apply, exists_eq_right]
    rwa [hset]

/-- Bijection invariance of `Order.Ideal.coveringNumberPow` in the target type `B`. -/
theorem coveringNumberPow_congr_equiv (J : Order.Ideal (Set A)) (θ : Cardinal.{u})
    {B₁ B₂ : Type u} (e : B₁ ≃ B₂) :
    J.coveringNumberPow θ B₁ = J.coveringNumberPow θ B₂ := by
  have hle : ∀ {X Y : Type u} (e' : X ≃ Y),
      J.coveringNumberPow θ Y ≤ J.coveringNumberPow θ X := by
    intro X Y e'
    let S : Set Cardinal.{u} :=
      {κ : Cardinal.{u} | ∃ P : Set (Set X), #P = κ ∧ J.IsCoveringFamilyPow θ X P}
    by_cases hne : S.Nonempty
    · obtain ⟨P, hP_card, hP⟩ := csInf_mem hne
      calc
        J.coveringNumberPow θ Y ≤ #((fun u ↦ e' '' u) '' P) :=
          coveringNumberPow_le_of_isCoveringFamilyPow (isCoveringFamilyPow_image_equiv e' hP)
        _ ≤ #P := Cardinal.mk_image_le
        _ = J.coveringNumberPow θ X := hP_card
    · have hempX : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hempY :
          {κ : Cardinal.{u} | ∃ P : Set (Set Y), #P = κ ∧ J.IsCoveringFamilyPow θ Y P} = ∅ := by
        ext κ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨Q, rfl, hQ⟩
        exact hne ⟨_, _, rfl, isCoveringFamilyPow_image_equiv e'.symm hQ⟩
      change sInf {κ : Cardinal.{u} | ∃ P : Set (Set Y), #P = κ ∧ J.IsCoveringFamilyPow θ Y P} ≤
        sInf S
      rw [hempX, hempY]
  exact le_antisymm (hle e.symm) (hle e)

private lemma isCoveringFamilyPow_image_biUnion {J : Order.Ideal (Set A)} (hA : ℵ₀ ≤ #A)
    {θ : Cardinal.{u}} (hθ : θ ≤ #A) {B : Type u} {Q : Set (Set (θ.ord.ToType → B))}
    (hQ : J.IsCoveringFamily (θ.ord.ToType → B) Q) :
    J.IsCoveringFamilyPow θ B ((fun v ↦ ⋃ g ∈ v, Set.range g) '' Q) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · rintro _ ⟨v, hvQ, rfl⟩
    have hrange : (⋃ g ∈ v, Set.range g) = Set.range (fun p : v × θ.ord.ToType ↦ p.1.val p.2) := by
      ext b
      simp only [Set.mem_iUnion, Set.mem_range, Prod.exists, Subtype.exists]
    calc
      #(⋃ g ∈ v, Set.range g)
        = #(Set.range (fun p : v × θ.ord.ToType ↦ p.1.val p.2)) := by rw [hrange]
      _ ≤ #(v × θ.ord.ToType) := Cardinal.mk_range_le
      _ = #v * θ := by rw [Cardinal.mk_prod, mk_ord_toType, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ #A * #A := mul_le_mul' (hQ.1 v hvQ) hθ
      _ = #A := Cardinal.mul_eq_self hA
  · obtain ⟨v, hvQ, hfv⟩ := hQ.2 f
    exact ⟨⋃ g ∈ v, Set.range g, ⟨v, hvQ, rfl⟩, fun hmem ↦
      hfv (J.lower (fun _ ha ↦ Set.subset_biUnion_of_mem (u := Set.range) ha) hmem)⟩

/-- Upper bound $\mathbf{U}^\theta_J(B) \le \mathbf{U}_J({}^\theta B)$ (`[Sh:1029]`):
whenever `Set.univ ∉ J`, `ℵ₀ ≤ #A`, and `θ ≤ #A`, replacing each `v ⊆ (θ.ord.ToType → B)` of size
`≤ #A` by `⋃ g ∈ v, Set.range g` yields a `(J, θ)`-tuple covering family on `B`. -/
theorem coveringNumberPow_le_coveringNumber_fun {J : Order.Ideal (Set A)} (hJ : Set.univ ∉ J)
    (hA : ℵ₀ ≤ #A) {θ : Cardinal.{u}} (hθ : θ ≤ #A) (B : Type u) :
    J.coveringNumberPow θ B ≤ J.coveringNumber (θ.ord.ToType → B) := by
  obtain ⟨Q, hQ_card, hQ⟩ :=
    exists_isCoveringFamily_card_eq_coveringNumber hJ (θ.ord.ToType → B)
  calc
    J.coveringNumberPow θ B ≤ #((fun v ↦ ⋃ g ∈ v, Set.range g) '' Q) :=
      coveringNumberPow_le_of_isCoveringFamilyPow (isCoveringFamilyPow_image_biUnion hA hθ hQ)
    _ ≤ #Q := Cardinal.mk_image_le
    _ = J.coveringNumber (θ.ord.ToType → B) := hQ_card

/-- Existence of a `(J, θ)`-tuple covering family for any proper ideal `J ≠ ⊤` with `ℵ₀ ≤ #A` and
`θ ≤ #A`. -/
theorem exists_isCoveringFamilyPow_of_ne_top {J : Order.Ideal (Set A)} (hJ : J ≠ ⊤)
    (hA : ℵ₀ ≤ #A) {θ : Cardinal.{u}} (hθ : θ ≤ #A) (B : Type u) :
    ∃ P : Set (Set B), J.IsCoveringFamilyPow θ B P := by
  obtain ⟨Q, hQ⟩ := exists_isCoveringFamily_of_ne_top hJ (θ.ord.ToType → B)
  exact ⟨(fun v ↦ ⋃ g ∈ v, Set.range g) '' Q, isCoveringFamilyPow_image_biUnion hA hθ hQ⟩

end CoveringNumbers

end Order.Ideal

/-! ### 5. Concrete witnesses and hypothesis sharpness -/

namespace Order

/-- Sharpness witness at countable cofinality: `Order.acc Set.univ = ∅` on `ℕ` because every
natural number has a finite initial segment. -/
theorem acc_univ_nat_eq_empty : acc (Set.univ : Set ℕ) = ∅ := by
  ext n
  simp only [mem_acc_iff, Set.mem_univ, Set.univ_inter, true_and,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨k, hkn⟩, hdens⟩
  have hpos : 0 < n := (Nat.zero_le k).trans_lt hkn
  obtain ⟨z, hpred, hzn⟩ := hdens (n - 1) (Nat.sub_one_lt_of_lt hpos)
  omega

/-- On `ℕ`, every point of `Set.univ` is a non-accumulation point. -/
theorem nacc_univ_nat_eq_univ : nacc (Set.univ : Set ℕ) = Set.univ := by
  rw [nacc_def, acc_univ_nat_eq_empty, Set.sdiff_empty]

/-- Sharpness witness for `IsClub.acc`: `Set.univ` is a club on `ℕ`, whereas `Order.acc Set.univ`
is not a club on `ℕ`. -/
theorem not_isClub_acc_univ_nat : ¬ IsClub (acc (Set.univ : Set ℕ)) := by
  rw [acc_univ_nat_eq_empty, isClub_empty_iff]
  exact not_isEmpty_of_nonempty ℕ

end Order

namespace Cardinal

/-- Sharpness witness for `κ < lam` in `Cardinal.isStationary_cofSet`:
`Cardinal.cofSet ℵ₀ ℵ₀ = ∅` because every strict initial segment of `(ℵ₀).ord.ToType` is finite. -/
theorem cofSet_aleph0_aleph0_eq_empty : cofSet (ℵ₀ : Cardinal.{u}) ℵ₀ = ∅ := by
  have : IsRegularCardinalOrder (ℵ₀ : Cardinal.{u}).ord.ToType :=
    isRegularCardinalOrder_ord_toType isRegular_aleph0
  ext x
  simp only [mem_cofSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hcof⟩
  have hlt : #(Set.Iio x) < (ℵ₀ : Cardinal.{u}) := by
    have hlt_mk : #(Set.Iio x) < #(ℵ₀ : Cardinal.{u}).ord.ToType :=
      Cardinal.mk_Iio_lt x (Cardinal.ord_cardinalMk (α := (ℵ₀ : Cardinal.{u}).ord.ToType))
    rwa [mk_ord_toType] at hlt_mk
  exact ((Order.cof_le_cardinalMk (Set.Iio x)).trans_lt hlt).ne hcof

/-- Sharpness witness: `Cardinal.cofSet ℵ₀ ℵ₀` is not stationary in `(ℵ₀).ord.ToType`. -/
theorem not_isStationary_cofSet_aleph0_aleph0 :
    ¬ IsStationary (cofSet (ℵ₀ : Cardinal.{u}) ℵ₀) := by
  rw [cofSet_aleph0_aleph0_eq_empty]
  exact not_isStationary_empty

private lemma isRegular_aleph_two : (ℵ_ 2 : Cardinal.{u}).IsRegular := by
  have h2 : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2]
  exact isRegular_aleph_add_one 1

private lemma succ_aleph0_lt_aleph_two : Order.succ (ℵ₀ : Cardinal.{u}) < ℵ_ 2 := by
  rw [succ_aleph0]
  exact aleph_lt_aleph.mpr (by norm_num : (1 : Ordinal.{u}) < 2)

/-- Positive witness: `Cardinal.cofSet (ℵ_ 2) ℵ₀` is stationary in `(ℵ_ 2).ord.ToType`. -/
theorem isStationary_cofSet_aleph_two_aleph0 :
    IsStationary (cofSet (ℵ_ 2 : Cardinal.{u}) ℵ₀) :=
  isStationary_cofSet isRegular_aleph0 isRegular_aleph_two
    ((Order.lt_succ (ℵ₀ : Cardinal.{u})).trans succ_aleph0_lt_aleph_two)

/-- Concrete instantiation of Shelah's club guessing theorem at `(κ, lam) = (ℵ₀, ℵ_ 2)`: in pure
ZFC, there exists a ladder system on `Cardinal.cofSet (ℵ_ 2) ℵ₀` of order type `ω` tail-guessing
every club of `(ℵ_ 2).ord.ToType` stationarily often. -/
theorem exists_clubGuessing_aleph_two_aleph0 :
    ∃ C : (ℵ_ 2 : Cardinal.{u}).ord.ToType → Set (ℵ_ 2 : Cardinal.{u}).ord.ToType,
      (∀ δ ∈ cofSet (ℵ_ 2 : Cardinal.{u}) ℵ₀,
        Order.IsClubInIio (C δ) δ ∧
          Ordinal.type ((· < ·) : C δ → C δ → Prop) = (ℵ₀ : Cardinal.{u}).ord ∧
          #(C δ) = ℵ₀ ∧ #(Order.nacc (C δ)) = ℵ₀) ∧
      ∀ E : Set (ℵ_ 2 : Cardinal.{u}).ord.ToType, IsClub E →
        IsStationary {δ ∈ cofSet (ℵ_ 2 : Cardinal.{u}) ℵ₀ | ∃ γ < δ, C δ \ E ⊆ Set.Iio γ} :=
  exists_clubGuessing_of_succ_lt isRegular_aleph0 isRegular_aleph_two succ_aleph0_lt_aleph_two
    Set.Subset.rfl isStationary_cofSet_aleph_two_aleph0

end Cardinal

namespace Order.Ideal

/-- Concrete witness for ideal covering numbers: for the Fréchet ideal `finiteIdeal ℕ` of finite
subsets of `ℕ`, `coveringNumber (finiteIdeal ℕ) ℕ = 1`. -/
theorem coveringNumber_finiteIdeal_nat : (finiteIdeal ℕ).coveringNumber ℕ = 1 := by
  refine coveringNumber_eq_one_of_mk_le (fun hfin ↦ ?_) le_rfl
  exact Set.infinite_univ ((mem_finiteIdeal_iff Set.univ).mp hfin)

end Order.Ideal

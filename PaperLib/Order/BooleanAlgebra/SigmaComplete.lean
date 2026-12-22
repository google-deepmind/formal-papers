module

public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.Quotient

import TauCeti.Order.Disjoint

/-!
# $\sigma$-Complete Boolean Algebras and Countable Grids

This module develops $\sigma$-complete Boolean algebras (`BooleanAlgebra.IsSigmaComplete`),
countable suprema and infima (`BooleanAlgebra.cSup`, `BooleanAlgebra.cInf`), countable
distributivity, countable partitions (`BooleanAlgebra.CountablePartition`), countable grids
(`BooleanAlgebra.CountableGrid`), the existence of countable grids in every infinite
$\sigma$-complete Boolean algebra (`BooleanAlgebra.exists_countableGrid`), and sharp domain
witnesses on `Set ℕ` and the finite–cofinite algebra `BooleanAlgebra.FiniteCofiniteNat`.

## Main declarations

- `BooleanAlgebra.IsSigmaComplete`, `BooleanAlgebra.isSigmaComplete_iff`,
  `BooleanAlgebra.isSigmaComplete_iff_forall_seq`,
  `BooleanAlgebra.isSigmaComplete_iff_forall_isGLB`,
  `BooleanAlgebra.isSigmaComplete_iff_forall_seq_isGLB`: $\sigma$-completeness predicate requiring
  every countable subset to admit a least upper bound, together with sequence and De Morgan dual
  characterizations.
- `BooleanAlgebra.cSup`, `BooleanAlgebra.cSup_def`, `BooleanAlgebra.isLUB_range_cSup`,
  `BooleanAlgebra.le_cSup`, `BooleanAlgebra.cSup_le`, `BooleanAlgebra.cSup_le_iff`,
  `BooleanAlgebra.cInf`, `BooleanAlgebra.cInf_def`, `BooleanAlgebra.isGLB_range_cInf`,
  `BooleanAlgebra.cInf_le`, `BooleanAlgebra.le_cInf`, `BooleanAlgebra.le_cInf_iff`,
  `BooleanAlgebra.compl_cSup`, `BooleanAlgebra.compl_cInf`: chosen countable supremum and infimum
  calculus.
- `BooleanAlgebra.isLUB_inf_of_isLUB`, `BooleanAlgebra.inf_cSup_eq_cSup_inf`,
  `BooleanAlgebra.cSup_inf_eq_cSup_inf`, `BooleanAlgebra.isGLB_sup_of_isGLB`,
  `BooleanAlgebra.sup_cInf_eq_cInf_sup`, `BooleanAlgebra.cInf_sup_eq_cInf_sup`: countable
  distributivity laws.
- `CompleteBooleanAlgebra.toIsSigmaComplete`, `Set.Iic.instIsSigmaComplete`,
  `Set.Iic.coe_cSup`, `OrderIso.isSigmaComplete`, `OrderIso.isSigmaComplete_iff`,
  `Prod.instIsSigmaComplete`, `BooleanAlgebra.prod_isSigmaComplete_iff`: closure under principal
  lower intervals, order isomorphisms, and binary products.
- `BooleanAlgebra.CountablePartition`, `BooleanAlgebra.CountableGrid`: countable partitions of an
  element and two-level countable grids in an arbitrary Boolean algebra.
- `BooleanAlgebra.exists_infinite_antichain_of_infinite`,
  `BooleanAlgebra.exists_countablePartition_top_infinite_iic`,
  `BooleanAlgebra.exists_countableGrid`: extraction of infinite disjoint antichains in infinite
  Boolean algebras, partitions of `⊤` into elements with infinite lower intervals, and countable
  grids in infinite $\sigma$-complete Boolean algebras.
- `BooleanAlgebra.isSigmaComplete_set_nat`, `BooleanAlgebra.nonempty_countableGrid_set_nat`,
  `BooleanAlgebra.FiniteCofiniteNat`, `BooleanAlgebra.not_isSigmaComplete_finiteCofiniteNat`,
  `BooleanAlgebra.nonempty_countablePartition_top_finiteCofiniteNat`,
  `BooleanAlgebra.isEmpty_countableGrid_finiteCofiniteNat`: positive completeness/grid witness on
  `Set ℕ` and sharpness counterexample on the finite–cofinite algebra of `ℕ`.

## References

* Evgeny Kuznetsov, *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for
  an infinite compact Hausdorff space $T$*, arXiv:2608.08251 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Function

namespace BooleanAlgebra

/-! ### $\sigma$-Complete Boolean algebras and countable supremum/infimum calculus -/

/-- A Boolean algebra `B` is **$\sigma$-complete** (`BooleanAlgebra.IsSigmaComplete B`) if every
countable subset `S : Set B` admits a least upper bound in `B`. -/
class IsSigmaComplete (B : Type*) [BooleanAlgebra B] : Prop where
  /-- Every countable subset of `B` admits a least upper bound. -/
  exists_isLUB_of_countable : ∀ S : Set B, S.Countable → ∃ a : B, IsLUB S a

section SigmaCompleteCharacterizations
variable {B : Type*} [BooleanAlgebra B]

/-- Definitional characterization of `BooleanAlgebra.IsSigmaComplete`. -/
@[simp, grind =] theorem isSigmaComplete_iff :
    IsSigmaComplete B ↔ ∀ S : Set B, S.Countable → ∃ a : B, IsLUB S a :=
  ⟨fun h ↦ h.exists_isLUB_of_countable, fun h ↦ ⟨h⟩⟩

/-- Sequential characterization of $\sigma$-completeness: `B` is $\sigma$-complete if and only if
every sequence `f : ℕ → B` has a least upper bound in `B`. -/
theorem isSigmaComplete_iff_forall_seq :
    IsSigmaComplete B ↔ ∀ f : ℕ → B, ∃ a : B, IsLUB (Set.range f) a := by
  rw [isSigmaComplete_iff]
  refine ⟨fun h f ↦ h (Set.range f) (Set.countable_range f), fun h S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, isLUB_empty_iff.mpr isBot_bot⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne; exact h f

/-- Complementation swaps least upper bounds and greatest lower bounds: `a` is the least upper
bound of `Compl.compl '' S` if and only if `aᶜ` is the greatest lower bound of `S`. -/
theorem isLUB_compl_image_iff {S : Set B} {a : B} : IsLUB (Compl.compl '' S) a ↔ IsGLB S aᶜ := by
  refine ⟨fun ⟨hub, hleast⟩ ↦ ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩,
    fun ⟨hlb, hgreat⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · exact compl_le_iff_compl_le.mp (hub (Set.mem_image_of_mem Compl.compl hx))
  · refine le_compl_comm.mp (hleast ?_)
    rintro _ ⟨x, hx, rfl⟩; exact compl_le_compl (hb hx)
  · rintro _ ⟨x, hx, rfl⟩; exact compl_le_iff_compl_le.mpr (hlb hx)
  · refine compl_le_compl_iff_le.mp (hgreat fun x hx ↦ ?_)
    exact compl_le_iff_compl_le.mp (hb (Set.mem_image_of_mem Compl.compl hx))

/-- Dual complementation correspondence: `a` is the greatest lower bound of `Compl.compl '' S` if
and only if `aᶜ` is the least upper bound of `S`. -/
theorem isGLB_compl_image_iff {S : Set B} {a : B} : IsGLB (Compl.compl '' S) a ↔ IsLUB S aᶜ := by
  rw [← compl_compl a, ← isLUB_compl_image_iff, compl_compl, Set.image_image]
  simp only [compl_compl, Set.image_id']

/-- In a $\sigma$-complete Boolean algebra, every countable subset admits a greatest lower bound. -/
theorem exists_isGLB_of_countable [IsSigmaComplete B] {S : Set B} (hS : S.Countable) :
    ∃ a : B, IsGLB S a := by
  obtain ⟨b, hb⟩ := IsSigmaComplete.exists_isLUB_of_countable (Compl.compl '' S) (hS.image _)
  exact ⟨bᶜ, isLUB_compl_image_iff.mp hb⟩

/-- Dual characterization of $\sigma$-completeness via countable greatest lower bounds. -/
theorem isSigmaComplete_iff_forall_isGLB :
    IsSigmaComplete B ↔ ∀ S : Set B, S.Countable → ∃ a : B, IsGLB S a := by
  refine ⟨fun _ _ hS ↦ exists_isGLB_of_countable hS, fun h ↦ ⟨fun S hS ↦ ?_⟩⟩
  obtain ⟨b, hb⟩ := h (Compl.compl '' S) (hS.image _)
  exact ⟨bᶜ, isGLB_compl_image_iff.mp hb⟩

/-- Dual sequential characterization of $\sigma$-completeness via sequence greatest lower bounds. -/
theorem isSigmaComplete_iff_forall_seq_isGLB :
    IsSigmaComplete B ↔ ∀ f : ℕ → B, ∃ a : B, IsGLB (Set.range f) a := by
  rw [isSigmaComplete_iff_forall_isGLB]
  refine ⟨fun h f ↦ h (Set.range f) (Set.countable_range f), fun h S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊤, isGLB_empty_iff.mpr isTop_top⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne; exact h f
end SigmaCompleteCharacterizations

section CountableOperations
variable {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B]

/-- Chosen countable supremum `cSup f` of a countably indexed family `f : ι → B` in a
$\sigma$-complete Boolean algebra `B`. -/
noncomputable def cSup {ι : Type*} [Countable ι] (f : ι → B) : B :=
  Classical.choose
    (IsSigmaComplete.exists_isLUB_of_countable (Set.range f) (Set.countable_range f))

/-- Definitional unfolding of `BooleanAlgebra.cSup`. -/
theorem cSup_def {ι : Type*} [Countable ι] (f : ι → B) :
    cSup f = Classical.choose
      (IsSigmaComplete.exists_isLUB_of_countable (Set.range f) (Set.countable_range f)) := rfl

/-- `cSup f` is the least upper bound of `Set.range f`. -/
theorem isLUB_range_cSup {ι : Type*} [Countable ι] (f : ι → B) : IsLUB (Set.range f) (cSup f) :=
  Classical.choose_spec
    (IsSigmaComplete.exists_isLUB_of_countable (Set.range f) (Set.countable_range f))

/-- Every member `f i` lies below `cSup f`. -/
theorem le_cSup {ι : Type*} [Countable ι] (f : ι → B) (i : ι) : f i ≤ cSup f :=
  (isLUB_range_cSup f).1 (Set.mem_range_self i)

/-- If `b` bounds every `f i` above, then `cSup f ≤ b`. -/
theorem cSup_le {ι : Type*} [Countable ι] {f : ι → B} {b : B} (h : ∀ i, f i ≤ b) : cSup f ≤ b :=
  (isLUB_range_cSup f).2 (Set.forall_mem_range.mpr h)

@[simp, grind =] theorem cSup_le_iff {ι : Type*} [Countable ι] {f : ι → B} {b : B} :
    cSup f ≤ b ↔ ∀ i, f i ≤ b := ⟨fun h i ↦ (le_cSup f i).trans h, cSup_le⟩

/-- Uniqueness of `cSup`: any least upper bound of `Set.range f` equals `cSup f`. -/
theorem IsLUB.cSup_eq {ι : Type*} [Countable ι] {f : ι → B} {a : B} (ha : IsLUB (Set.range f) a) :
    cSup f = a := (isLUB_range_cSup f).unique ha

/-- Monotonicity of `cSup`. -/
theorem cSup_mono {ι : Type*} [Countable ι] {f g : ι → B} (h : ∀ i, f i ≤ g i) :
    cSup f ≤ cSup g := cSup_le fun i ↦ (h i).trans (le_cSup g i)

/-- `cSup` of a constant family over a nonempty countable index type equals that constant. -/
@[simp] theorem cSup_const {ι : Type*} [Countable ι] [Nonempty ι] (a : B) :
    cSup (fun _ : ι ↦ a) = a :=
  le_antisymm (cSup_le fun _ ↦ le_rfl) (le_cSup (fun _ : ι ↦ a) (Classical.arbitrary ι))

/-- `cSup` of an empty family equals `⊥`. -/
@[simp] theorem cSup_of_isEmpty {ι : Type*} [IsEmpty ι] (f : ι → B) : cSup f = ⊥ :=
  le_antisymm (cSup_le fun i ↦ (IsEmpty.false i).elim) _root_.bot_le

/-- Chosen countable infimum `cInf f` of a countably indexed family `f : ι → B` in a
$\sigma$-complete Boolean algebra `B`, defined via De Morgan duality as `(cSup fun i ↦ (f i)ᶜ)ᶜ`. -/
noncomputable def cInf {ι : Type*} [Countable ι] (f : ι → B) : B := (cSup (fun i ↦ (f i)ᶜ))ᶜ

/-- Definitional unfolding of `BooleanAlgebra.cInf`. -/
theorem cInf_def {ι : Type*} [Countable ι] (f : ι → B) : cInf f = (cSup (fun i ↦ (f i)ᶜ))ᶜ := rfl

/-- `cInf f` is the greatest lower bound of `Set.range f`. -/
theorem isGLB_range_cInf {ι : Type*} [Countable ι] (f : ι → B) : IsGLB (Set.range f) (cInf f) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact compl_le_iff_compl_le.mp (le_cSup (fun j ↦ (f j)ᶜ) i)
  · intro b hb; refine le_compl_comm.mp (cSup_le fun i ↦ ?_)
    exact compl_le_compl (hb (Set.mem_range_self i))

/-- `cInf f` lies below every member `f i`. -/
theorem cInf_le {ι : Type*} [Countable ι] (f : ι → B) (i : ι) : cInf f ≤ f i :=
  (isGLB_range_cInf f).1 (Set.mem_range_self i)

/-- If `b` bounds every `f i` below, then `b ≤ cInf f`. -/
theorem le_cInf {ι : Type*} [Countable ι] {f : ι → B} {b : B} (h : ∀ i, b ≤ f i) : b ≤ cInf f :=
  (isGLB_range_cInf f).2 (Set.forall_mem_range.mpr h)

@[simp, grind =] theorem le_cInf_iff {ι : Type*} [Countable ι] {f : ι → B} {b : B} :
    b ≤ cInf f ↔ ∀ i, b ≤ f i := ⟨fun h i ↦ h.trans (cInf_le f i), le_cInf⟩

/-- Uniqueness of `cInf`: any greatest lower bound of `Set.range f` equals `cInf f`. -/
theorem IsGLB.cInf_eq {ι : Type*} [Countable ι] {f : ι → B} {a : B} (ha : IsGLB (Set.range f) a) :
    cInf f = a := (isGLB_range_cInf f).unique ha

/-- Monotonicity of `cInf`. -/
theorem cInf_mono {ι : Type*} [Countable ι] {f g : ι → B} (h : ∀ i, f i ≤ g i) :
    cInf f ≤ cInf g := le_cInf fun i ↦ (cInf_le f i).trans (h i)

/-- `cInf` of a constant family over a nonempty countable index type equals that constant. -/
@[simp] theorem cInf_const {ι : Type*} [Countable ι] [Nonempty ι] (a : B) :
    cInf (fun _ : ι ↦ a) = a :=
  le_antisymm (cInf_le (fun _ : ι ↦ a) (Classical.arbitrary ι)) (le_cInf fun _ ↦ le_rfl)

/-- `cInf` of an empty family equals `⊤`. -/
@[simp] theorem cInf_of_isEmpty {ι : Type*} [IsEmpty ι] (f : ι → B) : cInf f = ⊤ :=
  le_antisymm (OrderTop.le_top _) (le_cInf fun i ↦ (IsEmpty.false i).elim)

/-- De Morgan law for `cSup`: `(cSup f)ᶜ = cInf (fun i ↦ (f i)ᶜ)`. -/
theorem compl_cSup {ι : Type*} [Countable ι] (f : ι → B) :
    (cSup f)ᶜ = cInf (fun i ↦ (f i)ᶜ) := by simp only [cInf_def, compl_compl]

/-- De Morgan law for `cInf`: `(cInf f)ᶜ = cSup (fun i ↦ (f i)ᶜ)`. -/
theorem compl_cInf {ι : Type*} [Countable ι] (f : ι → B) :
    (cInf f)ᶜ = cSup (fun i ↦ (f i)ᶜ) := by simp only [cInf_def, compl_compl]
end CountableOperations

section CountableDistributivity
/-- **Boolean meet–join distributivity**: in any Boolean algebra `B`, if `s` is the least upper
bound of `S`, then `x ⊓ s` is the least upper bound of `(x ⊓ ·) '' S`. -/
theorem isLUB_inf_of_isLUB {B : Type*} [BooleanAlgebra B] (x : B) {S : Set B} {s : B}
    (hs : IsLUB S s) : IsLUB ((x ⊓ ·) '' S) (x ⊓ s) := by
  have hadj : ∀ a b : B, x ⊓ a ≤ b ↔ a ≤ b ⊔ xᶜ := fun a b ↦ by
    rw [inf_comm, le_himp_iff.symm, himp_eq]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact inf_le_inf_left x (hs.1 ha)
  · refine (hadj s b).mpr (hs.2 fun a ha ↦ ?_)
    exact (hadj a b).mp (hb (Set.mem_image_of_mem (x ⊓ ·) ha))

/-- Dual Boolean join–meet distributivity: in any Boolean algebra `B`, if `s` is the greatest lower
bound of `S`, then `x ⊔ s` is the greatest lower bound of `(x ⊔ ·) '' S`. -/
theorem isGLB_sup_of_isGLB {B : Type*} [BooleanAlgebra B] (x : B) {S : Set B} {s : B}
    (hs : IsGLB S s) : IsGLB ((x ⊔ ·) '' S) (x ⊔ s) := by
  rw [← compl_compl (x ⊔ s), ← isLUB_compl_image_iff, compl_sup, Set.image_image]
  have himg : (fun a ↦ (x ⊔ a)ᶜ) '' S = (xᶜ ⊓ ·) '' (Compl.compl '' S) := by
    ext y; simp [compl_sup]
  rw [himg]
  exact isLUB_inf_of_isLUB xᶜ (isLUB_compl_image_iff.mpr (by simpa only [compl_compl] using hs))

variable {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B]
/-- Left distributivity of `⊓` over countable suprema `cSup`. -/
theorem inf_cSup_eq_cSup_inf {ι : Type*} [Countable ι] (x : B) (f : ι → B) :
    x ⊓ cSup f = cSup (fun i ↦ x ⊓ f i) := by
  have h := isLUB_inf_of_isLUB x (isLUB_range_cSup f); rw [← Set.range_comp] at h
  exact (IsLUB.cSup_eq h).symm

/-- Right distributivity of `⊓` over countable suprema `cSup`. -/
theorem cSup_inf_eq_cSup_inf {ι : Type*} [Countable ι] (f : ι → B) (x : B) :
    cSup f ⊓ x = cSup (fun i ↦ f i ⊓ x) := by simp only [inf_comm, inf_cSup_eq_cSup_inf]

/-- Left distributivity of `⊔` over countable infima `cInf`. -/
theorem sup_cInf_eq_cInf_sup {ι : Type*} [Countable ι] (x : B) (f : ι → B) :
    x ⊔ cInf f = cInf (fun i ↦ x ⊔ f i) := by
  have h := isGLB_sup_of_isGLB x (isGLB_range_cInf f); rw [← Set.range_comp] at h
  exact (IsGLB.cInf_eq h).symm

/-- Right distributivity of `⊔` over countable infima `cInf`. -/
theorem cInf_sup_eq_cInf_sup {ι : Type*} [Countable ι] (f : ι → B) (x : B) :
    cInf f ⊔ x = cInf (fun i ↦ f i ⊔ x) := by simp only [sup_comm, sup_cInf_eq_cInf_sup]
end CountableDistributivity
end BooleanAlgebra

section InstancesAndTransfers
/-- Every complete Boolean algebra is $\sigma$-complete. -/
instance (priority := 100) CompleteBooleanAlgebra.toIsSigmaComplete (B : Type*)
    [CompleteBooleanAlgebra B] : BooleanAlgebra.IsSigmaComplete B where
  exists_isLUB_of_countable S _ := ⟨sSup S, isLUB_sSup S⟩

/-- Characterization of `IsLUB` in a principal lower interval `Set.Iic a` via image in `B`. -/
theorem Set.Iic.isLUB_image_coe_iff {B : Type*} [BooleanAlgebra B] {a : B}
    {S : Set (Set.Iic a)} {s : Set.Iic a} : IsLUB (Subtype.val '' S) (s : B) ↔ IsLUB S s := by
  refine ⟨fun h ↦ IsLUB.of_image Subtype.coe_le_coe h, fun ⟨hub, hleast⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hub hu
  · have hba : s ≤ ⟨b ⊓ a, inf_le_right⟩ :=
      hleast fun u hu ↦ le_inf (hb (Set.mem_image_of_mem Subtype.val hu)) u.property
    exact (Subtype.coe_le_coe.mpr hba).trans inf_le_left

/-- Every principal lower interval `Set.Iic a` in a $\sigma$-complete Boolean algebra is
$\sigma$-complete. -/
instance Set.Iic.instIsSigmaComplete {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] (a : B) :
    BooleanAlgebra.IsSigmaComplete (Set.Iic a) where
  exists_isLUB_of_countable S hS := by
    obtain ⟨s, hs⟩ := BooleanAlgebra.IsSigmaComplete.exists_isLUB_of_countable
      (Subtype.val '' S) (hS.image _)
    have hsa : s ≤ a := hs.2 fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.property
    exact ⟨⟨s, hsa⟩, Set.Iic.isLUB_image_coe_iff.mp hs⟩

/-- Coercion of `cSup` in `Set.Iic a` agrees with `cSup` in the ambient algebra `B`. -/
@[simp, norm_cast]
theorem Set.Iic.coe_cSup {B : Type*} [BooleanAlgebra B] [BooleanAlgebra.IsSigmaComplete B]
    (a : B) {ι : Type*} [Countable ι] (f : ι → Set.Iic a) :
    ((BooleanAlgebra.cSup f : Set.Iic a) : B) = BooleanAlgebra.cSup (fun i ↦ (f i : B)) := by
  have h := BooleanAlgebra.isLUB_range_cSup f
  rw [← Set.Iic.isLUB_image_coe_iff, ← Set.range_comp] at h
  exact (BooleanAlgebra.IsLUB.cSup_eq h).symm

private lemma isLUB_orderIso_image {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {s : Set α} {a : α} (h : IsLUB s a) : IsLUB (e '' s) (e a) :=
  ⟨fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ e.monotone (h.1 hx),
    fun _ hb ↦ e.le_symm_apply.mp (h.2 fun _ hx ↦
      e.le_symm_apply.mpr (hb (Set.mem_image_of_mem e hx)))⟩

/-- Order isomorphisms preserve $\sigma$-completeness of Boolean algebras. -/
theorem OrderIso.isSigmaComplete {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete A] (e : A ≃o B) : BooleanAlgebra.IsSigmaComplete B where
  exists_isLUB_of_countable S hS := by
    obtain ⟨a, ha⟩ := BooleanAlgebra.IsSigmaComplete.exists_isLUB_of_countable
      (e.symm '' S) (hS.image _)
    have himg : e '' (e.symm '' S) = S := by
      rw [← Set.image_comp, show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Set.image_id]
    exact ⟨e a, himg ▸ isLUB_orderIso_image e ha⟩

/-- Order isomorphisms preserve and reflect $\sigma$-completeness of Boolean algebras. -/
theorem OrderIso.isSigmaComplete_iff {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : BooleanAlgebra.IsSigmaComplete A ↔ BooleanAlgebra.IsSigmaComplete B :=
  ⟨fun _ ↦ e.isSigmaComplete, fun _ ↦ e.symm.isSigmaComplete⟩

/-- Binary products of $\sigma$-complete Boolean algebras are $\sigma$-complete. -/
instance Prod.instIsSigmaComplete {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete A] [BooleanAlgebra.IsSigmaComplete B] :
    BooleanAlgebra.IsSigmaComplete (A × B) where
  exists_isLUB_of_countable S hS := by
    obtain ⟨a, ha⟩ := BooleanAlgebra.IsSigmaComplete.exists_isLUB_of_countable
      (Prod.fst '' S) (hS.image _)
    obtain ⟨b, hb⟩ := BooleanAlgebra.IsSigmaComplete.exists_isLUB_of_countable
      (Prod.snd '' S) (hS.image _)
    exact ⟨(a, b), isLUB_prod.mpr ⟨ha, hb⟩⟩

/-- A binary product `A × B` of Boolean algebras is $\sigma$-complete if and only if both factors
are $\sigma$-complete. -/
theorem BooleanAlgebra.prod_isSigmaComplete_iff {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] :
    BooleanAlgebra.IsSigmaComplete (A × B) ↔
      BooleanAlgebra.IsSigmaComplete A ∧ BooleanAlgebra.IsSigmaComplete B := by
  refine ⟨fun _ ↦ ⟨⟨fun S hS ↦ ?_⟩, ⟨fun S hS ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨p, hp⟩ := BooleanAlgebra.IsSigmaComplete.exists_isLUB_of_countable
      ((fun x : A ↦ (x, (⊥ : B))) '' S) (hS.image _)
    have hp1 := (isLUB_prod.mp hp).1; rw [Set.image_image] at hp1
    exact ⟨p.1, by simpa only [Set.image_id'] using hp1⟩
  · obtain ⟨p, hp⟩ := BooleanAlgebra.IsSigmaComplete.exists_isLUB_of_countable
      ((fun y : B ↦ ((⊥ : A), y)) '' S) (hS.image _)
    have hp2 := (isLUB_prod.mp hp).2; rw [Set.image_image] at hp2
    exact ⟨p.2, by simpa only [Set.image_id'] using hp2⟩
end InstancesAndTransfers

namespace BooleanAlgebra

/-! ### Countable partitions and countable grids -/

/-- A **countable partition** of an element `e : B` in a Boolean algebra `B` is a sequence
`piece : ℕ → B` of nonzero, pairwise disjoint elements whose least upper bound in `B` is `e`. -/
@[ext]
structure CountablePartition (B : Type*) [BooleanAlgebra B] (e : B) where
  /-- The countably many pieces of the partition, indexed by `ℕ`. -/
  piece : ℕ → B
  /-- Every piece of the partition is nonzero. -/
  ne_bot' : ∀ n : ℕ, piece n ≠ ⊥
  /-- Distinct pieces of the partition are disjoint. -/
  pairwise_disjoint' : Pairwise (Disjoint on piece)
  /-- The least upper bound of all pieces equals `e`. -/
  isLUB' : IsLUB (Set.range piece) e

namespace CountablePartition
section PartitionAPI
variable {B : Type*} [BooleanAlgebra B] {e : B}

@[simp] theorem piece_mk (f : ℕ → B) (h₁ : ∀ n, f n ≠ ⊥) (h₂ : Pairwise (Disjoint on f))
    (h₃ : IsLUB (Set.range f) e) (n : ℕ) : (mk f h₁ h₂ h₃).piece n = f n := rfl

/-- Every piece `P.piece n` is nonzero (`≠ ⊥`). -/
theorem piece_ne_bot (P : CountablePartition B e) (n : ℕ) : P.piece n ≠ ⊥ := P.ne_bot' n

/-- Every piece `P.piece n` is strictly positive (`⊥ < P.piece n`). -/
theorem bot_lt_piece (P : CountablePartition B e) (n : ℕ) : ⊥ < P.piece n :=
  bot_lt_iff_ne_bot.mpr (P.ne_bot' n)

/-- The pieces `P.piece` are pairwise disjoint. -/
theorem pairwise_disjoint (P : CountablePartition B e) : Pairwise (Disjoint on P.piece) :=
  P.pairwise_disjoint'

/-- Distinct indices yield disjoint pieces. -/
theorem disjoint_piece (P : CountablePartition B e) {m n : ℕ} (h : m ≠ n) :
    Disjoint (P.piece m) (P.piece n) := P.pairwise_disjoint' h

@[simp, grind =] theorem disjoint_piece_iff (P : CountablePartition B e) {m n : ℕ} :
    Disjoint (P.piece m) (P.piece n) ↔ m ≠ n :=
  Pairwise.disjoint_iff_ne P.pairwise_disjoint' (P.ne_bot' m)

/-- The least upper bound of `Set.range P.piece` is `e`. -/
theorem isLUB_range (P : CountablePartition B e) : IsLUB (Set.range P.piece) e := P.isLUB'

@[simp] theorem piece_le (P : CountablePartition B e) (n : ℕ) : P.piece n ≤ e :=
  P.isLUB'.1 (Set.mem_range_self n)

/-- Universal upper-bound property: if `b` dominates every piece, then `e ≤ b`. -/
theorem le_of_forall_piece_le (P : CountablePartition B e) {b : B} (hb : ∀ n, P.piece n ≤ b) :
    e ≤ b := P.isLUB'.2 (Set.forall_mem_range.mpr hb)

/-- In a $\sigma$-complete Boolean algebra, `cSup P.piece = e`. -/
@[simp, grind =] theorem cSup_piece [IsSigmaComplete B] (P : CountablePartition B e) :
    cSup P.piece = e := IsLUB.cSup_eq P.isLUB'

/-- The piece map `P.piece` is injective. -/
theorem piece_injective (P : CountablePartition B e) : Function.Injective P.piece := by
  intro m n h; by_contra hne
  have hd := P.disjoint_piece hne; rw [h] at hd; exact P.ne_bot' n (disjoint_self.mp hd)

/-- Transport a `CountablePartition` along an order isomorphism `φ : A ≃o B`. -/
def mapOrderIso {A : Type*} [BooleanAlgebra A] (φ : A ≃o B) {a : A}
    (P : CountablePartition A a) : CountablePartition B (φ a) where
  piece n := φ (P.piece n)
  ne_bot' n := fun h ↦ P.ne_bot' n (φ.injective (h.trans (map_bot φ).symm))
  pairwise_disjoint' m n h := by
    rw [Function.onFun, disjoint_iff, ← map_inf, disjoint_iff.mp (P.disjoint_piece h), map_bot]
  isLUB' := by
    change IsLUB (Set.range (⇑φ ∘ P.piece)) (φ a); rw [Set.range_comp]
    exact isLUB_orderIso_image φ P.isLUB'

@[simp] theorem mapOrderIso_piece {A : Type*} [BooleanAlgebra A] (φ : A ≃o B) {a : A}
    (P : CountablePartition A a) (n : ℕ) : (P.mapOrderIso φ).piece n = φ (P.piece n) := rfl
end PartitionAPI
end CountablePartition

/-- A **countable grid** in a Boolean algebra `B` consists of a countable partition `row` of `⊤`
together with, for each `j : ℕ`, a countable partition `cell j` of `row j`. -/
@[ext]
structure CountableGrid (B : Type*) [BooleanAlgebra B] where
  /-- The countably many rows partitioning `⊤`. -/
  row : ℕ → B
  /-- Every row element is nonzero. -/
  row_ne_bot' : ∀ j : ℕ, row j ≠ ⊥
  /-- Distinct rows are disjoint. -/
  row_pairwise_disjoint' : Pairwise (Disjoint on row)
  /-- The least upper bound of all rows is `⊤`. -/
  isLUB_row' : IsLUB (Set.range row) ⊤
  /-- The countably many cells subdividing each row. -/
  cell : ℕ → ℕ → B
  /-- Every cell element is nonzero. -/
  cell_ne_bot' : ∀ j k : ℕ, cell j k ≠ ⊥
  /-- Distinct cells in the same row are disjoint. -/
  cell_pairwise_disjoint' : ∀ j : ℕ, Pairwise (Disjoint on cell j)
  /-- For each `j : ℕ`, the least upper bound of `cell j` is `row j`. -/
  isLUB_cell' : ∀ j : ℕ, IsLUB (Set.range (cell j)) (row j)

namespace CountableGrid
section GridAPI
variable {B : Type*} [BooleanAlgebra B]

@[simp] theorem row_mk (r : ℕ → B) (hr₁ : ∀ j, r j ≠ ⊥) (hr₂ : Pairwise (Disjoint on r))
    (hr₃ : IsLUB (Set.range r) ⊤) (c : ℕ → ℕ → B) (hc₁ : ∀ j k, c j k ≠ ⊥)
    (hc₂ : ∀ j, Pairwise (Disjoint on c j)) (hc₃ : ∀ j, IsLUB (Set.range (c j)) (r j))
    (j : ℕ) : (mk r hr₁ hr₂ hr₃ c hc₁ hc₂ hc₃).row j = r j := rfl

@[simp] theorem cell_mk (r : ℕ → B) (hr₁ : ∀ j, r j ≠ ⊥) (hr₂ : Pairwise (Disjoint on r))
    (hr₃ : IsLUB (Set.range r) ⊤) (c : ℕ → ℕ → B) (hc₁ : ∀ j k, c j k ≠ ⊥)
    (hc₂ : ∀ j, Pairwise (Disjoint on c j)) (hc₃ : ∀ j, IsLUB (Set.range (c j)) (r j))
    (j k : ℕ) : (mk r hr₁ hr₂ hr₃ c hc₁ hc₂ hc₃).cell j k = c j k := rfl

/-- Construct a `CountableGrid B` from a countable partition of `⊤` and a family of countable
partitions of its pieces. -/
def ofPartitions (R : CountablePartition B ⊤) (C : ∀ j : ℕ, CountablePartition B (R.piece j)) :
    CountableGrid B where
  row := R.piece; row_ne_bot' := R.ne_bot'; row_pairwise_disjoint' := R.pairwise_disjoint'
  isLUB_row' := R.isLUB'; cell j := (C j).piece; cell_ne_bot' j := (C j).ne_bot'
  cell_pairwise_disjoint' j := (C j).pairwise_disjoint'; isLUB_cell' j := (C j).isLUB'

/-- The row partition of `⊤` extracted from a `CountableGrid B`. -/
def rowPartition (G : CountableGrid B) : CountablePartition B ⊤ :=
  ⟨G.row, G.row_ne_bot', G.row_pairwise_disjoint', G.isLUB_row'⟩

/-- The `j`-th cell partition of `G.row j` extracted from a `CountableGrid B`. -/
def cellPartition (G : CountableGrid B) (j : ℕ) : CountablePartition B (G.row j) :=
  ⟨G.cell j, G.cell_ne_bot' j, G.cell_pairwise_disjoint' j, G.isLUB_cell' j⟩

@[simp] theorem rowPartition_piece (G : CountableGrid B) (j : ℕ) :
    G.rowPartition.piece j = G.row j := rfl

@[simp] theorem cellPartition_piece (G : CountableGrid B) (j k : ℕ) :
    (G.cellPartition j).piece k = G.cell j k := rfl

/-- Every row `G.row j` is nonzero. -/
theorem row_ne_bot (G : CountableGrid B) (j : ℕ) : G.row j ≠ ⊥ := G.row_ne_bot' j

/-- Every cell `G.cell j k` is nonzero. -/
theorem cell_ne_bot (G : CountableGrid B) (j k : ℕ) : G.cell j k ≠ ⊥ := G.cell_ne_bot' j k

@[simp] theorem cell_le_row (G : CountableGrid B) (j k : ℕ) : G.cell j k ≤ G.row j :=
  (G.isLUB_cell' j).1 (Set.mem_range_self k)

/-- Distinct rows of a `CountableGrid` are disjoint. -/
theorem disjoint_row (G : CountableGrid B) {j₁ j₂ : ℕ} (h : j₁ ≠ j₂) :
    Disjoint (G.row j₁) (G.row j₂) := G.row_pairwise_disjoint' h

@[simp, grind =] theorem disjoint_row_iff (G : CountableGrid B) {j₁ j₂ : ℕ} :
    Disjoint (G.row j₁) (G.row j₂) ↔ j₁ ≠ j₂ :=
  Pairwise.disjoint_iff_ne G.row_pairwise_disjoint' (G.row_ne_bot' j₁)

/-- Any two cells at distinct coordinates `(j₁, k₁) ≠ (j₂, k₂)` are disjoint. -/
theorem disjoint_cell (G : CountableGrid B) {j₁ k₁ j₂ k₂ : ℕ} (h : (j₁, k₁) ≠ (j₂, k₂)) :
    Disjoint (G.cell j₁ k₁) (G.cell j₂ k₂) := by
  by_cases hj : j₁ = j₂
  · subst hj; exact G.cell_pairwise_disjoint' j₁ (fun hk ↦ h (congrArg (j₁, ·) hk))
  · exact (G.disjoint_row hj).mono (G.cell_le_row j₁ k₁) (G.cell_le_row j₂ k₂)

@[simp, grind =] theorem disjoint_cell_iff (G : CountableGrid B) {j₁ k₁ j₂ k₂ : ℕ} :
    Disjoint (G.cell j₁ k₁) (G.cell j₂ k₂) ↔ (j₁, k₁) ≠ (j₂, k₂) :=
  ⟨fun hd heq ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact G.cell_ne_bot' j₁ k₁ (disjoint_self.mp hd), G.disjoint_cell⟩

/-- All cells of a `CountableGrid` are globally pairwise disjoint over `ℕ × ℕ`. -/
theorem pairwise_disjoint_uncurry_cell (G : CountableGrid B) :
    Pairwise (Disjoint on Function.uncurry G.cell) := fun _ _ h ↦ G.disjoint_cell h

/-- The least upper bound of all cells `G.cell j k` is `⊤`. -/
theorem isLUB_uncurry_cell (G : CountableGrid B) :
    IsLUB (Set.range (Function.uncurry G.cell)) ⊤ :=
  ⟨fun x _ ↦ OrderTop.le_top x, fun _ hb ↦ G.isLUB_row'.2 (Set.forall_mem_range.mpr fun j ↦
    (G.isLUB_cell' j).2 (Set.forall_mem_range.mpr fun k ↦ hb ⟨(j, k), rfl⟩))⟩

@[simp, grind =] theorem cSup_row [IsSigmaComplete B] (G : CountableGrid B) : cSup G.row = ⊤ :=
  IsLUB.cSup_eq G.isLUB_row'

@[simp, grind =] theorem cSup_cell [IsSigmaComplete B] (G : CountableGrid B) (j : ℕ) :
    cSup (G.cell j) = G.row j := IsLUB.cSup_eq (G.isLUB_cell' j)

/-- The row map `G.row` is injective. -/
theorem row_injective (G : CountableGrid B) : Function.Injective G.row :=
  G.rowPartition.piece_injective

/-- The uncurried cell map `Function.uncurry G.cell` is injective. -/
theorem cell_injective (G : CountableGrid B) : Function.Injective (Function.uncurry G.cell) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h; by_contra hne
  have hd := G.disjoint_cell hne; rw [show G.cell j₁ k₁ = G.cell j₂ k₂ from h] at hd
  exact G.cell_ne_bot' j₂ k₂ (disjoint_self.mp hd)

/-- Transport a `CountableGrid` along an order isomorphism `φ : A ≃o B`. -/
def mapOrderIso {A : Type*} [BooleanAlgebra A] (φ : A ≃o B) (G : CountableGrid A) :
    CountableGrid B where
  row j := φ (G.row j)
  row_ne_bot' j := fun h ↦ G.row_ne_bot' j (φ.injective (h.trans (map_bot φ).symm))
  row_pairwise_disjoint' j₁ j₂ hj := by
    rw [Function.onFun, disjoint_iff, ← map_inf, disjoint_iff.mp (G.disjoint_row hj), map_bot]
  isLUB_row' := by
    change IsLUB (Set.range (⇑φ ∘ G.row)) ⊤; rw [Set.range_comp, ← map_top φ]
    exact isLUB_orderIso_image φ G.isLUB_row'
  cell j k := φ (G.cell j k)
  cell_ne_bot' j k := fun h ↦ G.cell_ne_bot' j k (φ.injective (h.trans (map_bot φ).symm))
  cell_pairwise_disjoint' j k₁ k₂ hk := by
    rw [Function.onFun, disjoint_iff, ← map_inf,
      disjoint_iff.mp (G.cell_pairwise_disjoint' j hk), map_bot]
  isLUB_cell' j := by
    change IsLUB (Set.range (⇑φ ∘ G.cell j)) (φ (G.row j)); rw [Set.range_comp]
    exact isLUB_orderIso_image φ (G.isLUB_cell' j)

@[simp] theorem mapOrderIso_row {A : Type*} [BooleanAlgebra A] (φ : A ≃o B) (G : CountableGrid A)
    (j : ℕ) : (G.mapOrderIso φ).row j = φ (G.row j) := rfl

@[simp] theorem mapOrderIso_cell {A : Type*} [BooleanAlgebra A] (φ : A ≃o B) (G : CountableGrid A)
    (j k : ℕ) : (G.mapOrderIso φ).cell j k = φ (G.cell j k) := rfl
end GridAPI
end CountableGrid

/-! ### Existence of infinite antichains, infinite-interval partitions, and countable grids -/

section GridExistence
private def iicOrderIsoCoe {B : Type*} [BooleanAlgebra B] {a : B} (u : Set.Iic a) :
    Set.Iic u ≃o Set.Iic (u : B) where
  toFun v := ⟨v.val.val, v.property⟩; invFun w := ⟨⟨w.val, w.property.trans u.property⟩, w.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def topIicEquiv (B : Type*) [BooleanAlgebra B] : Set.Iic (⊤ : B) ≃ B where
  toFun x := x.val; invFun x := ⟨x, OrderTop.le_top x⟩; left_inv _ := rfl; right_inv _ := rfl

private lemma infinite_peel_of_infinite_iic {B : Type*} [BooleanAlgebra B] {x : B}
    (hx : Infinite (Set.Iic x)) :
    ∃ a r : B, a ≠ ⊥ ∧ Disjoint a r ∧ a ≤ x ∧ r ≤ x ∧ Infinite (Set.Iic r) := by
  classical
  have : Infinite (Set.Iic x) := hx
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({⊥, ⊤} : Finset (Set.Iic x))
  have hu_bot : u ≠ ⊥ := fun h ↦ hu (by simp [h])
  have hu_top : u ≠ ⊤ := fun h ↦ hu (by simp [h])
  have huc_bot : uᶜ ≠ ⊥ := fun h ↦ hu_top (compl_eq_bot.mp h)
  have hprod : Infinite (Set.Iic u × Set.Iic uᶜ) :=
    (Equiv.infinite_iff (splitIicOrderIso u).toEquiv).mp hx
  have hdisj : Disjoint (u : B) ((uᶜ : Set.Iic x) : B) := by
    rw [disjoint_iff]; exact congrArg Subtype.val (inf_compl_eq_bot (a := u))
  have hor : Infinite (Set.Iic u) ∨ Infinite (Set.Iic uᶜ) := by
    by_contra hno; push Not at hno
    have _ : Finite (Set.Iic u) := hno.1; have _ : Finite (Set.Iic uᶜ) := hno.2
    exact not_finite (Set.Iic u × Set.Iic uᶜ)
  rcases hor with hinf | hinf
  · exact ⟨((uᶜ : Set.Iic x) : B), (u : B), Subtype.coe_ne_coe.mpr huc_bot, hdisj.symm,
      (uᶜ : Set.Iic x).property, u.property, (Equiv.infinite_iff
          (iicOrderIsoCoe u).toEquiv).mp hinf⟩
  · exact ⟨(u : B), ((uᶜ : Set.Iic x) : B), Subtype.coe_ne_coe.mpr hu_bot, hdisj,
      u.property, (uᶜ : Set.Iic x).property, (Equiv.infinite_iff
          (iicOrderIsoCoe uᶜ).toEquiv).mp hinf⟩

private noncomputable def peelStep {B : Type*} [BooleanAlgebra B]
    (s : {r : B // Infinite (Set.Iic r)}) : B × {r' : B // Infinite (Set.Iic r')} :=
  let h := infinite_peel_of_infinite_iic s.property
  (Classical.choose h, ⟨Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).2.2.2.2⟩)

private lemma peelStep_spec {B : Type*} [BooleanAlgebra B]
    (s : {r : B // Infinite (Set.Iic r)}) :
    (peelStep s).1 ≠ ⊥ ∧ Disjoint (peelStep s).1 (peelStep s).2.val ∧
      (peelStep s).1 ≤ s.val ∧ (peelStep s).2.val ≤ s.val := by
  have hs := Classical.choose_spec (Classical.choose_spec
      (infinite_peel_of_infinite_iic s.property))
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

private noncomputable def peelChain {B : Type*} [BooleanAlgebra B] [Infinite B] :
    ℕ → {r : B // Infinite (Set.Iic r)}
  | 0 => ⟨⊤, (Equiv.infinite_iff (topIicEquiv B)).mpr inferInstance⟩
  | n + 1 => (peelStep (peelChain n)).2

private lemma peelChain_antitone {B : Type*} [BooleanAlgebra B] [Infinite B] :
    Antitone (fun n ↦ (peelChain (B := B) n).val) :=
  antitone_nat_of_succ_le fun n ↦ (peelStep_spec (peelChain n)).2.2.2

/-- Every infinite Boolean algebra `B` contains an infinite sequence of pairwise disjoint nonzero
elements. -/
theorem exists_infinite_antichain_of_infinite (B : Type*) [BooleanAlgebra B] [Infinite B] :
    ∃ d : ℕ → B, (∀ n : ℕ, d n ≠ ⊥) ∧ Pairwise (Disjoint on d) := by
  let d : ℕ → B := fun n ↦ (peelStep (peelChain (B := B) n)).1
  refine ⟨d, fun n ↦ (peelStep_spec (peelChain n)).1,
    (pairwise_disjoint_on d).mpr fun {m n} hmn ↦ ?_⟩
  exact (peelStep_spec (peelChain m)).2.1.mono_right
    ((peelStep_spec (peelChain n)).2.2.1.trans (peelChain_antitone hmn))

private lemma countablePartition_top_of_pairwise_disjoint_infinite_iic
    {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B] {q : ℕ → B}
    (hne : ∀ n, q n ≠ ⊥) (hdisj : Pairwise (Disjoint on q))
    (hinf : ∀ n, Infinite (Set.Iic (q n))) :
    ∃ P : CountablePartition B ⊤, ∀ j : ℕ, Infinite (Set.Iic (P.piece j)) := by
  let S : B := cSup q
  let piece : ℕ → B
    | 0 => q 0 ⊔ Sᶜ
    | n + 1 => q (n + 1)
  have hne' : ∀ n, piece n ≠ ⊥ := by
    rintro (_ | k)
    · exact fun h ↦ hne 0 (le_bot_iff.mp (le_sup_left.trans h.le))
    · exact hne (k + 1)
  have hdisj' : Pairwise (Disjoint on piece) := by
    refine (pairwise_disjoint_on piece).mpr fun {m n} hmn ↦ ?_
    cases m with
    | zero =>
      cases n with
      | zero => exact (lt_irrefl 0 hmn).elim
      | succ k =>
        exact disjoint_sup_left.mpr ⟨hdisj (Nat.zero_ne_add_one k),
          disjoint_compl_left.mono_left (compl_le_compl (le_cSup q (k + 1)))⟩
    | succ m' =>
      cases n with
      | zero => exact (Nat.not_lt_zero _ hmn).elim
      | succ n' => exact hdisj hmn.ne
  have hlub : IsLUB (Set.range piece) ⊤ := by
    refine ⟨fun x _ ↦ OrderTop.le_top x, fun b hb ↦ ?_⟩
    have hq_le : ∀ n, q n ≤ b := by
      rintro (_ | k)
      · exact le_sup_left.trans (hb (Set.mem_range_self 0))
      · exact hb (Set.mem_range_self (k + 1))
    exact sup_compl_eq_top.symm.trans_le
      (sup_le (cSup_le hq_le) (le_sup_right.trans (hb (Set.mem_range_self 0))))
  refine ⟨⟨piece, hne', hdisj', hlub⟩, fun j ↦ ?_⟩
  cases j with
  | zero =>
    exact @Infinite.of_injective _ _ (hinf 0)
      (fun u : Set.Iic (q 0) ↦ (⟨u.val, u.property.trans le_sup_left⟩ : Set.Iic (piece 0)))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  | succ k => exact hinf (k + 1)

private lemma exists_countablePartition_top_infinite_iic_of_infinite_atom
    {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B]
    (hat : Infinite {p : B // IsAtom p}) :
    ∃ P : CountablePartition B ⊤, ∀ j : ℕ, Infinite (Set.Iic (P.piece j)) := by
  let a : ℕ ↪ {p : B // IsAtom p} := @Infinite.natEmbedding _ hat
  let α : ℕ → B := fun n ↦ (a n).val
  let q : ℕ → B := fun j ↦ cSup (fun k : ℕ ↦ α (Nat.pair j k))
  have hne : ∀ j, q j ≠ ⊥ := fun j hbot ↦ (a (Nat.pair j 0)).property.ne_bot
    (le_bot_iff.mp ((le_cSup (fun k ↦ α (Nat.pair j k)) 0).trans hbot.le))
  have hdisj : Pairwise (Disjoint on q) := by
    intro j₁ j₂ hj; change Disjoint (q j₁) (q j₂)
    rw [← le_compl_iff_disjoint_right, cSup_le_iff]; intro k₁
    rw [le_compl_comm, cSup_le_iff]; intro k₂
    have hpne : Nat.pair j₂ k₂ ≠ Nat.pair j₁ k₁ := fun h ↦ hj (Nat.pair_eq_pair.mp h).1.symm
    exact le_compl_iff_disjoint_right.mpr (pairwise_disjoint_atom (a.injective.ne hpne))
  have hinf : ∀ j, Infinite (Set.Iic (q j)) := fun j ↦
    Infinite.of_injective
      (fun k : ℕ ↦ (⟨α (Nat.pair j k), le_cSup (fun m ↦ α (Nat.pair j m)) k⟩ : Set.Iic (q j)))
      fun k₁ k₂ h ↦ (Nat.pair_eq_pair.mp (a.injective (Subtype.ext (Subtype.mk.inj h)))).2
  exact countablePartition_top_of_pairwise_disjoint_infinite_iic hne hdisj hinf

private lemma finite_iic_finset_sup_atom {B : Type*} [BooleanAlgebra B]
    (S : Finset {p : B // IsAtom p}) : Finite (Set.Iic (S.sup Subtype.val)) := by
  classical
  let f : Set.Iic (S.sup Subtype.val) → S.powerset := fun x ↦
    ⟨S.filter (fun p ↦ p.val ≤ x.val), Finset.mem_powerset.mpr (Finset.filter_subset _ S)⟩
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext ?_
  have hfilter : S.filter (fun p ↦ p.val ≤ x.val) = S.filter (fun p ↦ p.val ≤ y.val) :=
    congrArg Subtype.val hxy
  have hrec : ∀ z : Set.Iic (S.sup Subtype.val),
      z.val = (S.filter (fun p ↦ p.val ≤ z.val)).sup Subtype.val := fun z ↦ by
    refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ (Finset.mem_filter.mp hp).2)
    calc z.val = z.val ⊓ S.sup Subtype.val := (inf_eq_left.mpr z.property).symm
      _ = S.sup (fun p ↦ z.val ⊓ p.val) := Finset.sup_inf_distrib_left S Subtype.val z.val
      _ ≤ (S.filter (fun p ↦ p.val ≤ z.val)).sup Subtype.val := by
        refine Finset.sup_le fun p hp ↦ ?_
        rcases (isAtom_iff_le_or_disjoint.mp p.property).2 z.val with hle | hd
        · rw [inf_eq_right.mpr hle]; exact Finset.le_sup (Finset.mem_filter.mpr ⟨hp, hle⟩)
        · rw [hd.symm.eq_bot]; exact _root_.bot_le
  rw [hrec x, hrec y, hfilter]

private lemma isAtomless_iic_of_isAtomless {B : Type*} [BooleanAlgebra B] {a : B}
    [IsAtomless (Set.Iic a)] (u : Set.Iic a) : IsAtomless (Set.Iic u) where
  exists_lt_lt v hv := by
    obtain ⟨b, hb0, hbv⟩ := IsAtomless.exists_lt_lt v.val (hv : (⊥ : Set.Iic a) < v.val)
    exact ⟨⟨b, hbv.le.trans v.property⟩, hb0, hbv⟩

private noncomputable def atomlessPeel {A : Type*} [BooleanAlgebra A] [hA : IsAtomless A]
    (r : A) (hr : ⊥ < r) : A × A :=
  let h := isAtomless_iff_exists_disjoint_sup.mp hA r hr
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma atomlessPeel_spec {A : Type*} [BooleanAlgebra A] [hA : IsAtomless A]
    (r : A) (hr : ⊥ < r) :
    Disjoint (atomlessPeel r hr).1 (atomlessPeel r hr).2 ∧
      ⊥ < (atomlessPeel r hr).1 ∧ ⊥ < (atomlessPeel r hr).2 ∧
      (atomlessPeel r hr).1 ⊔ (atomlessPeel r hr).2 = r :=
  Classical.choose_spec (Classical.choose_spec (isAtomless_iff_exists_disjoint_sup.mp hA r hr))

private noncomputable def atomlessChain {A : Type*} [BooleanAlgebra A] [Nontrivial A]
    [IsAtomless A] : ℕ → {r : A // ⊥ < r}
  | 0 => ⟨⊤, bot_lt_top⟩
  | n + 1 => ⟨(atomlessPeel (atomlessChain n).val (atomlessChain n).property).2,
      (atomlessPeel_spec (atomlessChain n).val (atomlessChain n).property).2.2.1⟩

private lemma atomlessChain_antitone {A : Type*} [BooleanAlgebra A] [Nontrivial A]
    [IsAtomless A] : Antitone (fun n ↦ (atomlessChain (A := A) n).val) :=
  antitone_nat_of_succ_le fun n ↦
    (atomlessPeel_spec (atomlessChain (A :=
        A) n).val (atomlessChain n).property).2.2.2 ▸ le_sup_right

private lemma exists_countablePartition_top_infinite_iic_of_finite_atom
    {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B] [Infinite B]
    (hfin : Finite {p : B // IsAtom p}) :
    ∃ P : CountablePartition B ⊤, ∀ j : ℕ, Infinite (Set.Iic (P.piece j)) := by
  classical
  let _ : Fintype {p : B // IsAtom p} := Fintype.ofFinite {p : B // IsAtom p}
  let e : B := Finset.univ.sup (Subtype.val : {p : B // IsAtom p} → B)
  have hfin_e : Finite (Set.Iic e) := finite_iic_finset_sup_atom Finset.univ
  have hprod : Infinite (Set.Iic e × Set.Iic eᶜ) :=
    (Equiv.infinite_iff (splitIicOrderIso e).toEquiv).mp inferInstance
  have hinf_ec : Infinite (Set.Iic eᶜ) := by
    by_contra hno; rw [not_infinite_iff_finite] at hno; exact not_finite (Set.Iic e × Set.Iic eᶜ)
  have hal : IsAtomless (Set.Iic eᶜ) := by
    rw [isAtomless_iff_isEmpty_atom]; refine ⟨fun u ↦ ?_⟩
    have hu_atom : IsAtom (u.val : B) := u.property.of_isAtom_coe_Iic
    have hu_le_e : (u.val : B) ≤ e :=
      Finset.le_sup (f := Subtype.val) (Finset.mem_univ (⟨u.val, hu_atom⟩ : {p : B // IsAtom p}))
    exact hu_atom.ne_bot (le_bot_iff.mp ((le_inf hu_le_e u.val.property).trans inf_compl_eq_bot.le))
  have _ : Infinite (Set.Iic eᶜ) := hinf_ec
  let qA : ℕ → Set.Iic eᶜ :=
    fun n ↦ (atomlessPeel (atomlessChain (A := Set.Iic eᶜ) n).val (atomlessChain n).property).1
  let q : ℕ → B := fun n ↦ (qA n : B)
  have hne : ∀ n, q n ≠ ⊥ := fun n ↦ Subtype.coe_ne_coe.mpr (atomlessPeel_spec _ _).2.1.ne'
  have hdisj : Pairwise (Disjoint on q) := by
    refine (pairwise_disjoint_on q).mpr fun {m n} hmn ↦ ?_
    have hsp_m := atomlessPeel_spec (atomlessChain (A :=
        Set.Iic eᶜ) m).val (atomlessChain m).property
    have hsp_n := atomlessPeel_spec (atomlessChain (A :=
        Set.Iic eᶜ) n).val (atomlessChain n).property
    have hdjA : Disjoint (qA m) (qA n) :=
      hsp_m.1.mono_right ((hsp_n.2.2.2 ▸ le_sup_left).trans (atomlessChain_antitone hmn))
    rw [disjoint_iff]; exact congrArg Subtype.val (disjoint_iff.mp hdjA)
  have hinf : ∀ n, Infinite (Set.Iic (q n)) := fun n ↦ by
    have _ : IsAtomless (Set.Iic (qA n)) := isAtomless_iic_of_isAtomless (qA n)
    have hpos : (⊥ : Set.Iic eᶜ) < qA n := (atomlessPeel_spec _ _).2.1
    have _ : Nontrivial (Set.Iic (qA n)) :=
      ⟨⟨⊥, ⟨qA n, le_rfl⟩, fun h ↦ hpos.ne (congrArg Subtype.val h)⟩⟩
    exact (Equiv.infinite_iff (iicOrderIsoCoe (qA n)).toEquiv).mp IsAtomless.instInfinite
  exact countablePartition_top_of_pairwise_disjoint_infinite_iic hne hdisj hinf

/-- Every infinite $\sigma$-complete Boolean algebra `B` admits a countable partition of `⊤` whose
pieces each bound infinitely many elements below them. -/
theorem exists_countablePartition_top_infinite_iic (B : Type*) [BooleanAlgebra B]
    [IsSigmaComplete B] [Infinite B] :
    ∃ P : CountablePartition B ⊤, ∀ j : ℕ, Infinite (Set.Iic (P.piece j)) := by
  by_cases hat : Infinite {p : B // IsAtom p}
  · exact exists_countablePartition_top_infinite_iic_of_infinite_atom hat
  · rw [not_infinite_iff_finite] at hat
    exact exists_countablePartition_top_infinite_iic_of_finite_atom hat

/-- **Countable grid existence theorem**: every infinite $\sigma$-complete Boolean algebra admits a
countable grid. -/
theorem exists_countableGrid (B : Type*) [BooleanAlgebra B] [IsSigmaComplete B] [Infinite B] :
    Nonempty (CountableGrid B) := by
  classical
  obtain ⟨P, hP⟩ := exists_countablePartition_top_infinite_iic B
  choose Q _ using fun j : ℕ ↦
    @exists_countablePartition_top_infinite_iic (Set.Iic (P.piece j)) _ _ (hP j)
  refine ⟨⟨P.piece, P.ne_bot', P.pairwise_disjoint', P.isLUB',
    fun j k ↦ ((Q j).piece k : B), fun j k ↦ Subtype.coe_ne_coe.mpr ((Q j).ne_bot' k), ?_, ?_⟩⟩
  · intro j k₁ k₂ hne
    change Disjoint (((Q j).piece k₁ : Set.Iic (P.piece j)) : B)
      (((Q j).piece k₂ : Set.Iic (P.piece j)) : B)
    rw [disjoint_iff]; exact congrArg Subtype.val (disjoint_iff.mp ((Q j).disjoint_piece hne))
  · intro j
    have hLUB := (Q j).isLUB'
    rw [← Set.Iic.isLUB_image_coe_iff, ← Set.range_comp] at hLUB
    exact hLUB
end GridExistence

/-! ### Positive witness (`Set ℕ`) and sharpness counterexample (`FiniteCofiniteNat`) -/

section Witnesses
/-- `Set ℕ` is a $\sigma$-complete Boolean algebra. -/
theorem isSigmaComplete_set_nat : IsSigmaComplete (Set ℕ) := inferInstance

/-- Positive domain witness: `Set ℕ` admits a `CountableGrid`. -/
theorem nonempty_countableGrid_set_nat : Nonempty (CountableGrid (Set ℕ)) :=
  exists_countableGrid (Set ℕ)

/-- The finite–cofinite Boolean algebra of `ℕ`, consisting of subsets `S : Set ℕ` that are either
finite or cofinite. -/
def FiniteCofiniteNat : Type := {S : Set ℕ // S.Finite ∨ Sᶜ.Finite}

namespace FiniteCofiniteNat
/-- `SetLike` structure identifying elements of `FiniteCofiniteNat` with subsets of `ℕ`. -/
instance instSetLike : SetLike FiniteCofiniteNat ℕ where
  coe A := A.val
  coe_injective _ _ h := Subtype.ext h

/-- Constructor for `FiniteCofiniteNat` from a subset `S : Set ℕ` and a finiteness/cofiniteness
proof. -/
def mk (S : Set ℕ) (h : S.Finite ∨ Sᶜ.Finite) : FiniteCofiniteNat := ⟨S, h⟩

/-- Every element of `FiniteCofiniteNat` is either finite or cofinite as a subset of `ℕ`. -/
theorem finite_or_compl_finite (A : FiniteCofiniteNat) :
    (A : Set ℕ).Finite ∨ (A : Set ℕ)ᶜ.Finite := A.property

/-- Extensionality for `FiniteCofiniteNat`. -/
@[ext] theorem ext {A B : FiniteCofiniteNat} (h : ∀ n : ℕ, n ∈ A ↔ n ∈ B) : A = B :=
  SetLike.ext h

/-- Subset inclusion order on `FiniteCofiniteNat`. -/
instance instLE : LE FiniteCofiniteNat where le A B := (A : Set ℕ) ⊆ B

/-- Strict subset inclusion order on `FiniteCofiniteNat`. -/
instance instLT : LT FiniteCofiniteNat where lt A B := (A : Set ℕ) ⊂ B

/-- Empty-set bottom element of `FiniteCofiniteNat`. -/
instance instBot : Bot FiniteCofiniteNat where bot := ⟨∅, Or.inl Set.finite_empty⟩

/-- Full-set top element of `FiniteCofiniteNat`. -/
instance instTop : Top FiniteCofiniteNat where top := ⟨Set.univ, Or.inr (by simp)⟩

/-- Union join on `FiniteCofiniteNat`. -/
instance instMax : Max FiniteCofiniteNat where
  max A B := ⟨(A : Set ℕ) ∪ B, by
    rcases A.property with hA | hAc
    · rcases B.property with hB | hBc
      · exact Or.inl (hA.union hB)
      · exact Or.inr (by rw [Set.compl_union]; exact hBc.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_union]; exact hAc.subset Set.inter_subset_left)⟩

/-- Intersection meet on `FiniteCofiniteNat`. -/
instance instMin : Min FiniteCofiniteNat where
  min A B := ⟨(A : Set ℕ) ∩ B, by
    rcases A.property with hA | hAc
    · exact Or.inl (hA.subset Set.inter_subset_left)
    · rcases B.property with hB | hBc
      · exact Or.inl (hB.subset Set.inter_subset_right)
      · exact Or.inr (by rw [Set.compl_inter]; exact hAc.union hBc)⟩

/-- Set-complement operation on `FiniteCofiniteNat`. -/
instance instCompl : Compl FiniteCofiniteNat where
  compl A := ⟨(A : Set ℕ)ᶜ, by rw [compl_compl]; exact A.property.symm⟩

/-- Relative difference on `FiniteCofiniteNat`. -/
instance instSDiff : SDiff FiniteCofiniteNat where sdiff A B := A ⊓ Bᶜ

/-- Heyting implication on `FiniteCofiniteNat`. -/
instance instHImp : HImp FiniteCofiniteNat where himp A B := B ⊔ Aᶜ

/-- Canonical `BooleanAlgebra` instance on `FiniteCofiniteNat`, transferred via inclusion into
`Set ℕ`. -/
instance instBooleanAlgebra : BooleanAlgebra FiniteCofiniteNat :=
  SetLike.coe_injective.booleanAlgebra SetLike.coe Iff.rfl Iff.rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl)
    (fun _ _ ↦ (Set.sdiff_eq _ _).symm) (fun _ _ ↦ (Set.himp_def).symm)

@[simp] theorem mem_mk {S : Set ℕ} {h : S.Finite ∨ Sᶜ.Finite} {n : ℕ} : n ∈ mk S h ↔ n ∈ S :=
  Iff.rfl

@[simp, norm_cast] theorem coe_mk (S : Set ℕ) (h : S.Finite ∨ Sᶜ.Finite) :
    ((mk S h : FiniteCofiniteNat) : Set ℕ) = S := rfl

@[simp, norm_cast] theorem coe_bot : ((⊥ : FiniteCofiniteNat) : Set ℕ) = ∅ := rfl

@[simp, norm_cast] theorem coe_top : ((⊤ : FiniteCofiniteNat) : Set ℕ) = Set.univ := rfl

@[simp, norm_cast] theorem coe_sup (A B : FiniteCofiniteNat) :
    ((A ⊔ B : FiniteCofiniteNat) : Set ℕ) = (A : Set ℕ) ∪ B := rfl

@[simp, norm_cast] theorem coe_inf (A B : FiniteCofiniteNat) :
    ((A ⊓ B : FiniteCofiniteNat) : Set ℕ) = (A : Set ℕ) ∩ B := rfl

@[simp, norm_cast] theorem coe_compl (A : FiniteCofiniteNat) :
    ((Aᶜ : FiniteCofiniteNat) : Set ℕ) = (A : Set ℕ)ᶜ := rfl

@[simp, norm_cast] theorem coe_sdiff (A B : FiniteCofiniteNat) :
    ((A \ B : FiniteCofiniteNat) : Set ℕ) = (A : Set ℕ) \ B := (Set.sdiff_eq _ _).symm

@[simp, norm_cast] theorem coe_himp (A B : FiniteCofiniteNat) :
    ((A ⇨ B : FiniteCofiniteNat) : Set ℕ) = (A : Set ℕ) ⇨ B := (Set.himp_def).symm

@[simp] theorem coe_le_coe {A B : FiniteCofiniteNat} : A ≤ B ↔ (A : Set ℕ) ⊆ B := Iff.rfl

/-- Singleton element `{n}` in `FiniteCofiniteNat`. -/
def singleton (n : ℕ) : FiniteCofiniteNat := ⟨{n}, Or.inl (Set.finite_singleton n)⟩

@[simp, norm_cast] theorem coe_singleton (n : ℕ) : (singleton n : Set ℕ) = {n} := rfl

@[simp] theorem mem_singleton {m n : ℕ} : m ∈ singleton n ↔ m = n := Iff.rfl

/-- The singleton map `ℕ → FiniteCofiniteNat` is injective. -/
theorem singleton_injective : Function.Injective singleton := fun _ _ h ↦
  Set.singleton_injective (congrArg SetLike.coe h)

/-- Every singleton `{n}` is an atom in `FiniteCofiniteNat`. -/
theorem isAtom_singleton (n : ℕ) : IsAtom (singleton n) := by
  refine ⟨fun h ↦ (Set.singleton_nonempty n).ne_empty (congrArg SetLike.coe h), fun B hB ↦ ?_⟩
  have hss : (B : Set ℕ) ⊂ {n} := lt_iff_le_and_ne.mpr
    ⟨coe_le_coe.mp hB.le, fun heq ↦ hB.ne (SetLike.coe_injective heq)⟩
  exact SetLike.coe_injective (Set.ssubset_singleton_iff.mp hss)

/-- `FiniteCofiniteNat` is infinite. -/
instance instInfinite : Infinite FiniteCofiniteNat :=
  Infinite.of_injective singleton singleton_injective

/-- `FiniteCofiniteNat` has infinitely many atoms. -/
theorem infinite_atom : Infinite {p : FiniteCofiniteNat // IsAtom p} :=
  Infinite.of_injective (fun n ↦ ⟨singleton n, isAtom_singleton n⟩) fun _ _ h ↦
    singleton_injective (congrArg Subtype.val h)
end FiniteCofiniteNat

/-- `FiniteCofiniteNat` is not $\sigma$-complete: the countable set of odd singletons admits no
least upper bound in `FiniteCofiniteNat`. -/
theorem not_isSigmaComplete_finiteCofiniteNat : ¬ IsSigmaComplete FiniteCofiniteNat := by
  intro hsc
  let S : Set FiniteCofiniteNat := Set.range (fun n : ℕ ↦ FiniteCofiniteNat.singleton (2 * n + 1))
  obtain ⟨A, hA⟩ := hsc.exists_isLUB_of_countable S (Set.countable_range _)
  have hodd : ∀ n : ℕ, 2 * n + 1 ∈ (A : Set ℕ) := fun n ↦
    FiniteCofiniteNat.coe_le_coe.mp (hA.1 ⟨n, rfl⟩) (Set.mem_singleton _)
  have hAinf : (A : Set ℕ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
      (fun _ _ h ↦ by simpa using h) hodd
  have hAcfin : (A : Set ℕ)ᶜ.Finite := A.finite_or_compl_finite.resolve_left hAinf
  have heven_inf : (Set.range (fun n : ℕ ↦ 2 * n)).Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ by simpa using h
  obtain ⟨m, ⟨k, rfl⟩, hmA⟩ := (heven_inf.sdiff hAcfin).nonempty
  have hkA : 2 * k ∈ (A : Set ℕ) := Set.notMem_compl_iff.mp hmA
  let B : FiniteCofiniteNat := A \ FiniteCofiniteNat.singleton (2 * k)
  have hBub : B ∈ upperBounds S := by
    rintro _ ⟨n, rfl⟩
    rw [FiniteCofiniteNat.coe_le_coe, FiniteCofiniteNat.coe_singleton, Set.singleton_subset_iff]
    exact ⟨hodd n, fun heq ↦ by
      have hne : 2 * n + 1 = 2 * k := Set.mem_singleton_iff.mp heq; omega⟩
  have hmemB : 2 * k ∈ (B : Set ℕ) := FiniteCofiniteNat.coe_le_coe.mp (hA.2 hBub) hkA
  exact hmemB.2 (Set.mem_singleton _)

/-- Even though `FiniteCofiniteNat` is not $\sigma$-complete, `⊤` still admits a countable
partition into singleton atoms (whose lower intervals are finite). -/
theorem nonempty_countablePartition_top_finiteCofiniteNat :
    Nonempty (CountablePartition FiniteCofiniteNat ⊤) := by
  refine ⟨⟨FiniteCofiniteNat.singleton, fun n ↦ (FiniteCofiniteNat.isAtom_singleton n).ne_bot,
    fun m n hmn ↦ ?_, ⟨fun x _ ↦ OrderTop.le_top x, fun B hB ↦ ?_⟩⟩⟩
  · rw [Function.onFun, disjoint_iff]; exact SetLike.coe_injective (by simp [hmn])
  · rw [FiniteCofiniteNat.coe_le_coe, FiniteCofiniteNat.coe_top, Set.univ_subset_iff]
    exact Set.eq_univ_iff_forall.mpr fun n ↦
      FiniteCofiniteNat.coe_le_coe.mp (hB (Set.mem_range_self n)) (Set.mem_singleton n)

/-- Sharpness witness for `exists_countableGrid`: `FiniteCofiniteNat` is an infinite Boolean algebra
with infinitely many atoms, yet admits no countable grid. -/
theorem isEmpty_countableGrid_finiteCofiniteNat : IsEmpty (CountableGrid FiniteCofiniteNat) := by
  refine ⟨fun G ↦ ?_⟩
  have hrow_inf : ∀ j : ℕ, (G.row j : Set ℕ).Infinite := by
    intro j hfin
    have hne : ∀ k : ℕ, (G.cell j k : Set ℕ).Nonempty := fun k ↦
      Set.ne_empty_iff_nonempty.mp (fun h ↦ G.cell_ne_bot' j k (SetLike.coe_injective h))
    choose f hf using hne
    have hf_mem : ∀ k : ℕ, f k ∈ (G.row j : Set ℕ) := fun k ↦
      FiniteCofiniteNat.coe_le_coe.mp (G.cell_le_row j k) (hf k)
    have hf_inj : Function.Injective (fun k ↦ (⟨f k, hf_mem k⟩ : (G.row j : Set ℕ))) := by
      intro k₁ k₂ heq; by_contra hkne
      have hdisj : (G.cell j k₁ : Set ℕ) ∩ (G.cell j k₂ : Set ℕ) = ∅ :=
        congrArg SetLike.coe (disjoint_iff.mp (G.cell_pairwise_disjoint' j hkne))
      have hfeq : f k₁ = f k₂ := congrArg Subtype.val heq
      have hmem : f k₁ ∈ (G.cell j k₁ : Set ℕ) ∩ (G.cell j k₂ : Set ℕ) := ⟨hf k₁, hfeq ▸ hf k₂⟩
      rw [hdisj] at hmem; exact hmem
    have _ : Finite (G.row j : Set ℕ) := hfin
    have _ : Finite ℕ := Finite.of_injective _ hf_inj
    exact not_finite ℕ
  have h0c : (G.row 0 : Set ℕ)ᶜ.Finite := (G.row 0).finite_or_compl_finite.resolve_left (hrow_inf 0)
  have h1c : (G.row 1 : Set ℕ)ᶜ.Finite := (G.row 1).finite_or_compl_finite.resolve_left (hrow_inf 1)
  have hdisj01 : (G.row 0 : Set ℕ) ∩ (G.row 1 : Set ℕ) = ∅ :=
    congrArg SetLike.coe (disjoint_iff.mp (G.disjoint_row (by decide : (0 : ℕ) ≠ 1)))
  have huniv_fin : (Set.univ : Set ℕ).Finite := by
    rw [← Set.compl_empty, ← hdisj01, Set.compl_inter]; exact h0c.union h1c
  exact Set.infinite_univ huniv_fin
end Witnesses

end BooleanAlgebra

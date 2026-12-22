module

public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples

/-!
# Combinatorial Club Reduction for Jensen's Square Principle $\Box_\kappa$

This module provides the pure ordinal-combinatorial reduction for Pillar **C8b**
(`Cardinal.HasSquare κ` under $V = L$):

1. **Order-type and enumeration API** (`Ordinal.setOrdType`, `Ordinal.setEnum`) for bounded sets
   of ordinals `S ⊆ Set.Iio α`, establishing strict monotonicity, surjectivity onto `S`,
   initial-segment restriction, and club/limit-point transfer under `setEnum`.
2. **Global-to-local reduction (`Cardinal.hasSquare_of_exists_small_coherent_clubs`)**: reduces
   `Cardinal.HasSquare κ` (`otp(C α) ≤ κ`) to constructing coherent clubs `D α ⊆ α` with only
   `otp(D α) < α` for limit ordinals `α ∈ (κ, κ⁺)`, via well-founded recursion on `α` composing
   `setEnum (D α ∩ (κ, α))` with `C (setOrdType (D α ∩ (κ, α)))`.
3. **Reduction to singular limits of limit ordinals
   (`Cardinal.hasSquare_of_limit_of_limits`)**: disposes of non-limits-of-limit-ordinals
   `α = ω * (ξ + 1)` using cofinal `ω`-sequences with no limit points below `α`.
-/

@[expose] public section

open Order

universe u

namespace Ordinal

/-- Order type of a bounded set `S : Set Ordinal.{u}` lowered back to `Ordinal.{u}` (returns `0`
if `S` is unbounded in `Ordinal.{u}`). -/
noncomputable def setOrdType (S : Set Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if h : ∃ θ : Ordinal.{u}, Ordinal.lift.{u + 1} θ = Ordinal.type (· < · : S → S → Prop)
    then Classical.choose h else 0

/-- Strictly increasing enumeration of a set `S : Set Ordinal.{u}` indexed by ordinals
`i < setOrdType S` (returns `0` outside the domain). -/
noncomputable def setEnum (S : Set Ordinal.{u}) (i : Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if hi : Ordinal.lift.{u + 1} i < Ordinal.type (· < · : S → S → Prop)
    then (Ordinal.enum (· < · : S → S → Prop) ⟨Ordinal.lift.{u + 1} i, hi⟩).val else 0

private lemma type_lt_eq_of_eq {A B : Set Ordinal.{u}} (h : A = B) :
    Ordinal.type (· < · : A → A → Prop) = Ordinal.type (· < · : B → B → Prop) := by
  subst h; rfl

/-- Every bounded subset `S ⊆ Set.Iio α` has order type at most `Ordinal.lift.{u + 1} α`. -/
theorem type_lt_le_lift_of_subset_Iio {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) :
    Ordinal.type (· < · : S → S → Prop) ≤ Ordinal.lift.{u + 1} α := by
  have hEmb : (· < · : S → S → Prop) ↪r (· < · : Set.Iio α → Set.Iio α → Prop) :=
    ⟨⟨fun x ↦ ⟨x.val, hS x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg
        (fun z : Set.Iio α ↦ z.val) h)⟩,
      Iff.rfl⟩
  have hle : Ordinal.type (· < · : S → S → Prop) ≤
      Ordinal.type (· < · : Set.Iio α → Set.Iio α → Prop) :=
    Ordinal.type_le_iff'.mpr ⟨hEmb⟩
  have hIio : Ordinal.type (· < · : Set.Iio α → Set.Iio α → Prop) = Ordinal.lift.{u + 1} α := by
    rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
  exact hIio ▸ hle

/-- For any bounded subset `S ⊆ Set.Iio α`, `Ordinal.lift.{u + 1} (setOrdType S)` equals the
actual order type `Ordinal.type (· < · : S → S → Prop)`. -/
theorem lift_setOrdType_of_subset_Iio {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) :
    Ordinal.lift.{u + 1} (setOrdType S) = Ordinal.type (· < · : S → S → Prop) := by
  have hex : ∃ θ : Ordinal.{u}, Ordinal.lift.{u + 1} θ = Ordinal.type (· < · : S → S → Prop) :=
    let ⟨θ, _, hθ⟩ := Ordinal.le_lift_iff.mp (type_lt_le_lift_of_subset_Iio hS)
    ⟨θ, hθ⟩
  simp only [setOrdType, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

@[simp]
theorem setOrdType_empty : setOrdType (∅ : Set Ordinal.{u}) = 0 := by
  apply Ordinal.lift_inj.{u + 1}.mp
  rw [lift_setOrdType_of_subset_Iio (α := 0) (Set.empty_subset _), Ordinal.lift_zero]
  exact type_of_isEmpty (· < · : (∅ : Set Ordinal.{u}) → _ → Prop)

theorem setOrdType_le_of_subset_Iio {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) : setOrdType S ≤ α := by
  apply Ordinal.lift_le.{u + 1}.mp
  rw [lift_setOrdType_of_subset_Iio hS]
  exact type_lt_le_lift_of_subset_Iio hS

theorem setOrdType_lt_iff_of_subset_Iio {S : Set Ordinal.{u}} {α β : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) :
    setOrdType S < β ↔ Ordinal.type (· < · : S → S → Prop) < Ordinal.lift.{u + 1} β := by
  rw [← lift_setOrdType_of_subset_Iio hS, Ordinal.lift_lt]

theorem setOrdType_le_iff_of_subset_Iio {S : Set Ordinal.{u}} {α β : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) :
    setOrdType S ≤ β ↔ Ordinal.type (· < · : S → S → Prop) ≤ Ordinal.lift.{u + 1} β := by
  rw [← lift_setOrdType_of_subset_Iio hS, Ordinal.lift_le]

theorem setEnum_mem {S : Set Ordinal.{u}} {α : Ordinal.{u}} (hS : S ⊆ Set.Iio α)
    {i : Ordinal.{u}} (hi : i < setOrdType S) : setEnum S i ∈ S := by
  have hli : Ordinal.lift.{u + 1} i < Ordinal.type (· < · : S → S → Prop) :=
    (lift_setOrdType_of_subset_Iio hS) ▸ Ordinal.lift_lt.mpr hi
  simp only [setEnum, hli, ↓reduceDIte]
  exact (Ordinal.enum (· < · : S → S → Prop) ⟨Ordinal.lift.{u + 1} i, hli⟩).property

theorem setEnum_strictMono {S : Set Ordinal.{u}} {α : Ordinal.{u}} (hS : S ⊆ Set.Iio α)
    {i j : Ordinal.{u}} (hij : i < j) (hj : j < setOrdType S) :
    setEnum S i < setEnum S j := by
  have hli : Ordinal.lift.{u + 1} i < Ordinal.type (· < · : S → S → Prop) :=
    (lift_setOrdType_of_subset_Iio hS) ▸ Ordinal.lift_lt.mpr (lt_trans hij hj)
  have hlj : Ordinal.lift.{u + 1} j < Ordinal.type (· < · : S → S → Prop) :=
    (lift_setOrdType_of_subset_Iio hS) ▸ Ordinal.lift_lt.mpr hj
  simp only [setEnum, hli, hlj, ↓reduceDIte]
  exact (Ordinal.enum_lt_enum (r := (· < · : S → S → Prop))).mpr (Ordinal.lift_lt.mpr hij)

theorem setEnum_lt_iff {S : Set Ordinal.{u}} {α : Ordinal.{u}} (hS : S ⊆ Set.Iio α)
    {i j : Ordinal.{u}} (hi : i < setOrdType S) (hj : j < setOrdType S) :
    setEnum S i < setEnum S j ↔ i < j := by
  constructor
  · intro h
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hji
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (setEnum_strictMono hS hji hi)).elim
  · exact fun hij ↦ setEnum_strictMono hS hij hj

theorem setEnum_inj {S : Set Ordinal.{u}} {α : Ordinal.{u}} (hS : S ⊆ Set.Iio α)
    {i j : Ordinal.{u}} (hi : i < setOrdType S) (hj : j < setOrdType S)
    (heq : setEnum S i = setEnum S j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (ne_of_lt (setEnum_strictMono hS h hj)) heq
  · exact (ne_of_gt (setEnum_strictMono hS h hi)) heq

theorem mem_iff_exists_setEnum {S : Set Ordinal.{u}} {α : Ordinal.{u}} (hS : S ⊆ Set.Iio α)
    {x : Ordinal.{u}} :
    x ∈ S ↔ ∃ i < setOrdType S, setEnum S i = x := by
  constructor
  · intro hx
    have ht : Ordinal.typein (· < · : S → S → Prop) ⟨x, hx⟩ <
        Ordinal.lift.{u + 1} (setOrdType S) := by
      rw [lift_setOrdType_of_subset_Iio hS]
      exact Ordinal.typein_lt_type _ _
    obtain ⟨i, hi, hli⟩ := Ordinal.lt_lift_iff.mp ht
    refine ⟨i, hi, ?_⟩
    have hli' : Ordinal.lift.{u + 1} i < Ordinal.type (· < · : S → S → Prop) := by
      rw [← lift_setOrdType_of_subset_Iio hS]; exact Ordinal.lift_lt.mpr hi
    simp only [setEnum, hli', ↓reduceDIte]
    have hsub : (⟨Ordinal.lift.{u + 1} i, hli'⟩ : Set.Iio (Ordinal.type (· < · : S → S → Prop))) =
        ⟨Ordinal.typein (· < · : S → S → Prop) ⟨x, hx⟩, Ordinal.typein_lt_type _ _⟩ :=
      Subtype.ext hli
    rw [hsub, Ordinal.enum_typein]
  · rintro ⟨i, hi, rfl⟩
    exact setEnum_mem hS hi

theorem le_setEnum {S : Set Ordinal.{u}} {α : Ordinal.{u}} (hS : S ⊆ Set.Iio α)
    {i : Ordinal.{u}} (hi : i < setOrdType S) : i ≤ setEnum S i := by
  refine wellFounded_lt.induction i (C := fun i ↦ i < setOrdType S → i ≤ setEnum S i)
    (fun i ih hi ↦ ?_) hi
  by_contra hlt
  have h1 : setEnum S i < i := not_le.mp hlt
  have h2 := ih (setEnum S i) h1 (lt_trans h1 hi)
  exact (lt_irrefl _ (lt_of_lt_of_le (setEnum_strictMono hS h1 hi) h2)).elim

/-- If `S ⊆ Set.Iio α` is unbounded in a limit ordinal `α`, then `setOrdType S` is a limit
ordinal. -/
theorem isSuccLimit_setOrdType {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hα : IsSuccLimit α) (hS : S ⊆ Set.Iio α) (hunb : ∀ ξ < α, ∃ η ∈ S, ξ ≤ η) :
    IsSuccLimit (setOrdType S) := by
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨?_, Order.isSuccPrelimit_iff_succ_lt.mpr fun i hi ↦ ?_⟩
  · intro h0
    obtain ⟨η, hηS, _⟩ := hunb 0 hα.pos
    obtain ⟨i, hi, _⟩ := (mem_iff_exists_setEnum hS).mp hηS
    rw [h0] at hi
    exact (not_lt_of_ge zero_le hi).elim
  · have hmem : setEnum S i ∈ S := setEnum_mem hS hi
    have hltα : setEnum S i < α := hS hmem
    obtain ⟨η, hηS, hle⟩ := hunb (setEnum S i + 1) (hα.add_one_lt hltα)
    obtain ⟨j, hj, rfl⟩ := (mem_iff_exists_setEnum hS).mp hηS
    have hij : i < j := (setEnum_lt_iff hS hi hj).mp (lt_of_lt_of_le (lt_add_one _) hle)
    exact lt_of_le_of_lt (Order.succ_le_of_lt hij) hj

/-- Initial-segment restriction of `setOrdType` and `setEnum` at an element `β = setEnum S k`. -/
theorem setOrdType_inter_Iio_setEnum {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) {k : Ordinal.{u}} (hk : k < setOrdType S) :
    setOrdType (S ∩ Set.Iio (setEnum S k)) = k ∧
      ∀ i < k, setEnum (S ∩ Set.Iio (setEnum S k)) i = setEnum S i := by
  let T : Set Ordinal.{u} := S ∩ Set.Iio (setEnum S k)
  have hT : T ⊆ Set.Iio α := fun _ hx ↦ hS hx.1
  let f : Set.Iio k → T := fun o ↦
    ⟨setEnum S o.val, setEnum_mem hS (lt_trans o.property hk), setEnum_strictMono hS o.property hk⟩
  have hfRel : ∀ o₁ o₂ : Set.Iio k, f o₁ < f o₂ ↔ o₁ < o₂ := fun o₁ o₂ ↦
    setEnum_lt_iff hS (lt_trans o₁.property hk) (lt_trans o₂.property hk)
  have hfInj : Function.Injective f := fun o₁ o₂ h ↦
    Subtype.ext (setEnum_inj hS (lt_trans o₁.property hk) (lt_trans o₂.property hk)
      (congrArg (fun z : T ↦ z.val) h))
  have hfSurj : Function.Surjective f := by
    rintro ⟨x, hxS, hxk⟩
    obtain ⟨i, hi, rfl⟩ := (mem_iff_exists_setEnum hS).mp hxS
    have hik : i < k := (setEnum_lt_iff hS hi hk).mp hxk
    exact ⟨⟨i, hik⟩, rfl⟩
  let hIso : (· < · : Set.Iio k → Set.Iio k → Prop) ≃r (· < · : T → T → Prop) :=
    RelIso.ofSurjective ⟨⟨f, hfInj⟩, hfRel _ _⟩ hfSurj
  have hTypeIio : Ordinal.type (· < · : Set.Iio k → Set.Iio k → Prop) = Ordinal.lift.{u + 1} k := by
    rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
  have hTypeT : Ordinal.type (· < · : T → T → Prop) = Ordinal.lift.{u + 1} k := by
    have h1 : Ordinal.type (· < · : T → T → Prop) =
        Ordinal.type (· < · : Set.Iio k → Set.Iio k → Prop) := Quotient.sound ⟨hIso.symm⟩
    exact h1.trans hTypeIio
  have hOrdT : setOrdType T = k := by
    apply Ordinal.lift_inj.{u + 1}.mp
    rw [lift_setOrdType_of_subset_Iio hT, hTypeT]
  refine ⟨hOrdT, fun i hik ↦ ?_⟩
  have hliT : Ordinal.lift.{u + 1} i < Ordinal.type (· < · : T → T → Prop) := by
    rw [hTypeT]; exact Ordinal.lift_lt.mpr hik
  have hliI : Ordinal.lift.{u + 1} i < Ordinal.type (· < · : Set.Iio k → Set.Iio k → Prop) := by
    rw [hTypeIio]; exact Ordinal.lift_lt.mpr hik
  have hEqEnum := Ordinal.relIso_enum' hIso (Ordinal.lift.{u + 1} i) hliI hliT
  have hIioEnum : (Ordinal.enum (· < · : Set.Iio k → Set.Iio k → Prop)
      ⟨Ordinal.lift.{u + 1} i, hliI⟩).val = i := by
    have hti : Ordinal.typein (· < · : Set.Iio k → Set.Iio k → Prop) ⟨i, hik⟩ =
        Ordinal.lift.{u + 1} i := by
      change Ordinal.type (· < · : Set.Iio (⟨i, hik⟩ : Set.Iio k) → _ → Prop) =
        Ordinal.lift.{u + 1} i
      let he : (· < · : Set.Iio (⟨i, hik⟩ : Set.Iio k) → _ → Prop) ≃r
          (· < · : Set.Iio i → Set.Iio i → Prop) :=
        ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun x ↦ ⟨⟨x.val, lt_trans x.property hik⟩, x.property⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      have hq : Ordinal.type (· < · : Set.Iio (⟨i, hik⟩ : Set.Iio k) → _ → Prop) =
          Ordinal.type (· < · : Set.Iio i → Set.Iio i → Prop) := Quotient.sound ⟨he⟩
      rw [hq, Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
    have h2 := Ordinal.enum_typein (· < · : Set.Iio k → Set.Iio k → Prop) ⟨i, hik⟩
    have hsub : (⟨Ordinal.lift.{u + 1} i, hliI⟩ :
          Set.Iio (Ordinal.type (· < · : Set.Iio k → Set.Iio k → Prop))) =
        ⟨Ordinal.typein (· < · : Set.Iio k → Set.Iio k → Prop) ⟨i, hik⟩,
          Ordinal.typein_lt_type _ _⟩ := Subtype.ext hti.symm
    rw [hsub, h2]
  have hL : setEnum T i =
      (Ordinal.enum (· < · : T → T → Prop) ⟨Ordinal.lift.{u + 1} i, hliT⟩).val := by
    unfold setEnum
    split_ifs with h'
    · rfl
    · exact (h' hliT).elim
  change setEnum T i = setEnum S i
  rw [hL, ← hEqEnum]
  change setEnum S (Ordinal.enum (· < · : Set.Iio k → Set.Iio k → Prop)
    ⟨Ordinal.lift.{u + 1} i, hliI⟩).val = setEnum S i
  rw [hIioEnum]

/-- Continuity of `setEnum` at limit indices when `S` is closed in `α`: `setEnum S k` is a limit
point of `S` for every limit `k < setOrdType S`, and equals the supremum of earlier values. -/
theorem isLimitPoint_setEnum_of_closed {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) (hclosed : ∀ β < α, IsLimitPoint S β → β ∈ S)
    {k : Ordinal.{u}} (hk : k < setOrdType S) (hkLim : IsSuccLimit k) :
    IsLimitPoint S (setEnum S k) := by
  have hkS : setEnum S k ∈ S := setEnum_mem hS hk
  let s : Ordinal.{u} := sSup (setEnum S '' Set.Iio k)
  have hBdd : BddAbove (setEnum S '' Set.Iio k) :=
    ⟨setEnum S k, by rintro _ ⟨i, hi, rfl⟩; exact (setEnum_strictMono hS hi hk).le⟩
  have hsLe : s ≤ setEnum S k := csSup_le ⟨setEnum S 0, 0, hkLim.pos, rfl⟩
    (by rintro _ ⟨i, hi, rfl⟩; exact (setEnum_strictMono hS hi hk).le)
  have h01k : (0 : Ordinal.{u}) + 1 < k := hkLim.add_one_lt hkLim.pos
  have hsLim : IsLimitPoint S s := by
    have hlt01 : setEnum S 0 < setEnum S (0 + 1) :=
      setEnum_strictMono hS (lt_add_one 0) (lt_trans h01k hk)
    have hsPos : 0 < s := lt_of_le_of_lt zero_le
      (lt_of_lt_of_le hlt01 (le_csSup hBdd ⟨0 + 1, h01k, rfl⟩))
    refine ⟨hsPos, fun ξ hξ ↦ ?_⟩
    have hex : ∃ i < k, ξ < setEnum S i := by
      by_contra hall
      push Not at hall
      have hle : s ≤ ξ := csSup_le ⟨setEnum S 0, 0, hkLim.pos, rfl⟩
        (by rintro _ ⟨i, hi, rfl⟩; exact hall i hi)
      exact (not_lt_of_ge hle hξ).elim
    obtain ⟨i, hik, hξi⟩ := hex
    have hi1 : i + 1 < k := hkLim.add_one_lt hik
    have hlt1 : setEnum S i < setEnum S (i + 1) :=
      setEnum_strictMono hS (lt_add_one i) (lt_trans hi1 hk)
    exact ⟨setEnum S i, setEnum_mem hS (lt_trans hik hk), hξi,
      lt_of_lt_of_le hlt1 (le_csSup hBdd ⟨i + 1, hi1, rfl⟩)⟩
  have hsS : s ∈ S := hclosed s (lt_of_le_of_lt hsLe (hS hkS)) hsLim
  obtain ⟨j, hj, hjEq⟩ := (mem_iff_exists_setEnum hS).mp hsS
  have hkj : k ≤ j := by
    by_contra hjk
    have hlt : j < k := not_le.mp hjk
    have hj1 : j + 1 < k := hkLim.add_one_lt hlt
    have h1 : setEnum S j < setEnum S (j + 1) :=
      setEnum_strictMono hS (lt_add_one j) (lt_trans hj1 hk)
    have h2 : setEnum S (j + 1) ≤ s := le_csSup hBdd ⟨j + 1, hj1, rfl⟩
    exact (lt_irrefl _ (lt_of_lt_of_le h1 (hjEq ▸ h2))).elim
  have hjk : j ≤ k := by
    by_contra hlt
    have h1 : setEnum S k < setEnum S j := setEnum_strictMono hS (not_le.mp hlt) hj
    exact (not_lt_of_ge hsLe (hjEq ▸ h1)).elim
  have hEq : s = setEnum S k := hjEq.symm.trans (congrArg (setEnum S) (le_antisymm hjk hkj))
  exact hEq ▸ hsLim

/-- Pulling back a limit point of `setEnum S '' A` through `setEnum S` yields a limit point of
`A`. -/
theorem isLimitPoint_preimage_setEnum {S A : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α)
    (hA : A ⊆ Set.Iio (setOrdType S)) {k : Ordinal.{u}} (hk : k < setOrdType S)
    (hLim : IsLimitPoint (setEnum S '' A) (setEnum S k)) :
    IsLimitPoint A k := by
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    obtain ⟨η, ⟨i, hiA, rfl⟩, _, hηlt⟩ := hLim.2 0 hLim.1
    have hlt : i < k := (setEnum_lt_iff hS (hA hiA) hk).mp hηlt
    rw [hk0] at hlt
    exact not_lt_of_ge zero_le hlt
  refine ⟨hkpos, fun ξ hξk ↦ ?_⟩
  have hξlt : setEnum S ξ < setEnum S k := setEnum_strictMono hS hξk hk
  obtain ⟨η, ⟨i, hiA, rfl⟩, hξi, hik⟩ := hLim.2 (setEnum S ξ) hξlt
  exact ⟨i, hiA, (setEnum_lt_iff hS (lt_trans hξk hk) (hA hiA)).mp hξi,
    (setEnum_lt_iff hS (hA hiA) hk).mp hik⟩

/-- Order type of the image of `A ⊆ Set.Iio (setOrdType S)` under `setEnum S` equals the order
type of `A`. -/
theorem type_image_setEnum {S A : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) (hA : A ⊆ Set.Iio (setOrdType S)) :
    Ordinal.type (· < · : ↥(setEnum S '' A) → ↥(setEnum S '' A) → Prop) =
      Ordinal.type (· < · : A → A → Prop) := by
  let f : A → ↥(setEnum S '' A) := fun i ↦ ⟨setEnum S i.val, i.val, i.property, rfl⟩
  have hfRel : ∀ i j : A, f i < f j ↔ i < j := fun i j ↦
    setEnum_lt_iff hS (hA i.property) (hA j.property)
  have hfSurj : Function.Surjective f := by
    rintro ⟨_, i, hiA, rfl⟩; exact ⟨⟨i, hiA⟩, rfl⟩
  let iso : (· < · : A → A → Prop) ≃r (· < · : ↥(setEnum S '' A) → ↥(setEnum S '' A) → Prop) :=
    RelIso.ofSurjective ⟨⟨f, fun i j h ↦ Subtype.ext (setEnum_inj hS (hA i.property) (hA j.property)
      (congrArg (fun z : ↥(setEnum S '' A) ↦ z.val) h))⟩, hfRel _ _⟩ hfSurj
  exact Quotient.sound ⟨iso.symm⟩

end Ordinal

namespace Cardinal

open Ordinal

/-- **Global-to-local combinatorial reduction for $\Box_\kappa$**: to establish
`Cardinal.HasSquare κ` (`otp(C α) ≤ κ`), it suffices to construct for each limit ordinal
`α ∈ (κ.ord, (Order.succ κ).ord)` a club `D α ⊆ Set.Iio α` of order type strictly less than `α`
that coheres at every limit point `β ∈ (κ.ord, α)`. -/
theorem hasSquare_of_exists_small_coherent_clubs {κ : Cardinal.{u}}
    (D : Ordinal.{u} → Set Ordinal.{u})
    (hDsub : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α → D α ⊆ Set.Iio α)
    (hDunb : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      ∀ ξ < α, ∃ η ∈ D α, ξ ≤ η)
    (hDcl : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      ∀ β < α, IsLimitPoint (D α) β → β ∈ D α)
    (hDotp : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      Ordinal.type (· < · : D α → D α → Prop) < Ordinal.lift.{u + 1} α)
    (hDcoh : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      ∀ β < α, κ.ord < β → IsLimitPoint (D α) β → D β = D α ∩ Set.Iio β) :
    HasSquare κ := by
  classical
  -- Step A: restrict D α to (κ.ord, α), preserving all properties plus D' α ⊆ (κ.ord, α).
  let D' : Ordinal.{u} → Set Ordinal.{u} := fun α ↦ D α ∩ Set.Ioi κ.ord
  have hD'sub : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α → D' α ⊆ Set.Iio α :=
    fun α h1 h2 h3 _ hx ↦ hDsub α h1 h2 h3 hx.1
  have hD'gt : ∀ α, ∀ η ∈ D' α, κ.ord < η := fun _ _ hx ↦ hx.2
  have hD'unb : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      ∀ ξ < α, ∃ η ∈ D' α, ξ ≤ η := by
    intro α h1 h2 h3 ξ hξ
    let ζ : Ordinal.{u} := max ξ (κ.ord + 1)
    have hζlt : ζ < α := max_lt hξ (h3.add_one_lt h1)
    obtain ⟨η, hηD, hζη⟩ := hDunb α h1 h2 h3 ζ hζlt
    exact ⟨η, ⟨hηD, lt_of_lt_of_le (lt_add_one κ.ord) (le_trans (le_max_right _ _) hζη)⟩,
      le_trans (le_max_left _ _) hζη⟩
  have hD'cl : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      ∀ β < α, IsLimitPoint (D' α) β → β ∈ D' α := by
    intro α h1 h2 h3 β hβα hLim
    have hLimD : IsLimitPoint (D α) β :=
      ⟨hLim.1, fun ξ hξ ↦ let ⟨η, hη, h1', h2'⟩ := hLim.2 ξ hξ; ⟨η, hη.1, h1', h2'⟩⟩
    obtain ⟨η, hη, _, hηβ⟩ := hLim.2 0 hLim.1
    exact ⟨hDcl α h1 h2 h3 β hβα hLimD, lt_trans hη.2 hηβ⟩
  have hD'otp : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      setOrdType (D' α) < α := by
    intro α h1 h2 h3
    rw [setOrdType_lt_iff_of_subset_Iio (hD'sub α h1 h2 h3)]
    have hEmb : (· < · : D' α → D' α → Prop) ↪r (· < · : D α → D α → Prop) :=
      ⟨⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ h ↦ Subtype.ext (congrArg
          (fun z : D α ↦ z.val) h)⟩, Iff.rfl⟩
    exact lt_of_le_of_lt (Ordinal.type_le_iff'.mpr ⟨hEmb⟩) (hDotp α h1 h2 h3)
  have hD'coh : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      ∀ β < α, IsLimitPoint (D' α) β → D' β = D' α ∩ Set.Iio β := by
    intro α h1 h2 h3 β hβα hLim
    obtain ⟨η, hη, _, hηβ⟩ := hLim.2 0 hLim.1
    have hκβ : κ.ord < β := lt_trans hη.2 hηβ
    have hLimD : IsLimitPoint (D α) β :=
      ⟨hLim.1, fun ξ hξ ↦ let ⟨ζ, hζ, h1', h2'⟩ := hLim.2 ξ hξ; ⟨ζ, hζ.1, h1', h2'⟩⟩
    have hEq := hDcoh α h1 h2 h3 β hβα hκβ hLimD
    ext x
    simp only [D', Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, hEq]
    tauto
  -- Step B: define C α by well-founded recursion on α.
  let C : Ordinal.{u} → Set Ordinal.{u} :=
    wellFounded_lt.fix fun α rec ↦
      if h : κ.ord < α ∧ α < (Order.succ κ).ord ∧ IsSuccLimit α then
        let θ := setOrdType (D' α)
        if hθ : κ.ord < θ then
          setEnum (D' α) '' rec θ (hD'otp α h.1 h.2.1 h.2.2)
        else
          D' α
      else ∅
  have hCeq : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      C α = if κ.ord < setOrdType (D' α) then
        setEnum (D' α) '' C (setOrdType (D' α)) else D' α := by
    intro α h1 h2 h3
    change wellFounded_lt.fix _ α = _
    rw [WellFounded.fix_eq]
    simp only [h1, h2, h3, and_self, ↓reduceDIte]
    by_cases hθ : κ.ord < setOrdType (D' α) <;> simp only [hθ, ↓reduceDIte, ↓reduceIte]
    rfl
  -- Step C: prove all 5 properties plus C α ⊆ Set.Ioi κ.ord by strong induction on α.
  have hMain : ∀ α : Ordinal.{u}, κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
      C α ⊆ Set.Iio α ∧
      (∀ η ∈ C α, κ.ord < η) ∧
      (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
      (∀ β < α, IsLimitPoint (C α) β → β ∈ C α) ∧
      Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
      ∀ β < α, IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β := by
    intro α
    refine wellFounded_lt.induction α
      (C := fun α ↦ κ.ord < α → α < (Order.succ κ).ord → IsSuccLimit α →
        C α ⊆ Set.Iio α ∧
        (∀ η ∈ C α, κ.ord < η) ∧
        (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
        (∀ β < α, IsLimitPoint (C α) β → β ∈ C α) ∧
        Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < α, IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β) fun α ih h1 h2 h3 ↦ ?_
    have hsub := hD'sub α h1 h2 h3
    have hunb := hD'unb α h1 h2 h3
    have hcl := hD'cl α h1 h2 h3
    have hotp := hD'otp α h1 h2 h3
    have hcoh := hD'coh α h1 h2 h3
    by_cases hθ : κ.ord < setOrdType (D' α)
    · -- Branch 2: κ.ord < θ := setOrdType (D' α) < α.
      let θ : Ordinal.{u} := setOrdType (D' α)
      have hCα : C α = setEnum (D' α) '' C θ := by
        rw [hCeq α h1 h2 h3]; simp only [hθ, ↓reduceIte, θ]
      have hθLim : IsSuccLimit θ := isSuccLimit_setOrdType h3 hsub hunb
      obtain ⟨hCθsub, hCθgt, hCθunb, hCθcl, hCθotp, hCθcoh⟩ :=
        ih θ hotp hθ (lt_trans hotp h2) hθLim
      have hImgSubD' : setEnum (D' α) '' C θ ⊆ D' α := by
        rintro _ ⟨i, hiC, rfl⟩
        exact setEnum_mem hsub (hCθsub hiC)
      refine ⟨hCα ▸ fun x hx ↦ hsub (hImgSubD' hx),
        hCα ▸ fun η hη ↦ hD'gt α η (hImgSubD' hη), ?_, ?_, ?_, ?_⟩
      · -- Unbounded in α.
        intro ξ hξ
        rw [hCα]
        obtain ⟨η, hηD', hξη⟩ := hunb ξ hξ
        obtain ⟨i, hiθ, rfl⟩ := (mem_iff_exists_setEnum hsub).mp hηD'
        obtain ⟨j, hjC, hij⟩ := hCθunb i hiθ
        have hjθ : j < θ := hCθsub hjC
        have hle : setEnum (D' α) i ≤ setEnum (D' α) j := by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact (setEnum_strictMono hsub hlt hjθ).le
        exact ⟨setEnum (D' α) j, ⟨j, hjC, rfl⟩, le_trans hξη hle⟩
      · -- Closed in α.
        intro β hβα hLim
        rw [hCα] at hLim ⊢
        have hLimD' : IsLimitPoint (D' α) β :=
          ⟨hLim.1, fun ξ hξ ↦ let ⟨η, hη, h1', h2'⟩ := hLim.2 ξ hξ; ⟨η, hImgSubD' hη, h1', h2'⟩⟩
        have hβD' : β ∈ D' α := hcl β hβα hLimD'
        obtain ⟨k, hkθ, hkEq⟩ := (mem_iff_exists_setEnum hsub).mp hβD'
        have hkLim : IsLimitPoint (C θ) k :=
          isLimitPoint_preimage_setEnum hsub hCθsub hkθ (hkEq.symm ▸ hLim)
        exact ⟨k, hCθcl k hkθ hkLim, hkEq⟩
      · -- Order type ≤ κ.ord.
        rw [type_lt_eq_of_eq hCα, type_image_setEnum hsub hCθsub]
        exact hCθotp
      · -- Coherence at every limit point β < α of C α.
        intro β hβα hLim
        rw [hCα] at hLim ⊢
        have hLimD' : IsLimitPoint (D' α) β :=
          ⟨hLim.1, fun ξ hξ ↦ let ⟨η, hη, h1', h2'⟩ := hLim.2 ξ hξ; ⟨η, hImgSubD' hη, h1', h2'⟩⟩
        have hβD' : β ∈ D' α := hcl β hβα hLimD'
        obtain ⟨k, hkθ, hkEq⟩ := (mem_iff_exists_setEnum hsub).mp hβD'
        have hkLim : IsLimitPoint (C θ) k :=
          isLimitPoint_preimage_setEnum hsub hCθsub hkθ (hkEq.symm ▸ hLim)
        obtain ⟨i₀, hi₀C, _, hi₀k⟩ := hkLim.2 0 hkLim.1
        have hκk : κ.ord < k := lt_trans (hCθgt i₀ hi₀C) hi₀k
        have hκβ : κ.ord < β := hD'gt α β hβD'
        have hD'β : D' β = D' α ∩ Set.Iio β := hcoh β hβα hLimD'
        obtain ⟨hOrdβ, hEnumβ⟩ := setOrdType_inter_Iio_setEnum hsub hkθ
        rw [hkEq, ← hD'β] at hOrdβ hEnumβ
        rw [hCeq β hκβ (lt_trans hβα h2) hLim.isSuccLimit, hOrdβ]
        simp only [hκk, ↓reduceIte]
        rw [hCθcoh k hkθ hkLim]
        ext x
        constructor
        · rintro ⟨i, ⟨hiC, hik⟩, rfl⟩
          rw [hEnumβ i hik]
          exact ⟨⟨i, hiC, rfl⟩, hkEq ▸ setEnum_strictMono hsub hik hkθ⟩
        · rintro ⟨⟨i, hiC, rfl⟩, hxβ⟩
          have hik : i < k := (setEnum_lt_iff hsub (hCθsub hiC) hkθ).mp (hkEq.symm ▸ hxβ)
          exact ⟨i, ⟨hiC, hik⟩, hEnumβ i hik⟩
    · -- Branch 1: setOrdType (D' α) ≤ κ.ord.
      have hCα : C α = D' α := by rw [hCeq α h1 h2 h3]; simp only [hθ, ↓reduceIte]
      refine ⟨hCα ▸ hsub, hCα ▸ hD'gt α, hCα ▸ hunb, hCα ▸ hcl,
        (type_lt_eq_of_eq hCα).trans_le ((setOrdType_le_iff_of_subset_Iio hsub).mp (not_lt.mp hθ)),
        ?_⟩
      intro β hβα hLim
      rw [hCα] at hLim ⊢
      have hβD' : β ∈ D' α := hcl β hβα hLim
      obtain ⟨k, hkθ, hkEq⟩ := (mem_iff_exists_setEnum hsub).mp hβD'
      have hD'β : D' β = D' α ∩ Set.Iio β := hcoh β hβα hLim
      obtain ⟨hOrdβ, _⟩ := setOrdType_inter_Iio_setEnum hsub hkθ
      rw [hkEq, ← hD'β] at hOrdβ
      have hκβ : κ.ord < β := hD'gt α β hβD'
      have hnot : ¬ κ.ord < setOrdType (D' β) := by
        rw [hOrdβ]; exact not_lt.mpr (le_trans hkθ.le (not_lt.mp hθ))
      rw [hCeq β hκβ (lt_trans hβα h2) hLim.isSuccLimit]
      simp only [hnot, ↓reduceIte]
      exact hD'β
  exact ⟨C, fun α h1 h2 h3 ↦
    let ⟨a, _, c, d, e, f⟩ := hMain α h1 h2 h3
    ⟨a, c, d, e, f⟩⟩

/-- **Reduction of $\Box_\kappa$ to singular limits of limit ordinals**: if every limit of limit
ordinals `α ∈ (κ.ord, (Order.succ κ).ord)` admits a club `D α ⊆ Set.Iio α` consisting of limit
ordinals, with `otp(D α) < α`, coherent at limit points `β ∈ (κ.ord, α)`, then `HasSquare κ`. -/
theorem hasSquare_of_limit_of_limits {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (D : Ordinal.{u} → Set Ordinal.{u})
    (hDsub : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) → D α ⊆ Set.Iio α)
    (hDlim : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ η ∈ D α, IsSuccLimit η)
    (hDunb : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ ξ < α, ∃ η ∈ D α, ξ ≤ η)
    (hDcl : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ β < α, IsLimitPoint (D α) β → β ∈ D α)
    (hDotp : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      Ordinal.type (· < · : D α → D α → Prop) < Ordinal.lift.{u + 1} α)
    (hDcoh : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ β < α, κ.ord < β → IsLimitPoint (D α) β → D β = D α ∩ Set.Iio β) :
    HasSquare κ := by
  classical
  let IsLimLim : Ordinal.{u} → Prop :=
    fun α ↦ ∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ
  let E : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if IsLimLim α then D α
    else if h : ∃ γ : Ordinal.{u}, α = γ + Ordinal.omega0 then
      {η : Ordinal.{u} | ∃ n : ℕ, η = Classical.choose h + (n : Ordinal.{u})}
    else ∅
  have hω_le_κ : Ordinal.omega0 ≤ κ.ord := by
    rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr hκ
  have hDecomp : ∀ α : Ordinal.{u}, IsSuccLimit α →
      IsLimLim α ∨ ∃ γ : Ordinal.{u}, α = γ + Ordinal.omega0 := by
    intro α hα
    let δ : Ordinal.{u} := α / Ordinal.omega0
    have hmod : α % Ordinal.omega0 = 0 := by
      by_contra hne
      have hlt : α % Ordinal.omega0 < Ordinal.omega0 := Ordinal.mod_lt α Ordinal.omega0_pos.ne'
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt
      cases k with
      | zero => exact hne (by simpa using hk)
      | succ m =>
        have hEq : α = Ordinal.omega0 * δ + (m : Ordinal.{u}) + 1 := by
          have hd := (Ordinal.div_add_mod α Ordinal.omega0).symm
          rw [hk, Nat.cast_succ, ← add_assoc] at hd
          exact hd
        have hlt1 : Ordinal.omega0 * δ + (m : Ordinal.{u}) < α :=
          lt_of_lt_of_eq (lt_add_one _) hEq.symm
        exact (hα.add_one_lt hlt1).ne hEq.symm
    have hαEq : α = Ordinal.omega0 * δ := by
      have hd := (Ordinal.div_add_mod α Ordinal.omega0).symm
      rwa [hmod, add_zero] at hd
    have hδpos : 0 < δ := by
      by_contra h0
      have hδ0 : δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      rw [hδ0, mul_zero] at hαEq
      exact hα.ne_bot hαEq
    by_cases hδLim : IsSuccLimit δ
    · exact Or.inl ⟨δ, hδLim, hαEq⟩
    · rw [Ordinal.isSuccLimit_iff] at hδLim
      push Not at hδLim
      have hnotpre := hδLim hδpos.ne'
      rw [Order.isSuccPrelimit_iff_succ_lt] at hnotpre
      push Not at hnotpre
      obtain ⟨ζ, hζlt, hζge⟩ := hnotpre
      have hδEq : δ = ζ + 1 := le_antisymm hζge (Order.succ_le_of_lt hζlt)
      refine Or.inr ⟨Ordinal.omega0 * ζ, ?_⟩
      rw [hαEq, hδEq, mul_add, mul_one]
  have hNoLim : ∀ (γ : Ordinal.{u}) (β : Ordinal.{u}), β < γ + Ordinal.omega0 →
      ¬ IsLimitPoint {η : Ordinal.{u} | ∃ n : ℕ, η = γ + (n : Ordinal.{u})} β := by
    intro γ β hβ hLim
    by_cases hle : β ≤ γ
    · obtain ⟨η, ⟨n, rfl⟩, _, hηlt⟩ := hLim.2 0 hLim.1
      have hγle : γ ≤ γ + (n : Ordinal.{u}) := by simp
      exact (not_lt_of_ge (le_trans hle hγle) hηlt).elim
    · have hγβ : γ < β := not_le.mp hle
      have hsub : β - γ < Ordinal.omega0 := by
        have h1 : γ + (β - γ) < γ + Ordinal.omega0 := by
          rwa [Ordinal.add_sub_cancel_of_le hγβ.le]
        exact (add_lt_add_iff_left γ).mp h1
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
      have hβEq : β = γ + (k : Ordinal.{u}) := by
        rw [← hk, Ordinal.add_sub_cancel_of_le hγβ.le]
      cases k with
      | zero => rw [Nat.cast_zero, add_zero] at hβEq; exact (lt_irrefl γ (hβEq ▸ hγβ)).elim
      | succ m =>
        obtain ⟨η, ⟨n, rfl⟩, hgt, hlt⟩ := hLim.2 (γ + (m : Ordinal.{u}))
          (by rw [hβEq, Nat.cast_succ, ← add_assoc]; exact lt_add_one _)
        have hmn : m < n := Nat.cast_lt.mp ((add_lt_add_iff_left γ).mp hgt)
        have hnm : n < m + 1 := Nat.cast_lt.mp ((add_lt_add_iff_left γ).mp (hβEq ▸ hlt))
        omega
  have hLimLimOfLim : ∀ {S : Set Ordinal.{u}} {β : Ordinal.{u}},
      (∀ η ∈ S, IsSuccLimit η) → IsLimitPoint S β → IsLimLim β := by
    intro S β hSlim hLim
    rcases hDecomp β hLim.isSuccLimit with hLL | ⟨γ, hγ⟩
    · exact hLL
    · obtain ⟨η, hηS, hγη, hηβ⟩ := hLim.2 γ
        (by rw [hγ]; exact lt_add_of_pos_right γ Ordinal.omega0_pos)
      have hsub : η - γ < Ordinal.omega0 := by
        have h1 : γ + (η - γ) < γ + Ordinal.omega0 := by
          rw [Ordinal.add_sub_cancel_of_le hγη.le, ← hγ]; exact hηβ
        exact (add_lt_add_iff_left γ).mp h1
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
      have hηEq : η = γ + (k : Ordinal.{u}) := by
        rw [← hk, Ordinal.add_sub_cancel_of_le hγη.le]
      cases k with
      | zero => rw [Nat.cast_zero, add_zero] at hηEq; exact (lt_irrefl γ (hηEq ▸ hγη)).elim
      | succ m =>
        have hηS' : η = (γ + (m : Ordinal.{u})) + 1 := by
          rw [hηEq, Nat.cast_succ, ← add_assoc]
        have hlt1 : γ + (m : Ordinal.{u}) < η := lt_of_lt_of_eq (lt_add_one _) hηS'.symm
        exact (((hSlim η hηS).add_one_lt hlt1).ne hηS'.symm).elim
  refine hasSquare_of_exists_small_coherent_clubs E ?_ ?_ ?_ ?_ ?_
  · intro α h1 h2 h3
    by_cases hLL : IsLimLim α
    · have hE : E α = D α := by simp only [E, hLL, ↓reduceIte]
      rw [hE]; exact hDsub α h1 h2 hLL
    · have hAdd : ∃ γ, α = γ + Ordinal.omega0 := (hDecomp α h3).resolve_left hLL
      let γ := Classical.choose hAdd
      have hγEq : α = γ + Ordinal.omega0 := Classical.choose_spec hAdd
      have hE : E α = {η : Ordinal.{u} | ∃ n : ℕ, η = γ + (n : Ordinal.{u})} := by
        simp only [E, hLL, hAdd, ↓reduceIte, ↓reduceDIte, γ]
      rw [hE]
      rintro η ⟨n, rfl⟩
      rw [Set.mem_Iio, hγEq]
      exact (add_lt_add_iff_left γ).mpr (Ordinal.natCast_lt_omega0 n)
  · intro α h1 h2 h3 ξ hξ
    by_cases hLL : IsLimLim α
    · have hE : E α = D α := by simp only [E, hLL, ↓reduceIte]
      rw [hE]; exact hDunb α h1 h2 hLL ξ hξ
    · have hAdd : ∃ γ, α = γ + Ordinal.omega0 := (hDecomp α h3).resolve_left hLL
      have hE : E α = {η : Ordinal.{u} | ∃ n : ℕ, η = Classical.choose hAdd + (n : Ordinal.{u})} :=
        by simp only [E, hLL, hAdd, ↓reduceIte, ↓reduceDIte]
      rw [hE]
      let γ := Classical.choose hAdd
      have hγEq : α = γ + Ordinal.omega0 := Classical.choose_spec hAdd
      by_cases hle : ξ ≤ γ
      · exact ⟨γ + (0 : ℕ), ⟨0, rfl⟩, by simpa using hle⟩
      · have hγξ : γ < ξ := not_le.mp hle
        have hsub : ξ - γ < Ordinal.omega0 := by
          have h1' : γ + (ξ - γ) < γ + Ordinal.omega0 := by
            rw [Ordinal.add_sub_cancel_of_le hγξ.le, ← hγEq]; exact hξ
          exact (add_lt_add_iff_left γ).mp h1'
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
        refine ⟨γ + (n : Ordinal.{u}), ⟨n, rfl⟩, ?_⟩
        rw [← hn, Ordinal.add_sub_cancel_of_le hγξ.le]
  · intro α h1 h2 h3 β hβα hLim
    by_cases hLL : IsLimLim α
    · have hE : E α = D α := by simp only [E, hLL, ↓reduceIte]
      rw [hE] at hLim ⊢; exact hDcl α h1 h2 hLL β hβα hLim
    · have hAdd : ∃ γ, α = γ + Ordinal.omega0 := (hDecomp α h3).resolve_left hLL
      have hE : E α = {η : Ordinal.{u} | ∃ n : ℕ, η = Classical.choose hAdd + (n : Ordinal.{u})} :=
        by simp only [E, hLL, hAdd, ↓reduceIte, ↓reduceDIte]
      rw [hE] at hLim
      exact (hNoLim (Classical.choose hAdd) β (Classical.choose_spec hAdd ▸ hβα) hLim).elim
  · intro α h1 h2 h3
    by_cases hLL : IsLimLim α
    · have hE : E α = D α := by simp only [E, hLL, ↓reduceIte]
      rw [type_lt_eq_of_eq hE]; exact hDotp α h1 h2 hLL
    · have hAdd : ∃ γ, α = γ + Ordinal.omega0 := (hDecomp α h3).resolve_left hLL
      let γ := Classical.choose hAdd
      let T : Set Ordinal.{u} := {η : Ordinal.{u} | ∃ n : ℕ, η = γ + (n : Ordinal.{u})}
      have hE : E α = T := by simp only [E, hLL, hAdd, ↓reduceIte, ↓reduceDIte, T, γ]
      let idx : T → ℕ := fun x ↦
        Classical.choose (show ∃ n : ℕ, x.val = γ + (n : Ordinal.{u}) from x.property)
      have hidx : ∀ x : T, x.val = γ + (idx x : Ordinal.{u}) := fun x ↦
        Classical.choose_spec (show ∃ n : ℕ, x.val = γ + (n : Ordinal.{u}) from x.property)
      let f : T → Set.Iio (Ordinal.omega0.{u}) := fun x ↦
        ⟨(idx x : Ordinal.{u}), Ordinal.natCast_lt_omega0 _⟩
      have hfRel : ∀ x y : T, f x < f y ↔ x < y := fun x y ↦ by
        change (idx x : Ordinal.{u}) < (idx y : Ordinal.{u}) ↔ x.val < y.val
        rw [hidx x, hidx y, add_lt_add_iff_left]
      have hEmb : (· < · : T → T → Prop) ↪r
          (· < · : Set.Iio (Ordinal.omega0.{u}) → Set.Iio (Ordinal.omega0.{u}) → Prop) :=
        ⟨⟨f, fun x y h ↦ by
          have h1' : (idx x : Ordinal.{u}) = (idx y : Ordinal.{u}) :=
            congrArg (fun z : Set.Iio (Ordinal.omega0.{u}) ↦ z.val) h
          exact Subtype.ext ((hidx x).trans ((congrArg (γ + ·) h1').trans (hidx y).symm))⟩,
          hfRel _ _⟩
      have hTypeT : Ordinal.type (· < · : T → T → Prop) ≤
          Ordinal.lift.{u + 1} (Ordinal.omega0.{u}) := by
        have hIio : Ordinal.type (· < · : Set.Iio (Ordinal.omega0.{u}) → _ → Prop) =
            Ordinal.lift.{u + 1} (Ordinal.omega0.{u}) := by
          rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
        exact hIio ▸ Ordinal.type_le_iff'.mpr ⟨hEmb⟩
      rw [type_lt_eq_of_eq hE]
      exact lt_of_le_of_lt hTypeT (Ordinal.lift_lt.mpr (lt_of_le_of_lt hω_le_κ h1))
  · intro α h1 h2 h3 β hβα hκβ hLim
    by_cases hLL : IsLimLim α
    · have hEα : E α = D α := by simp only [E, hLL, ↓reduceIte]
      rw [hEα] at hLim ⊢
      have hβLL : IsLimLim β := hLimLimOfLim (hDlim α h1 h2 hLL) hLim
      have hEβ : E β = D β := by simp only [E, hβLL, ↓reduceIte]
      rw [hEβ]
      exact hDcoh α h1 h2 hLL β hβα hκβ hLim
    · have hAdd : ∃ γ, α = γ + Ordinal.omega0 := (hDecomp α h3).resolve_left hLL
      have hE : E α = {η : Ordinal.{u} | ∃ n : ℕ, η = Classical.choose hAdd + (n : Ordinal.{u})} :=
        by simp only [E, hLL, hAdd, ↓reduceIte, ↓reduceDIte]
      rw [hE] at hLim
      exact (hNoLim (Classical.choose hAdd) β (Classical.choose_spec hAdd ▸ hβα) hLim).elim

/-- **Eventual-coherence reduction for $\Box_\kappa$**: if every limit of limit ordinals
`α ∈ (κ.ord, (succ κ).ord)` admits a club `E α ⊆ Set.Iio α` of limit ordinals with `otp(E α) < α`
which is coherent above some threshold `τ α < α` (i.e. `E β = E α ∩ Set.Iio β` whenever
`max κ.ord (τ α) < β < α` is a limit point of `E α`), then `HasSquare κ`. -/
theorem hasSquare_of_eventually_coherent {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (E : Ordinal.{u} → Set Ordinal.{u})
    (hEsub : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) → E α ⊆ Set.Iio α)
    (hElim : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ η ∈ E α, IsSuccLimit η)
    (hEunb : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ ξ < α, ∃ η ∈ E α, ξ ≤ η)
    (hEcl : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ β < α, IsLimitPoint (E α) β → β ∈ E α)
    (hEotp : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      Ordinal.type (· < · : E α → E α → Prop) < Ordinal.lift.{u + 1} α)
    (hEcoh : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∃ τ < α, ∀ β < α, max κ.ord τ < β → IsLimitPoint (E α) β →
        E β = E α ∩ Set.Iio β) :
    HasSquare κ := by
  classical
  let Bad : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    {β : Ordinal.{u} | β < α ∧ κ.ord < β ∧ IsLimitPoint (E α) β ∧ E β ≠ E α ∩ Set.Iio β}
  let b : Ordinal.{u} → Ordinal.{u} := fun α ↦ sSup (Bad α)
  let D : Ordinal.{u} → Set Ordinal.{u} := fun α ↦ {η ∈ E α | b α < η}
  have hBad_bdd : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      b α < α := by
    intro α h1 h2 hLL
    obtain ⟨τ, hτα, hτ⟩ := hEcoh α h1 h2 hLL
    have hle : b α ≤ max κ.ord τ := by
      apply csSup_le'
      rintro β ⟨hβα, hκβ, hLim, hne⟩
      by_contra hgt
      exact hne (hτ β hβα (lt_of_not_ge hgt) hLim)
    exact lt_of_le_of_lt hle (max_lt h1 hτα)
  have hBad_le : ∀ α, κ.ord < α → α < (Order.succ κ).ord →
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ∀ γ ∈ Bad α, γ ≤ b α := by
    intro α h1 h2 hLL γ hγ
    exact le_csSup ⟨α, fun x hx ↦ hx.1.le⟩ hγ
  have hLim_of_D : ∀ α β, IsLimitPoint (D α) β → IsLimitPoint (E α) β ∧ b α < β := by
    intro α β hLim
    refine ⟨⟨hLim.1, fun ξ hξ ↦ ?_⟩, ?_⟩
    · obtain ⟨η, hηD, h1, h2⟩ := hLim.2 ξ hξ
      exact ⟨η, hηD.1, h1, h2⟩
    · obtain ⟨η, hηD, _, hηβ⟩ := hLim.2 0 hLim.1
      exact lt_trans hηD.2 hηβ
  refine hasSquare_of_limit_of_limits hκ D ?_ ?_ ?_ ?_ ?_ ?_
  · intro α h1 h2 hLL η hη
    exact hEsub α h1 h2 hLL hη.1
  · intro α h1 h2 hLL η hη
    exact hElim α h1 h2 hLL η hη.1
  · intro α h1 h2 hLL ξ hξ
    have hbα : b α < α := hBad_bdd α h1 h2 hLL
    have hmax : max ξ (b α + 1) < α := by
      rcases hLL with ⟨δ, hδ, rfl⟩
      have hαLim : IsSuccLimit (Ordinal.omega0 * δ) :=
        Ordinal.isSuccLimit_mul_right Ordinal.omega0_pos hδ
      exact max_lt hξ (hαLim.add_one_lt hbα)
    obtain ⟨η, hηE, hle⟩ := hEunb α h1 h2 hLL (max ξ (b α + 1)) hmax
    exact ⟨η, ⟨hηE, lt_of_lt_of_le (lt_add_one (b α)) (le_trans (le_max_right _ _) hle)⟩,
      le_trans (le_max_left _ _) hle⟩
  · intro α h1 h2 hLL β hβα hLim
    obtain ⟨hLimE, hbβ⟩ := hLim_of_D α β hLim
    exact ⟨hEcl α h1 h2 hLL β hβα hLimE, hbβ⟩
  · intro α h1 h2 hLL
    have hEmb : (· < · : D α → D α → Prop) ↪r (· < · : E α → E α → Prop) :=
      ⟨⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ h ↦ Subtype.ext (congrArg
          (fun z : E α ↦ z.val) h)⟩, Iff.rfl⟩
    exact lt_of_le_of_lt (Ordinal.type_le_iff'.mpr ⟨hEmb⟩) (hEotp α h1 h2 hLL)
  · intro α h1 h2 hLL β hβα hκβ hLim
    obtain ⟨hLimE, hbβ⟩ := hLim_of_D α β hLim
    have hEβ : E β = E α ∩ Set.Iio β := by
      by_contra hne
      have hmem : β ∈ Bad α := ⟨hβα, hκβ, hLimE, hne⟩
      exact not_le_of_gt hbβ (hBad_le α h1 h2 hLL β hmem)
    have hBadEq : Bad β = Bad α := by
      ext γ
      constructor
      · rintro ⟨hγβ, hκγ, hLimγ, hneγ⟩
        have hLimγα : IsLimitPoint (E α) γ := by
          refine ⟨hLimγ.1, fun ξ hξ ↦ ?_⟩
          obtain ⟨η, hηβ, h1', h2'⟩ := hLimγ.2 ξ hξ
          rw [hEβ] at hηβ
          exact ⟨η, hηβ.1, h1', h2'⟩
        have hInter : E β ∩ Set.Iio γ = E α ∩ Set.Iio γ := by
          rw [hEβ, Set.inter_assoc]
          congr 1
          ext x
          exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨lt_trans hx hγβ, hx⟩⟩
        exact ⟨lt_trans hγβ hβα, hκγ, hLimγα, hInter ▸ hneγ⟩
      · intro hγBad
        have hγle : γ ≤ b α := hBad_le α h1 h2 hLL γ hγBad
        have hγβ : γ < β := lt_of_le_of_lt hγle hbβ
        rcases hγBad with ⟨_, hκγ, hLimγα, hneγ⟩
        have hLimγβ : IsLimitPoint (E β) γ := by
          refine ⟨hLimγα.1, fun ξ hξ ↦ ?_⟩
          obtain ⟨η, hηα, h1', h2'⟩ := hLimγα.2 ξ hξ
          exact ⟨η, hEβ ▸ ⟨hηα, lt_trans h2' hγβ⟩, h1', h2'⟩
        have hInter : E β ∩ Set.Iio γ = E α ∩ Set.Iio γ := by
          rw [hEβ, Set.inter_assoc]
          congr 1
          ext x
          exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨lt_trans hx hγβ, hx⟩⟩
        exact ⟨hγβ, hκγ, hLimγβ, hInter.symm ▸ hneγ⟩
    have hbEq : b β = b α := by
      simp only [b, hBadEq]
    ext η
    simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, hEβ, hbEq]
    tauto

end Cardinal

module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareParam

@[expose] public section

/-!
# Branch 2A ($\alpha < \rho_n$, `IsSuccLimit ρ_n`) Club Construction for $\Box_\kappa$ in $L$

This file defines the canonical Branch 2A club `branch2AClub` and proves its complete
specification `branch2AClub_spec` (club properties, `IsMultIndec` elements, `otp < α`, and
eventual coherence preserving Branch 2A at coherent limit points), using the parameter reflection,
tower reflection, and peeling coherence infrastructure from `JensenSquareParam`.
-/

namespace ZFSet

universe u

open Order Ordinal

private lemma le_omega0_mul (α : Ordinal.{u}) : α ≤ Ordinal.omega0 * α := by
  simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le α

/-- `η < α` is closed under `StrictHullA ρ A (ordSeg η ∪ ordListSet q) ∩ α`. -/
def IsHullOrdFixed (α ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u})
    (η : Ordinal.{u}) : Prop :=
  η < α ∧ ∀ o < α, o.toZFSet ∈ StrictHullA ρ A (ordSeg η ∪ ordListSet q) → o < η

@[simp] theorem not_isHullOrdFixed_zero (ρ : Ordinal.{u}) (A : Set ZFSet.{u})
    (q : List Ordinal.{u}) (η : Ordinal.{u}) : ¬ IsHullOrdFixed 0 ρ A q η :=
  fun h ↦ zero_le.not_gt h.1

/-- Supremum of all fixed points `< α` of `StrictHullA ρ A (· ∪ ordListSet q) ∩ α`. -/
noncomputable def branch2AMaxFixed (α ρ : Ordinal.{u}) (A : Set ZFSet.{u})
    (q : List Ordinal.{u}) : Ordinal.{u} :=
  sSup {η : Ordinal.{u} | IsHullOrdFixed α ρ A q η}

@[simp] theorem branch2AMaxFixed_zero (ρ : Ordinal.{u}) (A : Set ZFSet.{u})
    (q : List Ordinal.{u}) : branch2AMaxFixed 0 ρ A q = 0 := by
  simp [branch2AMaxFixed]

/-- Canonical Branch 2A club `branch2AClub α` (valid whenever `IsMultIndecLim α`,
`∃ β', ¬ IsRegularInJensen α (β' + 1)`, `α < ρ_n`, and `IsSuccLimit ρ_n`). -/
noncomputable def branch2AClub (α : Ordinal.{u}) : Set Ordinal.{u} := by
  classical
  let β := singLevel α
  let n := singReductOf β α
  let ρ := (reductTower β n).1
  let An := (reductTower β n).2
  let q₀ := α :: branch2AParam ρ An α
  let k := peelStop ρ An q₀
  let γ := peelOrd ρ An q₀ k
  let q := peelList ρ An q₀ k
  let τFun : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
    hullSupOrd (StrictHullA ρ An (ordSeg ξ ∪ ordListSet q))
  let η₁ : Ordinal.{u} := branch2AMaxFixed α ρ An q + 1
  exact if γ = 0 ∨ ∃ ξ < γ, α ≤ alphaClosure α (τFun ξ) An q η₁ then
    if h : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
        (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m
      then Set.range (Classical.choose h)
      else ∅
  else
    (fun ξ : Ordinal.{u} ↦ alphaClosure α (τFun ξ) An q η₁) '' Set.Iio γ

/-- **Complete Verification of Branch 2A (`α < ρ_n`, `IsSuccLimit ρ_n`)**: club properties,
`IsMultIndec` elements, `otp < α`, and eventual coherence (preserving Branch 2A at coherent limit
points). -/
theorem branch2AClub_spec {α : Ordinal.{u}} (hML : IsMultIndecLim α)
    (hExReg : ∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α (β' + 1))
    (hαLtρ : α < (reductTower (singLevel α) (singReductOf (singLevel α) α)).1)
    (hρLim : IsSuccLimit (reductTower (singLevel α) (singReductOf (singLevel α) α)).1) :
    branch2AClub α ⊆ Set.Iio α ∧
    (∀ η ∈ branch2AClub α, IsMultIndec η) ∧
    (∀ ξ < α, ∃ η ∈ branch2AClub α, ξ ≤ η) ∧
    (∀ α₀ < α, IsLimitPoint (branch2AClub α) α₀ → α₀ ∈ branch2AClub α) ∧
    Ordinal.type (· < · : branch2AClub α → branch2AClub α → Prop) < Ordinal.lift.{u + 1} α ∧
    ∃ τ < α, ∀ α₀ < α, τ < α₀ → IsLimitPoint (branch2AClub α) α₀ →
      IsMultIndecLim α₀ ∧
      (∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1)) ∧
      α₀ < (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 ∧
      IsSuccLimit (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 ∧
      branch2AClub α₀ = branch2AClub α ∩ Set.Iio α₀ := by
  classical
  set β := singLevel α
  have hSingLv := singLevel_spec hML.1 hExReg
  have hNotReg : ¬ IsRegularInJensen α (β + 1) := hSingLv.1
  have hReg : IsRegularInJensen α β := hSingLv.2.1
  have hβPos : 0 < β := hSingLv.2.2.2.1
  have hαωβ : α ≤ Ordinal.omega0 * β := hSingLv.2.2.2.2
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hML.1.1
  have hαLim : IsSuccLimit α := hML.1.isSuccLimit
  have hExSing : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α :=
    exists_isSigma1SingA_reductTower hML.1 hβPos hαωβ hNotReg
  set n := singReductOf β α
  set ρ := (reductTower β n).1
  set An := (reductTower β n).2
  have hρPos : 0 < ρ := hρLim.bot_lt
  have hρLeβ : ρ ≤ β := reductTower_le hβPos (Nat.zero_le n)
  have hAm : IsAmenable ρ An := reductTower_amenable hβPos n
  have hSingN : IsSigma1SingA ρ An α := (singReductOf_spec hExSing).1
  have hExP : ∃ p, IsBranch2AParam ρ An α p := exists_isBranch2AParam hML.1 hβPos hReg hSingN
  set p_α := branch2AParam ρ An α
  have hpSpec : IsBranch2AParam ρ An α p_α := branch2AParam_spec hExP
  set q₀ := α :: p_α
  have hq₀Lt : ∀ o ∈ q₀, o < Ordinal.omega0 * ρ := by
    intro o ho; rcases List.mem_cons.mp ho with rfl | hmem
    · exact hαLtρ.trans_le (le_omega0_mul ρ)
    · exact hpSpec.2.1 o hmem
  -- Step 1: Existence of `δ* < α` with `StrictHullA ρ An (ordSeg δ* ∪ ordListSet q₀)` cofinal in
  -- BOTH `α` and `ρ` (via `strictHullA_bounded_of_lt_limit`).
  have hExCof0 : ∃ δStar < α,
      (∀ ξ < α, ∃ η < α, ξ ≤ η ∧
        η.toZFSet ∈ StrictHullA ρ An (ordSeg δStar ∪ ordListSet q₀)) ∧
      IsCofinalInLevel ρ An (ordSeg δStar ∪ ordListSet q₀) := by
    obtain ⟨δ, r, hδα, hrLt, hCof⟩ := hSingN
    have hExL : ∀ o ∈ r, ∃ δo < α, o.toZFSet ∈ StrictHullA ρ An (ordSeg δo ∪ ordListSet p_α) := by
      intro o ho
      obtain ⟨L, hLlt, hoL⟩ := exists_list_strictHullA_ordSeg_union
        (hpSpec.2.2 _ (toZFSet_mem_jensen_iff.mpr (hrLt o ho)))
      obtain ⟨μ, hμα, hLμ⟩ := max_lt_limit_of_list hαLim hLlt
      refine ⟨μ, hμα, strictHullA_mono (Set.union_subset_union_left _ fun z hz ↦ ?_) hoL⟩
      obtain ⟨ζ, hζ, rfl⟩ := hz
      exact ⟨ζ, hLμ ζ hζ, rfl⟩
    have hExδStar : ∃ δStar < α, δ ≤ δStar ∧
        ∀ o ∈ r, o.toZFSet ∈ StrictHullA ρ An (ordSeg δStar ∪ ordListSet p_α) := by
      clear hCof hrLt
      induction r with
      | nil => exact ⟨δ, hδα, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons a rest ih =>
        obtain ⟨δ₁, hδ₁, hδle, hrest⟩ := ih fun o ho ↦ hExL o (List.mem_cons_of_mem a ho)
        obtain ⟨δ₂, hδ₂, ha₂⟩ := hExL a (List.mem_cons_self ..)
        refine ⟨max δ₁ δ₂, max_lt hδ₁ hδ₂, hδle.trans (le_max_left _ _), fun o ho ↦ ?_⟩
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono (le_max_right _ _)))
            ha₂
        · exact strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono (le_max_left _ _)))
            (hrest o hmem)
    obtain ⟨δStar, hδStar, hδLe, hrIn⟩ := hExδStar
    have hCofα : ∀ ξ < α, ∃ η < α, ξ ≤ η ∧
        η.toZFSet ∈ StrictHullA ρ An (ordSeg δStar ∪ ordListSet q₀) := by
      intro ξ hξ
      obtain ⟨η, hηα, hξη, hηH⟩ := hCof ξ hξ
      have hSub : (ordSeg δ ∪ ordListSet r) ⊆
          StrictHullA ρ An (ordSeg δStar ∪ ordListSet q₀) := by
        rintro z (⟨ζ, hζδ, rfl⟩ | ⟨o, hor, rfl⟩)
        · exact subset_strictHullA hρPos (Or.inl ⟨ζ, hζδ.trans_le hδLe, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (((hζδ.trans hδα).trans hαLtρ).trans_le (le_omega0_mul ρ)))
        · exact strictHullA_mono (Set.union_subset_union_right _
            (ordListSet_subset_of_subset fun o' ho' ↦ List.mem_cons_of_mem α ho')) (hrIn o hor)
      exact ⟨η, hηα, hξη, (strictHullA_idem hρPos).subset (strictHullA_mono hSub hηH)⟩
    refine ⟨δStar, hδStar, hCofα, le_antisymm (hullSupOrd_le fun _ hy ↦ hy.1) ?_⟩
    by_contra hlt
    set τStar := hullSupOrd (StrictHullA ρ An (ordSeg δStar ∪ ordListSet q₀))
    have hτStarLt : τStar < ρ := lt_of_not_ge hlt
    have hSubJ : ∀ y ∈ StrictHullA ρ An (ordSeg δStar ∪ ordListSet q₀), y ∈ jensen τStar :=
      subset_jensen_hullSupOrd ⟨ρ, fun _ hy ↦ strictHullA_subset_jensen hy⟩
    have hτStarPos : 0 < τStar :=
      hullSupOrd_pos_of_isSigma1SubA hρPos (strictHullA_tarskiVaught hρPos)
    have hq₀τ : ∀ o ∈ q₀, o < Ordinal.omega0 * τStar := fun o ho ↦
      toZFSet_mem_jensen_iff.mp (hSubJ _ (subset_strictHullA hρPos (Or.inr ⟨o, ho, rfl⟩)
        (toZFSet_mem_jensen_iff.mpr (hq₀Lt o ho))))
    obtain ⟨b, hbα, hBnd⟩ := strictHullA_bounded_of_lt_limit hML.1 hReg hρLim hαLtρ hρLeβ hAm
      hτStarPos hτStarLt hδStar hq₀τ
    obtain ⟨η, hηα, hbη, hηH⟩ := hCofα b hbα
    have hEq := strictHullA_eq_inter_of_subset_jensen hρPos hτStarLt.le
      (A₁ := An ∩ {z | z ∈ jensen τStar}) (A₂ := An)
      (fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩) hSubJ
    exact (hBnd η hηα (hEq.symm ▸ hηH)).not_ge hbη
  obtain ⟨δStar, hδStar, hCofα₀, hCofρ₀⟩ := hExCof0
  have h0 : ∃ θ, IsCofinalInLevel ρ An (ordSeg θ ∪ ordListSet q₀) := ⟨δStar, hCofρ₀⟩
  have hθ₀Lt : peelOrd ρ An q₀ 0 < α :=
    (csInf_le' (s := {θ | IsCofinalInLevel ρ An (ordSeg θ ∪ ordListSet q₀)}) hCofρ₀).trans_lt
      hδStar
  set k := peelStop ρ An q₀
  set γ := peelOrd ρ An q₀ k
  set q := peelList ρ An q₀ k
  have hγLt : γ < α := (peelOrd_antitone_le_stop h0 (Nat.zero_le k) le_rfl).trans_lt hθ₀Lt
  have hqLt : ∀ o ∈ q, o < Ordinal.omega0 * ρ :=
    peelList_lt_bound h0 hq₀Lt (hθ₀Lt.le.trans (hαLtρ.le.trans (le_omega0_mul ρ))) k le_rfl
  have hq₀Subq : ∀ o ∈ q₀, o ∈ q := peelList_subset_of_le_stop h0 (Nat.zero_le k) le_rfl
  have hαMemq : α ∈ q := hq₀Subq α (List.mem_cons_self ..)
  let τFun : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
    hullSupOrd (StrictHullA ρ An (ordSeg ξ ∪ ordListSet q))
  have hηMaxLe : branch2AMaxFixed α ρ An q ≤ δStar := by
    refine csSup_le' fun η hη ↦ ?_
    by_contra hgt
    have hδltη : δStar < η := lt_of_not_ge hgt
    obtain ⟨o, hoα, hηo, hoH⟩ := hCofα₀ η hη.1
    have hoH' : o.toZFSet ∈ StrictHullA ρ An (ordSeg η ∪ ordListSet q) :=
      strictHullA_mono (Set.union_subset_union (ordSeg_mono hδltη.le)
        (ordListSet_subset_of_subset hq₀Subq)) hoH
    exact (hη.2 o hoα hoH').not_ge hηo
  set η₁ : Ordinal.{u} := branch2AMaxFixed α ρ An q + 1
  have hη₁Lt : η₁ < α := by
    simpa only [η₁, ← Order.succ_eq_add_one] using hαLim.succ_lt (hηMaxLe.trans_lt hδStar)
  have hNotFixedOfGe : ∀ L : Ordinal.{u}, η₁ ≤ L → L < α → ¬ IsHullOrdFixed α ρ An q L := by
    intro L hge hLα hFix
    have hBdd : BddAbove {η : Ordinal.{u} | IsHullOrdFixed α ρ An q η} :=
      ⟨α, fun _ h ↦ h.1.le⟩
    have hle : L ≤ branch2AMaxFixed α ρ An q := le_csSup hBdd hFix
    exact (Order.succ_eq_add_one (branch2AMaxFixed α ρ An q) ▸
      Order.lt_succ (branch2AMaxFixed α ρ An q)).not_ge (hge.trans hle)
  -- Helper for both degenerate `cof(α) = ω` branches.
  have hDegCase : (γ = 0 ∨ ∃ ξ < γ, α ≤ alphaClosure α (τFun ξ) An q η₁) →
      (∃ h : ℕ → Ordinal.{u}, (∀ m, h m < α) ∧ ∀ ξ < α, ∃ m, ξ ≤ h m) →
      branch2AClub α ⊆ Set.Iio α ∧ (∀ η ∈ branch2AClub α, IsMultIndec η) ∧
      (∀ ξ < α, ∃ η ∈ branch2AClub α, ξ ≤ η) ∧
      (∀ α₀ < α, IsLimitPoint (branch2AClub α) α₀ → α₀ ∈ branch2AClub α) ∧
      Ordinal.type (· < · : branch2AClub α → branch2AClub α → Prop) < Ordinal.lift.{u + 1} α ∧
      ∃ τ < α, ∀ α₀ < α, τ < α₀ → IsLimitPoint (branch2AClub α) α₀ →
        IsMultIndecLim α₀ ∧ (∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1)) ∧
        α₀ < (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 ∧
        IsSuccLimit (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 ∧
        branch2AClub α₀ = branch2AClub α ∩ Set.Iio α₀ := by
    rintro hCond ⟨h, hhLt, hhCof⟩
    have hExNat : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
        (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m :=
      exists_strictMono_multIndec_seq_of_cofinal_nat hML hhLt hhCof
    have hClubEq : branch2AClub α = Set.range (Classical.choose hExNat) := by
      simp only [branch2AClub]
      change (if γ = 0 ∨ ∃ ξ < γ, α ≤ alphaClosure α (τFun ξ) An q η₁ then
        if h' : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
            (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m
          then Set.range (Classical.choose h') else ∅
        else _) = _
      simp only [hCond, ↓reduceIte, hExNat, ↓reduceDIte]
    rw [hClubEq]
    obtain ⟨hSM, hMem, hCof⟩ := Classical.choose_spec hExNat
    obtain ⟨h1, h2, h3, hNoLim, h5⟩ := natSeqClub_spec hML.1.1 hSM hMem hCof
    exact ⟨h1, h2, h3, fun α₀ hα₀ hL ↦ (hNoLim α₀ hα₀ hL).elim, h5,
      0, hαPos, fun α₀ hα₀ _ hL ↦ (hNoLim α₀ hα₀ hL).elim⟩
  rcases peelOrd_peelStop_zero_or_limit h0 with hγ0 | hγLim
  · -- Subcase 2A-0 (`γ = 0`): `StrictHullA ρ An (ordListSet q)` is cofinal in `ρ`, so `cof(ρ)=ω`.
    have hCofQ : IsCofinalInLevel ρ An (ordListSet q) := by
      have h1 : IsCofinalInLevel ρ An (ordSeg γ ∪ ordListSet q) := peelOrd_mem_cofinal h0 k
      dsimp only [γ] at h1
      rw [hγ0, ordSeg_zero, Set.empty_union] at h1
      exact h1
    have hOrds := (isCofinalInLevel_iff_ords hρLim).mp hCofQ
    obtain ⟨g₀, hg₀Lt, hg₀Cof⟩ := exists_cofinal_nat_seq_of_cofinal_ordListSet
      (mul_pos Ordinal.omega0_pos hρPos) hOrds
    have hgLt : ∀ m, g₀ m / Ordinal.omega0 < ρ := fun m ↦
      (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_pos.ne').mp (hg₀Lt m)
    have hgCof : ∀ ξ < ρ, ∃ m, ξ ≤ g₀ m / Ordinal.omega0 := fun ξ hξ ↦ by
      obtain ⟨m, hm⟩ := hg₀Cof (Ordinal.omega0 * ξ) (mul_lt_mul_of_pos_left hξ Ordinal.omega0_pos)
      exact ⟨m, (Ordinal.mul_le_iff_le_div Ordinal.omega0_pos.ne').mp hm⟩
    exact hDegCase (Or.inl hγ0)
      (exists_cofinal_nat_seq_of_cofinal_nat_level hML.1 hReg hρLim hαLtρ hρLeβ hAm hSingN
        hgLt hgCof)
  · -- Subcase 2A-1 (`IsSuccLimit γ`): establish `τFun` properties on `Set.Iio γ`.
    have hτLt : ∀ ξ < γ, τFun ξ < ρ := fun ξ hξ ↦ by
      have hLe : τFun ξ ≤ ρ := hullSupOrd_le fun _ hy ↦ hy.1
      refine lt_of_le_of_ne hLe fun hEq ↦ ?_
      exact hξ.not_ge (csInf_le' (s := {θ | IsCofinalInLevel ρ An (ordSeg θ ∪ ordListSet q)}) hEq)
    have hτPos : ∀ ξ : Ordinal.{u}, 0 < τFun ξ := fun ξ ↦
      hullSupOrd_pos_of_isSigma1SubA hρPos (strictHullA_tarskiVaught hρPos)
    have hτLim : ∀ ξ < γ, IsSuccLimit (τFun ξ) := fun ξ hξ ↦
      isSuccLimit_hullSupOrd hρPos (strictHullA_tarskiVaught hρPos) (hτLt ξ hξ)
    have hτAm : ∀ ξ < γ, IsAmenable (τFun ξ) (An ∩ {z | z ∈ jensen (τFun ξ)}) := fun ξ hξ ↦
      isAmenable_inter_hullSupOrd hρPos hAm (strictHullA_tarskiVaught hρPos) (hτLt ξ hξ)
    have hτMono : ∀ ξ₁ ξ₂, ξ₁ ≤ ξ₂ → τFun ξ₁ ≤ τFun ξ₂ := fun ξ₁ ξ₂ hle ↦
      hullSupOrd_mono (strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono hle)))
        ⟨ρ, fun _ hy ↦ hy.1⟩
    have hqτ : ∀ ξ : Ordinal.{u}, ∀ o ∈ q, o < Ordinal.omega0 * τFun ξ := fun ξ o ho ↦
      toZFSet_mem_jensen_iff.mp
        (subset_jensen_hullSupOrd ⟨ρ, fun _ hy ↦ strictHullA_subset_jensen hy⟩ _
          (subset_strictHullA hρPos (Or.inr ⟨o, ho, rfl⟩) (toZFSet_mem_jensen_iff.mpr (hqLt o ho))))
    have hαLtτ : ∀ ξ : Ordinal.{u}, α < τFun ξ := fun ξ ↦
      lt_of_lt_omega0_mul_of_isMultIndec hML.1 (hqτ ξ α hαMemq)
    have hτCont : ∀ lam : Ordinal.{u}, IsSuccLimit lam →
        τFun lam = ⨆ ξ : Set.Iio lam, τFun ξ.val := fun lam hLim ↦ by
      change hullSupOrd (StrictHullA ρ An (ordSeg lam ∪ ordListSet q)) = _
      rw [strictHullA_ordSeg_union_eq_iUnion hLim]
      exact @hullSupOrd_iUnion _ ⟨⟨0, hLim.bot_lt⟩⟩ _ ⟨ρ, fun _ _ hy ↦ hy.1⟩
    have hτSupρ : (⨆ ξ : Set.Iio γ, τFun ξ.val) = ρ :=
      (hτCont γ hγLim).symm.trans (peelOrd_mem_cofinal h0 k)
    have hIterLt : ∀ ξ < γ, ∀ m : ℕ, alphaIter α (τFun ξ) An q η₁ m < α := by
      intro ξ hξ m; induction m with
      | zero => exact hη₁Lt
      | succ m ih =>
        obtain ⟨b, hbα, hBnd⟩ := strictHullA_bounded_of_lt_limit hML.1 hReg hρLim hαLtρ hρLeβ hAm
          (hτPos ξ) (hτLt ξ hξ) ih (hqτ ξ)
        exact (alphaStep_lt_of_bounded hBnd).trans_lt hbα
    by_cases hDeg : ∃ ξ < γ, α ≤ alphaClosure α (τFun ξ) An q η₁
    · -- Sub-subcase 2A-1a: `alphaIter` at `ξ` already yields a cofinal `ℕ`-sequence in `α`.
      obtain ⟨ξ, hξγ, hGe⟩ := hDeg
      refine hDegCase (Or.inr ⟨ξ, hξγ, hGe⟩) ⟨alphaIter α (τFun ξ) An q η₁, hIterLt ξ hξγ,
        fun μ hμα ↦ ?_⟩
      by_contra hNo; push Not at hNo
      exact (hμα.trans_le hGe).not_ge (ciSup_le' fun m ↦ (hNo m).le)
    · -- Main Sub-subcase 2A-1b: continuous `alphaClosure` club `fA '' Set.Iio γ`.
      push Not at hDeg
      let fA : Ordinal.{u} → Ordinal.{u} := fun ξ ↦ alphaClosure α (τFun ξ) An q η₁
      have hNotCond : ¬ (γ = 0 ∨ ∃ ξ < γ, α ≤ fA ξ) :=
        not_or.mpr ⟨hγLim.bot_lt.ne', fun ⟨ξ, hξ, hge⟩ ↦ (hDeg ξ hξ).not_ge hge⟩
      have hClubEq : branch2AClub α = fA '' Set.Iio γ := by
        simp only [branch2AClub]
        change (if γ = 0 ∨ ∃ ξ < γ, α ≤ fA ξ then _ else fA '' Set.Iio γ) = fA '' Set.Iio γ
        simp only [hNotCond, ↓reduceIte]
      have hfMono : ∀ ξ₁ ξ₂, ξ₁ ≤ ξ₂ → ξ₂ < γ → fA ξ₁ ≤ fA ξ₂ := fun ξ₁ ξ₂ hle _ ↦
        alphaClosure_mono_level (hτMono ξ₁ ξ₂ hle)
      have hfInd : ∀ ξ < γ, IsMultIndec (fA ξ) := by
        intro ξ hξ
        have hHξ := strictHullA_tarskiVaught (ρ := τFun ξ) (A := An ∩ {z | z ∈ jensen (τFun ξ)})
          (X := ordSeg (fA ξ) ∪ ordListSet q) (hτPos ξ)
        have h1lt : (1 : Ordinal.{u}) < τFun ξ :=
          (Order.one_le_iff_pos.mpr hαPos).trans_lt (hαLtτ ξ)
        have hωIn : Ordinal.omega0.toZFSet ∈
            StrictHullA (τFun ξ) (An ∩ {z | z ∈ jensen (τFun ξ)})
              (ordSeg (fA ξ) ∪ ordListSet q) :=
          omega0_mem_of_isSigma1SubA h1lt hHξ
        have hωLt : Ordinal.omega0 < fA ξ :=
          lt_alphaClosure_of_mem_strictHullA (hτPos ξ) (hαLtτ ξ).le
            (fun m ↦ (hIterLt ξ hξ m).le) hML.1.1 hωIn
        exact isMultIndec_of_ord_closed hML.1 (hαLtτ ξ).le hHξ hωLt (hDeg ξ hξ).le
          (fun x hx ↦ subset_strictHullA (hτPos ξ) (Or.inl ⟨x, hx, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr
              (((hx.trans (hDeg ξ hξ)).trans (hαLtτ ξ)).trans_le (le_omega0_mul _))))
          (fun o hoα hoH ↦ lt_alphaClosure_of_mem_strictHullA (hτPos ξ) (hαLtτ ξ).le
            (fun m ↦ (hIterLt ξ hξ m).le) hoα hoH)
      have hfCont : ∀ lam < γ, IsSuccLimit lam → fA lam = ⨆ ξ : Set.Iio lam, fA ξ.val := by
        intro lam hlamγ hlamLim
        set L := ⨆ ξ : Set.Iio lam, fA ξ.val
        refine le_antisymm ?_ (ciSup_le' fun ξ ↦ hfMono ξ.val lam ξ.property.le hlamγ)
        have hIterLe : ∀ m : ℕ, alphaIter α (τFun lam) An q η₁ m ≤ L := by
          intro m; induction m with
          | zero =>
            have h0 : η₁ ≤ fA 0 :=
              le_ciSup (f := alphaIter α (τFun 0) An q η₁) Ordinal.bddAbove_of_small 0
            exact h0.trans
              (le_ciSup (f := fun ξ : Set.Iio lam ↦ fA ξ.val) Ordinal.bddAbove_of_small
                ⟨0, hlamLim.bot_lt⟩)
          | succ m ih =>
            refine csSup_le' ?_
            rintro μ ⟨o, hoα, rfl, hoH⟩
            have hoH' : o.toZFSet ∈ StrictHullA (τFun lam) (An ∩ {z | z ∈ jensen (τFun lam)})
                (ordSeg L ∪ ordListSet q) :=
              strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono ih)) hoH
            obtain ⟨ξ, hξlam, hoξ⟩ := mem_strictHullA_descent_limit hlamLim (hτLim lam hlamγ)
              (fun a b hab _ ↦ hτMono a b hab) (fun a b hab hb ↦ hfMono a b hab (hb.trans hlamγ))
              (hτCont lam hlamLim).symm rfl hoH'
            have hoLt : o < fA ξ := lt_alphaClosure_of_mem_strictHullA (hτPos ξ) (hαLtτ ξ).le
              (fun j ↦ (hIterLt ξ (hξlam.trans hlamγ) j).le) hoα hoξ
            exact (Order.succ_eq_add_one o ▸ Order.succ_le_of_lt hoLt).trans
              (le_ciSup (f := fun ζ : Set.Iio lam ↦ fA ζ.val) Ordinal.bddAbove_of_small ⟨ξ, hξlam⟩)
        exact ciSup_le' hIterLe
      have hfSup : (⨆ ξ : Set.Iio γ, fA ξ.val) = α := by
        set L := ⨆ ξ : Set.Iio γ, fA ξ.val
        have hLe : L ≤ α := ciSup_le' fun ξ ↦ (hDeg ξ.val ξ.property).le
        refine le_antisymm hLe ?_
        by_contra hlt
        have hLα : L < α := lt_of_not_ge hlt
        have hη₁LeL : η₁ ≤ L :=
          (le_ciSup Ordinal.bddAbove_of_small (f := alphaIter α (τFun 0) An q η₁) 0).trans
            (le_ciSup Ordinal.bddAbove_of_small (f := fun ξ : Set.Iio γ ↦ fA ξ.val)
              ⟨0, hγLim.bot_lt⟩)
        refine hNotFixedOfGe L hη₁LeL hLα ⟨hLα, fun o hoα hoH ↦ ?_⟩
        have hoH' : o.toZFSet ∈ StrictHullA ρ (An ∩ {z | z ∈ jensen ρ})
            (ordSeg L ∪ ordListSet q) :=
          strictHullA_mono_level le_rfl (A₁ := An) (A₂ := An ∩ {z | z ∈ jensen ρ})
            (fun _ hx ↦ ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩) hoH
        obtain ⟨ξ, hξγ, hoξ⟩ := mem_strictHullA_descent_limit hγLim hρLim
          (fun a b hab _ ↦ hτMono a b hab) hfMono hτSupρ rfl hoH'
        exact (lt_alphaClosure_of_mem_strictHullA (hτPos ξ) (hαLtτ ξ).le
          (fun m ↦ (hIterLt ξ hξγ m).le) hoα hoξ).trans_le
          (le_ciSup (f := fun ζ : Set.Iio γ ↦ fA ζ.val) Ordinal.bddAbove_of_small ⟨ξ, hξγ⟩)
      obtain ⟨hSub, hUnb, hLimPt, hOtp⟩ := mono_cont_image_club hDeg hfMono hfCont hfSup
      -- Build the coherence threshold `τ₀ < α`.
      -- (1) Finite witness `(ζ_α, ξ_α)` for `α ∈ StrictHullA (τFun ξ_α) ... (ordSeg ζ_α ∪ p_α)`.
      have hExαWit : ∃ ζα < α, ∃ ξα < γ,
          α.toZFSet ∈ StrictHullA (τFun ξα) (An ∩ {z | z ∈ jensen (τFun ξα)})
            (ordSeg ζα ∪ ordListSet p_α) := by
        have hαIn := hpSpec.2.2 α.toZFSet (toZFSet_mem_jensen_iff.mpr
          (hαLtρ.trans_le (le_omega0_mul ρ)))
        obtain ⟨Lα, hLαlt, hαL⟩ := exists_list_strictHullA_ordSeg_union hαIn
        obtain ⟨ζα, hζα, hLζ⟩ := max_lt_limit_of_list hαLim hLαlt
        have hSubLα : ordListSet Lα ⊆ ordSeg ζα := fun z hz ↦ by
          obtain ⟨o, ho, rfl⟩ := hz
          exact ⟨o, hLζ o ho, rfl⟩
        have hαSeg : α.toZFSet ∈ StrictHullA ρ (An ∩ {z | z ∈ jensen ρ})
            (ordSeg ζα ∪ ordListSet p_α) :=
          strictHullA_mono_level le_rfl (A₁ := An) (A₂ := An ∩ {z | z ∈ jensen ρ})
            (fun _ hx ↦ ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩)
            (strictHullA_mono (Set.union_subset_union_left _ hSubLα) hαL)
        obtain ⟨ξα, hξα, hαξ⟩ := mem_strictHullA_descent_limit (f := fun _ ↦ ζα) hγLim hρLim
          (fun a b hab _ ↦ hτMono a b hab) (fun _ _ _ _ ↦ le_rfl) hτSupρ
          (@ciSup_const Ordinal.{u} (Set.Iio γ) _ ⟨⟨0, hγLim.bot_lt⟩⟩ ζα) hαSeg
        exact ⟨ζα, hζα, ξα, hξα, hαξ⟩
      obtain ⟨ζα, hζα, ξα, hξα, hαWit⟩ := hExαWit
      -- (2) Finite bound `fA ξ_i` for every peeling step `i < k`.
      have hExStep : ∀ i < k, ∃ ξi < γ, ∀ γi : Ordinal.{u}, peelOrd ρ An q₀ i = γi + 1 →
          hullSupOrd (StrictHullA ρ An (ordSeg γi ∪ ordListSet (peelList ρ An q₀ i))) <
            τFun ξi := by
        intro i hi
        have hNotDone : ¬ ¬ ∃ δ, peelOrd ρ An q₀ i = δ + 1 := (peelStop_spec h0).2 i hi
        push Not at hNotDone
        obtain ⟨γ₀, hγ₀⟩ := hNotDone
        set σi := hullSupOrd (StrictHullA ρ An (ordSeg γ₀ ∪ ordListSet (peelList ρ An q₀ i)))
        have hσiLt : σi < ρ := by
          refine lt_of_le_of_ne (hullSupOrd_le fun _ hy ↦ hy.1) fun hEq ↦ ?_
          have hle : peelOrd ρ An q₀ i ≤ γ₀ := csInf_le'
            (s := {θ | IsCofinalInLevel ρ An (ordSeg θ ∪ ordListSet (peelList ρ An q₀ i))}) hEq
          exact (Order.succ_eq_add_one γ₀ ▸ Order.lt_succ γ₀).not_ge (hγ₀ ▸ hle)
        have hExξ : ∃ ξi < γ, σi < τFun ξi := by
          by_contra hNo; push Not at hNo
          exact hσiLt.not_ge (hτSupρ ▸ ciSup_le' fun ξ ↦ hNo ξ.val ξ.property)
        obtain ⟨ξi, hξi, hσlt⟩ := hExξ
        refine ⟨ξi, hξi, fun γi hγi ↦ ?_⟩
        have hEqγ : γi = γ₀ :=
          Order.succ_injective (by simpa only [Order.succ_eq_add_one] using hγi.symm.trans hγ₀)
        exact hEqγ ▸ hσlt
      have hExStepBnd : ∃ μStep < α, ∀ i < k, ∀ γi : Ordinal.{u}, peelOrd ρ An q₀ i = γi + 1 →
          ∃ ξi < γ, fA ξi ≤ μStep ∧
            hullSupOrd (StrictHullA ρ An (ordSeg γi ∪ ordListSet (peelList ρ An q₀ i))) <
              τFun ξi := by
        have hInd : ∀ m ≤ k, ∃ μ < α, ∀ i < m, ∀ γi : Ordinal.{u}, peelOrd ρ An q₀ i = γi + 1 →
            ∃ ξi < γ, fA ξi ≤ μ ∧
              hullSupOrd (StrictHullA ρ An (ordSeg γi ∪ ordListSet (peelList ρ An q₀ i))) <
                τFun ξi := by
          intro m; induction m with
          | zero => exact fun _ ↦ ⟨0, hαPos, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
          | succ m ih =>
            intro hm1
            have hmLt : m < k := Nat.lt_of_succ_le hm1
            obtain ⟨μ₁, hμ₁, hPrev⟩ := ih hmLt.le
            obtain ⟨ξm, hξm, hBndM⟩ := hExStep m hmLt
            refine ⟨max μ₁ (fA ξm), max_lt hμ₁ (hDeg ξm hξm), fun i hi γi hγi ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · obtain ⟨ξi, hξi, hle, hσ⟩ := hPrev i hlt γi hγi
              exact ⟨ξi, hξi, hle.trans (le_max_left _ _), hσ⟩
            · exact ⟨ξm, hξm, le_max_right _ _, hBndM γi hγi⟩
        exact hInd k le_rfl
      obtain ⟨μStep, hμStep, hStepSpec⟩ := hExStepBnd
      have hη₂Lt : η₁ + 1 < α := Order.succ_eq_add_one η₁ ▸ hαLim.succ_lt hη₁Lt
      let τ₀ : Ordinal.{u} :=
        max (max (peelOrd ρ An q₀ 0) (η₁ + 1)) (max (max ζα (fA ξα)) μStep)
      have hτ₀Lt : τ₀ < α :=
        max_lt (max_lt hθ₀Lt hη₂Lt) (max_lt (max_lt hζα (hDeg ξα hξα)) hμStep)
      refine ⟨hClubEq ▸ hSub, fun η hη ↦ ?_, hClubEq ▸ hUnb,
        fun α₀ hα₀ hL ↦ ?_, (hClubEq ▸ hOtp).trans_lt (Ordinal.lift_lt.mpr hγLt),
        τ₀, hτ₀Lt, fun α₀ hα₀ hτ₀α₀ hL ↦ ?_⟩
      · rw [hClubEq] at hη; obtain ⟨ξ, hξ, rfl⟩ := hη; exact hfInd ξ hξ
      · rw [hClubEq] at hL ⊢
        obtain ⟨lam, hlamγ, _, _, hflam, _⟩ := hLimPt α₀ hα₀ hL
        exact ⟨lam, hlamγ, hflam⟩
      · -- Eventual coherence at limit point `α₀ = fA lam > τ₀`!
        rw [hClubEq] at hL
        obtain ⟨lam, hlamγ, hlamLim, hfLtα₀, hflamEq, hInter⟩ := hLimPt α₀ hα₀ hL
        have hα₀ML : IsMultIndecLim α₀ :=
          isMultIndecLim_of_isLimitPoint
            (fun η hη ↦ by obtain ⟨ξ, hξ, rfl⟩ := hη; exact hfInd ξ hξ) hL
        have hθ₀Ltα₀ : peelOrd ρ An q₀ 0 < α₀ :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hτ₀α₀
        have hη₂Ltα₀ : η₁ + 1 < α₀ :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hτ₀α₀
        have hη₁Ltα₀ : η₁ < α₀ :=
          (Order.succ_eq_add_one η₁ ▸ Order.lt_succ η₁).trans hη₂Ltα₀
        have hζαLtα₀ : ζα < α₀ :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt hτ₀α₀
        have hfξαLtα₀ : fA ξα < α₀ :=
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt hτ₀α₀
        have hμStepLtα₀ : μStep < α₀ :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hτ₀α₀
        have hξαLtLam : ξα < lam := by
          by_contra hge
          exact hfξαLtα₀.not_ge (hflamEq ▸ hfMono lam ξα (not_lt.mp hge) hξα)
        have hlamLtα₀ : lam < α₀ :=
          hlamγ.trans ((peelOrd_antitone_le_stop h0 (Nat.zero_le k) le_rfl).trans_lt hθ₀Ltα₀)
        set τLam := τFun lam
        set ALam := An ∩ {z | z ∈ jensen τLam}
        have hτLamPos : 0 < τLam := hτPos lam
        have hτLamLtρ : τLam < ρ := hτLt lam hlamγ
        have hτLamLim : IsSuccLimit τLam := hτLim lam hlamγ
        have hALamAm : IsAmenable τLam ALam := hτAm lam hlamγ
        have hτξLtLam : ∀ ξ < lam, τFun ξ < τLam := fun ξ hξlam ↦ by
          refine lt_of_le_of_ne (hτMono ξ lam hξlam.le) fun hEq ↦ ?_
          have h1 : fA ξ = α₀ := by
            change alphaClosure α (τFun ξ) An q η₁ = α₀
            rw [hEq]; exact hflamEq
          exact (hfLtα₀ ξ hξlam).ne h1
        set Hlam := StrictHullA ρ An (ordSeg lam ∪ ordListSet q)
        have hHlamSubJ : ∀ y ∈ Hlam, y ∈ jensen τLam :=
          subset_jensen_hullSupOrd ⟨ρ, fun _ hy ↦ strictHullA_subset_jensen hy⟩
        have hHlamEq : Hlam = StrictHullA τLam ALam (ordSeg lam ∪ ordListSet q) :=
          (strictHullA_eq_inter_of_subset_jensen hρPos hτLamLtρ.le
            (A₁ := ALam) (A₂ := An)
            (fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩) hHlamSubJ).symm
        set H := StrictHullA τLam ALam (ordSeg α₀ ∪ ordListSet q)
        have hHsub : IsSigma1SubA τLam ALam H := strictHullA_tarskiVaught hτLamPos
        have hHlamSubH : Hlam ⊆ H := by
          rw [hHlamEq]
          exact strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono hlamLtα₀.le))
        have hHsup : hullSupOrd H = τLam := by
          refine le_antisymm (hullSupOrd_le fun _ hy ↦ hy.1) ?_
          exact hullSupOrd_mono hHlamSubH ⟨τLam, fun _ hy ↦ hy.1⟩
        have hαH : α.toZFSet ∈ H :=
          subset_strictHullA hτLamPos (Or.inr ⟨α, hαMemq, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (hqτ lam α hαMemq))
        have hSegα₀ : ∀ o < α₀, o.toZFSet ∈ H := fun o ho ↦
          subset_strictHullA hτLamPos (Or.inl ⟨o, ho, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (((ho.trans hα₀).trans (hαLtτ lam)).trans_le
              (le_omega0_mul τLam)))
        have hHα₀ : ∀ o < α, o.toZFSet ∈ H → o < α₀ := fun o hoα hoH ↦ by
          obtain ⟨ξ, hξlam, hoξ⟩ := mem_strictHullA_descent_limit hlamLim hτLamLim
            (fun a b hab _ ↦ hτMono a b hab) (fun a b hab hb ↦ hfMono a b hab (hb.trans hlamγ))
            (hτCont lam hlamLim).symm ((hfCont lam hlamγ hlamLim).symm.trans hflamEq) hoH
          exact (lt_alphaClosure_of_mem_strictHullA (hτPos ξ) (hαLtτ ξ).le
            (fun m ↦ (hIterLt ξ (hξlam.trans hlamγ) m).le) hoα hoξ).trans (hfLtα₀ ξ hξlam)
        -- Singularizing witness in `H` via `exists_limit_ord_mem_of_lt_hullSupOrd` +
        -- `alphaClosure_mem_isSigma1SubA`.
        have hSingInH : ∃ (δ : Ordinal.{u}) (q' : List Ordinal.{u}),
            δ < α₀ ∧ (∀ o ∈ q', o.toZFSet ∈ H) ∧
            ∀ ξ < α₀, ∃ η < α₀, ξ ≤ η ∧
              η.toZFSet ∈ StrictHullA τLam ALam (ordSeg δ ∪ ordListSet q') := by
          set δS := max (η₁ + 1) lam
          have hδSLt : δS < α₀ := max_lt hη₂Ltα₀ hlamLtα₀
          set Hsing := StrictHullA τLam ALam (ordSeg δS ∪ ordListSet q)
          have hHsingSub : IsSigma1SubA τLam ALam Hsing := strictHullA_tarskiVaught hτLamPos
          have hHsingSup : hullSupOrd Hsing = τLam := by
            refine le_antisymm (hullSupOrd_le fun _ hy ↦ hy.1) ?_
            have hSubS : Hlam ⊆ Hsing := by
              rw [hHlamEq]
              exact strictHullA_mono
                (Set.union_subset_union_left _ (ordSeg_mono (le_max_right _ _)))
            exact hullSupOrd_mono hSubS ⟨τLam, fun _ hy ↦ hy.1⟩
          have hHsingJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ Hsing := fun w hw ↦
            strictHullA_mono (Set.empty_subset _)
              (jensen_one_subset_strictHullA_empty hτLamPos w hw)
          have hαS : α.toZFSet ∈ Hsing :=
            subset_strictHullA hτLamPos (Or.inr ⟨α, hαMemq, rfl⟩)
              (toZFSet_mem_jensen_iff.mpr (hqτ lam α hαMemq))
          have hη₁S : η₁.toZFSet ∈ Hsing :=
            subset_strictHullA hτLamPos
              (Or.inl ⟨η₁, (Order.succ_eq_add_one η₁ ▸ Order.lt_succ η₁).trans_le
                (le_max_left _ _), rfl⟩)
              (toZFSet_mem_jensen_iff.mpr ((hη₁Lt.trans (hαLtτ lam)).trans_le
                (le_omega0_mul τLam)))
          have hqS : ordListToTuple q ∈ Hsing :=
            ordListToTuple_mem_of_isSigma1SubA hτLamPos hHsingSub hHsingJ1 fun o ho ↦
              subset_strictHullA hτLamPos (Or.inr ⟨o, ho, rfl⟩)
                (toZFSet_mem_jensen_iff.mpr (hqτ lam o ho))
          refine ⟨δS, q, hδSLt, fun o ho ↦ subset_strictHullA hτLamPos (Or.inr ⟨o, ho, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (hqτ lam o ho)), fun μ hμα₀ ↦ ?_⟩
          have hExξ : ∃ ξ < lam, μ < fA ξ := by
            by_contra hNo; push Not at hNo
            have hle : (⨆ ξ : Set.Iio lam, fA ξ.val) ≤ μ := ciSup_le' fun ξ ↦ hNo ξ.val ξ.property
            rw [← hfCont lam hlamγ hlamLim] at hle
            change alphaClosure α τLam An q η₁ ≤ μ at hle
            rw [hflamEq] at hle
            exact hμα₀.not_ge hle
          obtain ⟨ξ, hξlam, hμltξ⟩ := hExξ
          obtain ⟨τ', hτξle', hτ'lt, hωτ'H⟩ := exists_limit_ord_mem_of_lt_hullSupOrd hτLamLim
            hHsingSub hHsingSup (hτξLtLam ξ hξlam)
          have hExζ : ∃ ζ < lam, τ' ≤ τFun ζ := by
            by_contra hNo; push Not at hNo
            have hτLamSup : (⨆ ζ : Set.Iio lam, τFun ζ.val) = τLam := (hτCont lam hlamLim).symm
            exact hτ'lt.not_ge (hτLamSup ▸ ciSup_le' fun ζ : Set.Iio lam ↦
                (hNo ζ.val ζ.property).le)
          obtain ⟨ζ, hζlam, hτ'leζ⟩ := hExζ
          set η := alphaClosure α τ' ALam q η₁
          have hAgreeALam : ∀ t ≤ τLam, alphaClosure α t ALam q η₁ = alphaClosure α t An q η₁ := by
            intro t ht
            have hA : ALam ∩ {z | z ∈ jensen t} = An ∩ {z | z ∈ jensen t} := by
              ext z; simp only [ALam, Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, jensen_subset_of_le ht h.2⟩, h.2⟩⟩
            have hIt : ∀ m, alphaIter α t ALam q η₁ m = alphaIter α t An q η₁ m := by
              intro m; induction m with
              | zero => rfl
              | succ m ih =>
                rw [alphaIter_succ, alphaIter_succ, ih]
                change sSup _ = sSup _; simp_rw [hA]
            exact iSup_congr hIt
          have hηEq : η = alphaClosure α τ' An q η₁ := hAgreeALam τ' hτ'lt.le
          have hμleη : μ ≤ η :=
            hμltξ.le.trans (hηEq ▸ alphaClosure_mono_level hτξle')
          have hηltα₀ : η < α₀ :=
            (hηEq ▸ alphaClosure_mono_level hτ'leζ).trans_lt (hfLtα₀ ζ hζlam)
          have hηHsing : η.toZFSet ∈ Hsing :=
            alphaClosure_mem_isSigma1SubA hML.1 hτLamLim hALamAm hHsingSub hHsingJ1
              ((hτPos ξ).trans_le hτξle') ((hαLtτ ξ).le.trans hτξle') hτ'lt
              (fun o ho ↦ (hqτ ξ o ho).trans_le (mul_le_mul_right hτξle' Ordinal.omega0))
              hη₁Lt (hηltα₀.trans hα₀) hαS hωτ'H hη₁S hqS
          exact ⟨η, hηltα₀, hμleη, hηHsing⟩
        -- Apply Branch 2A Tower Reflection!
        obtain ⟨β₀, ρ₀, A₀, π, hρ₀Pos, hρ₀Lim, hα₀Ltρ₀, _, _, _, hπ, hRan, hFixα₀, hπα,
            hExR₀, hSL0, hSR0, hTow0⟩ :=
          branch2A_reflection hML.1 hβPos hReg hτLamLim hτLamLtρ.le hALamAm
            hHsub hHsup hαH hα₀ML.1 hα₀ hSegα₀ hHα₀ hSingInH
        have hIdα₀ : ∀ x ∈ jensen α₀, π x = x := fun x hx ↦ (hFixα₀ x hx).2
        -- Prove `mapOrdList π (branch2AParam ρ₀ A₀ α₀) = p_α`!
        have hRanSubP : ∀ y : ZFSet.{u}, (∃ x ∈ jensen ρ₀, π x = y) →
            y ∈ StrictHullA τLam ALam (ordSeg α₀ ∪ ordListSet p_α) := by
          intro y hyRan
          have hyH : y ∈ H := (hRan y).mp hyRan
          have hSubQ : (ordSeg α₀ ∪ ordListSet q) ⊆
              StrictHullA τLam ALam (ordSeg α₀ ∪ ordListSet p_α) := by
            rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, hoq, rfl⟩)
            · exact subset_strictHullA hτLamPos (Or.inl ⟨ζ, hζ, rfl⟩)
                (toZFSet_mem_jensen_iff.mpr (((hζ.trans hα₀).trans (hαLtτ lam)).trans_le
                  (le_omega0_mul τLam)))
            · have hCases : o ∈ q₀ ∨ o < peelOrd ρ An q₀ 0 := by
                have hIndQ : ∀ i ≤ k, ∀ x ∈ peelList ρ An q₀ i, x ∈ q₀ ∨ x < peelOrd ρ An q₀ 0 := by
                  intro i; induction i with
                  | zero => exact fun _ _ hx ↦ Or.inl hx
                  | succ i ih =>
                    intro hi1 x hx
                    have hiLt : i < k := Nat.lt_of_succ_le hi1
                    have hNotDone : ¬ ¬ ∃ δ, peelOrd ρ An q₀ i = δ + 1 :=
                      (peelStop_spec h0).2 i hiLt
                    push Not at hNotDone
                    obtain ⟨γi, hγi⟩ := hNotDone
                    rw [(peelOrd_succ_le_pred h0 hγi).1] at hx
                    rcases List.mem_cons.mp hx with rfl | hmem
                    · exact Or.inr ((hγi ▸ (Order.succ_eq_add_one x ▸ Order.lt_succ x)).trans_le
                        (peelOrd_antitone_le_stop h0 (Nat.zero_le i) hiLt.le))
                    · exact ih hiLt.le x hmem
                exact hIndQ k le_rfl o hoq
              rcases hCases with hoq₀ | hoLtθ₀
              · rcases List.mem_cons.mp hoq₀ with rfl | hop
                · have hLift := strictHullA_mono_level (hτMono ξα lam hξαLtLam.le)
                    (A₁ := An ∩ {z | z ∈ jensen (τFun ξα)}) (A₂ := ALam)
                    (fun _ hx ↦ ⟨fun h ↦ ⟨h.1, jensen_subset_of_le (hτMono ξα lam hξαLtLam.le) hx⟩,
                      fun h ↦ ⟨h.1, hx⟩⟩) hαWit
                  exact strictHullA_mono
                    (Set.union_subset_union_left _ (ordSeg_mono hζαLtα₀.le)) hLift
                · exact subset_strictHullA hτLamPos (Or.inr ⟨o, hop, rfl⟩)
                    (toZFSet_mem_jensen_iff.mpr (hqτ lam o hoq))
              · exact subset_strictHullA hτLamPos (Or.inl ⟨o, hoLtθ₀.trans hθ₀Ltα₀, rfl⟩)
                  (toZFSet_mem_jensen_iff.mpr (hqτ lam o hoq))
          exact (strictHullA_idem hτLamPos).subset (strictHullA_mono hSubQ hyH)
        have hp₀Map : mapOrdList π (branch2AParam ρ₀ A₀ α₀) = p_α :=
          branch2AParam_eq_of_emb hρ₀Pos hτLamPos hτLamLtρ.le rfl hπ hα₀ML.1 hα₀.le hα₀Ltρ₀
            (hαLtρ.le.trans (le_omega0_mul ρ)) hIdα₀ hExP
            (fun o ho ↦ (hRan o.toZFSet).mpr (subset_strictHullA hτLamPos
              (Or.inr ⟨o, hq₀Subq o (List.mem_cons_of_mem α ho), rfl⟩)
              (toZFSet_mem_jensen_iff.mpr (hqτ lam o (hq₀Subq o (List.mem_cons_of_mem α ho))))))
            hRanSubP
        -- Peeling coherence between `(ρ₀, A₀, q₀')` and `(ρ, An, q₀)`.
        set q₀' := α₀ :: branch2AParam ρ₀ A₀ α₀
        have hExP₀ : ∃ p', IsBranch2AParam ρ₀ A₀ α₀ p' := by
          have hExS₀ := exists_isSigma1SingA_reductTower hα₀ML.1
            (singLevel_spec hα₀ML.1 hExR₀).2.2.2.1 (singLevel_spec hα₀ML.1 hExR₀).2.2.2.2
            (singLevel_spec hα₀ML.1 hExR₀).1
          rw [hSL0] at hExS₀
          have hSing₀' : IsSigma1SingA (reductTower β₀ n).1 (reductTower β₀ n).2 α₀ := by
            have h1 := (singReductOf_spec hExS₀).1; rw [hSR0] at h1; exact h1
          have hReg₀' : IsRegularInJensen α₀ β₀ := hSL0 ▸ (singLevel_spec hα₀ML.1 hExR₀).2.1
          have hβ₀Pos' : 0 < β₀ := hSL0 ▸ (singLevel_spec hα₀ML.1 hExR₀).2.2.2.1
          have h1 := exists_isBranch2AParam hα₀ML.1 hβ₀Pos' hReg₀' hSing₀'
          change ∃ p', IsBranch2AParam (reductTower β₀ (singReductOf β α)).1
            (reductTower β₀ (singReductOf β α)).2 α₀ p' at h1
          rw [hTow0] at h1
          exact h1
        have hq₀'Lt : ∀ o ∈ q₀', o < Ordinal.omega0 * ρ₀ := by
          intro o ho; rcases List.mem_cons.mp ho with rfl | hmem
          · exact hα₀Ltρ₀.trans_le (le_omega0_mul ρ₀)
          · exact (branch2AParam_spec hExP₀).2.1 o hmem
        have hq₀'Map : mapOrdList π q₀' = q₀ := by
          simp only [q₀', q₀, mapOrdList_cons, hπα, Ordinal.rank_toZFSet, hp₀Map]
        obtain ⟨hPeelAll, hPeelOrdK, hStopK⟩ := branch2A_peel_coherent hα₀ML.1 hρ₀Pos hρ₀Lim
          hτLamLim hτLamLtρ.le rfl hπ hRan hIdα₀ h0 hθ₀Ltα₀ hα₀Ltρ₀ hq₀'Lt hq₀'Map
          hlamγ hlamLim (hHlamEq ▸ hHlamSubH) (hHlamEq ▸ rfl)
          (fun i hi γi hγi ↦ by
            obtain ⟨ξi, hξi, hfLe, hσLt⟩ := hStepSpec i hi γi hγi
            have hξiLam : ξi < lam := by
              by_contra hge
              exact (hfLe.trans_lt hμStepLtα₀).not_ge
                (hflamEq ▸ hfMono lam ξi (not_lt.mp hge) hξi)
            exact hσLt.trans (hτξLtLam ξi hξiLam))
          hτξLtLam
        set q' := peelList ρ₀ A₀ q₀' k
        have hq'Map : mapOrdList π q' = q := (hPeelAll k le_rfl).1
        have hCofα₀' : IsCofinalInLevel ρ₀ A₀ (ordSeg α₀ ∪ ordListSet q₀') :=
          (isCofinalInLevel_iff_ords hρ₀Lim).mpr fun μ hμ ↦
            ⟨μ, hμ, le_rfl, strictHullA_mono (Set.union_subset_union_right _
              (ordListSet_subset_of_subset fun o ho ↦ List.mem_cons_of_mem α₀ ho))
              ((branch2AParam_spec hExP₀).2.2 _ (toZFSet_mem_jensen_iff.mpr hμ))⟩
        have h0' : ∃ θ, IsCofinalInLevel ρ₀ A₀ (ordSeg θ ∪ ordListSet q₀') := ⟨α₀, hCofα₀'⟩
        have hq'Lt : ∀ o ∈ q', o < Ordinal.omega0 * ρ₀ :=
          peelList_lt_bound h0' hq₀'Lt
            ((csInf_le' (s := {θ | IsCofinalInLevel ρ₀ A₀ (ordSeg θ ∪ ordListSet q₀')})
              hCofα₀').trans (hα₀Ltρ₀.le.trans (le_omega0_mul ρ₀)))
            k (hStopK ▸ le_rfl)
        -- Step: for every `ξ < lam`, `alphaClosure α₀ (τ₀Fun ξ) A₀ q' η₁ = fA ξ`!
        let τ₀Fun : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
          hullSupOrd (StrictHullA ρ₀ A₀ (ordSeg ξ ∪ ordListSet q'))
        have hClosEq : ∀ ξ < lam, alphaClosure α₀ (τ₀Fun ξ) A₀ q' η₁ = fA ξ := by
          intro ξ hξlam
          set H₀ξ := StrictHullA ρ₀ A₀ (ordSeg ξ ∪ ordListSet q')
          set Hξ := StrictHullA ρ An (ordSeg ξ ∪ ordListSet q)
          have hHξEq : Hξ = StrictHullA τLam ALam (ordSeg ξ ∪ ordListSet q) :=
            (strictHullA_eq_inter_of_subset_jensen hρPos hτLamLtρ.le
              (A₁ := ALam) (A₂ := An)
              (fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
              (fun y hy ↦ jensen_subset_of_le (hτMono ξ lam hξlam.le)
                (subset_jensen_hullSupOrd ⟨ρ, fun _ h ↦ strictHullA_subset_jensen h⟩ y hy))).symm
          have hImgξ : ∀ y : ZFSet.{u}, y ∈ Hξ ↔ ∃ x ∈ H₀ξ, π x = y := by
            intro y; rw [hHξEq]
            have hGenImg : π '' (ordSeg ξ ∪ ordListSet q') = ordSeg ξ ∪ ordListSet q := by
              rw [Set.image_union, image_ordSeg_of_id hα₀ML.1 (hξlam.le.trans hlamLtα₀.le) hIdα₀,
                image_ordListSet_of_emb hπ hρ₀Pos hq'Lt, hq'Map]
            constructor
            · intro hy
              have hyH : y ∈ H := strictHullA_mono
                (Set.union_subset_union_left _ (ordSeg_mono (hξlam.le.trans hlamLtα₀.le))) hy
              obtain ⟨x, hxJ, hxEq⟩ := (hRan y).mpr hyH
              refine ⟨x, strictHullA_reflect hπ ?_ hxJ ?_, hxEq⟩
              · rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, ho, rfl⟩)
                · exact toZFSet_mem_jensen_iff.mpr
                    (((hζ.trans (hξlam.trans hlamLtα₀)).trans hα₀Ltρ₀).trans_le (le_omega0_mul ρ₀))
                · exact toZFSet_mem_jensen_iff.mpr (hq'Lt o ho)
              · rw [hGenImg, hxEq]; exact hy
            · rintro ⟨x, hxH₀, rfl⟩
              have hPush := strictHullA_pushforward hπ ⟨x, hxH₀, rfl⟩
              rwa [hGenImg] at hPush
          have hτ₀Lt : τ₀Fun ξ < ρ₀ :=
            lt_of_le_of_ne (hullSupOrd_le fun _ hy ↦ hy.1) fun hEq ↦
              hξlam.not_ge (hPeelOrdK ▸
                csInf_le' (s := {θ | IsCofinalInLevel ρ₀ A₀ (ordSeg θ ∪ ordListSet q')}) hEq)
          have hπξ := isSigma1EmbA_restrict_hullSupOrd hρ₀Pos hτLamPos hπ
            (strictHullA_tarskiVaught hρ₀Pos)
            (hHξEq ▸ strictHullA_tarskiVaught (ρ := τLam) (A := ALam) hτLamPos) hImgξ
            hτ₀Lt (hτξLtLam ξ hξlam)
          have hτ₀Pos : 0 < τ₀Fun ξ :=
            hullSupOrd_pos_of_isSigma1SubA hρ₀Pos (strictHullA_tarskiVaught hρ₀Pos)
          have hq'τ₀ : ∀ o ∈ q', o < Ordinal.omega0 * τ₀Fun ξ := fun o ho ↦
            toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd
              ⟨ρ₀, fun _ h ↦ strictHullA_subset_jensen h⟩ _
              (subset_strictHullA hρ₀Pos (Or.inr ⟨o, ho, rfl⟩)
                (toZFSet_mem_jensen_iff.mpr (hq'Lt o ho))))
          have hα₀Memq' : α₀ ∈ q' :=
            peelList_subset_of_le_stop h0' (Nat.zero_le k) (hStopK ▸ le_rfl) α₀
              (List.mem_cons_self ..)
          have hα₀Ltτ₀ : α₀ < τ₀Fun ξ :=
            lt_of_lt_omega0_mul_of_isMultIndec hα₀ML.1 (hq'τ₀ α₀ hα₀Memq')
          exact alphaClosure_eq_of_emb hα₀ML.1 hα₀ hτ₀Pos hα₀Ltτ₀ (hτMono ξ lam hξlam.le)
            rfl hπξ hIdα₀ hq'τ₀ hq'Map (hfLtα₀ ξ hξlam)
        -- Fixed-point threshold coherence: `branch2AMaxFixed α₀ ρ₀ A₀ q' = branch2AMaxFixed ...`.
        have hMaxFixedEq : branch2AMaxFixed α₀ ρ₀ A₀ q' = branch2AMaxFixed α ρ An q := by
          refine le_antisymm ?_ ?_
          · refine csSup_le' fun η hη ↦ ?_
            by_contra hgt
            have hη₁Le : η₁ ≤ η := by
              simpa only [η₁, ← Order.succ_eq_add_one] using Order.succ_le_of_lt (lt_of_not_ge hgt)
            have hLeη : ∀ ξ < lam, fA ξ ≤ η := fun ξ hξlam ↦ by
              rw [← hClosEq ξ hξlam]
              refine ciSup_le' fun m ↦ ?_
              induction m with
              | zero => exact hη₁Le
              | succ m ih =>
                refine csSup_le' ?_
                rintro μ ⟨o, hoα₀, rfl, hoH⟩
                have hτ₀Le : τ₀Fun ξ ≤ ρ₀ := hullSupOrd_le fun _ hy ↦ hy.1
                have hoIn : o.toZFSet ∈ StrictHullA ρ₀ A₀ (ordSeg η ∪ ordListSet q') :=
                  strictHullA_mono_level hτ₀Le (A₁ := A₀ ∩ {z | z ∈ jensen (τ₀Fun ξ)}) (A₂ := A₀)
                    (fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
                    (strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono ih)) hoH)
                exact Order.succ_eq_add_one o ▸ Order.succ_le_of_lt (hη.2 o hoα₀ hoIn)
            have hα₀Leη : α₀ ≤ η := by
              rw [← hflamEq]
              change fA lam ≤ η
              rw [hfCont lam hlamγ hlamLim]
              exact ciSup_le' fun ξ ↦ hLeη ξ.val ξ.property
            exact hη.1.not_ge hα₀Leη
          · refine csSup_le' fun η hη ↦ ?_
            have hBdd₀ : BddAbove {η' : Ordinal.{u} | IsHullOrdFixed α₀ ρ₀ A₀ q' η'} :=
              ⟨α₀, fun _ h ↦ h.1.le⟩
            have hMaxLt : branch2AMaxFixed α ρ An q < η₁ := by
              simpa only [η₁, ← Order.succ_eq_add_one] using
                Order.lt_succ (branch2AMaxFixed α ρ An q)
            have hηLtα₀ : η < α₀ :=
              ((le_csSup (s := {η' | IsHullOrdFixed α ρ An q η'}) ⟨α, fun _ h ↦ h.1.le⟩
                hη).trans_lt hMaxLt).trans hη₁Ltα₀
            refine le_csSup hBdd₀ ⟨hηLtα₀, fun o hoα₀ hoH ↦ ?_⟩
            have hoJ : o.toZFSet ∈ jensen α₀ :=
              toZFSet_mem_jensen_iff.mpr (hα₀ML.1.omega0_mul_eq.symm ▸ hoα₀)
            have hPush := strictHullA_pushforward hπ ⟨o.toZFSet, hoH, hIdα₀ _ hoJ⟩
            rw [Set.image_union, image_ordSeg_of_id hα₀ML.1 hηLtα₀.le hIdα₀,
              image_ordListSet_of_emb hπ hρ₀Pos hq'Lt, hq'Map] at hPush
            have hLift : StrictHullA τLam ALam (ordSeg η ∪ ordListSet q) ⊆
                StrictHullA ρ An (ordSeg η ∪ ordListSet q) :=
              strictHullA_mono_level hτLamLtρ.le (A₁ := ALam) (A₂ := An)
                (fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
            exact hη.2 o (hoα₀.trans hα₀) (hLift hPush)
        -- Assemble all 5 coherence conclusions!
        have hTow0' : reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀) = (ρ₀, A₀) := by
          rw [hSL0, hSR0]; exact hTow0
        refine ⟨hα₀ML, hExR₀, (congrArg Prod.fst hTow0').symm ▸ hα₀Ltρ₀,
          (congrArg Prod.fst hTow0').symm ▸ hρ₀Lim, ?_⟩
        have hNotCond₀ : ¬ (lam = 0 ∨ ∃ ξ < lam, α₀ ≤ alphaClosure α₀ (τ₀Fun ξ) A₀ q' η₁) :=
          not_or.mpr ⟨hlamLim.bot_lt.ne', fun ⟨ξ, hξ, hge⟩ ↦ by
            have hge' : α₀ ≤ fA ξ := hClosEq ξ hξ ▸ hge
            exact (hfLtα₀ ξ hξ).not_ge hge'⟩
        have hClub0Eq : branch2AClub α₀ =
            (fun ξ : Ordinal.{u} ↦ alphaClosure α₀ (τ₀Fun ξ) A₀ q' η₁) '' Set.Iio lam := by
          have hρ0Eq : (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 = ρ₀ :=
            congrArg Prod.fst hTow0'
          have hA0Eq : (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).2 = A₀ :=
            congrArg Prod.snd hTow0'
          simp only [branch2AClub, hρ0Eq, hA0Eq]
          change (if peelOrd ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀') = 0 ∨
              ∃ ξ < peelOrd ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀'),
                α₀ ≤ alphaClosure α₀
                  (hullSupOrd (StrictHullA ρ₀ A₀
                    (ordSeg ξ ∪ ordListSet (peelList ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀')))))
                  A₀ (peelList ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀'))
                  (branch2AMaxFixed α₀ ρ₀ A₀ (peelList ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀')) + 1)
            then _ else
              (fun ξ : Ordinal.{u} ↦ alphaClosure α₀
                (hullSupOrd (StrictHullA ρ₀ A₀
                  (ordSeg ξ ∪ ordListSet (peelList ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀')))))
                A₀ (peelList ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀'))
                (branch2AMaxFixed α₀ ρ₀ A₀ (peelList ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀')) + 1)) ''
              Set.Iio (peelOrd ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀'))) = _
          simp only [hStopK, hPeelOrdK]
          change (if lam = 0 ∨ ∃ ξ < lam, α₀ ≤ alphaClosure α₀ (τ₀Fun ξ) A₀ q'
              (branch2AMaxFixed α₀ ρ₀ A₀ q' + 1)
            then _ else (fun ξ : Ordinal.{u} ↦ alphaClosure α₀ (τ₀Fun ξ) A₀ q'
              (branch2AMaxFixed α₀ ρ₀ A₀ q' + 1)) '' Set.Iio lam) = _
          rw [hMaxFixedEq]
          change (if lam = 0 ∨ ∃ ξ < lam, α₀ ≤ alphaClosure α₀ (τ₀Fun ξ) A₀ q' η₁
            then _ else (fun ξ : Ordinal.{u} ↦ alphaClosure α₀ (τ₀Fun ξ) A₀ q' η₁) ''
              Set.Iio lam) = _
          simp only [hNotCond₀, ↓reduceIte]
        rw [hClub0Eq, hClubEq, hInter]
        ext y; simp only [Set.mem_image, Set.mem_Iio]
        exact exists_congr fun ξ ↦ and_congr_right fun hξlam ↦ by rw [hClosEq ξ hξlam]

end ZFSet

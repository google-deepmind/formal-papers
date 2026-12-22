module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareOrd

@[expose] public section

/-!
# Canonical Reflection and Upward Extension for $\Box_\kappa$ in $L$

This file establishes the fine-structural embedding and reflection theorems needed for the
coherence of Jensen's $\Box_\kappa$ sequence:

1. **Range-preserving iterated upward extensions** (`exists_iterated_upward_extension_full_ranges`
   and `exists_iterated_upward_extension_succ_ranges`), upgrading
   `exists_iterated_upward_extension_full` / `exists_iterated_upward_extension_succ` with the
   exact `StrictHullA` range characterization at every tower stage.
2. **Limit preservation and hull-supremum restriction of $\Sigma_1$-embeddings**:
   `IsSigma1EmbA.map_sStage`, `isSuccLimit_of_cofinal_emb`, and
   `isSigma1EmbA_restrict_hullSupOrd`.
3. **Parameter-free ($J_1$-parameterized) tower $\Delta_1$ compression** (`IsTowerHFS1`,
   `IsTowerHFD1`) and the **Branch 2B Tower Escape Lemmas**
   (`exists_escape_bound_same_level` and `exists_escape_bound_drop_level`).
-/

namespace ZFSet

universe u

/-! ### 1. Embedding Preservation of Stages, Limits, and Hull Suprema -/

private lemma le_omega0_mul (α : Ordinal.{u}) : α ≤ Ordinal.omega0 * α := by
  simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le α

/-- Any `IsSigma1EmbA ρ0 A0 ρ A π` preserves `sStage ν` for every `ν < ω * ρ0`. -/
theorem IsSigma1EmbA.map_sStage {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {ν : Ordinal.{u}} (hν : ν < Ordinal.omega0 * ρ0) :
    π (sStage ν) = sStage (π ν.toZFSet).rank := by
  have hνJ : ν.toZFSet ∈ jensen ρ0 := toZFSet_mem_jensen_iff.mpr hν
  have hFJ : sOrdSeq ν ∈ jensen ρ0 := sOrdSeq_mem_jensen hν
  have hSJ : sStage ν ∈ jensen ρ0 := (sStage_sOrder_mem_jensen hν).1
  have hRJ : sOrder ν ∈ jensen ρ0 := (sStage_sOrder_mem_jensen hν).2
  have h1 : d0AIsStagePair.{u}.Eval A0 ![ν.toZFSet, sOrdSeq ν, sStage ν, sOrder ν] :=
    (eval_d0A_isStagePair A0).mpr ⟨ν, rfl, rfl, rfl, rfl⟩
  have hcomp : π ∘ ![ν.toZFSet, sOrdSeq ν, sStage ν, sOrder ν] =
      ![π ν.toZFSet, π (sOrdSeq ν), π (sStage ν), π (sOrder ν)] :=
    funext fun i ↦ by match i with | 0 | 1 | 2 | 3 => rfl
  have h2 : d0AIsStagePair.{u}.Eval A
      ![π ν.toZFSet, π (sOrdSeq ν), π (sStage ν), π (sOrder ν)] := by
    rw [← hcomp]
    exact (hπ.eval_delta0 hρ0 d0AIsStagePair fun i ↦ by
      match i with | 0 => exact hνJ | 1 => exact hFJ | 2 => exact hSJ | 3 => exact hRJ).mp h1
  obtain ⟨ν', hν'Eq, _, hSEq, _⟩ := (eval_d0A_isStagePair A).mp h2
  have hRank : (π ν.toZFSet).rank = ν' := by rw [hν'Eq, Ordinal.rank_toZFSet]
  rw [hRank, hSEq]

/-- Any `IsSigma1EmbA ρ0 A0 ρ A π` preserves adding a natural number to an ordinal `< ω * ρ0`. -/
theorem IsSigma1EmbA.map_ord_add_nat {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {ν : Ordinal.{u}} : ∀ k : ℕ, ν + (k : Ordinal.{u}) < Ordinal.omega0 * ρ0 →
      π (ν + (k : Ordinal.{u})).toZFSet = ((π ν.toZFSet).rank + (k : Ordinal.{u})).toZFSet
  | 0, hν => by
    rw [Nat.cast_zero, add_zero, add_zero]
    exact (hπ.map_rank_toZFSet hρ0 (by simpa using hν)).2.symm
  | k + 1, hν => by
    have hklt : ν + (k : Ordinal.{u}) < Ordinal.omega0 * ρ0 := by
      refine lt_of_lt_of_le ?_ hν.le
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
      exact Order.lt_succ _
    have hprev := hπ.map_ord_add_nat hρ0 k hklt
    have hmem : (ν + (k : Ordinal.{u})).toZFSet ∈ jensen ρ0 := toZFSet_mem_jensen_iff.mpr hklt
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc,
      toZFSet_add_one_eq_insert, toZFSet_add_one_eq_insert,
      hπ.map_insert hρ0 hmem hmem, hprev]

/-- If `π : ⟨jensen ρ0, A0⟩ ≺_{Σ₁} ⟨jensen τ, A⟩` has cofinal ordinal image in `ω * τ` and
`Order.IsSuccLimit τ`, then `Order.IsSuccLimit ρ0`. -/
theorem isSuccLimit_of_cofinal_emb {ρ0 τ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hτLim : Order.IsSuccLimit τ)
    (hπ : IsSigma1EmbA ρ0 A0 τ A π)
    (hCof : ∀ ξ < Ordinal.omega0 * τ,
      ∃ ν < Ordinal.omega0 * ρ0, ξ ≤ (π ν.toZFSet).rank) :
    Order.IsSuccLimit ρ0 := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit ρ0 with h0 | ⟨γ, hγ⟩ | hLim
  · exact False.elim (hρ0.ne' h0)
  · have hγlt : γ < ρ0 := hγ ▸ Order.lt_succ γ
    have hωγlt : Ordinal.omega0 * γ < Ordinal.omega0 * ρ0 :=
      mul_lt_mul_of_pos_left hγlt Ordinal.omega0_pos
    set o : Ordinal.{u} := (π (Ordinal.omega0 * γ).toZFSet).rank
    have hoLt : o < Ordinal.omega0 * τ := (hπ.map_rank_toZFSet hρ0 hωγlt).1
    have hoω : o + Ordinal.omega0 < Ordinal.omega0 * τ := by
      have hmem : o.toZFSet ∈ jensen τ := toZFSet_mem_jensen_iff.mpr hoLt
      rw [jensen_of_isSuccLimit hτLim, mem_iUnion] at hmem
      obtain ⟨⟨σ, hστ⟩, hoσ⟩ := hmem
      have hoσ' : o < Ordinal.omega0 * σ := toZFSet_mem_jensen_iff.mp hoσ
      have h1 : o + Ordinal.omega0 ≤ Ordinal.omega0 * σ + Ordinal.omega0 :=
        add_le_add_left hoσ'.le Ordinal.omega0
      have h2 : Ordinal.omega0 * σ + Ordinal.omega0 = Ordinal.omega0 * Order.succ σ := by
        rw [Order.succ_eq_add_one, mul_add, mul_one]
      exact (h1.trans_eq h2).trans_lt
        (mul_lt_mul_of_pos_left (hτLim.succ_lt hστ) Ordinal.omega0_pos)
    obtain ⟨ν, hνlt, hle⟩ := hCof (o + Ordinal.omega0) hoω
    have hνlt' : ν < Ordinal.omega0 * γ + Ordinal.omega0 := by
      have hEq : Ordinal.omega0 * ρ0 = Ordinal.omega0 * γ + Ordinal.omega0 := by
        rw [← hγ, Order.succ_eq_add_one, mul_add, mul_one]
      exact hEq ▸ hνlt
    have hνge : Ordinal.omega0 * γ ≤ ν := by
      by_contra hlt
      have h1 := (hπ.map_rank_lt_iff hρ0 hνlt hωγlt).mpr (lt_of_not_ge hlt)
      have h2 : o < o + Ordinal.omega0 :=
        lt_add_of_pos_right o Ordinal.omega0_pos
      exact (h1.trans h2).not_ge hle
    have hdiff : ν - Ordinal.omega0 * γ < Ordinal.omega0 := by
      by_contra hge
      have h1 := add_le_add_right (not_lt.mp hge) (Ordinal.omega0 * γ)
      rw [Ordinal.add_sub_cancel_of_le hνge] at h1
      exact hνlt'.not_ge h1
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiff
    have hνEq : ν = Ordinal.omega0 * γ + (k : Ordinal.{u}) := by
      rw [← hk, Ordinal.add_sub_cancel_of_le hνge]
    have hMap := hπ.map_ord_add_nat hρ0 k (hνEq ▸ hνlt)
    rw [← hνEq] at hMap
    have hRank : (π ν.toZFSet).rank = o + (k : Ordinal.{u}) := by
      rw [hMap, Ordinal.rank_toZFSet]
    rw [hRank] at hle
    exact False.elim ((add_lt_add_right (Ordinal.natCast_lt_omega0 k) o).not_ge hle)
  · exact hLim

/-- Restricting a $\Sigma_1$-embedding `π : ⟨jensen ρ0, A0⟩ ≺_{Σ₁} ⟨jensen τ, A⟩` to the bounded
hull suprema of `H0 ≺_{Σ₁} ⟨jensen ρ0, A0⟩` and `H = π '' H0` yields a $\Sigma_1$-embedding
`⟨jensen (hullSupOrd H0), A0 ∩ jensen (hullSupOrd H0)⟩ ≺_{Σ₁} ⟨jensen (hullSupOrd H), A ∩ ...⟩`. -/
theorem isSigma1EmbA_restrict_hullSupOrd {ρ0 τ : Ordinal.{u}} {A0 A H0 H : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hτ : 0 < τ) (hπ : IsSigma1EmbA ρ0 A0 τ A π)
    (hH0 : IsSigma1SubA ρ0 A0 H0) (hH : IsSigma1SubA τ A H)
    (hImg : ∀ y : ZFSet.{u}, y ∈ H ↔ ∃ x ∈ H0, π x = y)
    (hBdd0 : hullSupOrd H0 < ρ0) (hBdd : hullSupOrd H < τ) :
    IsSigma1EmbA (hullSupOrd H0) (A0 ∩ {z | z ∈ jensen (hullSupOrd H0)})
      (hullSupOrd H) (A ∩ {z | z ∈ jensen (hullSupOrd H)}) π := by
  set τ0 := hullSupOrd H0
  set τ1 := hullSupOrd H
  set A0' : Set ZFSet.{u} := A0 ∩ {z | z ∈ jensen τ0}
  set A1' : Set ZFSet.{u} := A ∩ {z | z ∈ jensen τ1}
  have hτ0Pos : 0 < τ0 := hullSupOrd_pos_of_isSigma1SubA hρ0 hH0
  have hτ1Pos : 0 < τ1 := hullSupOrd_pos_of_isSigma1SubA hτ hH
  have hAgr0 : ∀ t ∈ jensen τ0, t ∈ A0' ↔ t ∈ A0 := fun t ht ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
  have hAgr1 : ∀ t ∈ jensen τ1, t ∈ A1' ↔ t ∈ A := fun t ht ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
  have hMapMem : ∀ x ∈ jensen τ0, π x ∈ jensen τ1 := by
    intro x hx
    obtain ⟨ν, hνlt, hxν⟩ := exists_sStage_of_mem_jensen hτ0Pos hx
    obtain ⟨o, hoLt, hνo, hoH0⟩ := hullSupOrd_ords_cofinal hρ0 hH0 hBdd0 ν hνlt
    have hoρ0 : o < Ordinal.omega0 * ρ0 :=
      hoLt.trans (mul_lt_mul_of_pos_left hBdd0 Ordinal.omega0_pos)
    have hπoH : π o.toZFSet ∈ H := (hImg _).mpr ⟨o.toZFSet, hoH0, rfl⟩
    have hπoOrd : (π o.toZFSet).rank < Ordinal.omega0 * τ1 := by
      have h1 : π o.toZFSet ∈ jensen τ1 := subset_jensen_hullSupOrd ⟨τ, hH.1⟩ _ hπoH
      rw [← (hπ.map_rank_toZFSet hρ0 hoρ0).2] at h1
      exact toZFSet_mem_jensen_iff.mp h1
    have hxS : x ∈ sStage o := sStage_subset_of_le hνo hxν
    have hπxS : π x ∈ sStage (π o.toZFSet).rank := by
      rw [← hπ.map_sStage hρ0 hoρ0]
      exact (hπ.mem_iff hρ0 (jensen_subset_of_le hBdd0.le hx)
        (sStage_sOrder_mem_jensen hoρ0).1).mp hxS
    exact sStage_omega0_mul τ1 ▸ sStage_subset_of_le hπoOrd.le hπxS
  refine ⟨hMapMem, fun m φ xs hxs ↦ ?_⟩
  have hxsρ0 : ∀ i, xs i ∈ jensen ρ0 := fun i ↦ jensen_subset_of_le hBdd0.le (hxs i)
  constructor
  · rintro ⟨z, hzτ0, hEval⟩
    have hzρ0 : z ∈ jensen ρ0 := jensen_subset_of_le hBdd0.le hzτ0
    have hEval0 : φ.Eval A0 (Fin.snoc xs z) :=
      (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ0) hAgr0 φ
        (fun i ↦ by cases i using Fin.lastCases <;> simp [hzτ0, hxs])).mp hEval
    have hEval1 : φ.Eval A (Fin.snoc (π ∘ xs) (π z)) := by
      have hcomp : π ∘ Fin.snoc xs z = Fin.snoc (π ∘ xs) (π z) :=
        funext fun i ↦ by cases i using Fin.lastCases <;> simp
      rw [← hcomp]
      exact (hπ.eval_delta0 hρ0 φ
        (fun i ↦ by cases i using Fin.lastCases <;> simp [hzρ0, hxsρ0])).mp hEval0
    refine ⟨π z, hMapMem z hzτ0,
      (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ1) hAgr1 φ (fun i ↦ by
        cases i using Fin.lastCases <;> simp [hMapMem, hzτ0, hxs])).mpr hEval1⟩
  · rintro ⟨z, hzτ1, hEval⟩
    obtain ⟨ν, hνlt, hzν⟩ := exists_sStage_of_mem_jensen hτ1Pos hzτ1
    obtain ⟨o', ho'Lt, hνo', ho'H⟩ := hullSupOrd_ords_cofinal hτ hH hBdd ν hνlt
    obtain ⟨x₀, hx₀H0, hπx₀⟩ := (hImg _).mp ho'H
    have hx₀ρ0 : x₀ ∈ jensen ρ0 := hH0.1 _ hx₀H0
    have hx₀Ord : x₀.IsOrdinal := by
      have h1 : d0AIsOrdinal.{u}.Eval A ![π x₀] := by
        rw [hπx₀]; exact (eval_d0A_isOrdinal A).mpr (isOrdinal_toZFSet o')
      have hcomp : π ∘ ![x₀] = ![π x₀] := funext fun i ↦ by match i with | 0 => rfl
      rw [← hcomp] at h1
      exact (eval_d0A_isOrdinal A0).mp ((hπ.eval_delta0 hρ0 d0AIsOrdinal
        (fun i ↦ by match i with | 0 => exact hx₀ρ0)).mpr h1)
    obtain ⟨o0, ho0Eq⟩ : ∃ o0 : Ordinal.{u}, o0.toZFSet = x₀ := ⟨x₀.rank, hx₀Ord.toZFSet_rank_eq⟩
    subst ho0Eq
    have ho0τ0 : o0 < Ordinal.omega0 * τ0 :=
      toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨ρ0, hH0.1⟩ _ hx₀H0)
    have ho0ρ0 : o0 < Ordinal.omega0 * ρ0 :=
      ho0τ0.trans (mul_lt_mul_of_pos_left hBdd0 Ordinal.omega0_pos)
    have hπS : π (sStage o0) = sStage o' := by
      rw [hπ.map_sStage hρ0 ho0ρ0, hπx₀, Ordinal.rank_toZFSet]
    have hEvalA : φ.Eval A (Fin.snoc (π ∘ xs) z) :=
      (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ1) hAgr1 φ (fun i ↦ by
        cases i using Fin.lastCases <;> simp [hMapMem, hzτ1, hxs])).mp hEval
    -- Express `∃ z ∈ sStage o0, φ(xs, z)` as a `Delta0A (m + 1)` formula and reflect via `hπ`.
    let ψ : Delta0A (m + 1) :=
      Delta0A.bdEx (Fin.last m) (φ.mapVars (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc)
        (Fin.last (m + 1))))
    have hψEval : ∀ (B : Set ZFSet.{u}) (ys : Fin m → ZFSet.{u}) (S : ZFSet.{u}),
        ψ.Eval B (Fin.snoc ys S) ↔ ∃ z ∈ S, φ.Eval B (Fin.snoc ys z) := by
      intro B ys S
      simp only [ψ, Delta0A.eval_bdEx, Delta0A.mapVars_eval, Fin.snoc_last]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ iff_of_eq (congrArg (φ.Eval B) ?_)
      exact funext fun i ↦ by cases i using Fin.lastCases <;> simp
    have hψTrue : ψ.Eval A (π ∘ Fin.snoc xs (sStage o0)) := by
      have hcomp : π ∘ Fin.snoc xs (sStage o0) = Fin.snoc (π ∘ xs) (sStage o') :=
        funext fun i ↦ by cases i using Fin.lastCases with | last => simp [hπS] | cast j => simp
      rw [hcomp, hψEval]
      exact ⟨z, sStage_subset_of_le hνo' hzν, hEvalA⟩
    have hψ0 : ψ.Eval A0 (Fin.snoc xs (sStage o0)) :=
      (hπ.eval_delta0 hρ0 ψ (fun i ↦ by
        cases i using Fin.lastCases <;>
          simp [(sStage_sOrder_mem_jensen ho0ρ0).1, hxsρ0])).mpr hψTrue
    obtain ⟨w, hwS, hwEval⟩ := (hψEval A0 xs (sStage o0)).mp hψ0
    have hwτ0 : w ∈ jensen τ0 := sStage_omega0_mul τ0 ▸ sStage_subset_of_le ho0τ0.le hwS
    exact ⟨w, hwτ0, (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ0) hAgr0 φ
      (fun i ↦ by cases i using Fin.lastCases <;> simp [hwτ0, hxs])).mpr hwEval⟩

/-! ### 2. Iterated Upward Extension with Exact Ranges at Every Tower Level -/

/-- **Iterated Upward Extension (Full Reduct Level) with Exact Range Characterization**:
identical to `exists_iterated_upward_extension_full`, additionally recording at every `j < k`
that the range of `π₀` on `jensen (reductTower β0 j).1` equals
`StrictHullA ρ_j A_j (π₀ '' jensen (reductTower β0 (j + 1)).1 ∪ reductParam ρ_j A_j)`. -/
theorem exists_iterated_upward_extension_full_ranges {β τ : Ordinal.{u}} {A0 : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hβ : 0 < β) : ∀ (k : ℕ),
    0 < τ → (∀ x ∈ A0, x ∈ jensen τ) →
    IsSigma1EmbA τ A0 (reductTower β k).1 (reductTower β k).2 π →
    ∃ (β0 : Ordinal.{u}) (π₀ : ZFSet.{u} → ZFSet.{u}),
      0 < β0 ∧ β0 ≤ β ∧ IsSigma1EmbA β0 ∅ β ∅ π₀ ∧
      reductTower β0 k = (τ, A0) ∧
      (∀ x ∈ jensen τ, x ∈ jensen β0 ∧ π₀ x = π x) ∧
      (∀ j < k, IsSigma1EmbA (reductTower β0 j).1 (reductTower β0 j).2
        (reductTower β j).1 (reductTower β j).2 π₀) ∧
      (∀ j < k, mapOrdList π₀ (reductParam (reductTower β0 j).1 (reductTower β0 j).2) =
        reductParam (reductTower β j).1 (reductTower β j).2) ∧
      (∀ j < k, ∀ y : ZFSet.{u},
        (∃ x ∈ jensen (reductTower β0 j).1, π₀ x = y) ↔
          y ∈ StrictHullA (reductTower β j).1 (reductTower β j).2
            (π₀ '' {z | z ∈ jensen (reductTower β0 (j + 1)).1} ∪
              {z | ∃ o ∈ reductParam (reductTower β j).1 (reductTower β j).2, z = o.toZFSet}))
  | 0, hτ, hA0sub, hπ => by
    rw [reductTower_zero] at hπ; dsimp only at hπ
    have hA0e : A0 = ∅ := by
      ext x; constructor
      · intro hx; exact (hπ.pred_iff hτ (hA0sub x hx)).mp hx
      · exact False.elim
    refine ⟨τ, π, hτ, ?_, hA0e ▸ hπ, by rw [reductTower_zero, hA0e],
      fun x hx ↦ ⟨hx, rfl⟩, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    by_contra hlt
    have hβτ : β < τ := lt_of_not_ge hlt
    have hωlt := mul_lt_mul_of_pos_left hβτ Ordinal.omega0_pos
    have hMap := hπ.map_rank_toZFSet hτ hωlt
    exact hMap.1.not_ge (hπ.ord_le_map hτ hωlt hMap.2.symm)
  | k + 1, hτ, hA0sub, hπ => by
    set ρk := (reductTower β k).1; set Ak := (reductTower β k).2
    have hA'eq : (reductTower β (k + 1)).2 =
        reductPred ρk Ak ∩ {z | z ∈ jensen (reductOrd ρk Ak)} := by
      ext z; simp only [reductTower_succ, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hz ↦ ⟨hz, (reductTower_amenable hβ (k + 1)).1 z hz⟩, fun h ↦ h.1⟩
    obtain ⟨τk, A0k, πk, p0k, hτk_pos, _, hA0k_am, hπk, hAgreeK, hRedOrd, _, hParamK,
      hMapK, hRedPred, hRanK⟩ :=
      exists_upward_extension_reduct (reductTower_pos hβ k) (reductTower_amenable hβ k)
        (reductTower_hasParam hβ k) (reductTower_pos hβ (k + 1)) le_rfl hA'eq
        (reductTower_amenable hβ (k + 1)) hτ hA0sub hπ
    obtain ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowK, hAgree0, hEmb0, hMap0, hRan0⟩ :=
      exists_iterated_upward_extension_full_ranges hβ k hτk_pos hA0k_am.1 hπk
    have hTowK1 : reductTower β0 (k + 1) = (τ, A0) := by
      rw [reductTower_succ, hTowK, hRedOrd, hRedPred]
    refine ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowK1,
      fun x hxτ ↦ let ⟨hxτk, hπkx⟩ := hAgreeK x hxτ; let ⟨hxβ0, hπ₀x⟩ := hAgree0 x hxτk;
        ⟨hxβ0, hπ₀x.trans hπkx⟩, ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hEmb0 j hlt
      · rw [hTowK]
        refine ⟨fun x hx ↦ (hAgree0 x hx).2 ▸ hπk.1 x hx, fun m φ xs hxs ↦ ?_⟩
        have hEqComp : π₀ ∘ xs = πk ∘ xs := funext fun i ↦ (hAgree0 (xs i) (hxs i)).2
        rw [hEqComp]; exact hπk.2 m φ xs hxs
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hMap0 j hlt
      · rw [hTowK, hParamK]
        have hCon : mapOrdList π₀ p0k = mapOrdList πk p0k := mapOrdList_congr fun o ho ↦
          (hAgree0 o.toZFSet (toZFSet_mem_jensen_iff.mpr
            (reductParam_lt τk A0k o (hParamK.symm ▸ ho)))).2
        rw [hCon, hMapK]
    · intro j hj y
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hRan0 j hlt y
      · rw [hTowK, hTowK1]
        have hImgEq : π₀ '' {z | z ∈ jensen τ} = π '' {z | z ∈ jensen τ} := by
          ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
          exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, by
              have h1 := (hAgreeK x hx).2; have h2 := (hAgree0 x (hAgreeK x hx).1).2
              rw [← h1, ← h2, hEq]⟩,
            fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, by
              have h1 := (hAgreeK x hx).2; have h2 := (hAgree0 x (hAgreeK x hx).1).2
              rw [h2, h1, hEq]⟩⟩
        rw [hImgEq]
        refine Iff.trans ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, (hAgree0 x hx).2.symm.trans hEq⟩,
          fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, (hAgree0 x hx).2.trans hEq⟩⟩ (hRanK y)

/-- **Iterated Upward Extension (Amenable Initial Segment at `k + 1`) with Exact Ranges**:
lifts `π : ⟨jensen τ, A0⟩ ≺_{Σ₁} ⟨jensen ρ', A'⟩` (for `ρ' ≤ (reductTower β (k + 1)).1`) to
`π₀ : jensen β0 ≺_{Σ₁} jensen β` with the exact `StrictHullA` range at every `j ≤ k`. -/
theorem exists_iterated_upward_extension_succ_ranges {β ρ' τ : Ordinal.{u}} {A' A0 : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hβ : 0 < β) (k : ℕ)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ (reductTower β (k + 1)).1)
    (hA'eq : A' = (reductTower β (k + 1)).2 ∩ {z | z ∈ jensen ρ'})
    (hA'am : IsAmenable ρ' A') (hτ : 0 < τ) (hA0sub : ∀ x ∈ A0, x ∈ jensen τ)
    (hπ : IsSigma1EmbA τ A0 ρ' A' π) :
    ∃ (β0 : Ordinal.{u}) (π₀ : ZFSet.{u} → ZFSet.{u}),
      0 < β0 ∧ β0 ≤ β ∧ IsSigma1EmbA β0 ∅ β ∅ π₀ ∧
      reductTower β0 (k + 1) = (τ, A0) ∧
      (∀ x ∈ jensen τ, x ∈ jensen β0 ∧ π₀ x = π x) ∧
      (∀ j ≤ k, IsSigma1EmbA (reductTower β0 j).1 (reductTower β0 j).2
        (reductTower β j).1 (reductTower β j).2 π₀) ∧
      (∀ j ≤ k, mapOrdList π₀ (reductParam (reductTower β0 j).1 (reductTower β0 j).2) =
        reductParam (reductTower β j).1 (reductTower β j).2) ∧
      (∀ j ≤ k, ∀ y : ZFSet.{u},
        (∃ x ∈ jensen (reductTower β0 j).1, π₀ x = y) ↔
          y ∈ StrictHullA (reductTower β j).1 (reductTower β j).2
            (π₀ '' {z | z ∈ jensen (reductTower β0 (j + 1)).1} ∪
              {z | ∃ o ∈ reductParam (reductTower β j).1 (reductTower β j).2, z = o.toZFSet})) := by
  set ρk := (reductTower β k).1; set Ak := (reductTower β k).2
  obtain ⟨τk, A0k, πk, p0k, hτk_pos, _, hA0k_am, hπk, hAgreeK, hRedOrd, _, hParamK,
    hMapK, hRedPred, hRanK⟩ :=
    exists_upward_extension_reduct (reductTower_pos hβ k) (reductTower_amenable hβ k)
      (reductTower_hasParam hβ k) hρ'pos hρ'le hA'eq hA'am hτ hA0sub hπ
  obtain ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowK, hAgree0, hEmb0, hMap0, hRan0⟩ :=
    exists_iterated_upward_extension_full_ranges hβ k hτk_pos hA0k_am.1 hπk
  have hTowK1 : reductTower β0 (k + 1) = (τ, A0) := by
    rw [reductTower_succ, hTowK, hRedOrd, hRedPred]
  refine ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowK1,
    fun x hxτ ↦ let ⟨hxτk, hπkx⟩ := hAgreeK x hxτ; let ⟨hxβ0, hπ₀x⟩ := hAgree0 x hxτk;
      ⟨hxβ0, hπ₀x.trans hπkx⟩, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hTowK]
      refine ⟨fun x hx ↦ (hAgree0 x hx).2 ▸ hπk.1 x hx, fun m φ xs hxs ↦ ?_⟩
      have hEqComp : π₀ ∘ xs = πk ∘ xs := funext fun i ↦ (hAgree0 (xs i) (hxs i)).2
      rw [hEqComp]; exact hπk.2 m φ xs hxs
    · exact hEmb0 j hlt
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hTowK, hParamK]
      have hCon : mapOrdList π₀ p0k = mapOrdList πk p0k := mapOrdList_congr fun o ho ↦
        (hAgree0 o.toZFSet (toZFSet_mem_jensen_iff.mpr
          (reductParam_lt τk A0k o (hParamK.symm ▸ ho)))).2
      rw [hCon, hMapK]
    · exact hMap0 j hlt
  · intro j hj y
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hTowK, hTowK1]
      have hImgEq : π₀ '' {z | z ∈ jensen τ} = π '' {z | z ∈ jensen τ} := by
        ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, by
            have h1 := (hAgreeK x hx).2; have h2 := (hAgree0 x (hAgreeK x hx).1).2
            rw [← h1, ← h2, hEq]⟩,
          fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, by
            have h1 := (hAgreeK x hx).2; have h2 := (hAgree0 x (hAgreeK x hx).1).2
            rw [h2, h1, hEq]⟩⟩
      rw [hImgEq]
      refine Iff.trans ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, (hAgree0 x hx).2.symm.trans hEq⟩,
        fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, (hAgree0 x hx).2.trans hEq⟩⟩ (hRanK y)
    · exact hRan0 j hlt y

/-! ### 3. $J_1$-Parameterized Tower $\Delta_1$ Compression (`IsTowerHFD1`) -/

/-- An `m`-ary relation is $\Sigma_1(A_k)$ on `(reductTower β k)` with a single parameter
`c ∈ jensen 1` (hence lying in every `IsSigma1SubA` containing `jensen 1`). -/
def IsTowerHFS1 (β : Ordinal.{u}) (k m : ℕ) (R : (Fin m → ZFSet.{u}) → Prop) : Prop :=
  ∃ (φ : Delta0A (m + 2)) (c : ZFSet.{u}),
    c ∈ jensen (1 : Ordinal.{u}) ∧
    ∀ xs : Fin m → ZFSet.{u}, (∀ i, xs i ∈ jensen (reductTower β k).1) →
      (R xs ↔ ∃ z ∈ jensen (reductTower β k).1,
        φ.Eval (reductTower β k).2 (Fin.snoc (Fin.cons c xs) z))

/-- An `m`-ary relation is $\Delta_1(A_k)$ on `(reductTower β k)` with parameters in `jensen 1`. -/
def IsTowerHFD1 (β : Ordinal.{u}) (k m : ℕ) (R : (Fin m → ZFSet.{u}) → Prop) : Prop :=
  IsTowerHFS1 β k m R ∧ IsTowerHFS1 β k m (fun xs ↦ ¬ R xs)

@[simp] theorem isTowerHFD1_not_iff {β : Ordinal.{u}} {k m : ℕ}
    {R : (Fin m → ZFSet.{u}) → Prop} :
    IsTowerHFD1 β k m (fun xs ↦ ¬ R xs) ↔ IsTowerHFD1 β k m R := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    obtain ⟨φ, c, hc, hφ⟩ := h2
    exact ⟨φ, c, hc, fun xs hxs ↦ (not_not.symm).trans (hφ xs hxs)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    obtain ⟨φ, c, hc, hφ⟩ := h1
    exact ⟨φ, c, hc, fun xs hxs ↦ not_not.trans (hφ xs hxs)⟩

/-- **Parameter-free Master Compression**: any $\Sigma_1(A_k)$ relation defined from
`ordListToTuple (reductParam ρ_k A_k)` plus a parameter `c ∈ jensen 1` compresses to
`IsTowerHFD1 β (k + 1) m R` (still with parameter in `jensen 1`). -/
theorem isTowerHFD1_succ_of_reductParam_s1 {β : Ordinal.{u}} (hβ : 0 < β) (k m : ℕ)
    {R : (Fin m → ZFSet.{u}) → Prop} (φ : Delta0A (m + 3)) {c : ZFSet.{u}}
    (hc : c ∈ jensen (1 : Ordinal.{u}))
    (hR : ∀ xs : Fin m → ZFSet.{u}, (∀ i, xs i ∈ jensen (reductTower β (k + 1)).1) →
      (R xs ↔ ∃ z ∈ jensen (reductTower β k).1,
        φ.Eval (reductTower β k).2
          (Fin.snoc (Fin.cons (ordListToTuple (reductParam (reductTower β k).1
            (reductTower β k).2)) (Fin.cons c xs)) z))) :
    IsTowerHFD1 β (k + 1) m R := by
  set ρk := (reductTower β k).1
  set Ak := (reductTower β k).2
  set ρ1 := (reductTower β (k + 1)).1
  set A1 := (reductTower β (k + 1)).2
  have hρ1 : 0 < ρ1 := reductTower_pos hβ (k + 1)
  have hrc1 := isRudClosedSet_jensen_of_pos hρ1
  have hrcOne := isRudClosedSet_jensen_of_pos (zero_lt_one : (0 : Ordinal.{u}) < 1)
  have hc1 : c ∈ jensen ρ1 := jensen_subset_of_le (Order.one_le_iff_pos.mpr hρ1) hc
  -- Pack `Fin.cons c xs` into `vecToTuple (Fin.cons c xs) = pair c (vecToTuple xs)`.
  let fOrd : Fin (m + 3) → Fin ((m + 1) + 2) :=
    Fin.snoc (Fin.cases (Fin.natAdd (m + 1) (0 : Fin 2)) (fun i : Fin (m + 1) ↦ Fin.castAdd 2 i))
      (Fin.natAdd (m + 1) (1 : Fin 2))
  obtain ⟨ψ1, hψ1⟩ := exists_delta0A_pack_vec (n := m + 1) (k := 2) (φ.mapVars fOrd)
  let ψ : Delta0A 3 := ψ1.mapVars ![1, 0, 2]
  have hψ : ∀ (xs : Fin m → ZFSet.{u}) (z : ZFSet.{u}),
      ψ.Eval Ak ![ordListToTuple (reductParam ρk Ak), pair c (vecToTuple xs), z] ↔
        φ.Eval Ak (Fin.snoc (Fin.cons (ordListToTuple (reductParam ρk Ak)) (Fin.cons c xs)) z) := by
    intro xs z
    have hVec : ![ordListToTuple (reductParam ρk Ak), pair c (vecToTuple xs), z] ∘ ![1, 0, 2] =
        Fin.cons (vecToTuple (Fin.cons c xs)) ![ordListToTuple (reductParam ρk Ak), z] :=
      funext fun r ↦ by match r with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [Delta0A.mapVars_eval, hVec, hψ1, Delta0A.mapVars_eval]
    refine iff_of_eq (congrArg (φ.Eval Ak) (funext fun r ↦ ?_))
    cases r using Fin.lastCases with
    | last => simp [fOrd, Fin.append_right]
    | cast r1 =>
      cases r1 using Fin.cases with
      | zero => simp [fOrd, Fin.append_right]
      | succ i =>
        simp only [Function.comp_apply, fOrd, Fin.snoc_castSucc, Fin.cases_succ, Fin.cons_succ]
        exact Fin.append_left (Fin.cons c xs) ![ordListToTuple (reductParam ρk Ak), z] i
  have hMC : ∀ xs : Fin m → ZFSet.{u}, (∀ i, xs i ∈ jensen ρ1) →
      (R xs ↔ pair ψ.toZFCode.{u} (pair c (vecToTuple xs)) ∈ A1) := by
    intro xs hxs
    have hPair1 : pair c (vecToTuple xs) ∈ jensen ρ1 :=
      hrc1.pair_mem hc1 (vecToTuple_mem_jensen hρ1 xs hxs)
    rw [hR xs hxs]
    have hEq1 : (∃ z ∈ jensen ρk,
        φ.Eval Ak (Fin.snoc (Fin.cons (ordListToTuple (reductParam ρk Ak)) (Fin.cons c xs)) z)) ↔
        (∃ z ∈ jensen ρk,
          ψ.Eval Ak ![ordListToTuple (reductParam ρk Ak), pair c (vecToTuple xs), z]) :=
      exists_congr fun z ↦ and_congr Iff.rfl (hψ xs z).symm
    rw [hEq1]
    change _ ↔ pair ψ.toZFCode.{u} (pair c (vecToTuple xs)) ∈ reductPred ρk Ak
    rw [reductPred_def]
    constructor
    · intro hEx
      exact ⟨hrc1.pair_mem (ψ.toZFCode_mem_jensen hρ1) hPair1, ψ, pair c (vecToTuple xs),
        hPair1, rfl, hEx⟩
    · rintro ⟨_, ψ', x', _, hEq, hEx⟩
      obtain ⟨h1, h2⟩ := pair_inj.mp hEq
      have hψEq : ψ' = ψ := Delta0A.toZFCode_injective h1.symm
      subst hψEq; subst h2; exact hEx
  -- Build `eqForm : Delta0A (m + 2)` testing `p = pair ψ.toZFCode (pair c (vecToTuple xs))`
  -- with parameter `pair ψ.toZFCode c ∈ jensen 1`.
  obtain ⟨θTup, hθTup⟩ := exists_delta0A_eq_vecToTuple.{u} m
  let idxC : Fin (m + 10) := ⟨0, by omega⟩
  let idxP : Fin (m + 10) := ⟨m + 1, by omega⟩
  let idxC0 : Fin (m + 10) := ⟨m + 3, by omega⟩
  let idxA0 : Fin (m + 10) := ⟨m + 5, by omega⟩
  let idxQ : Fin (m + 10) := ⟨m + 7, by omega⟩
  let idxT : Fin (m + 10) := ⟨m + 9, by omega⟩
  let fTup : Fin (m + 1) → Fin (m + 10) :=
    Fin.cases idxT (fun i : Fin m ↦ ⟨i.val + 1, by omega⟩)
  let eqBody : Delta0A (m + 10) :=
    (d0AEqPair.mapVars ![idxC, idxC0, idxA0]).and <|
      (d0AEqPair.mapVars ![idxP, idxC0, idxQ]).and <|
        (d0AEqPair.mapVars ![idxQ, idxA0, idxT]).and (θTup.mapVars fTup)
  let eqForm : Delta0A (m + 2) :=
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 2, by omega⟩ <|
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 4, by omega⟩ <|
    Delta0A.bdEx ⟨m + 1, by omega⟩ <| Delta0A.bdEx ⟨m + 6, by omega⟩ <|
    Delta0A.bdEx ⟨m + 7, by omega⟩ <| Delta0A.bdEx ⟨m + 8, by omega⟩ eqBody
  let c₀ : ZFSet.{u} := ψ.toZFCode.{u}
  have hc₀One : c₀ ∈ jensen (1 : Ordinal.{u}) := ψ.toZFCode_mem_jensen zero_lt_one
  have hcPairOne : pair c₀ c ∈ jensen (1 : Ordinal.{u}) := hrcOne.pair_mem hc₀One hc
  have hEqEval : ∀ (xs : Fin m → ZFSet.{u}) (p : ZFSet.{u}),
      eqForm.Eval A1 (Fin.snoc (Fin.cons (pair c₀ c) xs) p) ↔
        p = pair c₀ (pair c (vecToTuple xs)) := by
    intro xs p
    simp only [eqForm, eqBody, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    have hSnoc : ∀ {N : ℕ} (f : Fin N → ZFSet.{u}) (v : ZFSet.{u}) (k : ℕ) (hk : k < N + 1)
        (h : k < N), Fin.snoc (α := fun _ ↦ ZFSet.{u}) f v ⟨k, hk⟩ = f ⟨k, h⟩ :=
      fun {N} f v k hk h ↦ by simp only [Fin.snoc, h, ↓reduceDIte, cast_eq]; rfl
    have hSnocLast : ∀ {N : ℕ} (f : Fin N → ZFSet.{u}) (v : ZFSet.{u}) (k : ℕ) (hk : k < N + 1),
        k = N → Fin.snoc (α := fun _ ↦ ZFSet.{u}) f v ⟨k, hk⟩ = v :=
      fun {N} f v k hk h ↦ by
        rw [show (⟨k, hk⟩ : Fin (N + 1)) = Fin.last N from Fin.ext h, Fin.snoc_last]
    have hComp : ∀ w₁ c' w₂ a' u₁ q v₁ t : ZFSet.{u},
        let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons (pair c₀ c) xs) p) w₁) c') w₂) a')
            u₁) q) v₁) t
        env ∘ ![idxC, idxC0, idxA0] = ![pair c₀ c, c', a'] ∧
        env ∘ ![idxP, idxC0, idxQ] = ![p, c', q] ∧
        env ∘ ![idxQ, idxA0, idxT] = ![q, a', t] ∧
        env ∘ fTup = Fin.cons t xs := by
      intro w₁ c' w₂ a' u₁ q v₁ t
      let env : Fin (m + 10) → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons (pair c₀ c) xs) p) w₁) c') w₂) a')
            u₁) q) v₁) t
      have hC : env idxC = pair c₀ c := by
        dsimp only [env, idxC]; repeat (rw [hSnoc]; swap; · omega)
        rfl
      have hP : env idxP = p := by
        dsimp only [env, idxP]; repeat (rw [hSnoc]; swap; · omega)
        apply hSnocLast; omega
      have hC0 : env idxC0 = c' := by
        dsimp only [env, idxC0]; repeat (rw [hSnoc]; swap; · omega)
        apply hSnocLast; omega
      have hA0 : env idxA0 = a' := by
        dsimp only [env, idxA0]; repeat (rw [hSnoc]; swap; · omega)
        apply hSnocLast; omega
      have hQ : env idxQ = q := by
        dsimp only [env, idxQ]; repeat (rw [hSnoc]; swap; · omega)
        apply hSnocLast; omega
      have hT : env idxT = t := by
        dsimp only [env, idxT]; apply hSnocLast; omega
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with | 0 => exact hC | 1 => exact hC0 | 2 => exact hA0
      · match r with | 0 => exact hP | 1 => exact hC0 | 2 => exact hQ
      · match r with | 0 => exact hQ | 1 => exact hA0 | 2 => exact hT
      · cases r using Fin.cases with
        | zero => exact hT
        | succ i =>
          dsimp only [Function.comp_apply, fTup, Fin.cases_succ, env]
          repeat (rw [hSnoc]; swap; · omega)
          exact (Fin.cons_succ (α := fun _ ↦ ZFSet.{u}) (pair c₀ c) xs i).trans
            (Fin.cons_succ (α := fun _ ↦ ZFSet.{u}) t xs i).symm
    constructor
    · rintro ⟨w₁, _, c', _, w₂, _, a', _, u₁, _, q, _, v₁, _, t, _, h1, h2, h3, h4⟩
      obtain ⟨hA, hB, hC, hD⟩ := hComp w₁ c' w₂ a' u₁ q v₁ t
      rw [hA, eval_d0A_eq_pair] at h1
      rw [hB, eval_d0A_eq_pair] at h2
      rw [hC, eval_d0A_eq_pair] at h3
      rw [hD, hθTup] at h4
      obtain ⟨rfl, rfl⟩ := pair_inj.mp h1
      rw [h2, h3, h4]
    · rintro rfl
      refine ⟨{c₀}, by (rw [hSnoc]; swap; · omega); change {c₀} ∈ pair c₀ c; simp [pair],
        c₀, by (rw [hSnocLast]; swap; · omega); simp,
        {c₀, c}, by repeat (rw [hSnoc]; swap; · omega)
                    change {c₀, c} ∈ pair c₀ c; simp [pair],
        c, by (rw [hSnocLast]; swap; · omega); simp,
        {c₀, pair c (vecToTuple xs)},
        by repeat (rw [hSnoc]; swap; · omega)
           (rw [hSnocLast]; swap; · omega); simp [pair],
        pair c (vecToTuple xs), by (rw [hSnocLast]; swap; · omega); simp,
        {c, vecToTuple xs}, by (rw [hSnocLast]; swap; · omega); simp [pair],
        vecToTuple xs, by (rw [hSnocLast]; swap; · omega); simp, ?_⟩
      obtain ⟨hA, hB, hC, hD⟩ := hComp {c₀} c₀ {c₀, c} c
        {c₀, pair c (vecToTuple xs)} (pair c (vecToTuple xs)) {c, vecToTuple xs} (vecToTuple xs)
      rw [hA, hB, hC, hD, eval_d0A_eq_pair, eval_d0A_eq_pair, eval_d0A_eq_pair, hθTup]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨eqForm.and (Delta0A.pred (Fin.last (m + 1))), pair c₀ c, hcPairOne, fun xs hxs ↦ ?_⟩,
    ⟨eqForm.and (Delta0A.pred (Fin.last (m + 1))).not, pair c₀ c, hcPairOne, fun xs hxs ↦ ?_⟩⟩
  · rw [hMC xs hxs]
    have hpMem : pair c₀ (pair c (vecToTuple xs)) ∈ jensen ρ1 :=
      hrc1.pair_mem (jensen_subset_of_le (Order.one_le_iff_pos.mpr hρ1) hc₀One)
        (hrc1.pair_mem hc1 (vecToTuple_mem_jensen hρ1 xs hxs))
    constructor
    · intro hIn
      refine ⟨pair c₀ (pair c (vecToTuple xs)), hpMem, ?_⟩
      simp only [Delta0A.eval_and, Delta0A.eval_pred, Fin.snoc_last]
      exact ⟨(hEqEval xs _).mpr rfl, hIn⟩
    · rintro ⟨p, _, hEval⟩
      simp only [Delta0A.eval_and, Delta0A.eval_pred, Fin.snoc_last] at hEval
      rw [← (hEqEval xs p).mp hEval.1]; exact hEval.2
  · change ¬ R xs ↔ _
    rw [hMC xs hxs]
    have hpMem : pair c₀ (pair c (vecToTuple xs)) ∈ jensen ρ1 :=
      hrc1.pair_mem (jensen_subset_of_le (Order.one_le_iff_pos.mpr hρ1) hc₀One)
        (hrc1.pair_mem hc1 (vecToTuple_mem_jensen hρ1 xs hxs))
    constructor
    · intro hNotIn
      refine ⟨pair c₀ (pair c (vecToTuple xs)), hpMem, ?_⟩
      simp only [Delta0A.eval_and, Delta0A.eval_not, Delta0A.eval_pred, Fin.snoc_last]
      exact ⟨(hEqEval xs _).mpr rfl, hNotIn⟩
    · rintro ⟨p, _, hEval⟩
      simp only [Delta0A.eval_and, Delta0A.eval_not, Delta0A.eval_pred, Fin.snoc_last] at hEval
      rw [← (hEqEval xs p).mp hEval.1]; exact hEval.2

/-- One-step lifting of `IsTowerHFS1 β k m R` to `IsTowerHFD1 β (k + 1) m R`. -/
theorem isTowerHFD1_succ_of_hfs1 {β : Ordinal.{u}} (hβ : 0 < β) {k m : ℕ}
    {R : (Fin m → ZFSet.{u}) → Prop} (hR : IsTowerHFS1 β k m R) :
    IsTowerHFD1 β (k + 1) m R := by
  obtain ⟨φ, c, hc, hφ⟩ := hR
  let f : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (fun i : Fin (m + 1) ↦ i.succ.castSucc) (Fin.last (m + 2))
  refine isTowerHFD1_succ_of_reductParam_s1 hβ k m (φ.mapVars f) hc fun xs hxs ↦ ?_
  have hxsK : ∀ i, xs i ∈ jensen (reductTower β k).1 := fun i ↦
    jensen_subset_of_le (reductTower_le_succ hβ k) (hxs i)
  rw [hφ xs hxsK]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [Delta0A.mapVars_eval]
  refine iff_of_eq (congrArg (φ.Eval (reductTower β k).2) (funext fun i ↦ ?_))
  cases i using Fin.lastCases with
  | last => simp [f]
  | cast j => simp only [Function.comp_apply, f, Fin.snoc_castSucc, Fin.cons_succ]

/-- Lifting `IsTowerHFD1` upward along the reduct tower: `j ≤ n → IsTowerHFD1 β j m R →
IsTowerHFD1 β n m R`. -/
theorem isTowerHFD1_lift {β : Ordinal.{u}} (hβ : 0 < β) {j n m : ℕ} (hjn : j ≤ n)
    {R : (Fin m → ZFSet.{u}) → Prop} (hR : IsTowerHFD1 β j m R) :
    IsTowerHFD1 β n m R := by
  induction n with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjn
    subst hj0; exact hR
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
    · exact hR
    · exact isTowerHFD1_succ_of_hfs1 hβ (ih (Nat.le_of_lt_succ hlt)).1

/-! ### 4. Branch 2B Tower Escape and Reflection -/

/-- Packing a unique `StrictHullA` definition of `y ∈ StrictHullA ρ A (q ∪ p)` into a single
`Delta0A 4` formula taking `(ordListToTuple p, ordListToTuple q, y', u')`. -/
theorem exists_delta0A4_unique_of_mem_strictHullA_two_lists {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {p q : List Ordinal.{u}}
    {y : ZFSet.{u}} (hy : y ∈ StrictHullA ρ A
      ({z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet} ∪ {z : ZFSet.{u} | ∃ o ∈ p, z = o.toZFSet})) :
    ∃ θ : Delta0A 4,
      (∃ u ∈ jensen ρ, θ.Eval A ![ordListToTuple p, ordListToTuple q, y, u]) ∧
      ∀ y' ∈ jensen ρ, ∀ u ∈ jensen ρ,
        θ.Eval A ![ordListToTuple p, ordListToTuple q, y', u] → y' = y := by
  obtain ⟨hyJ, m, φ, ws, hws, u0, hu0, hev0⟩ := hy
  let pVec : Fin p.length → ZFSet.{u} := fun j ↦ (p.get j).toZFSet
  let qVec : Fin q.length → ZFSet.{u} := fun j ↦ (q.get j).toZFSet
  have hChoice : ∀ i : Fin m, ∃ idx : Fin (p.length + q.length),
      Fin.append pVec qVec idx = ws i := fun i ↦ by
    rcases (hws i).1 with ⟨o, hoq, hEq⟩ | ⟨o, hop, hEq⟩
    · obtain ⟨j, rfl⟩ := List.get_of_mem hoq
      exact ⟨Fin.natAdd p.length j, by simp [Fin.append_right, qVec, hEq]⟩
    · obtain ⟨j, rfl⟩ := List.get_of_mem hop
      exact ⟨Fin.castAdd q.length j, by simp [Fin.append_left, pVec, hEq]⟩
  choose f hf using hChoice
  let fExt : Fin (m + 2) → Fin (p.length + q.length + 2) :=
    Fin.snoc (Fin.snoc (fun i : Fin m ↦ Fin.castAdd 2 (f i))
      (Fin.natAdd (p.length + q.length) 0)) (Fin.natAdd (p.length + q.length) 1)
  let ψU : Delta0A (m + 2) := unifDelta0A.{u} φ
  obtain ⟨θ, hθ⟩ := exists_delta0A_pack_two_vecs (n := p.length) (m := q.length) (k := 2)
    (ψU.mapVars fExt)
  have hθIff : ∀ y' u' : ZFSet.{u},
      θ.Eval A ![ordListToTuple p, ordListToTuple q, y', u'] ↔
        ψU.Eval A (Fin.snoc (Fin.snoc ws y') u') := by
    intro y' u'
    have hC : Fin.cons (vecToTuple pVec) (Fin.cons (vecToTuple qVec) ![y', u']) =
        ![ordListToTuple p, ordListToTuple q, y', u'] := funext fun r ↦ by
      match r with
      | 0 => exact vecToTuple_get_eq_ordListToTuple p
      | 1 => exact vecToTuple_get_eq_ordListToTuple q
      | 2 => rfl
      | 3 => rfl
    rw [← hC, hθ, Delta0A.mapVars_eval]
    refine iff_of_eq (congrArg (ψU.Eval A) (funext fun r ↦ ?_))
    cases r using Fin.lastCases with
    | last => simp [fExt, Fin.append_right]
    | cast r1 =>
      cases r1 using Fin.lastCases with
      | last => simp [fExt, Fin.append_right]
      | cast i =>
        simp only [Function.comp_apply, fExt, Fin.snoc_castSucc]
        rw [Fin.append_left (Fin.append pVec qVec) ![y', u'] (f i)]
        exact hf i
  refine ⟨θ, ⟨u0, hu0, (hθIff y u0).mpr hev0⟩, fun y' _ u' hu'J hθ' ↦ ?_⟩
  exact unifDelta0A_unique φ hu'J hu0 ((hθIff y' u').mp hθ') hev0

/-- First projection of a Kuratowski pair in a $\Sigma_1$-elementary submodel stays in it. -/
private lemma fst_mem_of_pair_mem_isSigma1SubA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hH : IsSigma1SubA ρ A H) {a b : ZFSet.{u}} (hab : pair a b ∈ H) : a ∈ H := by
  have haJ : a ∈ jensen ρ :=
    (isTransitive_jensen ρ).mem_trans (mem_singleton.mpr rfl)
      ((isTransitive_jensen ρ).mem_trans (by simp [pair]) (hH.1 _ hab))
  have hD0Fst : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ c, xs 0 = pair (xs 1) c) := by
    have h1 := IsD0.bdEx_eq_pair (n := 2) 0 (IsD0.of_eq 0 3)
    exact h1.congr fun xs ↦ ⟨fun ⟨c, hEq⟩ ↦ ⟨xs 1, c, hEq, rfl⟩,
      fun ⟨a', c, hEq, ha'⟩ ↦ ⟨c, by change a' = xs 1 at ha'; rw [hEq, ha']⟩⟩
  exact mem_of_isSigma1SubA_isD0_unique hH hD0Fst (xs := ![pair a b])
    (fun i ↦ by match i with | 0 => exact hab) haJ ⟨b, rfl⟩
    (fun y' _ ⟨c, hEq⟩ ↦ by
      change pair a b = pair y' c at hEq; exact (pair_inj.mp hEq).1.symm)

/-- Any element `y ∈ jensen ρ` decoded by `reductDecForm` from `e ∈ sStage γ` and `p` belongs to
`StrictHullA ρ A (ω * (γ + 1) ∪ p)` (assuming `γ + 1 ≤ ρ`). -/
private lemma mem_strictHullA_of_reductDecForm_sStage {ρ γ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hγ1 : γ + 1 ≤ ρ) {p : List Ordinal.{u}}
    (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ) {e y z : ZFSet.{u}}
    (heS : e ∈ sStage γ) (hyJ : y ∈ jensen ρ) (hzJ : z ∈ jensen ρ)
    (hDec : reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
      ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z)) :
    y ∈ StrictHullA ρ A
      ({w : ZFSet.{u} | ∃ ζ < Ordinal.omega0 * (γ + 1), w = ζ.toZFSet} ∪
        {w : ZFSet.{u} | ∃ o ∈ p, w = o.toZFSet}) := by
  let X : Set ZFSet.{u} :=
    {w : ZFSet.{u} | ∃ ζ < Ordinal.omega0 * (γ + 1), w = ζ.toZFSet} ∪
      {w : ZFSet.{u} | ∃ o ∈ p, w = o.toZFSet}
  let H : Set ZFSet.{u} := StrictHullA ρ A X
  have hH : IsSigma1SubA ρ A H := strictHullA_tarskiVaught hρ
  have hJ1H : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H := fun w hw ↦
    strictHullA_mono (Set.empty_subset X) (jensen_one_subset_strictHullA_empty hρ w hw)
  have heH : e ∈ H := by
    have heJ : e ∈ jensen (γ + 1) := by
      have h1 : γ < Ordinal.omega0 * (γ + 1) :=
        (Order.succ_eq_add_one γ ▸ Order.lt_succ γ).trans_le (le_omega0_mul (γ + 1))
      exact sStage_omega0_mul (γ + 1) ▸ sStage_subset_of_le h1.le heS
    exact strictHullA_mono Set.subset_union_left (jensen_subset_strictHullA_ords hρ hγ1 e heJ)
  have hpMem : ∀ o ∈ p, o.toZFSet ∈ H := fun o ho ↦
    subset_strictHullA hρ (Or.inr ⟨o, ho, rfl⟩) (toZFSet_mem_jensen_iff.mpr (hp o ho))
  have hpTupH : ordListToTuple p ∈ H := by
    have hPairH : ∀ a b : ZFSet.{u}, a ∈ H → b ∈ H → pair a b ∈ H := fun a b ha hb ↦ by
      have haJ := hH.1 a ha; have hbJ := hH.1 b hb
      exact mem_of_isSigma1SubA_isD0_unique hH (isD0_eq_pair.relabel ![2, 0, 1]) (xs := ![a, b])
        (fun i ↦ by match i with | 0 => exact ha | 1 => exact hb)
        ((isRudClosedSet_jensen_of_pos hρ).pair_mem haJ hbJ) rfl (fun _ _ h ↦ h)
    have hEmpH : (∅ : ZFSet.{u}) ∈ H := hJ1H ∅ (isRudClosedSet_jensen_of_pos zero_lt_one).empty_mem
    have hTup : ∀ q : List Ordinal.{u}, (∀ o ∈ q, o.toZFSet ∈ H) → ordListToTuple q ∈ H := by
      intro q
      induction q with
      | nil => intro _; exact hEmpH
      | cons o rest ih =>
        intro hq
        exact hPairH o.toZFSet (ordListToTuple rest) (hq o (by simp))
          (ih fun x hx ↦ hq x (by simp [hx]))
    exact hTup p hpMem
  have hpsH : ∀ i : Fin 8,
      (![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] : Fin 8 → ZFSet.{u}) i ∈ H := fun i ↦ by
    match i with
    | 0 => exact hpTupH
    | 1 => exact hJ1H _ (natZF_mem_jensen zero_lt_one 0)
    | 2 => exact hJ1H _ (natZF_mem_jensen zero_lt_one 1)
    | 3 => exact hJ1H _ (natZF_mem_jensen zero_lt_one 2)
    | 4 => exact hJ1H _ (natZF_mem_jensen zero_lt_one 3)
    | 5 => exact hJ1H _ (natZF_mem_jensen zero_lt_one 4)
    | 6 => exact hJ1H _ (natZF_mem_jensen zero_lt_one 5)
    | 7 => exact heH
  -- Since `y` is the unique witness of `∃ z, reductDecForm(ps, y, z)`, reflect `pair y z` into `H`.
  let φP : Delta0A 9 :=
    Delta0A.bdEx (Fin.last 8) (Delta0A.bdEx (Fin.last 9)
      (Delta0A.bdEx (Fin.last 8).castSucc.castSucc (Delta0A.bdEx (Fin.last 11)
        ((d0AEqPair.mapVars ![(8 : Fin 13), 10, 12]).and
          (reductDecForm.{u}.mapVars ![0, 1, 2, 3, 4, 5, 6, 7, 10, 12])))))
  have hφP : ∀ w : ZFSet.{u},
      φP.Eval A (Fin.snoc ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] w) ↔
      ∃ y' z' : ZFSet.{u}, w = pair y' z' ∧
        reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
          ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y') z') := by
    intro w
    simp only [φP, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    constructor
    · rintro ⟨w₁, _, y', _, w₂, _, z', _, hEq, hR⟩
      have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] w) w₁) y') w₂) z' ∘
          ![(8 : Fin 13), 10, 12] = ![w, y', z'] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
      have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] w) w₁) y') w₂) z' ∘
          ![(0 : Fin 13), 1, 2, 3, 4, 5, 6, 7, 10, 12] =
          Fin.snoc (Fin.snoc ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y') z' :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
      rw [h1, eval_d0A_eq_pair] at hEq; rw [h2] at hR
      exact ⟨y', z', hEq, hR⟩
    · rintro ⟨y', z', rfl, hR⟩
      refine ⟨{y'}, by change {y'} ∈ pair y' z'; simp [pair], y',
        by change y' ∈ ({y'} : ZFSet.{u}); simp, {y', z'},
        by change {y', z'} ∈ pair y' z'; simp [pair], z',
        by change z' ∈ ({y', z'} : ZFSet.{u}); simp, ?_, ?_⟩
      · have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
              natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] (pair y' z')) {y'}) y') {y', z'}) z' ∘
            ![(8 : Fin 13), 10, 12] = ![pair y' z', y', z'] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        rw [h1, eval_d0A_eq_pair]
      · have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
              natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] (pair y' z')) {y'}) y') {y', z'}) z' ∘
            ![(0 : Fin 13), 1, 2, 3, 4, 5, 6, 7, 10, 12] =
            Fin.snoc (Fin.snoc ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
              natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y') z' :=
          funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
        rw [h2]; exact hR
  obtain ⟨w, hwH, hwEval⟩ := hH.2 8 φP _ hpsH
    ⟨pair y z, (isRudClosedSet_jensen_of_pos hρ).pair_mem hyJ hzJ, (hφP _).mpr ⟨y, z, rfl, hDec⟩⟩
  obtain ⟨y', z', hwEq, hDec'⟩ := (hφP w).mp hwEval
  have hz'J : z' ∈ jensen ρ := by
    have hwJ := hH.1 w hwH; rw [hwEq] at hwJ
    have hPairMem : ({y', z'} : ZFSet.{u}) ∈ pair y' z' := by simp [pair]
    exact (isTransitive_jensen ρ).mem_trans (by simp)
      ((isTransitive_jensen ρ).mem_trans hPairMem hwJ)
  have hyEq : y' = y := reductDecForm_unique hz'J hzJ hDec' hDec
  subst hyEq
  exact fst_mem_of_pair_mem_isSigma1SubA hH (hwEq ▸ hwH)

private lemma mem_jensen_of_pair_mem {ρ : Ordinal.{u}} {x y : ZFSet.{u}}
    (h : pair x y ∈ jensen ρ) : x ∈ jensen ρ ∧ y ∈ jensen ρ := by
  have hS : ({x} : ZFSet.{u}) ∈ pair x y := by simp [pair]
  have hP : ({x, y} : ZFSet.{u}) ∈ pair x y := by simp [pair]
  exact ⟨(isTransitive_jensen ρ).mem_trans (by simp) ((isTransitive_jensen ρ).mem_trans hS h),
    (isTransitive_jensen ρ).mem_trans (by simp) ((isTransitive_jensen ρ).mem_trans hP h)⟩

/-- **Tower Escape Lemma (Same-Height Stage `ρ_j = α`, `j < n`)**:
for any bounded `H ≺_{Σ₁} ⟨jensen α, A_n⟩` (`α₀ = hullSupOrd H < α`, `jensen 1 ⊆ H`),
if `j < n = singReductOf β α` and `(reductTower β j).1 = α`, then for every `γ < α₀` with
`γ.toZFSet ∈ H`, there exists `η₀ < α₀` such that every `y ∈ jensen α` decoded from `e ∈ sStage γ`
at stage `j` lies in `sStage η₀` (hence in `jensen α₀`). -/
theorem exists_escape_bound_same_level {α β : Ordinal.{u}} {H : Set ZFSet.{u}}
    (hM : Ordinal.IsMultIndec α) (hβ : 0 < β)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    {j : ℕ} (hj : j < singReductOf β α)
    (hρj : (reductTower β j).1 = α) (hρn : (reductTower β (singReductOf β α)).1 = α)
    (hH : IsSigma1SubA α (reductTower β (singReductOf β α)).2 H)
    (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H) (hα₀lt : hullSupOrd H < α)
    {γ : Ordinal.{u}} (hγH : γ.toZFSet ∈ H) :
    ∃ η₀ < hullSupOrd H, ∀ e ∈ sStage γ, ∀ y ∈ jensen α, ∀ z ∈ jensen α,
      reductDecForm.{u}.Eval (reductTower β j).2 (Fin.snoc (Fin.snoc
        ![ordListToTuple (reductParam (reductTower β j).1 (reductTower β j).2),
          natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
          natZF.{u} 4, natZF.{u} 5, e] y) z) → y ∈ sStage η₀ := by
  set n := singReductOf β α
  set Aj := (reductTower β j).2
  set An := (reductTower β n).2
  set pj := reductParam (reductTower β j).1 Aj
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hrcα := isRudClosedSet_jensen_of_pos hαPos
  have hrcOne := isRudClosedSet_jensen_of_pos (zero_lt_one : (0 : Ordinal.{u}) < 1)
  have hρj1 : (reductTower β (j + 1)).1 = α := by
    refine le_antisymm ?_ ?_
    · exact hρj ▸ reductTower_le_succ hβ j
    · exact hρn ▸ reductTower_le hβ (Nat.succ_le_of_lt hj)
  -- Define `Esc ![γz, ηz]` at level `j`: some `e ∈ sStage γz` decodes a `y ∉ sStage ηz`.
  let Esc : (Fin 2 → ZFSet.{u}) → Prop := fun xs ↦
    ∃ F₁ S₁ R₁ F₂ S₂ R₂ e y z : ZFSet.{u},
      F₁ ∈ jensen α ∧ S₁ ∈ jensen α ∧ R₁ ∈ jensen α ∧
      F₂ ∈ jensen α ∧ S₂ ∈ jensen α ∧ R₂ ∈ jensen α ∧
      e ∈ jensen α ∧ y ∈ jensen α ∧ z ∈ jensen α ∧
      d0AIsStagePair.{u}.Eval Aj ![xs 0, F₁, S₁, R₁] ∧
      d0AIsStagePair.{u}.Eval Aj ![xs 1, F₂, S₂, R₂] ∧
      e ∈ S₁ ∧ y ∉ S₂ ∧
      reductDecForm.{u}.Eval Aj (Fin.snoc (Fin.snoc
        ![ordListToTuple pj, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
          natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z)
  -- Pack `natZF 0..5` via `exists_delta0A_pack_vec`.
  -- Variables before packing: 0..5 = natZF 0..5, 6 = pTup, 7 = xs 0, 8 = xs 1, 9 = w (container).
  -- Bounded vars inside `w`: 10=F₁, 11=S₁, 12=R₁, 13=F₂, 14=S₂, 15=R₂, 16=e, 17=y, 18=z.
  let body : Delta0A 19 :=
    (d0AIsStagePair.{u}.mapVars ![7, 10, 11, 12]).and <|
    (d0AIsStagePair.{u}.mapVars ![8, 13, 14, 15]).and <|
    (Delta0A.mem 16 11).and <|
    (Delta0A.mem 17 14).not.and <|
    (reductDecForm.{u}.mapVars ![6, 0, 1, 2, 3, 4, 5, 16, 17, 18])
  let unp : Delta0A (6 + 4) :=
    Delta0A.bdEx ⟨9, by omega⟩ <| Delta0A.bdEx ⟨9, by omega⟩ <| Delta0A.bdEx ⟨9, by omega⟩ <|
    Delta0A.bdEx ⟨9, by omega⟩ <| Delta0A.bdEx ⟨9, by omega⟩ <| Delta0A.bdEx ⟨9, by omega⟩ <|
    Delta0A.bdEx ⟨9, by omega⟩ <| Delta0A.bdEx ⟨9, by omega⟩ <| Delta0A.bdEx ⟨9, by omega⟩ body
  obtain ⟨packed, hpacked⟩ := exists_delta0A_pack_vec (n := 6) (k := 4) unp
  -- Reorder `(natVec, pTup, xs0, xs1, w)` -> `(pTup, natVec, xs0, xs1, w)`.
  let φEsc : Delta0A 5 := packed.mapVars ![1, 0, 2, 3, 4]
  let natVec : ZFSet.{u} := vecToTuple ![natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
    natZF.{u} 3, natZF.{u} 4, natZF.{u} 5]
  have hNatVec1 : natVec ∈ jensen (1 : Ordinal.{u}) :=
    vecToTuple_mem_jensen zero_lt_one _ fun i ↦ by
      match i with
      | 0 => exact natZF_mem_jensen zero_lt_one 0
      | 1 => exact natZF_mem_jensen zero_lt_one 1
      | 2 => exact natZF_mem_jensen zero_lt_one 2
      | 3 => exact natZF_mem_jensen zero_lt_one 3
      | 4 => exact natZF_mem_jensen zero_lt_one 4
      | 5 => exact natZF_mem_jensen zero_lt_one 5
  have hEscD1 : IsTowerHFD1 β (j + 1) 2 Esc := by
    refine isTowerHFD1_succ_of_reductParam_s1 hβ j 2 φEsc hNatVec1 fun xs _ ↦ ?_
    change Esc xs ↔ ∃ w ∈ jensen (reductTower β j).1,
      φEsc.Eval Aj (Fin.snoc (Fin.cons (ordListToTuple pj) (Fin.cons natVec xs)) w)
    rw [hρj]
    have hEvalW : ∀ w : ZFSet.{u},
        φEsc.Eval Aj (Fin.snoc (Fin.cons (ordListToTuple pj) (Fin.cons natVec xs)) w) ↔
        ∃ F₁ ∈ w, ∃ S₁ ∈ w, ∃ R₁ ∈ w, ∃ F₂ ∈ w, ∃ S₂ ∈ w, ∃ R₂ ∈ w,
          ∃ e ∈ w, ∃ y ∈ w, ∃ z ∈ w,
            d0AIsStagePair.{u}.Eval Aj ![xs 0, F₁, S₁, R₁] ∧
            d0AIsStagePair.{u}.Eval Aj ![xs 1, F₂, S₂, R₂] ∧
            e ∈ S₁ ∧ y ∉ S₂ ∧
            reductDecForm.{u}.Eval Aj (Fin.snoc (Fin.snoc
              ![ordListToTuple pj, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
                natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z) := by
      intro w
      have hPerm : Fin.snoc (Fin.cons (ordListToTuple pj) (Fin.cons natVec xs)) w ∘
          ![1, 0, 2, 3, 4] = Fin.cons natVec ![ordListToTuple pj, xs 0, xs 1, w] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 => rfl
      rw [Delta0A.mapVars_eval, hPerm, hpacked]
      simp only [unp, body, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_mem,
        Delta0A.eval_not, Delta0A.mapVars_eval]
      refine exists_congr fun F₁ ↦ and_congr_right fun _ ↦
        exists_congr fun S₁ ↦ and_congr_right fun _ ↦
        exists_congr fun R₁ ↦ and_congr_right fun _ ↦
        exists_congr fun F₂ ↦ and_congr_right fun _ ↦
        exists_congr fun S₂ ↦ and_congr_right fun _ ↦
        exists_congr fun R₂ ↦ and_congr_right fun _ ↦
        exists_congr fun e ↦ and_congr_right fun _ ↦
        exists_congr fun y ↦ and_congr_right fun _ ↦
        exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
      let env : Fin 19 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.append ![natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
            natZF.{u} 4, natZF.{u} 5] ![ordListToTuple pj, xs 0, xs 1, w])
          F₁) S₁) R₁) F₂) S₂) R₂) e) y) z
      have h1 : env ∘ ![(7 : Fin 19), 10, 11, 12] = ![xs 0, F₁, S₁, R₁] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
      have h2 : env ∘ ![(8 : Fin 19), 13, 14, 15] = ![xs 1, F₂, S₂, R₂] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
      have h3 : env ∘ ![(6 : Fin 19), 0, 1, 2, 3, 4, 5, 16, 17, 18] =
          Fin.snoc (Fin.snoc ![ordListToTuple pj, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
      change (d0AIsStagePair.{u}.Eval Aj (env ∘ ![(7 : Fin 19), 10, 11, 12]) ∧
        d0AIsStagePair.{u}.Eval Aj (env ∘ ![(8 : Fin 19), 13, 14, 15]) ∧
        env 16 ∈ env 11 ∧ env 17 ∉ env 14 ∧
        reductDecForm.{u}.Eval Aj (env ∘ ![(6 : Fin 19), 0, 1, 2, 3, 4, 5, 16, 17, 18])) ↔ _
      rw [h1, h2, h3]; rfl
    constructor
    · rintro ⟨F₁, S₁, R₁, F₂, S₂, R₂, e, y, z, hF₁, hS₁, hR₁, hF₂, hS₂, hR₂, he, hy, hz, hProp⟩
      let w : ZFSet.{u} := insert F₁ (insert S₁ (insert R₁ (insert F₂ (insert S₂
        (insert R₂ (insert e (insert y {z})))))))
      have hwJ : w ∈ jensen α :=
        hrcα.insert_mem hF₁ (hrcα.insert_mem hS₁ (hrcα.insert_mem hR₁ (hrcα.insert_mem hF₂
          (hrcα.insert_mem hS₂ (hrcα.insert_mem hR₂ (hrcα.insert_mem he
            (hrcα.insert_mem hy (hrcα.singleton_mem hz))))))))
      exact ⟨w, hwJ, (hEvalW w).mpr ⟨F₁, by simp [w], S₁, by simp [w], R₁, by simp [w],
        F₂, by simp [w], S₂, by simp [w], R₂, by simp [w], e, by simp [w],
        y, by simp [w], z, by simp [w], hProp⟩⟩
    · rintro ⟨w, hwJ, hEv⟩
      obtain ⟨F₁, hF₁, S₁, hS₁, R₁, hR₁, F₂, hF₂, S₂, hS₂, R₂, hR₂, e, he, y, hy, z, hz, hProp⟩ :=
        (hEvalW w).mp hEv
      have htr := isTransitive_jensen α
      exact ⟨F₁, S₁, R₁, F₂, S₂, R₂, e, y, z,
        htr.mem_trans hF₁ hwJ, htr.mem_trans hS₁ hwJ, htr.mem_trans hR₁ hwJ,
        htr.mem_trans hF₂ hwJ, htr.mem_trans hS₂ hwJ, htr.mem_trans hR₂ hwJ,
        htr.mem_trans he hwJ, htr.mem_trans hy hwJ, htr.mem_trans hz hwJ, hProp⟩
  have hEscN : IsTowerHFD1 β n 2 Esc := isTowerHFD1_lift hβ (Nat.succ_le_of_lt hj) hEscD1
  obtain ⟨φNot, cNot, hcNot1, hφNot⟩ := hEscN.2
  -- By `master_boundedness`, find `θ < α` with `¬ Esc ![γ.toZFSet, θ.toZFSet]`.
  have hγlt : γ < α := by
    have h1 := toZFSet_mem_jensen_iff.mp (hH.1 _ hγH)
    rwa [hM.omega0_mul_eq] at h1
  have hγ1lt : γ + 1 < α := by
    rw [← Order.succ_eq_add_one]; exact hM.isSuccLimit.succ_lt hγlt
  have hωγ1 : Ordinal.omega0 * (γ + 1) < α := hM.2 hM.1 hγ1lt
  have hpjLt : ∀ o ∈ pj, o < Ordinal.omega0 * (reductTower β j).1 := reductParam_lt _ _
  obtain ⟨θ, hθα, hθBdd⟩ := master_boundedness hEx hj hωγ1 hpjLt
  have hNotEscθ : ¬ Esc ![γ.toZFSet, θ.toZFSet] := by
    rintro ⟨F₁, S₁, R₁, F₂, S₂, R₂, e, y, z, _, _, _, _, _, _, _, hyα, hzα, hSt1, hSt2,
      heS₁, hyNotS₂, hDec⟩
    obtain ⟨γ₁, hγ₁, _, hS₁Eq, _⟩ := (eval_d0A_isStagePair Aj).mp hSt1
    obtain ⟨θ₁, hθ₁, _, hS₂Eq, _⟩ := (eval_d0A_isStagePair Aj).mp hSt2
    have hγEq : γ = γ₁ := Ordinal.toZFSet_injective hγ₁
    have hθEq : θ = θ₁ := Ordinal.toZFSet_injective hθ₁
    subst hγEq; subst hθEq; rw [hS₁Eq] at heS₁; rw [hS₂Eq] at hyNotS₂
    have hyHull : y ∈ StrictHullA α Aj
        ({w | ∃ ζ < Ordinal.omega0 * (γ + 1), w = ζ.toZFSet} ∪
          {w | ∃ o ∈ pj, w = o.toZFSet}) :=
      mem_strictHullA_of_reductDecForm_sStage hαPos hγ1lt.le (hρj ▸ hpjLt) heS₁ hyα hzα hDec
    -- Reflect `∃ ν, y ∈ sStage ν` into this hull to bound `y` below `sStage θ`.
    obtain ⟨ν₀, hν₀α, hyν₀⟩ := exists_sStage_of_mem_jensen hαPos hyα
    have hHullSub := strictHullA_tarskiVaught (ρ := α) (A := Aj) (X :=
      {w | ∃ ζ < Ordinal.omega0 * (γ + 1), w = ζ.toZFSet} ∪ {w | ∃ o ∈ pj, w = o.toZFSet}) hαPos
    have hD0St : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ ν : Ordinal.{u}, xs 1 = pair ν.toZFSet (pair (sOrdSeq ν) (pair (sStage ν) (sOrder ν))) ∧
          xs 0 ∈ sStage ν) := by
      have h1 := IsD0.bdEx_eq_pair (n := 2) 1 <| IsD0.bdEx_eq_pair 1 <| IsD0.bdEx_eq_pair 1 <|
        (isD0_isStagePair.relabel ![4, 2, 0, 1]).and (IsD0.of_mem 6 0)
      refine h1.congr fun xs ↦ ⟨fun ⟨ν, hEq, hxS⟩ ↦
          ⟨ν.toZFSet, pair (sOrdSeq ν) (pair (sStage ν) (sOrder ν)), hEq,
            sOrdSeq ν, pair (sStage ν) (sOrder ν), rfl, sStage ν, sOrder ν, rfl,
            isStagePair_iff.mpr ⟨ν, rfl, rfl, rfl, rfl⟩, hxS⟩,
        fun ⟨νz, P₁, hEq, F, P₂, hP₁, S, R, hP₂, hSt, hxS⟩ ↦ ?_⟩
      change P₁ = pair F P₂ at hP₁; change P₂ = pair S R at hP₂; change xs 0 ∈ S at hxS
      obtain ⟨ν, rfl, rfl, rfl, rfl⟩ := isStagePair_iff.mp hSt
      exact ⟨ν, by rw [hEq, hP₁, hP₂], hxS⟩
    obtain ⟨φS, hφS⟩ := Delta0A.exists_delta0A_of_isD0 hD0St
    have hw0J : pair ν₀.toZFSet (pair (sOrdSeq ν₀) (pair (sStage ν₀) (sOrder ν₀))) ∈ jensen α :=
      hrcα.pair_mem (toZFSet_mem_jensen_iff.mpr hν₀α)
        (hrcα.pair_mem (sOrdSeq_mem_jensen hν₀α)
          (hrcα.pair_mem (sStage_sOrder_mem_jensen hν₀α).1 (sStage_sOrder_mem_jensen hν₀α).2))
    obtain ⟨w, hwHull, hφw⟩ := hHullSub.2 1 φS ![y] (fun i ↦ by match i with | 0 => exact hyHull)
      ⟨_, hw0J, (hφS Aj _).mpr ⟨ν₀, rfl, hyν₀⟩⟩
    obtain ⟨ν, hwEq, hyν⟩ := (hφS Aj _).mp hφw
    change w = pair ν.toZFSet (pair (sOrdSeq ν) (pair (sStage ν) (sOrder ν))) at hwEq
    change y ∈ sStage ν at hyν
    have hνJ : ν.toZFSet ∈ jensen α := (mem_jensen_of_pair_mem (hwEq ▸ hHullSub.1 w hwHull)).1
    have hνHull : ν.toZFSet ∈ StrictHullA α Aj
        ({w | ∃ ζ < Ordinal.omega0 * (γ + 1), w = ζ.toZFSet} ∪ {w | ∃ o ∈ pj, w = o.toZFSet}) :=
      fst_mem_of_pair_mem_isSigma1SubA hHullSub (hwEq ▸ hwHull)
    have hνα : ν < α := hM.omega0_mul_eq ▸ toZFSet_mem_jensen_iff.mp hνJ
    have hνltθ : ν < θ := hθBdd ν hνα (by simpa [hρj] using hνHull)
    exact hyNotS₂ (sStage_subset_of_le hνltθ.le hyν)
  -- Reflect `∃ η, η.IsOrdinal ∧ ¬ Esc ![γ.toZFSet, η]` into `H ≺_{Σ₁} ⟨jensen α, An⟩`.
  have hθJ : θ.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hθα)
  have hγJ : γ.toZFSet ∈ jensen α := hH.1 _ hγH
  obtain ⟨zθ, hzθJ, hφθ⟩ := (hφNot ![γ.toZFSet, θ.toZFSet] (fun i ↦ by
    match i with | 0 => exact hρn.symm ▸ hγJ | 1 => exact hρn.symm ▸ hθJ)).mp hNotEscθ
  rw [hρn] at hzθJ
  let ψRef : Delta0A 3 :=
    Delta0A.bdEx (2 : Fin 3) (Delta0A.bdEx (Fin.last 3)
      (Delta0A.bdEx (2 : Fin 3).castSucc.castSucc (Delta0A.bdEx (Fin.last 5)
        ((d0AEqPair.mapVars ![(2 : Fin 7), 4, 6]).and <|
          (d0AIsOrdinal.{u}.mapVars ![4]).and (φNot.mapVars ![0, 1, 4, 6])))))
  have hψRef : ∀ w : ZFSet.{u}, ψRef.Eval An (Fin.snoc ![cNot, γ.toZFSet] w) ↔
      ∃ ηz z' : ZFSet.{u}, w = pair ηz z' ∧ ηz.IsOrdinal ∧
        φNot.Eval An (Fin.snoc (Fin.cons cNot ![γ.toZFSet, ηz]) z') := by
    intro w
    simp only [ψRef, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    constructor
    · rintro ⟨w₁, _, ηz, _, w₂, _, z', _, hEq, hOrd, hP⟩
      let env : Fin 7 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![cNot, γ.toZFSet] w) w₁) ηz) w₂) z'
      have h1 : env ∘ ![(2 : Fin 7), 4, 6] = ![w, ηz, z'] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
      have h2 : env ∘ ![(4 : Fin 7)] = ![ηz] := funext fun r ↦ by match r with | 0 => rfl
      have h3 : env ∘ ![(0 : Fin 7), 1, 4, 6] = Fin.snoc (Fin.cons cNot ![γ.toZFSet, ηz]) z' :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
      change d0AEqPair.Eval An (env ∘ ![(2 : Fin 7), 4, 6]) at hEq
      change d0AIsOrdinal.{u}.Eval An (env ∘ ![(4 : Fin 7)]) at hOrd
      change φNot.Eval An (env ∘ ![(0 : Fin 7), 1, 4, 6]) at hP
      rw [h1, eval_d0A_eq_pair] at hEq; rw [h2, eval_d0A_isOrdinal] at hOrd; rw [h3] at hP
      exact ⟨ηz, z', hEq, hOrd, hP⟩
    · rintro ⟨ηz, z', rfl, hOrd, hP⟩
      refine ⟨{ηz}, by change {ηz} ∈ pair ηz z'; simp [pair], ηz,
        by change ηz ∈ ({ηz} : ZFSet.{u}); simp, {ηz, z'},
        by change {ηz, z'} ∈ pair ηz z'; simp [pair], z',
        by change z' ∈ ({ηz, z'} : ZFSet.{u}); simp, ?_, ?_, ?_⟩
      · let env : Fin 7 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![cNot, γ.toZFSet]
            (pair ηz z')) {ηz}) ηz) {ηz, z'}) z'
        have h1 : env ∘ ![(2 : Fin 7), 4, 6] = ![pair ηz z', ηz, z'] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        change d0AEqPair.Eval An (env ∘ ![(2 : Fin 7), 4, 6]); rw [h1, eval_d0A_eq_pair]
      · let env : Fin 7 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![cNot, γ.toZFSet]
            (pair ηz z')) {ηz}) ηz) {ηz, z'}) z'
        have h2 : env ∘ ![(4 : Fin 7)] = ![ηz] := funext fun r ↦ by match r with | 0 => rfl
        change d0AIsOrdinal.{u}.Eval An (env ∘ ![(4 : Fin 7)])
        rw [h2, eval_d0A_isOrdinal]; exact hOrd
      · let env : Fin 7 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![cNot, γ.toZFSet]
            (pair ηz z')) {ηz}) ηz) {ηz, z'}) z'
        have h3 : env ∘ ![(0 : Fin 7), 1, 4, 6] = Fin.snoc (Fin.cons cNot ![γ.toZFSet, ηz]) z' :=
          funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
        change φNot.Eval An (env ∘ ![(0 : Fin 7), 1, 4, 6]); rw [h3]; exact hP
  obtain ⟨w, hwH, hwEv⟩ := hH.2 2 ψRef ![cNot, γ.toZFSet]
    (fun i ↦ by match i with | 0 => exact hJ1 cNot hcNot1 | 1 => exact hγH)
    ⟨pair θ.toZFSet zθ, hrcα.pair_mem hθJ hzθJ,
      (hψRef _).mpr ⟨θ.toZFSet, zθ, rfl, isOrdinal_toZFSet θ, hφθ⟩⟩
  obtain ⟨ηz, z', hwEq, hηOrd, hφ'⟩ := (hψRef w).mp hwEv
  obtain ⟨η₀, hη₀Eq⟩ : ∃ η₀ : Ordinal.{u}, η₀.toZFSet = ηz := ⟨ηz.rank, hηOrd.toZFSet_rank_eq⟩
  subst hη₀Eq
  obtain ⟨hη₀J, hz'J⟩ := mem_jensen_of_pair_mem (hwEq ▸ hH.1 w hwH)
  have hη₀H : η₀.toZFSet ∈ H := fst_mem_of_pair_mem_isSigma1SubA hH (hwEq ▸ hwH)
  have hα₀M : Ordinal.IsMultIndec (hullSupOrd H) := isMultIndec_hullSupOrd hM hH hα₀lt
  have hη₀Lt : η₀ < hullSupOrd H := by
    have h1 := toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨α, hH.1⟩ _ hη₀H)
    rwa [hα₀M.omega0_mul_eq] at h1
  have hNotEsc0 : ¬ Esc ![γ.toZFSet, η₀.toZFSet] :=
    (hφNot ![γ.toZFSet, η₀.toZFSet] (fun i ↦ by
      match i with | 0 => exact hρn.symm ▸ hγJ | 1 => exact hρn.symm ▸ hη₀J)).mpr
      ⟨z', hρn.symm ▸ hz'J, hφ'⟩
  refine ⟨η₀, hη₀Lt, fun e heS y hyα z hzα hDec ↦ ?_⟩
  by_contra hNotS
  have hγωα : γ < Ordinal.omega0 * α := hM.omega0_mul_eq.symm ▸ hγlt
  have hηωα : η₀ < Ordinal.omega0 * α := hM.omega0_mul_eq.symm ▸ (hη₀Lt.trans hα₀lt)
  exact hNotEsc0 ⟨sOrdSeq γ, sStage γ, sOrder γ, sOrdSeq η₀, sStage η₀, sOrder η₀, e, y, z,
    sOrdSeq_mem_jensen hγωα, (sStage_sOrder_mem_jensen hγωα).1, (sStage_sOrder_mem_jensen hγωα).2,
    sOrdSeq_mem_jensen hηωα, (sStage_sOrder_mem_jensen hηωα).1, (sStage_sOrder_mem_jensen hηωα).2,
    (isTransitive_jensen α).mem_trans heS (sStage_sOrder_mem_jensen hγωα).1, hyα, hzα,
    (eval_d0A_isStagePair Aj).mpr ⟨γ, rfl, rfl, rfl, rfl⟩,
    (eval_d0A_isStagePair Aj).mpr ⟨η₀, rfl, rfl, rfl, rfl⟩, heS, hNotS, hDec⟩

/-- **Tower Escape Lemma (Drop Stage `ρ_{j_* + 1} = α < ρ_{j_*}`)**:
if `j_* < singReductOf β α`, `(reductTower β (j_* + 1)).1 = α < (reductTower β j_*).1`,
`Q₀ ⊆ α` generates `α.toZFSet` over `(ρ_{j_*}, A_{j_*}, p_{j_*})`, and `H ≺_{Σ₁} ⟨jensen α, A_n⟩`
contains `jensen 1`, `ordListToTuple Q₀`, and `γ.toZFSet` (with `α₀ = hullSupOrd H < α`), then
there exists `η₀ < α₀` bounding every ordinal `< α` decoded from `e ∈ sStage γ` at stage `j_*`. -/
theorem exists_escape_bound_drop_level {α β : Ordinal.{u}} {H : Set ZFSet.{u}}
    (hM : Ordinal.IsMultIndec α) (hβ : 0 < β)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    {jStar : ℕ} (hjStar : jStar < singReductOf β α)
    (hLt : α < (reductTower β jStar).1)
    (hρn : (reductTower β (singReductOf β α)).1 = α)
    {Q₀ : List Ordinal.{u}}
    (hαGen : α.toZFSet ∈ StrictHullA (reductTower β jStar).1 (reductTower β jStar).2
      ({z | ∃ o ∈ Q₀, z = o.toZFSet} ∪
        {z | ∃ o ∈ reductParam (reductTower β jStar).1 (reductTower β jStar).2, z = o.toZFSet}))
    (hH : IsSigma1SubA α (reductTower β (singReductOf β α)).2 H)
    (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H)
    (hQ₀H : ordListToTuple Q₀ ∈ H) (hα₀lt : hullSupOrd H < α)
    {γ : Ordinal.{u}} (hγH : γ.toZFSet ∈ H) :
    ∃ η₀ < hullSupOrd H, ∀ e ∈ sStage γ, ∀ o < α, ∀ z ∈ jensen (reductTower β jStar).1,
      reductDecForm.{u}.Eval (reductTower β jStar).2 (Fin.snoc (Fin.snoc
        ![ordListToTuple (reductParam (reductTower β jStar).1 (reductTower β jStar).2),
          natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
          natZF.{u} 4, natZF.{u} 5, e] o.toZFSet) z) → o < η₀ := by
  set n := singReductOf β α
  set ρs := (reductTower β jStar).1
  set As := (reductTower β jStar).2
  set An := (reductTower β n).2
  set ps := reductParam ρs As
  have hρsPos : 0 < ρs := reductTower_pos hβ jStar
  have hrcS := isRudClosedSet_jensen_of_pos hρsPos
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hrcα := isRudClosedSet_jensen_of_pos hαPos
  have hαωρs : α < Ordinal.omega0 * ρs := hLt.trans_le (le_omega0_mul ρs)
  obtain ⟨θ_α, ⟨u_α, hu_α, hθ_α⟩, hθ_uniq⟩ :=
    exists_delta0A4_unique_of_mem_strictHullA_two_lists hαGen
  -- `Esc ![qTup, γz, ηz]`: `a` is decoded by `θ_α`, some `e ∈ sStage γz` decodes an ordinal `ζ ∈ a`
  -- with `ηz ≤ ζ` (i.e. `ηz = ζ ∨ ηz ∈ ζ`).
  let Esc : (Fin 3 → ZFSet.{u}) → Prop := fun xs ↦
    ∃ a u F₁ S₁ R₁ e ζ z : ZFSet.{u},
      a ∈ jensen ρs ∧ u ∈ jensen ρs ∧ F₁ ∈ jensen ρs ∧ S₁ ∈ jensen ρs ∧
      R₁ ∈ jensen ρs ∧ e ∈ jensen ρs ∧ ζ ∈ jensen ρs ∧ z ∈ jensen ρs ∧
      θ_α.Eval As ![ordListToTuple ps, xs 0, a, u] ∧
      d0AIsStagePair.{u}.Eval As ![xs 1, F₁, S₁, R₁] ∧
      e ∈ S₁ ∧ ζ.IsOrdinal ∧ ζ ∈ a ∧ (xs 2 = ζ ∨ xs 2 ∈ ζ) ∧
      reductDecForm.{u}.Eval As (Fin.snoc (Fin.snoc
        ![ordListToTuple ps, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
          natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] ζ) z)
  -- Variables before packing: 0..5 = natZF 0..5, 6 = pTup, 7 = xs 0, 8 = xs 1, 9 = xs 2, 10 = w.
  -- Bounded vars inside `w`: 11=a, 12=u, 13=F₁, 14=S₁, 15=R₁, 16=e, 17=ζ, 18=z.
  let body : Delta0A 19 :=
    (θ_α.mapVars ![6, 7, 11, 12]).and <|
    (d0AIsStagePair.{u}.mapVars ![8, 13, 14, 15]).and <|
    (Delta0A.mem 16 14).and <|
    (d0AIsOrdinal.{u}.mapVars ![17]).and <|
    (Delta0A.mem 17 11).and <|
    ((Delta0A.eq 9 17).or (Delta0A.mem 9 17)).and <|
    (reductDecForm.{u}.mapVars ![6, 0, 1, 2, 3, 4, 5, 16, 17, 18])
  let unp : Delta0A (6 + 5) :=
    Delta0A.bdEx ⟨10, by omega⟩ <| Delta0A.bdEx ⟨10, by omega⟩ <| Delta0A.bdEx ⟨10, by omega⟩ <|
    Delta0A.bdEx ⟨10, by omega⟩ <| Delta0A.bdEx ⟨10, by omega⟩ <| Delta0A.bdEx ⟨10, by omega⟩ <|
    Delta0A.bdEx ⟨10, by omega⟩ <| Delta0A.bdEx ⟨10, by omega⟩ body
  obtain ⟨packed, hpacked⟩ := exists_delta0A_pack_vec (n := 6) (k := 5) unp
  let φEsc : Delta0A 6 := packed.mapVars ![1, 0, 2, 3, 4, 5]
  let natVec : ZFSet.{u} := vecToTuple ![natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
    natZF.{u} 3, natZF.{u} 4, natZF.{u} 5]
  have hNatVec1 : natVec ∈ jensen (1 : Ordinal.{u}) :=
    vecToTuple_mem_jensen zero_lt_one _ fun i ↦ by
      match i with
      | 0 => exact natZF_mem_jensen zero_lt_one 0
      | 1 => exact natZF_mem_jensen zero_lt_one 1
      | 2 => exact natZF_mem_jensen zero_lt_one 2
      | 3 => exact natZF_mem_jensen zero_lt_one 3
      | 4 => exact natZF_mem_jensen zero_lt_one 4
      | 5 => exact natZF_mem_jensen zero_lt_one 5
  have hEscD1 : IsTowerHFD1 β (jStar + 1) 3 Esc := by
    refine isTowerHFD1_succ_of_reductParam_s1 hβ jStar 3 φEsc hNatVec1 fun xs _ ↦ ?_
    have hEvalW : ∀ w : ZFSet.{u},
        φEsc.Eval As (Fin.snoc (Fin.cons (ordListToTuple ps) (Fin.cons natVec xs)) w) ↔
        ∃ a ∈ w, ∃ u ∈ w, ∃ F₁ ∈ w, ∃ S₁ ∈ w, ∃ R₁ ∈ w, ∃ e ∈ w, ∃ ζ ∈ w, ∃ z ∈ w,
          θ_α.Eval As ![ordListToTuple ps, xs 0, a, u] ∧
          d0AIsStagePair.{u}.Eval As ![xs 1, F₁, S₁, R₁] ∧
          e ∈ S₁ ∧ ζ.IsOrdinal ∧ ζ ∈ a ∧ (xs 2 = ζ ∨ xs 2 ∈ ζ) ∧
          reductDecForm.{u}.Eval As (Fin.snoc (Fin.snoc
            ![ordListToTuple ps, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
              natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] ζ) z) := by
      intro w
      have hPerm : Fin.snoc (Fin.cons (ordListToTuple ps) (Fin.cons natVec xs)) w ∘
          ![1, 0, 2, 3, 4, 5] = Fin.cons natVec ![ordListToTuple ps, xs 0, xs 1, xs 2, w] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      rw [Delta0A.mapVars_eval, hPerm, hpacked]
      simp only [unp, body, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_or, Delta0A.eval_mem,
        Delta0A.eval_eq, Delta0A.mapVars_eval]
      refine exists_congr fun a ↦ and_congr_right fun _ ↦
        exists_congr fun u ↦ and_congr_right fun _ ↦
        exists_congr fun F₁ ↦ and_congr_right fun _ ↦
        exists_congr fun S₁ ↦ and_congr_right fun _ ↦
        exists_congr fun R₁ ↦ and_congr_right fun _ ↦
        exists_congr fun e ↦ and_congr_right fun _ ↦
        exists_congr fun ζ ↦ and_congr_right fun _ ↦
        exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
      let env : Fin 19 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.append ![natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
            natZF.{u} 4, natZF.{u} 5] ![ordListToTuple ps, xs 0, xs 1, xs 2, w])
          a) u) F₁) S₁) R₁) e) ζ) z
      have h1 : env ∘ ![(6 : Fin 19), 7, 11, 12] = ![ordListToTuple ps, xs 0, a, u] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
      have h2 : env ∘ ![(8 : Fin 19), 13, 14, 15] = ![xs 1, F₁, S₁, R₁] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
      have h3 : env ∘ ![(17 : Fin 19)] = ![ζ] := funext fun r ↦ by match r with | 0 => rfl
      have h4 : env ∘ ![(6 : Fin 19), 0, 1, 2, 3, 4, 5, 16, 17, 18] =
          Fin.snoc (Fin.snoc ![ordListToTuple ps, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] ζ) z :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
      change (θ_α.Eval As (env ∘ ![(6 : Fin 19), 7, 11, 12]) ∧
        d0AIsStagePair.{u}.Eval As (env ∘ ![(8 : Fin 19), 13, 14, 15]) ∧
        env 16 ∈ env 14 ∧ d0AIsOrdinal.{u}.Eval As (env ∘ ![(17 : Fin 19)]) ∧
        env 17 ∈ env 11 ∧ (env 9 = env 17 ∨ env 9 ∈ env 17) ∧
        reductDecForm.{u}.Eval As (env ∘ ![(6 : Fin 19), 0, 1, 2, 3, 4, 5, 16, 17, 18])) ↔ _
      rw [h1, h2, h3, eval_d0A_isOrdinal, h4]; rfl
    constructor
    · rintro ⟨a, u, F₁, S₁, R₁, e, ζ, z, ha, hu, hF₁, hS₁, hR₁, he, hζ, hz, hProp⟩
      let w : ZFSet.{u} :=
        insert a (insert u (insert F₁ (insert S₁ (insert R₁ (insert e (insert ζ {z}))))))
      have hwJ : w ∈ jensen ρs :=
        hrcS.insert_mem ha (hrcS.insert_mem hu (hrcS.insert_mem hF₁ (hrcS.insert_mem hS₁
          (hrcS.insert_mem hR₁ (hrcS.insert_mem he (hrcS.insert_mem hζ (hrcS.singleton_mem hz)))))))
      exact ⟨w, hwJ, (hEvalW w).mpr ⟨a, by simp [w], u, by simp [w], F₁, by simp [w],
        S₁, by simp [w], R₁, by simp [w], e, by simp [w], ζ, by simp [w], z, by simp [w], hProp⟩⟩
    · rintro ⟨w, hwJ, hEv⟩
      obtain ⟨a, ha, u, hu, F₁, hF₁, S₁, hS₁, R₁, hR₁, e, he, ζ, hζ, z, hz, hProp⟩ :=
        (hEvalW w).mp hEv
      have htr := isTransitive_jensen ρs
      exact ⟨a, u, F₁, S₁, R₁, e, ζ, z, htr.mem_trans ha hwJ, htr.mem_trans hu hwJ,
        htr.mem_trans hF₁ hwJ, htr.mem_trans hS₁ hwJ, htr.mem_trans hR₁ hwJ,
        htr.mem_trans he hwJ, htr.mem_trans hζ hwJ, htr.mem_trans hz hwJ, hProp⟩
  have hEscN : IsTowerHFD1 β n 3 Esc := isTowerHFD1_lift hβ (Nat.succ_le_of_lt hjStar) hEscD1
  obtain ⟨φNot, cNot, hcNot1, hφNot⟩ := hEscN.2
  -- Find `θ < α` via `master_boundedness` with `¬ Esc ![ordListToTuple Q₀, γ.toZFSet, θ.toZFSet]`.
  have hγlt : γ < α := hM.omega0_mul_eq ▸ toZFSet_mem_jensen_iff.mp (hH.1 _ hγH)
  have hγ1lt : γ + 1 < α := by
    rw [← Order.succ_eq_add_one]; exact hM.isSuccLimit.succ_lt hγlt
  have hωγ1 : Ordinal.omega0 * (γ + 1) < α := hM.2 hM.1 hγ1lt
  have hpsLt : ∀ o ∈ ps, o < Ordinal.omega0 * ρs := reductParam_lt _ _
  obtain ⟨θ, hθα, hθBdd⟩ := master_boundedness hEx hjStar hωγ1 hpsLt
  have hNotEscθ : ¬ Esc ![ordListToTuple Q₀, γ.toZFSet, θ.toZFSet] := by
    rintro ⟨a, u, F₁, S₁, R₁, e, ζ, z, haJ, huJ, _, _, _, _, hζJ, hzJ, hθa, hSt1, heS₁,
      hζOrd, hζa, hLe, hDec⟩
    have haEq : a = α.toZFSet := hθ_uniq a haJ u huJ hθa
    subst haEq
    obtain ⟨γ₁, hγ₁, _, hS₁Eq, _⟩ := (eval_d0A_isStagePair As).mp hSt1
    have hγEq : γ = γ₁ := Ordinal.toZFSet_injective hγ₁
    subst hγEq; rw [hS₁Eq] at heS₁
    obtain ⟨o, hoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζa
    have hoHull := mem_strictHullA_of_reductDecForm_sStage hρsPos (hγ1lt.le.trans hLt.le) hpsLt
      heS₁ hζJ hzJ hDec
    have holt : o < θ := hθBdd o hoα hoHull
    rcases hLe with hEq | hMem
    · exact holt.ne' (Ordinal.toZFSet_injective hEq)
    · exact holt.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp hMem)
  -- Reflect `∃ η, η.IsOrdinal ∧ ¬ Esc ![ordListToTuple Q₀, γ.toZFSet, η]` into `H`.
  have hθJ : θ.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hθα)
  have hγJ : γ.toZFSet ∈ jensen α := hH.1 _ hγH
  have hQ₀J : ordListToTuple Q₀ ∈ jensen α := hH.1 _ hQ₀H
  obtain ⟨zθ, hzθJ, hφθ⟩ := (hφNot ![ordListToTuple Q₀, γ.toZFSet, θ.toZFSet] (fun i ↦ by
    match i with
    | 0 => exact hρn.symm ▸ hQ₀J
    | 1 => exact hρn.symm ▸ hγJ
    | 2 => exact hρn.symm ▸ hθJ)).mp hNotEscθ
  rw [hρn] at hzθJ
  let ψRef : Delta0A 4 :=
    Delta0A.bdEx (3 : Fin 4) (Delta0A.bdEx (Fin.last 4)
      (Delta0A.bdEx (3 : Fin 4).castSucc.castSucc (Delta0A.bdEx (Fin.last 6)
        ((d0AEqPair.mapVars ![(3 : Fin 8), 5, 7]).and <|
          (d0AIsOrdinal.{u}.mapVars ![5]).and (φNot.mapVars ![0, 1, 2, 5, 7])))))
  have hψRef : ∀ w : ZFSet.{u},
      ψRef.Eval An (Fin.snoc ![cNot, ordListToTuple Q₀, γ.toZFSet] w) ↔
      ∃ ηz z' : ZFSet.{u}, w = pair ηz z' ∧ ηz.IsOrdinal ∧
        φNot.Eval An (Fin.snoc (Fin.cons cNot ![ordListToTuple Q₀, γ.toZFSet, ηz]) z') := by
    intro w
    simp only [ψRef, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    constructor
    · rintro ⟨w₁, _, ηz, _, w₂, _, z', _, hEq, hOrd, hP⟩
      let env : Fin 8 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          ![cNot, ordListToTuple Q₀, γ.toZFSet] w) w₁) ηz) w₂) z'
      have h1 : env ∘ ![(3 : Fin 8), 5, 7] = ![w, ηz, z'] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
      have h2 : env ∘ ![(5 : Fin 8)] = ![ηz] := funext fun r ↦ by match r with | 0 => rfl
      have h3 : env ∘ ![(0 : Fin 8), 1, 2, 5, 7] =
          Fin.snoc (Fin.cons cNot ![ordListToTuple Q₀, γ.toZFSet, ηz]) z' :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 => rfl
      change d0AEqPair.Eval An (env ∘ ![(3 : Fin 8), 5, 7]) at hEq
      change d0AIsOrdinal.{u}.Eval An (env ∘ ![(5 : Fin 8)]) at hOrd
      change φNot.Eval An (env ∘ ![(0 : Fin 8), 1, 2, 5, 7]) at hP
      rw [h1, eval_d0A_eq_pair] at hEq; rw [h2, eval_d0A_isOrdinal] at hOrd; rw [h3] at hP
      exact ⟨ηz, z', hEq, hOrd, hP⟩
    · rintro ⟨ηz, z', rfl, hOrd, hP⟩
      refine ⟨{ηz}, by change {ηz} ∈ pair ηz z'; simp [pair], ηz,
        by change ηz ∈ ({ηz} : ZFSet.{u}); simp, {ηz, z'},
        by change {ηz, z'} ∈ pair ηz z'; simp [pair], z',
        by change z' ∈ ({ηz, z'} : ZFSet.{u}); simp, ?_, ?_, ?_⟩
      · let env : Fin 8 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            ![cNot, ordListToTuple Q₀, γ.toZFSet] (pair ηz z')) {ηz}) ηz) {ηz, z'}) z'
        have h1 : env ∘ ![(3 : Fin 8), 5, 7] = ![pair ηz z', ηz, z'] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        change d0AEqPair.Eval An (env ∘ ![(3 : Fin 8), 5, 7]); rw [h1, eval_d0A_eq_pair]
      · let env : Fin 8 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            ![cNot, ordListToTuple Q₀, γ.toZFSet] (pair ηz z')) {ηz}) ηz) {ηz, z'}) z'
        have h2 : env ∘ ![(5 : Fin 8)] = ![ηz] := funext fun r ↦ by match r with | 0 => rfl
        change d0AIsOrdinal.{u}.Eval An (env ∘ ![(5 : Fin 8)])
        rw [h2, eval_d0A_isOrdinal]; exact hOrd
      · let env : Fin 8 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            ![cNot, ordListToTuple Q₀, γ.toZFSet] (pair ηz z')) {ηz}) ηz) {ηz, z'}) z'
        have h3 : env ∘ ![(0 : Fin 8), 1, 2, 5, 7] =
            Fin.snoc (Fin.cons cNot ![ordListToTuple Q₀, γ.toZFSet, ηz]) z' :=
          funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 => rfl
        change φNot.Eval An (env ∘ ![(0 : Fin 8), 1, 2, 5, 7]); rw [h3]; exact hP
  obtain ⟨w, hwH, hwEv⟩ := hH.2 3 ψRef ![cNot, ordListToTuple Q₀, γ.toZFSet]
    (fun i ↦ by match i with | 0 => exact hJ1 cNot hcNot1 | 1 => exact hQ₀H | 2 => exact hγH)
    ⟨pair θ.toZFSet zθ, hrcα.pair_mem hθJ hzθJ,
      (hψRef _).mpr ⟨θ.toZFSet, zθ, rfl, isOrdinal_toZFSet θ, hφθ⟩⟩
  obtain ⟨ηz, z', hwEq, hηOrd, hφ'⟩ := (hψRef w).mp hwEv
  obtain ⟨η₀, hη₀Eq⟩ : ∃ η₀ : Ordinal.{u}, η₀.toZFSet = ηz := ⟨ηz.rank, hηOrd.toZFSet_rank_eq⟩
  subst hη₀Eq
  obtain ⟨hη₀J, hz'J⟩ := mem_jensen_of_pair_mem (hwEq ▸ hH.1 w hwH)
  have hη₀H : η₀.toZFSet ∈ H := fst_mem_of_pair_mem_isSigma1SubA hH (hwEq ▸ hwH)
  have hα₀M : Ordinal.IsMultIndec (hullSupOrd H) := isMultIndec_hullSupOrd hM hH hα₀lt
  have hη₀Lt : η₀ < hullSupOrd H :=
    hα₀M.omega0_mul_eq ▸ toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨α, hH.1⟩ _ hη₀H)
  have hNotEsc0 : ¬ Esc ![ordListToTuple Q₀, γ.toZFSet, η₀.toZFSet] :=
    (hφNot ![ordListToTuple Q₀, γ.toZFSet, η₀.toZFSet] (fun i ↦ by
      match i with
      | 0 => exact hρn.symm ▸ hQ₀J
      | 1 => exact hρn.symm ▸ hγJ
      | 2 => exact hρn.symm ▸ hη₀J)).mpr ⟨z', hρn.symm ▸ hz'J, hφ'⟩
  refine ⟨η₀, hη₀Lt, fun e heS o hoα z hzS hDec ↦ ?_⟩
  by_contra hge
  have hγS : γ < Ordinal.omega0 * ρs := hγlt.trans hαωρs
  exact hNotEsc0 ⟨α.toZFSet, u_α, sOrdSeq γ, sStage γ, sOrder γ, e, o.toZFSet, z,
    toZFSet_mem_jensen_iff.mpr hαωρs, hu_α, sOrdSeq_mem_jensen hγS,
    (sStage_sOrder_mem_jensen hγS).1, (sStage_sOrder_mem_jensen hγS).2,
    (isTransitive_jensen ρs).mem_trans heS (sStage_sOrder_mem_jensen hγS).1,
    toZFSet_mem_jensen_iff.mpr (hoα.trans hαωρs), hzS, hθ_α,
    (eval_d0A_isStagePair As).mpr ⟨γ, rfl, rfl, rfl, rfl⟩,
    heS, isOrdinal_toZFSet o, Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα,
    (eq_or_lt_of_le (not_lt.mp hge)).imp (fun h ↦ by simp [h])
      (fun h ↦ Ordinal.toZFSet_mem_toZFSet_iff.mpr h), hDec⟩

end ZFSet

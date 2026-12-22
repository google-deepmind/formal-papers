module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebMeasure

import PaperLib.Combinatorics.HypergraphRegularity.LoebFubini
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Keisler's Fubini Theorem on Loeb Probability Spaces

This module establishes Keisler's Fubini theorem for Loeb probability spaces on
`UltraTuple N U (j + l)`, covering internal sets, Loeb null sets, arbitrary Loeb-measurable
sets, and bounded Loeb-measurable real-valued functions, factored onto
`LoebProduct.keisler_fubini_set`, `LoebProduct.keisler_fubini_integral`, and
`LoebProduct.measurable_keisler_fubini_integral` from
`PaperLib.Combinatorics.HypergraphRegularity.LoebFubini`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

/-! ### Completeness and ultrafilter-limit helpers -/

section Helpers

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}

lemma measurableSet_of_ae_eq_loeb (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {S T : Set (UltraTuple N U k)} (hT : MeasurableSet[loebMeasurableSpace hN U k] T)
    (hnull : loebMeasure hN hU k (symmDiff S T) = 0) :
    MeasurableSet[loebMeasurableSpace hN U k] S := by
  have hdiff : MeasurableSet[loebMeasurableSpace hN U k] (symmDiff S T) :=
    measurableSet_of_loebMeasure_eq_zero hN hU hnull
  have hEq : S = symmDiff T (symmDiff S T) := by
    ext x; simp only [Set.mem_symmDiff]
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]
  rw [hEq]
  exact (hT.diff hdiff).union (hdiff.diff hT)

lemma measurable_of_ae_eq_loeb (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {f g : UltraTuple N U k → ℝ} (hg : Measurable[loebMeasurableSpace hN U k] g)
    (hae : f =ᵐ[loebMeasure hN hU k] g) :
    Measurable[loebMeasurableSpace hN U k] f := by
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  intro s hs
  have hsub : symmDiff (f ⁻¹' s) (g ⁻¹' s) ⊆ {x | f x ≠ g x} := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_preimage] at hx
    intro heq
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (heq ▸ h1)
    · exact h2 (heq.symm ▸ h1)
  have hnull : loebMeasure hN hU k (symmDiff (f ⁻¹' s) (g ⁻¹' s)) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  exact measurableSet_of_ae_eq_loeb hN hU (hg hs) hnull

lemma ultraLim_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h0 : ∀ i ∈ s, ∀ᶠ n in (U : Filter ℕ), 0 ≤ a i n)
    (h1 : ∀ i ∈ s, ∀ᶠ n in (U : Filter ℕ), a i n ≤ M) :
    ultraLim U (fun n ↦ ∑ i ∈ s, a i n) = ∑ i ∈ s, ultraLim U (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h0j : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a j n := h0 j (Finset.mem_insert_self j s)
    have h1j : ∀ᶠ n in (U : Filter ℕ), a j n ≤ M := h1 j (Finset.mem_insert_self j s)
    have h0s : ∀ᶠ n in (U : Filter ℕ), 0 ≤ ∑ i ∈ s, a i n := by
      have hall := (Filter.eventually_all_finset s).mpr fun i hi ↦
        h0 i (Finset.mem_insert_of_mem hi)
      exact hall.mono fun n hn ↦ Finset.sum_nonneg hn
    have h1s : ∀ᶠ n in (U : Filter ℕ), ∑ i ∈ s, a i n ≤ (#s : ℝ) * M := by
      have hall := (Filter.eventually_all_finset s).mpr fun i hi ↦
        h1 i (Finset.mem_insert_of_mem hi)
      exact hall.mono fun n hn ↦ by
        calc ∑ i ∈ s, a i n ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hn
          _ = (#s : ℝ) * M := by simp
    have hM' : M ≤ ((#s : ℝ) + 1) * M := by
      have : (0 : ℝ) ≤ (#s : ℝ) * M := by positivity
      linarith
    have hMs' : (#s : ℝ) * M ≤ ((#s : ℝ) + 1) * M := by linarith
    have heq : (fun n ↦ ∑ i ∈ insert j s, a i n) = fun n ↦ a j n + ∑ i ∈ s, a i n := by
      funext n; exact Finset.sum_insert hj
    rw [heq, Finset.sum_insert hj,
      ultraLim_add (M := ((#s : ℝ) + 1) * M) h0j (h1j.mono fun _ h ↦ h.trans hM')
        h0s (h1s.mono fun _ h ↦ h.trans hMs'),
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))]

lemma ultraLim_const_mul {a : ℕ → ℝ} {c M : ℝ}
    (h0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (hM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M) :
    ultraLim U (fun n ↦ c * a n) = c * ultraLim U a :=
  ((tendsto_ultraLim h0 hM).const_mul c).limUnder_eq

end Helpers

/-! ### Concatenation of ultraproduct tuples and Keisler's Fubini theorem -/

section KeislerFubini

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

/-- Concatenate a `j`-tuple and an `l`-tuple of ultraproduct vertices. -/
@[expose] def appendTuple {j l : ℕ} (y : UltraTuple N U j) (z : UltraTuple N U l) :
    UltraTuple N U (j + l) :=
  fun i ↦ Fin.addCases (motive := fun _ ↦ UltraVertex N U) (fun a ↦ y.coords a)
    (fun b ↦ z.coords b) i

@[simp] lemma appendTuple_coords_castAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) (a : Fin j) :
    (appendTuple y z).coords (Fin.castAdd l a) = y.coords a := by
  change Fin.addCases (motive := fun _ ↦ UltraVertex N U) (fun a ↦ y.coords a)
    (fun b ↦ z.coords b) (Fin.castAdd l a) = y.coords a
  simp

@[simp] lemma appendTuple_coords_natAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) (b : Fin l) :
    (appendTuple y z).coords (Fin.natAdd j b) = z.coords b := by
  change Fin.addCases (motive := fun _ ↦ UltraVertex N U) (fun a ↦ y.coords a)
    (fun b ↦ z.coords b) (Fin.natAdd j b) = z.coords b
  simp

@[simp] lemma appendTuple_reindex_castAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) :
    (appendTuple y z).reindex (Fin.castAdd l) = y := by
  ext i; simp

@[simp] lemma appendTuple_reindex_natAdd {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) :
    (appendTuple y z).reindex (Fin.natAdd j) = z := by
  ext i; simp

@[simp] lemma appendTuple_reindex_split {j l : ℕ} (x : UltraTuple N U (j + l)) :
    appendTuple (x.reindex (Fin.castAdd l)) (x.reindex (Fin.natAdd j)) = x := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

@[simp] lemma repTuple_appendTuple {j l : ℕ} (y : UltraTuple N U j) (z : UltraTuple N U l)
    (n : ℕ) :
    repTuple (appendTuple y z) n = Fin.addCases (repTuple y n) (repTuple z n) := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

/-- Finite slice of `A ⊆ (Fin (j + l) → Fin m)` at fixed right coordinates `t₂ : Fin l → Fin m`. -/
@[expose] def sliceFinset {j l m : ℕ}
    (A : Finset (Fin (j + l) → Fin m)) (t₂ : Fin l → Fin m) :
    Finset (Fin j → Fin m) :=
  Finset.univ.filter fun t₁ ↦ Fin.addCases t₁ t₂ ∈ A

@[simp] lemma mem_sliceFinset {j l m : ℕ} {A : Finset (Fin (j + l) → Fin m)}
    {t₂ : Fin l → Fin m} {t₁ : Fin j → Fin m} :
    t₁ ∈ sliceFinset A t₂ ↔ Fin.addCases t₁ t₂ ∈ A := by
  simp [sliceFinset]

lemma slice_internalSet {j l : ℕ} (A : ∀ n : ℕ, Finset (Fin (j + l) → Fin (N n)))
    (z : UltraTuple N U l) :
    {y : UltraTuple N U j | appendTuple y z ∈ internalSet U A} =
      internalSet U (fun n ↦ sliceFinset (A n) (repTuple z n)) := by
  ext y
  simp [mem_internalSet_iff, repTuple_appendTuple]

lemma card_eq_sum_sliceFinset {j l m : ℕ} (A : Finset (Fin (j + l) → Fin m)) :
    #A = ∑ t₂ : Fin l → Fin m, #(sliceFinset A t₂) := by
  classical
  let e : (Fin (j + l) → Fin m) ≃ (Fin j → Fin m) × (Fin l → Fin m) :=
    { toFun := fun t ↦ (t ∘ Fin.castAdd l, t ∘ Fin.natAdd j)
      invFun := fun p ↦ Fin.addCases p.1 p.2
      left_inv := fun t ↦ by
        funext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
      right_inv := fun ⟨t₁, t₂⟩ ↦ by
        ext i <;> simp }
  have hcard : #A = #((Finset.univ : Finset ((Fin j → Fin m) × (Fin l → Fin m))).filter
      fun p ↦ Fin.addCases p.1 p.2 ∈ A) := by
    refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change e.symm (e t) ∈ A
      rw [e.symm_apply_apply]
      exact ht
    · intro t₁ _ t₂ _ h; exact e.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨e.symm p, hp.2, e.apply_symm_apply p⟩
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [sliceFinset, Finset.card_filter]

/-! #### Bridge between `LoebProduct.Space` and `UltraTuple` -/

section Bridge

private noncomputable def finsetOfPred {α : Type*} [Fintype α] (s : Set α) : Finset α := by
  classical
  exact Finset.univ.filter (· ∈ s)

private lemma mem_finsetOfPred {α : Type*} [Fintype α] (s : Set α) (x : α) :
    x ∈ finsetOfPred s ↔ x ∈ s := by
  classical
  simp [finsetOfPred]

private def univFinsetEquiv (m : ℕ) : Fin m ≃ (Finset.univ : Finset (Fin m)) where
  toFun i := ⟨i, Finset.mem_univ i⟩
  invFun t := t.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private def toTuple {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (x : LoebProduct.Space (fun n (_ : Fin m) ↦ Fin (N n)) U S) : UltraTuple N U p :=
  mkUltraTuple (fun n i ↦ x.atStage n (e i))

private noncomputable def ofTuple {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (x : UltraTuple N U p) : LoebProduct.Space (fun n (_ : Fin m) ↦ Fin (N n)) U S :=
  ⟨fun n t ↦ repTuple x n (e.symm t)⟩

private lemma toTuple_ofTuple {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (x : UltraTuple N U p) : toTuple e (ofTuple e x) = x := by
  dsimp only [toTuple, ofTuple]
  simp_rw [e.symm_apply_apply]
  exact mkUltraTuple_repTuple x

private lemma preimage_toTuple_internalSet {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (A : ∀ n : ℕ, Finset (Fin p → Fin (N n))) :
    toTuple e ⁻¹' internalSet U A =
      LoebProduct.intSet (fun n (_ : Fin m) ↦ Fin (N n)) U S
        (fun n ↦ {t | (fun i ↦ t (e i)) ∈ A n}) := by
  ext x
  simp only [Set.mem_preimage, toTuple, mkUltraTuple_mem_internalSet_iff, LoebProduct.mem_intSet,
    Set.mem_ofPred_eq]
  rfl

private lemma preimage_ofTuple_intSet {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (B : ∀ n : ℕ, Set (LoebProduct.Coord (fun n (_ : Fin m) ↦ Fin (N n)) S n)) :
    ofTuple e ⁻¹' LoebProduct.intSet (fun n (_ : Fin m) ↦ Fin (N n)) U S B =
      internalSet U
        (fun n ↦ finsetOfPred {u : Fin p → Fin (N n) | (fun t ↦ u (e.symm t)) ∈ B n}) := by
  ext x
  simp only [Set.mem_preimage, LoebProduct.mem_intSet, mem_internalSet_iff, mem_finsetOfPred]
  rfl

private lemma loebMeasure_preimage_toTuple_internalSet (hN : ∀ n, 0 < N n)
    (hU : (U : Filter ℕ) ≤ atTop) {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (A : ∀ n : ℕ, Finset (Fin p → Fin (N n)))
    (hNE : ∀ n (t : Fin m), Nonempty ((fun n _ ↦ Fin (N n)) n t)) :
    @LoebProduct.loebMeasure m (fun n _ ↦ Fin (N n)) (fun _ _ ↦ inferInstance) hNE U hU S
        (toTuple e ⁻¹' internalSet U A) =
      loebMeasure hN hU p (internalSet U A) := by
  classical
  let V : ℕ → Fin m → Type := fun n _ ↦ Fin (N n)
  let hFin : ∀ n t, Fintype (V n t) := fun _ _ ↦ inferInstance
  rw [preimage_toTuple_internalSet,
    @LoebProduct.loebMeasure_intSet m V hFin hNE U hU S, loebMeasure_internalSet hN hU]
  congr 1
  change ultraLim U (fun n ↦ @LoebProduct.finProb m V hFin S n _) = _
  refine ultraLim_congr (Eventually.of_forall fun n ↦ ?_)
  have hncard : {t : @LoebProduct.Coord m V S n | (fun i ↦ t (e i)) ∈ A n}.ncard = #(A n) := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine Finset.card_bij (fun t _ i ↦ t (e i)) ?_ ?_ ?_
    · intro t ht; simpa [Set.Finite.mem_toFinset] using ht
    · intro t₁ _ t₂ _ h; funext s
      have hs := congrFun h (e.symm s)
      rwa [e.apply_symm_apply] at hs
    · intro u hu
      refine ⟨fun s ↦ u (e.symm s), ?_, ?_⟩
      · simpa [Set.Finite.mem_toFinset] using hu
      · funext i; simp
  dsimp only
  rw [@LoebProduct.finProb_eq_div m V hFin S n _, hncard]
  have hcard : Fintype.card (@LoebProduct.Coord m V S n) = (N n) ^ p := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr e.symm, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]

private lemma loebMeasure_preimage_ofTuple_intSet (hN : ∀ n, 0 < N n)
    (hU : (U : Filter ℕ) ≤ atTop) {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (B : ∀ n : ℕ, Set (LoebProduct.Coord (fun n (_ : Fin m) ↦ Fin (N n)) S n))
    (hNE : ∀ n (t : Fin m), Nonempty ((fun n _ ↦ Fin (N n)) n t)) :
    loebMeasure hN hU p (ofTuple e ⁻¹' LoebProduct.intSet (fun n _ ↦ Fin (N n)) U S B) =
      @LoebProduct.loebMeasure m (fun n _ ↦ Fin (N n)) (fun _ _ ↦ inferInstance) hNE U hU S
        (LoebProduct.intSet (fun n _ ↦ Fin (N n)) U S B) := by
  classical
  let V : ℕ → Fin m → Type := fun n _ ↦ Fin (N n)
  let hFin : ∀ n t, Fintype (V n t) := fun _ _ ↦ inferInstance
  rw [preimage_ofTuple_intSet, loebMeasure_internalSet hN hU,
    @LoebProduct.loebMeasure_intSet m V hFin hNE U hU S]
  congr 1
  change _ = ultraLim U (fun n ↦ @LoebProduct.finProb m V hFin S n (B n))
  refine ultraLim_congr (Eventually.of_forall fun n ↦ ?_)
  have hncard : #(finsetOfPred {u : Fin p → Fin (N n) | (fun t ↦ u (e.symm t)) ∈ B n}) =
      (B n).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine Finset.card_bij (fun u _ t ↦ u (e.symm t)) ?_ ?_ ?_
    · intro u hu; rw [mem_finsetOfPred] at hu; simpa using hu
    · intro u₁ _ u₂ _ h; funext i; simpa using congrFun h (e i)
    · intro g hg
      refine ⟨fun i ↦ g (e i), ?_, ?_⟩
      · rw [mem_finsetOfPred, Set.mem_ofPred_eq]
        have heq : (fun t ↦ g (e (e.symm t))) = g :=
          funext fun t ↦ congrArg g (e.apply_symm_apply t)
        rw [heq]; exact (Set.Finite.mem_toFinset _).mp hg
      · funext s; exact congrArg g (e.apply_symm_apply s)
  dsimp only
  rw [@LoebProduct.finProb_eq_div m V hFin S n (B n), hncard]
  have hcard : Fintype.card (@LoebProduct.Coord m V S n) = (N n) ^ p := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr e.symm, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]

private lemma measurePreserving_toTuple (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (hNE : ∀ n (t : Fin m), Nonempty ((fun n _ ↦ Fin (N n)) n t)) :
    @MeasurePreserving
      (LoebProduct.Space (fun n (_ : Fin m) ↦ Fin (N n)) U S) (UltraTuple N U p)
      (@LoebProduct.instMeasurableSpaceSpace m (fun n _ ↦ Fin (N n))
        (fun _ _ ↦ inferInstance) hNE U S)
      (loebMeasurableSpace hN U p) (toTuple e)
      (@LoebProduct.loebMeasure m (fun n _ ↦ Fin (N n))
        (fun _ _ ↦ inferInstance) hNE U hU S)
      (loebMeasure hN hU p) := by
  let V : ℕ → Fin m → Type := fun n _ ↦ Fin (N n)
  let hFin : ∀ n t, Fintype (V n t) := fun _ _ ↦ inferInstance
  let mS := @LoebProduct.instMeasurableSpaceSpace m V hFin hNE U S
  let mP := loebMeasurableSpace hN U p
  let μS := @LoebProduct.loebMeasure m V hFin hNE U hU S
  let μP := loebMeasure hN hU p
  have hnull : ∀ E, μP E = 0 → μS (toTuple e ⁻¹' E) = 0 := by
    intro E hE0
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    obtain ⟨A, hEA, hsum⟩ := exists_internal_cover hN hU E (ENNReal.coe_ne_zero.mpr hε.ne')
    calc μS (toTuple e ⁻¹' E)
        ≤ μS (⋃ i, toTuple e ⁻¹' internalSet U (A i)) :=
          measure_mono ((Set.preimage_mono hEA).trans_eq Set.preimage_iUnion)
      _ ≤ ∑' i, μS (toTuple e ⁻¹' internalSet U (A i)) := measure_iUnion_le _
      _ = ∑' i, μP (internalSet U (A i)) :=
          tsum_congr fun i ↦ loebMeasure_preimage_toTuple_internalSet hN hU e (A i) hNE
      _ ≤ μP E + ↑ε := hsum
      _ = 0 + ↑ε := by rw [hE0]
  have hmeas : @Measurable _ _ mS mP (toTuple e) := by
    intro T hT
    obtain ⟨A, hA⟩ := exists_internal_ae_eq hN hU hT
    have h0 : μS (symmDiff (toTuple e ⁻¹' T) (toTuple e ⁻¹' internalSet U A)) = 0 :=
      hnull _ hA
    have hdiff_meas : MeasurableSet[mS]
        (symmDiff (toTuple e ⁻¹' T) (toTuple e ⁻¹' internalSet U A)) :=
      @LoebProduct.measurableSet_of_loebMeasure_eq_zero m V hFin hNE U hU S _ h0
    have hA_meas : MeasurableSet[mS] (toTuple e ⁻¹' internalSet U A) := by
      rw [preimage_toTuple_internalSet]
      exact @LoebProduct.measurableSet_of_isInternal m V hFin hNE U S _
        (LoebProduct.isInternal_intSet V U S _)
    have hEq : toTuple e ⁻¹' T = symmDiff (toTuple e ⁻¹' internalSet U A)
        (symmDiff (toTuple e ⁻¹' T) (toTuple e ⁻¹' internalSet U A)) := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_preimage]
      by_cases h1 : toTuple e x ∈ T <;>
        by_cases h2 : toTuple e x ∈ internalSet U A <;> simp [h1, h2]
    rw [hEq]
    exact (hA_meas.diff hdiff_meas).union (hdiff_meas.diff hA_meas)
  refine ⟨hmeas, ?_⟩
  ext T hT
  rw [@Measure.map_apply _ _ mS mP μS (toTuple e) hmeas T hT]
  obtain ⟨A, hA⟩ := exists_internal_ae_eq hN hU hT
  have h0 : μS (symmDiff (toTuple e ⁻¹' T) (toTuple e ⁻¹' internalSet U A)) = 0 := hnull _ hA
  have hL : μS (toTuple e ⁻¹' T) = μS (toTuple e ⁻¹' internalSet U A) :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left h0,
      measure_mono_null Set.subset_union_right h0⟩)
  have hR : μP T = μP (internalSet U A) :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hA,
      measure_mono_null Set.subset_union_right hA⟩)
  rw [hL, hR, loebMeasure_preimage_toTuple_internalSet hN hU e A hNE]

private lemma measurePreserving_ofTuple (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {m p : ℕ} {S : Finset (Fin m)} (e : Fin p ≃ S)
    (hNE : ∀ n (t : Fin m), Nonempty ((fun n _ ↦ Fin (N n)) n t)) :
    @MeasurePreserving
      (UltraTuple N U p) (LoebProduct.Space (fun n (_ : Fin m) ↦ Fin (N n)) U S)
      (loebMeasurableSpace hN U p)
      (@LoebProduct.instMeasurableSpaceSpace m (fun n _ ↦ Fin (N n))
        (fun _ _ ↦ inferInstance) hNE U S)
      (ofTuple e) (loebMeasure hN hU p)
      (@LoebProduct.loebMeasure m (fun n _ ↦ Fin (N n))
        (fun _ _ ↦ inferInstance) hNE U hU S) := by
  let V : ℕ → Fin m → Type := fun n _ ↦ Fin (N n)
  let hFin : ∀ n t, Fintype (V n t) := fun _ _ ↦ inferInstance
  let mS := @LoebProduct.instMeasurableSpaceSpace m V hFin hNE U S
  let mP := loebMeasurableSpace hN U p
  let μS := @LoebProduct.loebMeasure m V hFin hNE U hU S
  let μP := loebMeasure hN hU p
  have hnull : ∀ E, μS E = 0 → μP (ofTuple e ⁻¹' E) = 0 := by
    intro E hE0
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    obtain ⟨f, hfInt, hCov, hSum⟩ :=
      @LoebProduct.exists_internal_cover_of_null m V hFin hNE U hU S E hE0 ↑ε
        (ENNReal.coe_pos.mpr hε)
    choose B hB using hfInt
    calc μP (ofTuple e ⁻¹' E)
        ≤ μP (⋃ i, ofTuple e ⁻¹' LoebProduct.intSet V U S (B i)) := by
          refine measure_mono fun x hx ↦ Set.mem_iUnion.mpr ?_
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov hx)
          exact ⟨i, by rw [← hB i]; exact hi⟩
      _ ≤ ∑' i, μP (ofTuple e ⁻¹' LoebProduct.intSet V U S (B i)) := measure_iUnion_le _
      _ = ∑' i, μS (f i) :=
          tsum_congr fun i ↦ by
            rw [loebMeasure_preimage_ofTuple_intSet hN hU e (B i) hNE, ← hB i]
      _ ≤ ↑ε := hSum.le
      _ = 0 + ↑ε := (zero_add _).symm
  have hgen_meas : ∀ {A : Set (LoebProduct.Space V U S)},
      MeasurableSet[MeasurableSpace.generateFrom {s | LoebProduct.IsInternal V U S s}] A →
      MeasurableSet[mP] (ofTuple e ⁻¹' A) := by
    intro A hA
    induction hA with
    | basic s hs =>
      rcases hs with ⟨B, rfl⟩
      rw [preimage_ofTuple_intSet]; exact measurableSet_internalSet hN _
    | empty => exact @MeasurableSet.empty _ mP
    | compl s _ ih => exact ih.compl
    | iUnion f _ ih => rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion ih
  have hmeas : @Measurable _ _ mP mS (ofTuple e) := by
    intro T hT
    obtain ⟨A, B, hAm, _, hAT, hTB, hBA0⟩ :=
      @LoebProduct.exists_generateFrom_sandwich m V hFin hNE U hU S T hT
    have h0 : μP (ofTuple e ⁻¹' T \ ofTuple e ⁻¹' A) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left (Set.preimage_mono hTB))
        (hnull _ hBA0)
    have hEq : ofTuple e ⁻¹' T =
        ofTuple e ⁻¹' A ∪ (ofTuple e ⁻¹' T \ ofTuple e ⁻¹' A) :=
      (Set.union_sdiff_cancel (Set.preimage_mono hAT)).symm
    rw [hEq]
    exact (hgen_meas hAm).union (measurableSet_of_loebMeasure_eq_zero hN hU h0)
  have hgen_eq : ∀ {A : Set (LoebProduct.Space V U S)},
      MeasurableSet[MeasurableSpace.generateFrom {s | LoebProduct.IsInternal V U S s}] A →
      μP (ofTuple e ⁻¹' A) = μS A := by
    intro A hA
    let mGen := MeasurableSpace.generateFrom {s : Set (LoebProduct.Space V U S) |
      LoebProduct.IsInternal V U S s}
    have hgen_le : mGen ≤ mS := @LoebProduct.generateFrom_isInternal_le m V hFin hNE U S
    let ν : @Measure (LoebProduct.Space V U S) mGen :=
      (@Measure.map _ _ mP mS (ofTuple e) μP).trim hgen_le
    have hagree : ∀ s ∈ {s : Set (LoebProduct.Space V U S) | LoebProduct.IsInternal V U S s},
        ν s = μS.trim hgen_le s := by
      rintro _ ⟨B, rfl⟩
      have hs : MeasurableSet[mGen] (LoebProduct.intSet V U S B) :=
        MeasurableSpace.measurableSet_generateFrom (show _ ∈ {s | LoebProduct.IsInternal V U S s}
          from LoebProduct.isInternal_intSet V U S B)
      rw [trim_measurableSet_eq hgen_le hs, trim_measurableSet_eq hgen_le hs,
        @Measure.map_apply _ _ mP mS μP (ofTuple e) hmeas _ (hgen_le _ hs),
        loebMeasure_preimage_ofTuple_intSet hN hU e B hNE]
    have hfin : @IsFiniteMeasure (LoebProduct.Space V U S) mGen ν := by
      refine ⟨?_⟩
      rw [trim_measurableSet_eq hgen_le MeasurableSet.univ,
        @Measure.map_apply _ _ mP mS μP (ofTuple e) hmeas Set.univ MeasurableSet.univ,
        Set.preimage_univ,
        @IsProbabilityMeasure.measure_univ _ mP μP (isProbabilityMeasure_loebMeasure hN hU)]
      exact ENNReal.one_lt_top
    have hext := @ext_of_generate_finite (LoebProduct.Space V U S) mGen
      ν (μS.trim hgen_le) {s | LoebProduct.IsInternal V U S s} rfl
      (@LoebProduct.isPiSystem_isInternal m V U S) hfin hagree
      (hagree Set.univ (LoebProduct.isInternal_univ V U S))
    have hval : ν A = μS.trim hgen_le A := by rw [hext]
    simpa only [ν, trim_measurableSet_eq hgen_le hA,
      @Measure.map_apply _ _ mP mS μP (ofTuple e) hmeas A (hgen_le _ hA)] using hval
  refine ⟨hmeas, ?_⟩
  ext T hT
  rw [@Measure.map_apply _ _ mP mS μP (ofTuple e) hmeas T hT]
  obtain ⟨A, B, hAm, hBm, hAT, hTB, hBA0⟩ :=
    @LoebProduct.exists_generateFrom_sandwich m V hFin hNE U hU S T hT
  have hBA : μS B = μS A := by
    have hsub : B = A ∪ (B \ A) := (Set.union_sdiff_cancel (hAT.trans hTB)).symm
    refine le_antisymm ?_ (measure_mono (hAT.trans hTB))
    calc μS B = μS (A ∪ (B \ A)) := congrArg _ hsub
      _ ≤ μS A + μS (B \ A) := measure_union_le _ _
      _ = μS A := by rw [hBA0, add_zero]
  have hTA : μS T = μS A := le_antisymm ((measure_mono hTB).trans_eq hBA) (measure_mono hAT)
  refine le_antisymm ?_ ?_
  · calc μP (ofTuple e ⁻¹' T) ≤ μP (ofTuple e ⁻¹' B) := measure_mono (Set.preimage_mono hTB)
      _ = μS B := hgen_eq hBm
      _ = μS T := hBA.trans hTA.symm
  · calc μS T = μS A := hTA
      _ = μP (ofTuple e ⁻¹' A) := (hgen_eq hAm).symm
      _ ≤ μP (ofTuple e ⁻¹' T) := measure_mono (Set.preimage_mono hAT)

private def leftSliceEquiv (j l : ℕ) :
    Fin j ≃ (Finset.univ.image (Fin.castAdd l) : Finset (Fin (j + l))) where
  toFun a := ⟨Fin.castAdd l a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  invFun t := ⟨t.val.val, by
    rcases Finset.mem_image.mp t.property with ⟨a, _, ha⟩
    have : t.val.val = a.val := congrArg Fin.val ha.symm
    omega⟩
  left_inv a := Fin.ext rfl
  right_inv t := Subtype.ext (Fin.ext rfl)

private def rightSliceEquiv (j l : ℕ) :
    Fin l ≃ (Finset.univ \ (Finset.univ.image (Fin.castAdd l)) : Finset (Fin (j + l))) where
  toFun b := ⟨Fin.natAdd j b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro h
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
    have := congrArg Fin.val ha
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega⟩⟩
  invFun t := ⟨t.val.val - j, by
    have hlt := t.val.isLt
    have hge : j ≤ t.val.val := by
      by_contra hltj
      push Not at hltj
      have hmem : t.val ∈ Finset.univ.image (Fin.castAdd l) :=
        Finset.mem_image.mpr ⟨⟨t.val.val, hltj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.mem_sdiff.mp t.property).2 hmem
    omega⟩
  left_inv b := Fin.ext (by simp)
  right_inv t := Subtype.ext (Fin.ext (by
    have hge : j ≤ t.val.val := by
      by_contra hltj
      push Not at hltj
      exact (Finset.mem_sdiff.mp t.property).2
        (Finset.mem_image.mpr ⟨⟨t.val.val, hltj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [Fin.val_natAdd]; omega))

private lemma splitSpace_symm_ofTuple {j l : ℕ}
    (y : UltraTuple N U j) (z : UltraTuple N U l) :
    (LoebProduct.splitSpace (fun n (_ : Fin (j + l)) ↦ Fin (N n)) U
        (Finset.subset_univ (Finset.univ.image (Fin.castAdd l)))).symm
      (ofTuple (leftSliceEquiv j l) y, ofTuple (rightSliceEquiv j l) z) =
    ofTuple (univFinsetEquiv (j + l)) (appendTuple y z) := by
  ext n t
  simp only [LoebProduct.splitSpace_symm_atStage, LoebProduct.splitCoord, Equiv.coe_fn_symm_mk,
    ofTuple, univFinsetEquiv, Equiv.coe_fn_symm_mk, repTuple_appendTuple]
  by_cases h : t.val ∈ Finset.univ.image (Fin.castAdd l)
  · simp only [h, ↓reduceDIte]
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
    have heq : t.val = Fin.castAdd l a := ha.symm
    have hL : (leftSliceEquiv j l).symm ⟨t.val, h⟩ = a := by
      ext; simp [leftSliceEquiv, heq]
    rw [hL, heq, Fin.addCases_left]
  · simp only [h, ↓reduceDIte]
    have hge : j ≤ t.val.val := by
      by_contra hlt; push Not at hlt
      exact h (Finset.mem_image.mpr ⟨⟨t.val.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    let b : Fin l := ⟨t.val.val - j, by have := t.val.isLt; omega⟩
    have heq : t.val = Fin.natAdd j b := Fin.ext (by simp [b]; omega)
    have hR : (rightSliceEquiv j l).symm ⟨t.val, Finset.mem_sdiff.mpr ⟨t.property, h⟩⟩ = b := by
      ext; simp [rightSliceEquiv, b]
    rw [hR, heq, Fin.addCases_right]

end Bridge

/-- Keisler's Fubini theorem for arbitrary Loeb-measurable sets. -/
theorem loeb_fubini_set (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {j l : ℕ}
    {S : Set (UltraTuple N U (j + l))}
    (hS : MeasurableSet[loebMeasurableSpace hN U (j + l)] S) :
    (∀ᵐ z ∂(loebMeasure hN hU l),
      MeasurableSet[loebMeasurableSpace hN U j] {y | appendTuple y z ∈ S}) ∧
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal) ∧
    ∫ z, (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal
      ∂(loebMeasure hN hU l) =
      (loebMeasure hN hU (j + l) S).toReal := by
  let V : ℕ → Fin (j + l) → Type := fun n _ ↦ Fin (N n)
  let hFin : ∀ n t, Fintype (V n t) := fun _ _ ↦ inferInstance
  let hNE : ∀ n t, Nonempty (V n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  let S_L : Finset (Fin (j + l)) := Finset.univ.image (Fin.castAdd l)
  let e_all := univFinsetEquiv (j + l)
  let e_L := leftSliceEquiv j l
  let e_R := rightSliceEquiv j l
  let mPjl := loebMeasurableSpace hN U (j + l)
  let mPj := loebMeasurableSpace hN U j
  let mPl := loebMeasurableSpace hN U l
  let μjl := loebMeasure hN hU (j + l)
  let μj := loebMeasure hN hU j
  let μl := loebMeasure hN hU l
  let mSall := @LoebProduct.instMeasurableSpaceSpace (j + l) V hFin hNE U Finset.univ
  let mSL := @LoebProduct.instMeasurableSpaceSpace (j + l) V hFin hNE U S_L
  let mSD := @LoebProduct.instMeasurableSpaceSpace (j + l) V hFin hNE U (Finset.univ \ S_L)
  let μSall := @LoebProduct.loebMeasure (j + l) V hFin hNE U hU Finset.univ
  let μSL := @LoebProduct.loebMeasure (j + l) V hFin hNE U hU S_L
  let μSD := @LoebProduct.loebMeasure (j + l) V hFin hNE U hU (Finset.univ \ S_L)
  have mp_to_all := measurePreserving_toTuple hN hU e_all hNE
  have mp_of_L := measurePreserving_ofTuple hN hU e_L hNE
  have mp_of_R := measurePreserving_ofTuple hN hU e_R hNE
  let E : Set (LoebProduct.Space V U Finset.univ) := toTuple e_all ⁻¹' S
  have hE : MeasurableSet[mSall] E := mp_to_all.measurable hS
  have hfub := @LoebProduct.keisler_fubini_set (j + l) V hFin hNE U hU S_L Finset.univ
    (Finset.subset_univ S_L) E hE
  have hslice_pre : ∀ z : UltraTuple N U l,
      ofTuple e_L ⁻¹' LoebProduct.sliceSet V U (Finset.subset_univ S_L) E (ofTuple e_R z) =
      {y | appendTuple y z ∈ S} := fun z ↦ by
    ext y
    change (LoebProduct.splitSpace (fun n (_ : Fin (j + l)) ↦ Fin (N n)) U
        (Finset.subset_univ (Finset.univ.image (Fin.castAdd l)))).symm
      (ofTuple (leftSliceEquiv j l) y, ofTuple (rightSliceEquiv j l) z) ∈
      toTuple e_all ⁻¹' S ↔ appendTuple y z ∈ S
    rw [splitSpace_symm_ofTuple, Set.mem_preimage, toTuple_ofTuple]
  have hae_meas : ∀ᵐ z ∂μl, MeasurableSet[mPj] {y | appendTuple y z ∈ S} := by
    refine (mp_of_R.quasiMeasurePreserving.ae hfub.1).mono fun z hz ↦ ?_
    rw [← hslice_pre z]
    exact mp_of_L.measurable hz
  have hae_eq : (fun z ↦ (μj {y | appendTuple y z ∈ S}).toReal) =ᵐ[μl]
      (fun z ↦ (μSL (LoebProduct.sliceSet V U
        (Finset.subset_univ S_L) E (ofTuple e_R z))).toReal) := by
    refine (mp_of_R.quasiMeasurePreserving.ae hfub.1).mono fun z hz ↦ ?_
    dsimp only
    rw [← hslice_pre z,
      @MeasurePreserving.measure_preimage _ _ mPj mSL μj μSL (ofTuple e_L) mp_of_L
        _ hz.nullMeasurableSet]
  have hrhs_meas : Measurable[mPl]
      (fun z ↦ (μSL (LoebProduct.sliceSet V U
        (Finset.subset_univ S_L) E (ofTuple e_R z))).toReal) :=
    hfub.2.1.ennreal_toReal.comp mp_of_R.measurable
  have hmeas : Measurable[mPl] (fun z ↦ (μj {y | appendTuple y z ∈ S}).toReal) :=
    measurable_of_ae_eq_loeb hN hU hrhs_meas hae_eq
  refine ⟨hae_meas, hmeas, ?_⟩
  let _ : MeasurableSpace (UltraTuple N U l) := mPl
  let _ : MeasurableSpace (LoebProduct.Space V U (Finset.univ \ S_L)) := mSD
  have hmapR : μSD = @Measure.map _ _ mPl mSD (ofTuple e_R) μl := mp_of_R.map_eq.symm
  have hint_eq : ∫ z, (μj {y | appendTuple y z ∈ S}).toReal ∂μl =
      ∫ z', (μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z')).toReal ∂μSD := by
    rw [integral_congr_ae hae_eq, hmapR,
      integral_map mp_of_R.aemeasurable hfub.2.1.ennreal_toReal.aestronglyMeasurable]
  have htoReal : ENNReal.ofReal
      (∫ z', (μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z')).toReal ∂μSD) =
      ∫⁻ z', μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z') ∂μSD := by
    let _ : IsProbabilityMeasure μSL :=
      @LoebProduct.instIsProbabilityMeasureLoeb (j + l) V hFin hNE U hU S_L
    let _ : IsProbabilityMeasure μSD :=
      @LoebProduct.instIsProbabilityMeasureLoeb (j + l) V hFin hNE U hU (Finset.univ \ S_L)
    have hfin : ∀ z', μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z') < ⊤ :=
      fun z' ↦ @measure_lt_top _ mSL μSL _ _
    have hIntToReal :
        ∫ z', (μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z')).toReal ∂μSD =
          (∫⁻ z', μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z') ∂μSD).toReal :=
      @integral_toReal _ mSD μSD _ hfub.2.1.aemeasurable (Eventually.of_forall hfin)
    rw [hIntToReal, ENNReal.ofReal_toReal]
    refine ((@lintegral_mono _ mSD μSD _ _ fun z' ↦ by
      let _ : MeasurableSpace (LoebProduct.Space V U S_L) := mSL
      exact prob_le_one (μ := μSL)).trans_lt ?_).ne
    rw [@lintegral_const _ mSD μSD 1, @IsProbabilityMeasure.measure_univ _ mSD μSD _, one_mul]
    exact ENNReal.one_lt_top
  rw [hint_eq]
  have hfin_int : 0 ≤ ∫ z', (μSL (LoebProduct.sliceSet V U (Finset.subset_univ S_L) E z')).toReal
      ∂μSD :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_ofReal hfin_int, htoReal, ← hfub.2.2,
    @MeasurePreserving.measure_preimage _ _ mSall mPjl μSall μjl
      (toTuple e_all) mp_to_all _ hS.nullMeasurableSet]

/-- Keisler's Fubini theorem for internal subsets of `UltraTuple N U (j + l)`. -/
theorem loeb_fubini_internal (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {j l : ℕ}
    (A : ∀ n : ℕ, Finset (Fin (j + l) → Fin (N n))) :
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A}).toReal) ∧
    ∫ z, (loebMeasure hN hU j {y | appendTuple y z ∈ internalSet U A}).toReal
      ∂(loebMeasure hN hU l) =
      (loebMeasure hN hU (j + l) (internalSet U A)).toReal :=
  let h := loeb_fubini_set hN hU (measurableSet_internalSet hN A)
  ⟨h.2.1, h.2.2⟩

/-- Keisler's Fubini theorem for Loeb null sets. -/
theorem loeb_fubini_null (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {j l : ℕ}
    {S : Set (UltraTuple N U (j + l))} (hS : loebMeasure hN hU (j + l) S = 0) :
    ∀ᵐ z ∂(loebMeasure hN hU l),
      loebMeasure hN hU j {y | appendTuple y z ∈ S} = 0 := by
  let _ : MeasurableSpace (UltraTuple N U l) := loebMeasurableSpace hN U l
  have hSm : MeasurableSet[loebMeasurableSpace hN U (j + l)] S :=
    measurableSet_of_loebMeasure_eq_zero hN hU hS
  obtain ⟨_, hm, hint⟩ := loeb_fubini_set hN hU hSm
  rw [hS, ENNReal.toReal_zero] at hint
  have hint_pos : Integrable (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal)
      (loebMeasure hN hU l) := by
    let _ := isProbabilityMeasure_loebMeasure (N := N) (k := l) hN hU
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((loebMeasure_le_one hN hU _).trans_eq ENNReal.ofReal_one.symm)
  have hae :
      (fun z ↦ (loebMeasure hN hU j {y | appendTuple y z ∈ S}).toReal) =ᵐ[loebMeasure hN hU l] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hint_pos).mp hint
  refine hae.mono fun z hz ↦ ?_
  dsimp only [Pi.zero_apply] at hz
  rw [← ENNReal.ofReal_toReal (loebMeasure_ne_top hN hU _), hz, ENNReal.ofReal_zero]

/-- **Keisler's Fubini Theorem** for bounded Loeb-measurable functions on
`UltraTuple N U (j + l)`. -/
theorem loeb_fubini_integral (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j l : ℕ} {f : UltraTuple N U (j + l) → ℝ} {C : ℝ}
    (hf : Measurable[loebMeasurableSpace hN U (j + l)] f)
    (hbound : ∀ x, |f x| ≤ C) :
    (∀ᵐ z ∂(loebMeasure hN hU l),
      Measurable[loebMeasurableSpace hN U j] (fun y ↦ f (appendTuple y z))) ∧
    Measurable[loebMeasurableSpace hN U l]
      (fun z ↦ ∫ y, f (appendTuple y z) ∂(loebMeasure hN hU j)) ∧
    ∫ x, f x ∂(loebMeasure hN hU (j + l)) =
      ∫ z, (∫ y, f (appendTuple y z) ∂(loebMeasure hN hU j)) ∂(loebMeasure hN hU l) := by
  let V : ℕ → Fin (j + l) → Type := fun n _ ↦ Fin (N n)
  let hFin : ∀ n t, Fintype (V n t) := fun _ _ ↦ inferInstance
  let hNE : ∀ n t, Nonempty (V n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  let S_L : Finset (Fin (j + l)) := Finset.univ.image (Fin.castAdd l)
  let e_all := univFinsetEquiv (j + l)
  let e_L := leftSliceEquiv j l
  let e_R := rightSliceEquiv j l
  let mPj := loebMeasurableSpace hN U j
  let mPl := loebMeasurableSpace hN U l
  let mPjl := loebMeasurableSpace hN U (j + l)
  let μj := loebMeasure hN hU j
  let μl := loebMeasure hN hU l
  let μjl := loebMeasure hN hU (j + l)
  let mSall := @LoebProduct.instMeasurableSpaceSpace (j + l) V hFin hNE U Finset.univ
  let mSL := @LoebProduct.instMeasurableSpaceSpace (j + l) V hFin hNE U S_L
  let mSD := @LoebProduct.instMeasurableSpaceSpace (j + l) V hFin hNE U (Finset.univ \ S_L)
  let μSall := @LoebProduct.loebMeasure (j + l) V hFin hNE U hU Finset.univ
  let μSL := @LoebProduct.loebMeasure (j + l) V hFin hNE U hU S_L
  let μSD := @LoebProduct.loebMeasure (j + l) V hFin hNE U hU (Finset.univ \ S_L)
  have mp_to_all := measurePreserving_toTuple hN hU e_all hNE
  have mp_of_L := measurePreserving_ofTuple hN hU e_L hNE
  have mp_of_R := measurePreserving_ofTuple hN hU e_R hNE
  let F : LoebProduct.Space V U Finset.univ → ℝ := f ∘ toTuple e_all
  have hF_meas : Measurable[mSall] F := hf.comp mp_to_all.measurable
  have hF_bdd : ∀ w, |F w| ≤ C := fun w ↦ hbound (toTuple e_all w)
  have hfub := @LoebProduct.keisler_fubini_integral (j + l) V hFin hNE U hU S_L Finset.univ
    (Finset.subset_univ S_L) F hF_meas C hF_bdd
  have hF_outer_meas := @LoebProduct.measurable_keisler_fubini_integral (j + l) V hFin hNE U hU
    S_L Finset.univ (Finset.subset_univ S_L) F hF_meas C hF_bdd
  have hslice_eq : ∀ (y : UltraTuple N U j) (z : UltraTuple N U l),
      F ((LoebProduct.splitSpace V U (Finset.subset_univ S_L)).symm
        (ofTuple e_L y, ofTuple e_R z)) = f (appendTuple y z) := fun y z ↦ by
    change f (toTuple e_all ((LoebProduct.splitSpace (fun n (_ : Fin (j + l)) ↦ Fin (N n)) U
        (Finset.subset_univ (Finset.univ.image (Fin.castAdd l)))).symm
      (ofTuple (leftSliceEquiv j l) y, ofTuple (rightSliceEquiv j l) z))) = f (appendTuple y z)
    rw [splitSpace_symm_ofTuple, toTuple_ofTuple]
  have hae_slice : ∀ᵐ z ∂μl, Measurable[mPj] (fun y ↦ f (appendTuple y z)) := by
    refine (mp_of_R.quasiMeasurePreserving.ae hfub.1).mono fun z hz ↦ ?_
    have hfun : (fun y ↦ f (appendTuple y z)) =
        (fun y' ↦ F ((LoebProduct.splitSpace V U (Finset.subset_univ S_L)).symm
          (y', ofTuple e_R z))) ∘ ofTuple e_L := by
      funext y; exact (hslice_eq y z).symm
    rw [hfun]
    exact hz.comp mp_of_L.measurable
  have hmapL : μSL = @Measure.map _ _ mPj mSL (ofTuple e_L) μj := mp_of_L.map_eq.symm
  have hmapAll : μjl = @Measure.map _ _ mSall mPjl (toTuple e_all) μSall := mp_to_all.map_eq.symm
  have hmapR : μSD = @Measure.map _ _ mPl mSD (ofTuple e_R) μl := mp_of_R.map_eq.symm
  have hae_outer_eq : (fun z : UltraTuple N U l ↦ ∫ y, f (appendTuple y z) ∂μj) =ᵐ[μl]
      fun z ↦ ∫ y', F ((LoebProduct.splitSpace V U (Finset.subset_univ S_L)).symm
        (y', ofTuple e_R z)) ∂μSL := by
    refine (mp_of_R.quasiMeasurePreserving.ae hfub.1).mono fun z hz ↦ ?_
    let _ : MeasurableSpace (UltraTuple N U j) := mPj
    let _ : MeasurableSpace (LoebProduct.Space V U S_L) := mSL
    dsimp only
    rw [hmapL, integral_map mp_of_L.aemeasurable hz.aestronglyMeasurable]
    congr 1; funext y; exact (hslice_eq y z).symm
  have houter_meas : Measurable[mPl] (fun z ↦ ∫ y, f (appendTuple y z) ∂μj) :=
    measurable_of_ae_eq_loeb hN hU (hF_outer_meas.comp mp_of_R.measurable) hae_outer_eq
  refine ⟨hae_slice, houter_meas, ?_⟩
  let _ : MeasurableSpace (UltraTuple N U (j + l)) := mPjl
  let _ : MeasurableSpace (UltraTuple N U l) := mPl
  let _ : MeasurableSpace (LoebProduct.Space V U Finset.univ) := mSall
  let _ : MeasurableSpace (LoebProduct.Space V U (Finset.univ \ S_L)) := mSD
  calc ∫ x, f x ∂μjl
      = ∫ w, f (toTuple e_all w) ∂μSall := by
        rw [hmapAll, integral_map mp_to_all.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ z', (∫ y', F ((LoebProduct.splitSpace V U (Finset.subset_univ S_L)).symm
          (y', z')) ∂μSL) ∂μSD := hfub.2
    _ = ∫ z, (∫ y', F ((LoebProduct.splitSpace V U (Finset.subset_univ S_L)).symm
          (y', ofTuple e_R z)) ∂μSL) ∂μl := by
        rw [hmapR, integral_map mp_of_R.aemeasurable hF_outer_meas.aestronglyMeasurable]
    _ = ∫ z, (∫ y, f (appendTuple y z) ∂μj) ∂μl := integral_congr_ae hae_outer_eq.symm

end KeislerFubini

end TauCeti.UniformHypergraph.InducedRemoval

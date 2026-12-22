module

public import PaperLib.Combinatorics.KeyPolynomial.Kohnert

/-!
# Placement Characterization of Kohnert Diagrams

This module characterizes `kohnertDiagrams α` via valid Kohnert placements `P : Fin n → ℕ → Fin n`:
a diagram `D : Diagram n` is Kohnert-reachable from `skylineDiagram α` if and only if there exists
a map `P` sending each cell `(r, c)` with `c < α r` to a cell `(P r c, c) ∈ D`, bijectively onto
`D` within each column, weakly below its original row (`P r c ≤ r`), and weakly decreasing along
each original row (`P r (c + 1) ≤ P r c`).

It also provides reusable placement-transformation lemmas (single-cell updates, two-row column
swaps, and move-and-swap column bijections) used to establish the Demazure crystal structure on
Kohnert diagrams.

## Main declarations

- `KeyPolynomial.IsKohnertPlacement`, `KeyPolynomial.isKohnertPlacement_def`,
  `KeyPolynomial.IsKohnertPlacement.mono_le`, `KeyPolynomial.IsKohnertPlacement.eq_self_of_le`,
  `KeyPolynomial.isKohnertPlacement_skylineDiagram`: Kohnert placements and monotonicity.
- `KeyPolynomial.mem_kohnertDiagrams_iff_exists_placement`: characterization
  `D ∈ kohnertDiagrams α ↔ ∃ P, IsKohnertPlacement α D P`.
- `KeyPolynomial.isKohnertPlacement_of_swap_pair`,
  `KeyPolynomial.isKohnertPlacement_of_move_and_swap`: reusable placement-preserving
  transformations for crystal operators and adjacent row swaps.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Kohnert Placements -/

section Placements

variable {n : ℕ}

/-- A valid Kohnert placement `P : Fin n → ℕ → Fin n` of a weak composition `α` onto a diagram `D`
assigns each cell `(r, c)` with `c < α r` to a row `P r c ≤ r` in column `c`, bijectively onto the
cells of `D`, weakly decreasing along each original row `r`. -/
def IsKohnertPlacement (α : Fin n → ℕ) (D : Diagram n) (P : Fin n → ℕ → Fin n) : Prop :=
  (∀ r : Fin n, ∀ c : ℕ, c < α r → (P r c, c) ∈ D) ∧
  (∀ p ∈ D, ∃ r : Fin n, p.2 < α r ∧ P r p.2 = p.1) ∧
  (∀ c : ℕ, ∀ r₁ r₂ : Fin n, c < α r₁ → c < α r₂ → P r₁ c = P r₂ c → r₁ = r₂) ∧
  (∀ r : Fin n, ∀ c : ℕ, c < α r → P r c ≤ r) ∧
  (∀ r : Fin n, ∀ c : ℕ, c + 1 < α r → P r (c + 1) ≤ P r c)

/-- Defining equivalence for `IsKohnertPlacement`. -/
theorem isKohnertPlacement_def (α : Fin n → ℕ) (D : Diagram n) (P : Fin n → ℕ → Fin n) :
    IsKohnertPlacement α D P ↔
      (∀ r : Fin n, ∀ c : ℕ, c < α r → (P r c, c) ∈ D) ∧
      (∀ p ∈ D, ∃ r : Fin n, p.2 < α r ∧ P r p.2 = p.1) ∧
      (∀ c : ℕ, ∀ r₁ r₂ : Fin n, c < α r₁ → c < α r₂ → P r₁ c = P r₂ c → r₁ = r₂) ∧
      (∀ r : Fin n, ∀ c : ℕ, c < α r → P r c ≤ r) ∧
      (∀ r : Fin n, ∀ c : ℕ, c + 1 < α r → P r (c + 1) ≤ P r c) :=
  Iff.rfl

/-- A Kohnert placement is antitone (weakly decreasing) in the column index along each row `r`. -/
theorem IsKohnertPlacement.mono_le {α : Fin n → ℕ} {D : Diagram n} {P : Fin n → ℕ → Fin n}
    (hP : IsKohnertPlacement α D P) {r : Fin n} {c₁ c₂ : ℕ}
    (h12 : c₁ ≤ c₂) (hc₂ : c₂ < α r) : P r c₂ ≤ P r c₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (hP.2.2.2.2 r (c₁ + k) (by omega)).trans (ih (by omega) (by omega))

/-- If `P r c = r` in a Kohnert placement, then `P r c' = r` for all `c' ≤ c`. -/
theorem IsKohnertPlacement.eq_self_of_le {α : Fin n → ℕ} {D : Diagram n} {P : Fin n → ℕ → Fin n}
    (hP : IsKohnertPlacement α D P) {r : Fin n} {c₁ c₂ : ℕ}
    (h12 : c₁ ≤ c₂) (hc₂ : c₂ < α r) (heq : P r c₂ = r) : P r c₁ = r :=
  le_antisymm (hP.2.2.2.1 r c₁ (lt_of_le_of_lt h12 hc₂))
    (calc r = P r c₂ := heq.symm
      _ ≤ P r c₁ := hP.mono_le h12 hc₂)

/-- The identity placement witnesses `IsKohnertPlacement` for `skylineDiagram α`. -/
theorem isKohnertPlacement_skylineDiagram (α : Fin n → ℕ) :
    IsKohnertPlacement α (skylineDiagram α) (fun r _ ↦ r) := by
  refine ⟨fun r c hc ↦ mem_skylineDiagram_iff.mpr hc, ?_, ?_, fun _ _ _ ↦ le_rfl,
    fun _ _ _ ↦ le_rfl⟩
  · intro ⟨r, c⟩ hp
    exact ⟨r, mem_skylineDiagram_iff.mp hp, rfl⟩
  · intro _ _ _ _ _ h
    exact h

private lemma kohnertMove_kohnertMove_chain {D : Diagram n} {a s b : Fin n} {c : ℕ}
    (has : a ≠ s) (hab : a ≠ b) (hs : (s, c) ∈ D) :
    kohnertMove (kohnertMove D s b c) a s c = kohnertMove D a b c := by
  ext ⟨r, m⟩
  simp only [mem_kohnertMove_iff, Prod.mk.injEq]
  by_cases hm : m = c
  · subst hm
    constructor
    · rintro (⟨rfl, _⟩ | ⟨hne, ⟨rfl, _⟩ | ⟨_, hD⟩⟩)
      · exact Or.inr ⟨fun h ↦ has (Prod.mk.inj h).1.symm, hs⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hne, hD⟩
    · rintro (⟨rfl, _⟩ | ⟨hne, hD⟩)
      · exact Or.inr ⟨fun h ↦ hab (Prod.mk.inj h).1.symm, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hrs : r = s
        · subst hrs; exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hne, Or.inr ⟨fun h ↦ hrs (Prod.mk.inj h).1, hD⟩⟩
  · simp [hm]

private lemma isKohnertPlacement_update_cell {α : Fin n → ℕ} {D : Diagram n}
    {P : Fin n → ℕ → Fin n} (hP : IsKohnertPlacement α D P)
    {r₀ : Fin n} {c₀ : ℕ} {a b : Fin n}
    (hc₀ : c₀ < α r₀) (ha : P r₀ c₀ = a) (hb_not : (b, c₀) ∉ D)
    (hbr : b ≤ r₀)
    (hleft : 0 < c₀ → b ≤ P r₀ (c₀ - 1))
    (hright : c₀ + 1 < α r₀ → P r₀ (c₀ + 1) ≤ b) :
    IsKohnertPlacement α (kohnertMove D a b c₀)
      (fun r c ↦ if r = r₀ ∧ c = c₀ then b else P r c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r c hc
    rw [mem_kohnertMove_iff]
    dsimp only
    split_ifs with hrc
    · rcases hrc with ⟨rfl, rfl⟩; exact Or.inl rfl
    · refine Or.inr ⟨?_, hP.1 r c hc⟩
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      subst h2
      exact hrc ⟨hP.2.2.1 c r r₀ hc hc₀ (h1.trans ha.symm), rfl⟩
  · intro ⟨s, c⟩ hp
    rw [mem_kohnertMove_iff] at hp
    rcases hp with heq | ⟨hne, hD⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨r₀, hc₀, by simp⟩
    · rcases hP.2.1 (s, c) hD with ⟨r, hcr, hPr⟩
      dsimp only at hcr hPr
      refine ⟨r, hcr, ?_⟩
      dsimp only
      split_ifs with hrc
      · rcases hrc with ⟨rfl, rfl⟩
        exact False.elim (hne (Prod.ext (hPr.symm.trans ha) rfl))
      · exact hPr
  · intro c r₁ r₂ h1 h2 heq
    dsimp only at heq
    by_cases hc : c = c₀
    · subst hc
      by_cases h10 : r₁ = r₀ <;> by_cases h20 : r₂ = r₀
      · exact h10.trans h20.symm
      · simp only [h10, h20, and_self, ite_true, false_and, ite_false] at heq
        exact absurd (heq ▸ hP.1 r₂ c h2) hb_not
      · simp only [h10, h20, and_self, ite_true, false_and, ite_false] at heq
        exact absurd (heq.symm ▸ hP.1 r₁ c h1) hb_not
      · simp only [h10, h20, false_and, ite_false] at heq
        exact hP.2.2.1 c r₁ r₂ h1 h2 heq
    · simp only [hc, and_false, ite_false] at heq
      exact hP.2.2.1 c r₁ r₂ h1 h2 heq
  · intro r c hc
    dsimp only
    split_ifs with hrc
    · rcases hrc with ⟨rfl, rfl⟩; exact hbr
    · exact hP.2.2.2.1 r c hc
  · intro r c hc
    dsimp only
    by_cases hr : r = r₀
    · subst hr
      by_cases h1 : c + 1 = c₀
      · have hpos : 0 < c₀ := by omega
        have hc_eq : c = c₀ - 1 := by omega
        have hne : c ≠ c₀ := by omega
        simp only [h1, hne, and_self, ite_true, and_false, ite_false]
        exact hc_eq ▸ hleft hpos
      · by_cases h2 : c = c₀
        · subst h2
          simp only [h1, and_false, ite_false, and_self, ite_true]
          exact hright hc
        · simp only [h1, h2, and_false, ite_false]
          exact hP.2.2.2.2 r c hc
    · simp only [hr, false_and, ite_false]
      exact hP.2.2.2.2 r c hc

private lemma exists_placement_kohnertMove_drop {α : Fin n → ℕ} :
    ∀ (k : ℕ) {D : Diagram n} {P : Fin n → ℕ → Fin n} {a b : Fin n} {c : ℕ},
      (a : ℕ) = k →
      IsKohnertPlacement α D P →
      b < a →
      (a, c) ∈ D →
      (b, c) ∉ D →
      (∀ s : Fin n, b < s → s < a → (s, c) ∈ D) →
      (∀ r : Fin n, c < α r → P r c = a → c + 1 < α r → P r (c + 1) < a) →
      ∃ P' : Fin n → ℕ → Fin n,
        IsKohnertPlacement α (kohnertMove D a b c) P' ∧
        ∀ r : Fin n, ∀ c' : ℕ, (c' ≠ c ∨ a < P r c') → P' r c' = P r c' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro D P a b c hak hP hba ha_mem hb_not hmid hstrict
    rcases hP.2.1 (a, c) ha_mem with ⟨r₀, hc₀, hPr₀⟩
    dsimp only at hc₀ hPr₀
    by_cases hstop : c + 1 < α r₀ → P r₀ (c + 1) ≤ b
    · refine ⟨fun r c' ↦ if r = r₀ ∧ c' = c then b else P r c', ?_, ?_⟩
      · refine isKohnertPlacement_update_cell hP hc₀ hPr₀ hb_not
          (hba.le.trans (hPr₀ ▸ hP.2.2.2.1 r₀ c hc₀)) ?_ hstop
        intro hpos
        exact hba.le.trans (hPr₀ ▸ hP.mono_le (by omega : c - 1 ≤ c) hc₀)
      · intro r c' hcond
        dsimp only
        split_ifs with hrc
        · rcases hrc with ⟨rfl, rfl⟩
          rcases hcond with hne | hlt
          · exact absurd rfl hne
          · exact absurd hlt (not_lt_of_ge hPr₀.le)
        · rfl
    · push Not at hstop
      rcases hstop with ⟨hc1, hbs⟩
      set s := P r₀ (c + 1)
      have hsa : s < a := hstrict r₀ hc₀ hPr₀ hc1
      have hs_mem : (s, c) ∈ D := hmid s hbs hsa
      have hstrict_s : ∀ r : Fin n, c < α r → P r c = s → c + 1 < α r → P r (c + 1) < s := by
        intro r hcr hPrc hcr1
        have hle : P r (c + 1) ≤ s := hPrc ▸ hP.2.2.2.2 r c hcr1
        have hr_ne : r ≠ r₀ := fun heq ↦ hsa.ne (hPrc.symm.trans (heq ▸ hPr₀))
        have hne : P r (c + 1) ≠ s := fun heq ↦ hr_ne (hP.2.2.1 (c + 1) r r₀ hcr1 hc1 heq)
        exact lt_of_le_of_ne hle hne
      obtain ⟨P₁, hP₁, hP₁_eq⟩ := ih (s : ℕ) (hak ▸ hsa) rfl hP hbs hs_mem hb_not
        (fun t hbt hts ↦ hmid t hbt (hts.trans hsa)) hstrict_s
      have hP₁r₀ : P₁ r₀ c = a := (hP₁_eq r₀ c (Or.inr (hPr₀ ▸ hsa))).trans hPr₀
      have hP₁r₀_succ : P₁ r₀ (c + 1) = s := hP₁_eq r₀ (c + 1) (Or.inl (by omega))
      have hs_not : (s, c) ∉ kohnertMove D s b c := by
        rw [mem_kohnertMove_iff]
        rintro (heq | ⟨hne, _⟩)
        · exact hbs.ne' (Prod.mk.inj heq).1
        · exact hne rfl
      have hP' : IsKohnertPlacement α (kohnertMove (kohnertMove D s b c) a s c)
          (fun r c' ↦ if r = r₀ ∧ c' = c then s else P₁ r c') := by
        refine isKohnertPlacement_update_cell hP₁ hc₀ hP₁r₀ hs_not
          (hP.2.2.2.1 r₀ (c + 1) hc1) ?_ (fun _ ↦ hP₁r₀_succ.le)
        intro hpos
        rw [hP₁_eq r₀ (c - 1) (Or.inl (by omega))]
        exact hsa.le.trans (hPr₀ ▸ hP.mono_le (by omega : c - 1 ≤ c) hc₀)
      rw [kohnertMove_kohnertMove_chain hsa.ne' hba.ne' hs_mem] at hP'
      refine ⟨fun r c' ↦ if r = r₀ ∧ c' = c then s else P₁ r c', hP', ?_⟩
      intro r c' hcond
      dsimp only
      split_ifs with hrc
      · rcases hrc with ⟨rfl, rfl⟩
        rcases hcond with hne | hlt
        · exact absurd rfl hne
        · exact absurd hlt (not_lt_of_ge hPr₀.le)
      · exact hP₁_eq r c' (hcond.imp id (fun hlt ↦ hsa.trans hlt))

private lemma exists_placement_of_kohnertStep {α : Fin n → ℕ} {D D' : Diagram n}
    (hD : ∃ P, IsKohnertPlacement α D P) (hstep : KohnertStep D D') :
    ∃ P', IsKohnertPlacement α D' P' := by
  rcases hD with ⟨P, hP⟩
  rcases hstep with ⟨a, b, c, hright, htgt, rfl⟩
  have hstrict : ∀ r : Fin n, c < α r → P r c = a → c + 1 < α r → P r (c + 1) < a := by
    intro r _ hPrc hcr1
    have hle : P r (c + 1) ≤ a := hPrc ▸ hP.2.2.2.2 r c hcr1
    have hne : P r (c + 1) ≠ a := fun heq ↦ by
      have hle_c := hright.le_of_mem (heq ▸ hP.1 r (c + 1) hcr1)
      omega
    exact lt_of_le_of_ne hle hne
  obtain ⟨P', hP', _⟩ := exists_placement_kohnertMove_drop (a : ℕ) rfl hP htgt.1 hright.mem
    htgt.2.1 htgt.2.2 hstrict
  exact ⟨P', hP'⟩

private def placementDropSum (α : Fin n → ℕ) (P : Fin n → ℕ → Fin n) : ℕ :=
  ∑ r : Fin n, ∑ c ∈ Finset.range (α r), ((r : ℕ) - (P r c : ℕ))

private lemma kohnertReach_of_isKohnertPlacement {α : Fin n → ℕ} :
    ∀ (m : ℕ) {D : Diagram n} {P : Fin n → ℕ → Fin n},
      placementDropSum α P = m → IsKohnertPlacement α D P →
      KohnertReach (skylineDiagram α) D := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D P hm hP
    by_cases h0 : m = 0
    · have hEq : D = skylineDiagram α := by
        have hsum0 : placementDropSum α P = 0 := hm.trans h0
        have hPr : ∀ r : Fin n, ∀ c : ℕ, c < α r → P r c = r := by
          intro r c hc
          have h1 := Finset.sum_eq_zero_iff.mp hsum0 r (Finset.mem_univ r)
          have h2 := Finset.sum_eq_zero_iff.mp h1 c (Finset.mem_range.mpr hc)
          have hle := hP.2.2.2.1 r c hc
          exact Fin.ext (by omega)
        ext ⟨r, c⟩
        rw [mem_skylineDiagram_iff]
        constructor
        · intro hp
          rcases hP.2.1 (r, c) hp with ⟨r', hcr', hPr'⟩
          dsimp only at hcr' hPr'
          rw [hPr r' c hcr'] at hPr'
          exact hPr' ▸ hcr'
        · intro hc
          exact hPr r c hc ▸ hP.1 r c hc
      exact hEq ▸ kohnertReach_refl _
    · have hex : ∃ r : Fin n, ∃ c : ℕ, c < α r ∧ P r c < r := by
        by_contra hno
        push Not at hno
        apply h0
        rw [← hm, placementDropSum]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c hc ↦ ?_
        have hge := hno r c (Finset.mem_range.mp hc)
        have hle := hP.2.2.2.1 r c (Finset.mem_range.mp hc)
        have : (P r c : ℕ) = (r : ℕ) := le_antisymm hle hge
        omega
      let S : Finset (Fin n) := Finset.univ.biUnion fun r : Fin n ↦
        ((Finset.range (α r)).filter fun c ↦ P r c < r).image (fun c ↦ P r c)
      have hSne : S.Nonempty := by
        rcases hex with ⟨r, c, hc, hlt⟩
        exact ⟨P r c, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hlt⟩, rfl⟩⟩⟩
      let b : Fin n := S.max' hSne
      have hb_mem : b ∈ S := Finset.max'_mem S hSne
      have hgt_unmoved : ∀ r : Fin n, ∀ c : ℕ, c < α r → b < P r c → P r c = r := by
        intro r c hc hlt
        by_contra hne
        have hlt_r : P r c < r := lt_of_le_of_ne (hP.2.2.2.1 r c hc) hne
        have hmemS : P r c ∈ S := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hlt_r⟩, rfl⟩⟩
        exact not_le_of_gt hlt (Finset.le_max' S (P r c) hmemS)
      rcases Finset.mem_biUnion.mp hb_mem with ⟨r₀, _, hr₀_img⟩
      rcases Finset.mem_image.mp hr₀_img with ⟨c₁, hc₁_flt, hPc₁⟩
      rcases Finset.mem_filter.mp hc₁_flt with ⟨hc₁_rng, hc₁_lt⟩
      let C₀ : Finset ℕ := (Finset.range (α r₀)).filter fun c ↦ P r₀ c = b
      have hC₀ne : C₀.Nonempty := ⟨c₁, Finset.mem_filter.mpr ⟨hc₁_rng, hPc₁⟩⟩
      let c₀ : ℕ := C₀.min' hC₀ne
      have hc₀_mem : c₀ ∈ C₀ := Finset.min'_mem C₀ hC₀ne
      have hc₀ : c₀ < α r₀ := Finset.mem_range.mp (Finset.mem_filter.mp hc₀_mem).1
      have hPc₀ : P r₀ c₀ = b := (Finset.mem_filter.mp hc₀_mem).2
      have hbr₀ : b < r₀ := hPc₁ ▸ hc₁_lt
      have hr₀_not : (r₀, c₀) ∉ D := by
        intro hmem
        rcases hP.2.1 (r₀, c₀) hmem with ⟨r', hcr', hPr'⟩
        dsimp only at hcr' hPr'
        have hr'eq : r' = r₀ := (hgt_unmoved r' c₀ hcr' (hPr'.symm ▸ hbr₀)).symm.trans hPr'
        exact hbr₀.ne (hPc₀.symm.trans (hr'eq ▸ hPr'))
      let A : Finset (Fin n) := Finset.univ.filter fun s ↦ b < s ∧ (s, c₀) ∉ D
      have hAne : A.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hbr₀, hr₀_not⟩⟩
      let a : Fin n := A.min' hAne
      have ha_mem : a ∈ A := Finset.min'_mem A hAne
      have hba : b < a := (Finset.mem_filter.mp ha_mem).2.1
      have ha_not : (a, c₀) ∉ D := (Finset.mem_filter.mp ha_mem).2.2
      have har₀ : a ≤ r₀ :=
        Finset.min'_le A r₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hbr₀, hr₀_not⟩)
      have hmid : ∀ s : Fin n, b < s → s < a → (s, c₀) ∈ D := by
        intro s hbs hsa
        by_contra hnot
        have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hbs, hnot⟩
        exact not_le_of_gt hsa (Finset.min'_le A s hsA)
      have ha_right : ∀ c' : ℕ, (a, c') ∈ D → c' ≤ c₀ := by
        intro c' hc'
        by_contra hgt
        push Not at hgt
        rcases hP.2.1 (a, c') hc' with ⟨r', hcr', hPr'⟩
        dsimp only at hcr' hPr'
        have hr'eq : r' = a := (hgt_unmoved r' c' hcr' (hPr'.symm ▸ hba)).symm.trans hPr'
        have hPa : P r' c₀ = r' := hP.eq_self_of_le (le_of_lt hgt) hcr' (hPr'.trans hr'eq.symm)
        have ha_in : (a, c₀) ∈ D := hr'eq ▸ (hPa ▸ hP.1 r' c₀ (lt_trans hgt hcr'))
        exact ha_not ha_in
      have hleft : 0 < c₀ → a ≤ P r₀ (c₀ - 1) := by
        intro hpos
        have hle : b ≤ P r₀ (c₀ - 1) := hPc₀ ▸ hP.mono_le (by omega : c₀ - 1 ≤ c₀) hc₀
        have hne : P r₀ (c₀ - 1) ≠ b := fun heq ↦ by
          have hmem' : c₀ - 1 ∈ C₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
          have := Finset.min'_le C₀ (c₀ - 1) hmem'
          omega
        have hgt : b < P r₀ (c₀ - 1) := lt_of_le_of_ne hle hne.symm
        rw [hgt_unmoved r₀ (c₀ - 1) (by omega) hgt]
        exact har₀
      have hright : c₀ + 1 < α r₀ → P r₀ (c₀ + 1) ≤ a := fun h1 ↦
        (hPc₀ ▸ hP.2.2.2.2 r₀ c₀ h1).trans hba.le
      let D_prev : Diagram n := kohnertMove D b a c₀
      let P_prev : Fin n → ℕ → Fin n := fun r c ↦ if r = r₀ ∧ c = c₀ then a else P r c
      have hP_prev : IsKohnertPlacement α D_prev P_prev :=
        isKohnertPlacement_update_cell hP hc₀ hPc₀ ha_not har₀ hleft hright
      have hstep : KohnertStep D_prev D := by
        refine ⟨a, b, c₀, ?_, ?_, ?_⟩
        · refine ⟨mem_kohnertMove_iff.mpr (Or.inl rfl), fun c' hc' ↦ ?_⟩
          rcases mem_kohnertMove_iff.mp hc' with heq | ⟨_, hD'⟩
          · exact (Prod.mk.inj heq).2.le
          · exact ha_right c' hD'
        · refine ⟨hba, ?_, fun s hbs hsa ↦ ?_⟩
          · rw [mem_kohnertMove_iff]
            rintro (heq | ⟨hne, _⟩)
            · exact hba.ne (Prod.mk.inj heq).1
            · exact hne rfl
          · exact mem_kohnertMove_iff.mpr
              (Or.inr ⟨fun h ↦ hbs.ne' (Prod.mk.inj h).1, hmid s hbs hsa⟩)
        · ext ⟨s, c⟩
          simp only [D_prev, mem_kohnertMove_iff, Prod.mk.injEq]
          by_cases hsc : s = b ∧ c = c₀
          · rcases hsc with ⟨rfl, rfl⟩
            simp [hba.ne, hPc₀ ▸ hP.1 r₀ c₀ hc₀]
          · by_cases hsa : s = a ∧ c = c₀
            · rcases hsa with ⟨rfl, rfl⟩
              simp [ha_not, hba.ne']
            · simp [hsc, hsa]
      have hdrop_lt : placementDropSum α P_prev < placementDropSum α P := by
        rw [placementDropSum, placementDropSum]
        refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
        · refine Finset.sum_le_sum fun c hc ↦ ?_
          simp only [P_prev]
          split_ifs with hrc
          · rcases hrc with ⟨rfl, rfl⟩
            have : (b : ℕ) < (a : ℕ) := hba
            have : (a : ℕ) ≤ (r : ℕ) := har₀
            omega
          · exact le_rfl
        · refine Finset.sum_lt_sum (fun c _ ↦ ?_) ⟨c₀, Finset.mem_range.mpr hc₀, ?_⟩
          · simp only [P_prev]
            split_ifs with hrc
            · rcases hrc with ⟨_, rfl⟩
              have : (b : ℕ) < (a : ℕ) := hba
              have : (a : ℕ) ≤ (r₀ : ℕ) := har₀
              omega
            · exact le_rfl
          · simp only [P_prev, and_self, ite_true, hPc₀]
            have : (b : ℕ) < (a : ℕ) := hba
            have : (a : ℕ) ≤ (r₀ : ℕ) := har₀
            omega
      exact (ih (placementDropSum α P_prev) (hm ▸ hdrop_lt) rfl hP_prev).trans hstep.kohnertReach

/-- Placement characterization of Kohnert diagrams: `D ∈ kohnertDiagrams α` if and only if there
exists a valid Kohnert placement `P` of `α` onto `D`. -/
theorem mem_kohnertDiagrams_iff_exists_placement {α : Fin n → ℕ} {D : Diagram n} :
    D ∈ kohnertDiagrams α ↔ ∃ P : Fin n → ℕ → Fin n, IsKohnertPlacement α D P := by
  rw [mem_kohnertDiagrams_iff]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨fun r _ ↦ r, isKohnertPlacement_skylineDiagram α⟩
    | tail _ hstep ih => exact exists_placement_of_kohnertStep ih hstep
  · rintro ⟨P, hP⟩
    exact kohnertReach_of_isKohnertPlacement (placementDropSum α P) rfl hP

/-! ### Reusable Placement-Transformation Helpers -/

/-- Swapping the assignments of two labels `u, v` in any set of columns `Swap` where both are
defined preserves the diagram-bijection axioms of `IsKohnertPlacement`. -/
theorem isKohnertPlacement_of_swap_pair {α : Fin n → ℕ} {D : Diagram n}
    {P : Fin n → ℕ → Fin n} (hP : IsKohnertPlacement α D P)
    {u v : Fin n} (Swap : ℕ → Prop) [DecidablePred Swap]
    (hSwap_dom : ∀ c : ℕ, Swap c → c < α u ∧ c < α v)
    (hle_row : ∀ s : Fin n, ∀ c : ℕ, c < α s →
      (if Swap c then P (Equiv.swap u v s) c else P s c) ≤ s)
    (hmono : ∀ s : Fin n, ∀ c : ℕ, c + 1 < α s →
      (if Swap (c + 1) then P (Equiv.swap u v s) (c + 1) else P s (c + 1)) ≤
        (if Swap c then P (Equiv.swap u v s) c else P s c)) :
    IsKohnertPlacement α D (fun s c ↦ if Swap c then P (Equiv.swap u v s) c else P s c) := by
  have hdom : ∀ s c, Swap c → c < α s → c < α (Equiv.swap u v s) := by
    intro s c hsc hcs
    by_cases hsu : s = u
    · subst hsu; rw [Equiv.swap_apply_left]; exact (hSwap_dom c hsc).2
    · by_cases hsv : s = v
      · subst hsv; rw [Equiv.swap_apply_right]; exact (hSwap_dom c hsc).1
      · rwa [Equiv.swap_apply_of_ne_of_ne hsu hsv]
  refine ⟨?_, ?_, ?_, hle_row, hmono⟩
  · intro s c hc
    dsimp only
    split_ifs with hsc
    · exact hP.1 (Equiv.swap u v s) c (hdom s c hsc hc)
    · exact hP.1 s c hc
  · intro ⟨row, c⟩ hp
    rcases hP.2.1 (row, c) hp with ⟨s, hcs, hPs⟩
    dsimp only at hcs hPs
    by_cases hsc : Swap c
    · refine ⟨Equiv.swap u v s, hdom s c hsc hcs, ?_⟩
      simp [hsc, hPs]
    · exact ⟨s, hcs, by simp [hsc, hPs]⟩
  · intro c s₁ s₂ h1 h2 heq
    dsimp only at heq
    split_ifs at heq with hsc
    · exact (Equiv.swap u v).injective
        (hP.2.2.1 c _ _ (hdom s₁ c hsc h1) (hdom s₂ c hsc h2) heq)
    · exact hP.2.2.1 c s₁ s₂ h1 h2 heq

/-- Moving a single cell of label `r₀` from `(a, c₀)` to `(b, c₀)` while swapping `r₀` (at row `a`)
with the occupant of `(b, c)` in every column `c` satisfying `Seg c` preserves the diagram-bijection
axioms of `IsKohnertPlacement` onto `kohnertMove D a b c₀`. -/
theorem isKohnertPlacement_of_move_and_swap {α : Fin n → ℕ} {D : Diagram n}
    {P : Fin n → ℕ → Fin n} (hP : IsKohnertPlacement α D P)
    {r₀ a b : Fin n} {c₀ : ℕ} (hab : a ≠ b) (hc₀ : c₀ < α r₀) (hPr₀ : P r₀ c₀ = a)
    (hb_not : (b, c₀) ∉ D) (Seg : ℕ → Prop) [DecidablePred Seg]
    (hnot_c₀ : ¬ Seg c₀)
    (hSeg : ∀ c : ℕ, Seg c → c < α r₀ ∧ P r₀ c = a ∧ (b, c) ∈ D)
    (hle_row : ∀ s : Fin n, ∀ c : ℕ, c < α s →
      (if s = r₀ ∧ (c = c₀ ∨ Seg c) then b
       else if Seg c ∧ c < α s ∧ P s c = b then a
       else P s c) ≤ s)
    (hmono : ∀ s : Fin n, ∀ c : ℕ, c + 1 < α s →
      (if s = r₀ ∧ (c + 1 = c₀ ∨ Seg (c + 1)) then b
       else if Seg (c + 1) ∧ c + 1 < α s ∧ P s (c + 1) = b then a
       else P s (c + 1)) ≤
      (if s = r₀ ∧ (c = c₀ ∨ Seg c) then b
       else if Seg c ∧ c < α s ∧ P s c = b then a
       else P s c)) :
    IsKohnertPlacement α (kohnertMove D a b c₀)
      (fun s c ↦ if s = r₀ ∧ (c = c₀ ∨ Seg c) then b
        else if Seg c ∧ c < α s ∧ P s c = b then a
        else P s c) := by
  refine ⟨?_, ?_, ?_, hle_row, hmono⟩
  · intro s c hc
    rw [mem_kohnertMove_iff]
    dsimp only
    split_ifs with h1 h2
    · rcases h1.2 with rfl | hseg
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h ↦ hab.symm (Prod.mk.inj h).1, (hSeg c hseg).2.2⟩
    · exact Or.inr ⟨fun h ↦ hnot_c₀ ((Prod.mk.inj h).2 ▸ h2.1),
        (hSeg c h2.1).2.1 ▸ hP.1 r₀ c (hSeg c h2.1).1⟩
    · refine Or.inr ⟨?_, hP.1 s c hc⟩
      intro heq
      rcases Prod.mk.inj heq with ⟨hPs, rfl⟩
      exact h1 ⟨hP.2.2.1 c s r₀ hc hc₀ (hPs.trans hPr₀.symm), Or.inl rfl⟩
  · intro ⟨row, c⟩ hp
    rw [mem_kohnertMove_iff] at hp
    rcases hp with heq | ⟨hne, hD⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨r₀, hc₀, by simp⟩
    · by_cases hseg : Seg c
      · by_cases hrow_b : row = b
        · subst hrow_b
          exact ⟨r₀, (hSeg c hseg).1, by simp [hseg]⟩
        · by_cases hrow_a : row = a
          · subst hrow_a
            rcases hP.2.1 (b, c) (hSeg c hseg).2.2 with ⟨s, hcs, hPs⟩
            dsimp only at hcs hPs
            have hsne : s ≠ r₀ := fun heq ↦ hab.symm (hPs.symm.trans (heq ▸ (hSeg c hseg).2.1))
            exact ⟨s, hcs, by simp [hsne, hseg, hcs, hPs]⟩
          · rcases hP.2.1 (row, c) hD with ⟨s, hcs, hPs⟩
            dsimp only at hcs hPs
            have hsne : s ≠ r₀ := fun heq ↦ hrow_a (hPs.symm.trans (heq ▸ (hSeg c hseg).2.1))
            exact ⟨s, hcs, by simp [hsne, hPs, hrow_b]⟩
      · rcases hP.2.1 (row, c) hD with ⟨s, hcs, hPs⟩
        dsimp only at hcs hPs
        have hnot1 : ¬ (s = r₀ ∧ c = c₀) := by
          rintro ⟨rfl, rfl⟩
          exact hne (Prod.ext (hPs.symm.trans hPr₀) rfl)
        refine ⟨s, hcs, ?_⟩
        dsimp only
        split_ifs with h1 h2
        · exfalso
          rcases h1 with ⟨rfl, rfl | hs⟩
          · exact hnot1 ⟨rfl, rfl⟩
          · exact hseg hs
        · exact False.elim (hseg h2.1)
        · exact hPs
  · intro c s₁ s₂ h1 h2 heq
    dsimp only at heq
    by_cases hcc : c = c₀
    · subst hcc
      by_cases h10 : s₁ = r₀ <;> by_cases h20 : s₂ = r₀
      · exact h10.trans h20.symm
      · simp only [h10, h20, hnot_c₀, true_or, and_self, ite_true, false_and, ite_false] at heq
        exact absurd (heq.symm ▸ hP.1 s₂ c h2) hb_not
      · simp only [h10, h20, hnot_c₀, true_or, and_self, ite_true, false_and, ite_false] at heq
        exact absurd (heq ▸ hP.1 s₁ c h1) hb_not
      · simp only [h10, h20, hnot_c₀, false_and, ite_false] at heq
        exact hP.2.2.1 c s₁ s₂ h1 h2 heq
    · by_cases hseg : Seg c
      · by_cases h10 : s₁ = r₀ <;> by_cases h20 : s₂ = r₀
        · exact h10.trans h20.symm
        · simp only [h10, h20, hseg, or_true, and_self, ite_true, false_and, ite_false, h2,
            true_and] at heq
          split_ifs at heq with h2b
          · exact absurd heq hab.symm
          · exact absurd heq.symm h2b
        · simp only [h10, h20, hseg, or_true, and_self, ite_true, false_and, ite_false, h1,
            true_and] at heq
          split_ifs at heq with h1b
          · exact absurd heq hab
          · exact absurd heq h1b
        · simp only [h10, h20, hseg, false_and, ite_false, h1, h2, true_and] at heq
          split_ifs at heq with h1b h2b h2b'
          · exact hP.2.2.1 c s₁ s₂ h1 h2 (h1b.trans h2b.symm)
          · exact absurd (hP.2.2.1 c s₂ r₀ h2 (hSeg c hseg).1
              (heq.symm.trans (hSeg c hseg).2.1.symm)) h20
          · exact absurd (hP.2.2.1 c s₁ r₀ h1 (hSeg c hseg).1
              (heq.trans (hSeg c hseg).2.1.symm)) h10
          · exact hP.2.2.1 c s₁ s₂ h1 h2 heq
      · simp only [hcc, hseg, or_self, and_false, false_and, ite_false] at heq
        exact hP.2.2.1 c s₁ s₂ h1 h2 heq

end Placements

end KeyPolynomial

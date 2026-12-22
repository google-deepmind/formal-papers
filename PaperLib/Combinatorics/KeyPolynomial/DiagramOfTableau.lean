module

public import PaperLib.Combinatorics.KeyPolynomial.QuasiKeyBijection

/-!
# Kohnert Diagrams of Quasi-Key Tableaux

This module constructs the forward map `diagramOfTableau` sending a skyline filling `T` of shape `α`
to the Kohnert diagram obtained by moving each cell `(r, c)` of `skylineDiagram α` down to row
`T r c` in column `c`, and proves that every quasi-key tableau `T` of shape `β ∈ lswap α` maps to a
Kohnert diagram of `α` with the same row weight.

## Main declarations

- `KeyPolynomial.diagramOfTableau`, `KeyPolynomial.diagramOfTableau_def`,
  `KeyPolynomial.mem_diagramOfTableau_iff`, `KeyPolynomial.diagramOfTableau_superFilling`,
  `KeyPolynomial.mem_diagramOfTableau_col_lt_sup`,
  `KeyPolynomial.diagramRowWeight_diagramOfTableau`: the Kohnert diagram of a skyline filling and
  weight preservation for quasi-key tableaux.
- `KeyPolynomial.kohnertReach_cascade`,
  `KeyPolynomial.kohnertReach_skylineDiagram_of_isLeftSwapStep`,
  `KeyPolynomial.kohnertReach_skylineDiagram_of_isLeftSwap`,
  `KeyPolynomial.kohnertReach_diagramOfTableau`,
  `KeyPolynomial.diagramOfTableau_mem_kohnertDiagrams`: Kohnert reachability of left-swap skyline
  diagrams and of `diagramOfTableau T`.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Forward Map `diagramOfTableau` and Weight Preservation -/

section DiagramOfTableau

variable {n : ℕ}

/-- The Kohnert diagram associated to a skyline filling `T` of shape `α`, obtained by placing each
cell `(r, c)` of `skylineDiagram α` at `(T r c, c)`. -/
def diagramOfTableau {α : Fin n → ℕ} (T : SkylineFilling α) : Diagram n :=
  Finset.univ.biUnion fun r : Fin n ↦
    Finset.univ.image fun c : Fin (α r) ↦ (T r c, c.val)

/-- Defining equation for `diagramOfTableau`. -/
theorem diagramOfTableau_def {α : Fin n → ℕ} (T : SkylineFilling α) :
    diagramOfTableau T =
      Finset.univ.biUnion fun r : Fin n ↦ Finset.univ.image fun c : Fin (α r) ↦ (T r c, c.val) :=
  rfl

@[simp, grind =]
lemma mem_diagramOfTableau_iff {α : Fin n → ℕ} {T : SkylineFilling α} {v : Fin n} {c : ℕ} :
    (v, c) ∈ diagramOfTableau T ↔ ∃ (r : Fin n) (hc : c < α r), T r ⟨c, hc⟩ = v := by
  simp only [diagramOfTableau, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨c', hc'⟩, h⟩
    have h1 := (Prod.mk.inj h).1
    have h2 : c' = c := (Prod.mk.inj h).2
    subst h2; exact ⟨r, hc', h1⟩
  · rintro ⟨r, hc, rfl⟩
    exact ⟨r, ⟨c, hc⟩, rfl⟩

/-- The diagram of the canonical super filling `superFilling α` is `skylineDiagram α`. -/
@[simp]
theorem diagramOfTableau_superFilling (α : Fin n → ℕ) :
    diagramOfTableau (superFilling α) = skylineDiagram α := by
  ext ⟨v, c⟩
  simp only [mem_diagramOfTableau_iff, superFilling_apply, mem_skylineDiagram_iff]
  exact ⟨fun ⟨r, hc, hrv⟩ ↦ hrv ▸ hc, fun hc ↦ ⟨v, hc, rfl⟩⟩

/-- Every cell of `diagramOfTableau T` has column index strictly less than `Finset.univ.sup α`. -/
theorem mem_diagramOfTableau_col_lt_sup {α : Fin n → ℕ} {T : SkylineFilling α}
    {p : Fin n × ℕ} (hp : p ∈ diagramOfTableau T) :
    p.2 < Finset.univ.sup α := by
  rcases p with ⟨v, c⟩
  rcases mem_diagramOfTableau_iff.mp hp with ⟨r, hc, _⟩
  exact lt_of_lt_of_le hc (Finset.le_sup (f := α) (Finset.mem_univ r))

/-- For any quasi-key tableau `T`, `diagramOfTableau T` has row weight equal to
`fillingWeight T`. -/
theorem diagramRowWeight_diagramOfTableau {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) :
    diagramRowWeight (diagramOfTableau T) = fillingWeight T := by
  ext v
  rw [diagramRowWeight_apply, fillingWeight_eq_card_sigma]
  refine Finset.card_bij (fun p hp ↦
      let h := mem_diagramOfTableau_iff.mp (Finset.mem_filter.mp hp).1
      ⟨h.choose, ⟨p.2, h.choose_spec.choose⟩⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun ⟨r, c⟩ hrc ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_filter.mp hp with ⟨hmem, hpv⟩
    have hspec := (mem_diagramOfTableau_iff.mp hmem).choose_spec.choose_spec
    exact hspec.trans hpv
  · rcases Finset.mem_filter.mp hp₁ with ⟨_, hpv₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hpv₂⟩
    have h2 : p₁.2 = p₂.2 := by
      have := congrArg (fun q : (r : Fin n) × Fin (α r) ↦ q.2.val) heq
      simpa using this
    exact Prod.ext (hpv₁.trans hpv₂.symm) h2
  · have hTv : T r c = v := (Finset.mem_filter.mp hrc).2
    have hmem : (v, c.val) ∈ diagramOfTableau T := mem_diagramOfTableau_iff.mpr ⟨r, c.isLt, hTv⟩
    refine ⟨(v, c.val), Finset.mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩
    dsimp only
    have hr_eq : (mem_diagramOfTableau_iff.mp hmem).choose = r :=
      hT.col_injective c.val _ r (mem_diagramOfTableau_iff.mp hmem).choose_spec.choose c.isLt
        ((mem_diagramOfTableau_iff.mp hmem).choose_spec.choose_spec.trans hTv.symm)
    refine Sigma.ext hr_eq ?_
    exact (Fin.heq_ext_iff (congrArg α hr_eq)).mpr rfl

end DiagramOfTableau

/-! ### Kohnert Cascade and Forward Reachability -/

section ForwardReach

variable {n : ℕ}

/-- Kohnert cascade lemma: if `(r, c)` is rightmost in row `r`, `(r', c) ∉ D` with `r' < r`, and
every unoccupied intermediate row `s ∈ (r', r)` has no cell in column `≥ c`, then
`kohnertMove D r r' c` is Kohnert-reachable from `D`. -/
theorem kohnertReach_cascade {D : Diagram n} {r r' : Fin n} {c : ℕ}
    (hrm : IsRightmostInRow D r c) (hlt : r' < r) (hnot : (r', c) ∉ D)
    (hmid : ∀ s : Fin n, r' < s → s < r → (s, c) ∉ D → ∀ c' : ℕ, c ≤ c' → (s, c') ∉ D) :
    KohnertReach D (kohnertMove D r r' c) := by
  suffices h : ∀ (d : ℕ) (D : Diagram n) (r r' : Fin n),
      r.val - r'.val = d → IsRightmostInRow D r c → r' < r → (r', c) ∉ D →
      (∀ s : Fin n, r' < s → s < r → (s, c) ∉ D → ∀ c' : ℕ, c ≤ c' → (s, c') ∉ D) →
      KohnertReach D (kohnertMove D r r' c) from
    h (r.val - r'.val) D r r' rfl hrm hlt hnot hmid
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro D r r' hd hrm hlt hnot hmid
    let E : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ r' < s ∧ s < r ∧ (s, c) ∉ D
    by_cases hEne : E.Nonempty
    · let s : Fin n := E.max' hEne
      have hs_mem : s ∈ E := Finset.max'_mem E hEne
      rcases (Finset.mem_filter.mp hs_mem).2 with ⟨hr's, hsr, hsnot⟩
      have htgt : IsKohnertTarget D r s c := by
        refine ⟨hsr, hsnot, fun w hsw hwr ↦ ?_⟩
        by_contra hwnot
        exact not_le_of_gt hsw (Finset.le_max' E w
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr's.trans hsw, hwr, hwnot⟩))
      have hstep1 : KohnertStep D (kohnertMove D r s c) := ⟨r, s, c, hrm, htgt, rfl⟩
      set D₁ := kohnertMove D r s c
      have hrm₁ : IsRightmostInRow D₁ s c := by
        refine ⟨Finset.mem_insert_self _ _, fun c' hc' ↦ ?_⟩
        by_contra hgt; push Not at hgt
        rcases mem_kohnertMove_iff.mp hc' with heq | ⟨_, hmem⟩
        · have := (Prod.mk.inj heq).2; omega
        · exact hmid s hr's hsr hsnot c' (le_of_lt hgt) hmem
      have hnot₁ : (r', c) ∉ D₁ := by
        intro h; rcases mem_kohnertMove_iff.mp h with heq | ⟨_, hmem⟩
        · exact hr's.ne (Prod.mk.inj heq).1
        · exact hnot hmem
      have hmid₁ : ∀ w : Fin n, r' < w → w < s → (w, c) ∉ D₁ →
          ∀ c' : ℕ, c ≤ c' → (w, c') ∉ D₁ := by
        intro w hr'w hws hwnot₁ c' hcc' hmem₁
        have hwnot : (w, c) ∉ D := fun hwD ↦ hwnot₁ (mem_kohnertMove_iff.mpr
          (Or.inr ⟨fun h ↦ (hws.trans hsr).ne (Prod.mk.inj h).1, hwD⟩))
        rcases mem_kohnertMove_iff.mp hmem₁ with heq | ⟨_, hwD'⟩
        · exact hws.ne (Prod.mk.inj heq).1
        · exact hmid w hr'w (hws.trans hsr) hwnot c' hcc' hwD'
      have hsub_lt : s.val - r'.val < d := by
        have := Fin.lt_def.mp hsr; have := Fin.lt_def.mp hr's; omega
      have hreach2 := ih (s.val - r'.val) hsub_lt D₁ s r' rfl hrm₁ hr's hnot₁ hmid₁
      have hkm : kohnertMove D₁ s r' c = kohnertMove D r r' c := by
        ext p; simp only [D₁, mem_kohnertMove_iff]
        constructor
        · rintro (rfl | ⟨hne_s, rfl | ⟨hne_r, hpD⟩⟩)
          · exact Or.inl rfl
          · exact absurd rfl hne_s
          · exact Or.inr ⟨hne_r, hpD⟩
        · rintro (rfl | ⟨hne_r, hpD⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨fun h ↦ hsnot (h ▸ hpD), Or.inr ⟨hne_r, hpD⟩⟩
      exact hstep1.kohnertReach.trans (hkm ▸ hreach2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hEne
      have htgt : IsKohnertTarget D r r' c := ⟨hlt, hnot, fun w hr'w hwr ↦ by
        by_contra hwnot
        have : w ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'w, hwr, hwnot⟩
        rw [hEne] at this; exact Finset.notMem_empty _ this⟩
      exact (KohnertStep.kohnertReach ⟨r, r', c, hrm, htgt, rfl⟩)

/-- Every single left-swap step `IsLeftSwapStep α β` produces a Kohnert-reachable skyline
diagram. -/
theorem kohnertReach_skylineDiagram_of_isLeftSwapStep {α β : Fin n → ℕ}
    (hstep : IsLeftSwapStep α β) :
    KohnertReach (skylineDiagram α) (skylineDiagram β) := by
  rcases hstep with ⟨i, j, hij, hlt, rfl⟩
  let D : ℕ → Diagram n := fun t ↦
    (skylineDiagram α \ (Finset.Ico (α i + t) (α j)).image fun c ↦ (j, c)) ∪
      (Finset.Ico (α i + t) (α j)).image fun c ↦ (i, c)
  have hmemD : ∀ (t : ℕ), t ≤ α j - α i → ∀ (r : Fin n) (c' : ℕ),
      (r, c') ∈ D t ↔
        (if r = j then c' < α i + t
         else if r = i then c' < α i ∨ (α i + t ≤ c' ∧ c' < α j)
         else c' < α r) := by
    intro t ht r c'
    simp only [D, Finset.mem_union, Finset.mem_sdiff, mem_skylineDiagram_iff, Finset.mem_image,
      Finset.mem_Ico, Prod.mk.injEq]
    by_cases hrj : r = j
    · subst hrj
      simp only [hij.ne, false_and, and_false, exists_false, or_false, true_and, ite_true]
      constructor
      · rintro ⟨hc', hnot⟩; by_contra hge; exact hnot ⟨c', ⟨by omega, hc'⟩, rfl⟩
      · intro hc'; refine ⟨by omega, ?_⟩; rintro ⟨c'', ⟨h1, _⟩, rfl⟩; omega
    · by_cases hri : r = i
      · subst hri
        simp only [hij.ne, hij.ne', false_and, and_false, exists_false, not_false_eq_true,
          and_true, true_and, ite_false, ite_true]
        constructor
        · rintro (h | ⟨c'', hc'', rfl⟩)
          · exact Or.inl h
          · exact Or.inr hc''
        · rintro (h | hc'')
          · exact Or.inl h
          · exact Or.inr ⟨c', hc'', rfl⟩
      · simp only [hrj, hri, Ne.symm hrj, Ne.symm hri, false_and, and_false, exists_false,
          not_false_eq_true, and_true, or_false, ite_false]
  have hD_start : D (α j - α i) = skylineDiagram α := by
    ext ⟨r, c'⟩; rw [hmemD _ le_rfl, mem_skylineDiagram_iff]
    by_cases hrj : r = j
    · subst hrj; simp only [ite_true]; omega
    · by_cases hri : r = i
      · subst hri; simp only [hij.ne, ite_false, ite_true]; omega
      · simp only [hrj, hri, ite_false]
  have hD_end : D 0 = skylineDiagram (α ∘ Equiv.swap i j) := by
    ext ⟨r, c'⟩; rw [hmemD _ (Nat.zero_le _), mem_skylineDiagram_iff]
    simp only [Function.comp_apply]
    by_cases hrj : r = j
    · subst hrj; simp
    · by_cases hri : r = i
      · subst hri; simp only [hij.ne, ite_false, ite_true, Equiv.swap_apply_left]; omega
      · simp [hrj, hri, Equiv.swap_apply_of_ne_of_ne hri hrj]
  suffices h : ∀ t ≤ α j - α i, KohnertReach (D (α j - α i)) (D t) by
    rw [← hD_start, ← hD_end]; exact h 0 (Nat.zero_le _)
  intro t ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  induction k generalizing t with
  | zero =>
    have : t = α j - α i := by omega
    rw [this]; exact kohnertReach_refl _
  | succ k ih =>
    have ht1 : t + 1 ≤ α j - α i := by omega
    have hprev := ih (t + 1) ht1 (by omega)
    refine hprev.trans ?_
    set c := α i + t
    have hrm : IsRightmostInRow (D (t + 1)) j c := by
      refine ⟨(hmemD _ ht1 j c).mpr (by simp [c]), fun c' hc' ↦ ?_⟩
      have := (hmemD _ ht1 j c').mp hc'; simp only [ite_true] at this; omega
    have hnot : (i, c) ∉ D (t + 1) := by
      rw [hmemD _ ht1 i c]; simp only [hij.ne, ite_false, ite_true]; omega
    have hmid : ∀ s : Fin n, i < s → s < j → (s, c) ∉ D (t + 1) →
        ∀ c' : ℕ, c ≤ c' → (s, c') ∉ D (t + 1) := by
      intro s his hsj hsnot c' hcc' hc'
      rw [hmemD _ ht1 s c] at hsnot
      rw [hmemD _ ht1 s c'] at hc'
      simp only [hsj.ne, his.ne', ite_false] at hsnot hc'; omega
    have hcas := kohnertReach_cascade hrm hij hnot hmid
    have hmove : kohnertMove (D (t + 1)) j i c = D t := by
      ext ⟨r, c'⟩
      rw [mem_kohnertMove_iff, hmemD _ ht1, hmemD _ ht]
      simp only [ne_eq, Prod.mk.injEq]
      by_cases hrj : r = j
      · subst hrj; simp only [hij.ne', false_and, false_or, true_and, ite_true]; omega
      · by_cases hri : r = i
        · subst hri; simp only [hij.ne, false_and, not_false_eq_true, true_and, ite_false,
            ite_true]; omega
        · simp [hrj, hri]
    rwa [hmove] at hcas

/-- Every left-swap `IsLeftSwap α β` yields `KohnertReach (skylineDiagram α) (skylineDiagram β)`. -/
theorem kohnertReach_skylineDiagram_of_isLeftSwap {α β : Fin n → ℕ} (h : IsLeftSwap α β) :
    KohnertReach (skylineDiagram α) (skylineDiagram β) := by
  induction h with
  | refl => exact kohnertReach_refl _
  | tail _ hstep ih => exact ih.trans (kohnertReach_skylineDiagram_of_isLeftSwapStep hstep)

private def sweepDiagram {β : Fin n → ℕ} (T : SkylineFilling β) (t c : ℕ) : Diagram n :=
  Finset.univ.biUnion fun r : Fin n ↦
    Finset.univ.image fun k : Fin (β r) ↦
      if (T r k).val < t ∨ ((T r k).val = t ∧ c ≤ k.val) then (T r k, k.val) else (r, k.val)

private lemma mem_sweepDiagram_iff {β : Fin n → ℕ} {T : SkylineFilling β} {t c : ℕ}
    {v : Fin n} {col : ℕ} :
    (v, col) ∈ sweepDiagram T t c ↔
      ∃ (r : Fin n) (hc : col < β r),
        (if (T r ⟨col, hc⟩).val < t ∨ ((T r ⟨col, hc⟩).val = t ∧ c ≤ col)
          then T r ⟨col, hc⟩ else r) = v := by
  simp only [sweepDiagram, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨k, hk⟩, h⟩
    by_cases hcond : (T r ⟨k, hk⟩).val < t ∨ ((T r ⟨k, hk⟩).val = t ∧ c ≤ k)
    · simp only [hcond, ite_true] at h
      have h1 : T r ⟨k, hk⟩ = v := (Prod.mk.inj h).1
      have h2 : k = col := (Prod.mk.inj h).2
      subst h2
      exact ⟨r, hk, by simp only [hcond, ite_true]; exact h1⟩
    · simp only [hcond, ite_false] at h
      have h1 : r = v := (Prod.mk.inj h).1
      have h2 : k = col := (Prod.mk.inj h).2
      subst h2
      exact ⟨r, hk, by simp only [hcond, ite_false]; exact h1⟩
  · rintro ⟨r, hc, hv⟩
    refine ⟨r, ⟨col, hc⟩, ?_⟩
    by_cases hcond : (T r ⟨col, hc⟩).val < t ∨ ((T r ⟨col, hc⟩).val = t ∧ c ≤ col)
    · simp only [hcond, ite_true] at hv ⊢; exact Prod.ext hv rfl
    · simp only [hcond, ite_false] at hv ⊢; exact Prod.ext hv rfl

/-- For every quasi-key tableau `T` of shape `β`, `diagramOfTableau T` is Kohnert-reachable from
`skylineDiagram β`. -/
theorem kohnertReach_diagramOfTableau {β : Fin n → ℕ} {T : SkylineFilling β}
    (hT : IsQuasiKeyTableau β T) :
    KohnertReach (skylineDiagram β) (diagramOfTableau T) := by
  let M := Finset.univ.sup β
  have hstart : sweepDiagram T 0 M = skylineDiagram β := by
    ext ⟨v, col⟩
    rw [mem_sweepDiagram_iff, mem_skylineDiagram_iff]
    constructor
    · rintro ⟨r, hc, hv⟩
      have hltM : col < M := lt_of_lt_of_le hc (Finset.le_sup (f := β) (Finset.mem_univ r))
      have hneg : ¬ ((T r ⟨col, hc⟩).val < 0 ∨ ((T r ⟨col, hc⟩).val = 0 ∧ M ≤ col)) := by omega
      simp only [hneg, ite_false] at hv; exact hv ▸ hc
    · intro hc
      have hltM : col < M := lt_of_lt_of_le hc (Finset.le_sup (f := β) (Finset.mem_univ v))
      have hneg : ¬ ((T v ⟨col, hc⟩).val < 0 ∨ ((T v ⟨col, hc⟩).val = 0 ∧ M ≤ col)) := by omega
      exact ⟨v, hc, by simp only [hneg, ite_false]⟩
  have hend : sweepDiagram T n 0 = diagramOfTableau T := by
    ext ⟨v, col⟩
    rw [mem_sweepDiagram_iff, mem_diagramOfTableau_iff]
    refine exists_congr fun r ↦ exists_congr fun hc ↦ ?_
    simp [(T r ⟨col, hc⟩).isLt]
  have hshift : ∀ t : ℕ, sweepDiagram T t 0 = sweepDiagram T (t + 1) M := by
    intro t; ext ⟨v, col⟩; rw [mem_sweepDiagram_iff, mem_sweepDiagram_iff]
    refine exists_congr fun r ↦ exists_congr fun hc ↦ ?_
    have hltM : col < M := lt_of_lt_of_le hc (Finset.le_sup (f := β) (Finset.mem_univ r))
    have heq : ((T r ⟨col, hc⟩).val < t ∨ ((T r ⟨col, hc⟩).val = t ∧ 0 ≤ col)) ↔
        ((T r ⟨col, hc⟩).val < t + 1 ∨ ((T r ⟨col, hc⟩).val = t + 1 ∧ M ≤ col)) := by omega
    simp only [heq]
  have hcol_step : ∀ (t c : ℕ), t < n →
      KohnertReach (sweepDiagram T t (c + 1)) (sweepDiagram T t c) := by
    intro t c ht
    let r' : Fin n := ⟨t, ht⟩
    by_cases hex : ∃ (r : Fin n) (hc : c < β r), T r ⟨c, hc⟩ = r'
    · rcases hex with ⟨r, hc, hTr⟩
      have hr'le : r' ≤ r := hTr ▸ hT.entry_le_row r ⟨c, hc⟩
      rcases hr'le.eq_or_lt with hEq | hlt
      · have hsame : sweepDiagram T t (c + 1) = sweepDiagram T t c := by
          ext ⟨v, col⟩; rw [mem_sweepDiagram_iff, mem_sweepDiagram_iff]
          refine exists_congr fun r₀ ↦ exists_congr fun hc₀ ↦ ?_
          by_cases hcol : col = c
          · subst hcol
            by_cases hT0 : (T r₀ ⟨col, hc₀⟩).val = t
            · have hr0_eq : r₀ = r :=
                hT.col_injective col r₀ r hc₀ hc ((Fin.ext hT0).trans hTr.symm)
              subst hr0_eq; simp [hTr, hEq]
            · have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col + 1 ≤ col)) ↔
                  ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col ≤ col)) := by omega
              simp only [heq]
          · have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c + 1 ≤ col)) ↔
                ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c ≤ col)) := by omega
            simp only [heq]
        rw [hsame]; exact kohnertReach_refl _
      · have hrm : IsRightmostInRow (sweepDiagram T t (c + 1)) r c := by
          refine ⟨mem_sweepDiagram_iff.mpr ⟨r, hc, ?_⟩, fun c' hc' ↦ ?_⟩
          · have hneg : ¬ ((T r ⟨c, hc⟩).val < t ∨ ((T r ⟨c, hc⟩).val = t ∧ c + 1 ≤ c)) := by
              rw [hTr]; dsimp [r']; omega
            simp only [hneg, ite_false]
          · by_contra hgt; push Not at hgt
            rcases mem_sweepDiagram_iff.mp hc' with ⟨r₂, hc₂, hv₂⟩
            split_ifs at hv₂ with hcond
            · have : r.val ≤ t := by rw [← hv₂]; omega
              have : t < r.val := Fin.lt_def.mp hlt; omega
            · subst hv₂
              have hle := hT.row_antitone r₂ ⟨c, hc⟩ ⟨c', hc₂⟩ (le_of_lt hgt)
              have h1 : (T r₂ ⟨c', hc₂⟩).val ≤ t := by
                have := Fin.le_def.mp hle; rw [hTr] at this; exact this
              exact hcond (by omega)
        have hnot : (r', c) ∉ sweepDiagram T t (c + 1) := by
          intro hmem
          rcases mem_sweepDiagram_iff.mp hmem with ⟨r₂, hc₂, hv₂⟩
          split_ifs at hv₂ with hcond
          · have := hT.col_injective c r₂ r hc₂ hc (hv₂.trans hTr.symm)
            subst this; rw [hTr] at hcond; dsimp [r'] at hcond; omega
          · have hr2_val : r₂.val = t := by rw [hv₂]
            have hle : (T r₂ ⟨c, hc₂⟩).val ≤ t := by
              have := Fin.le_def.mp (hT.entry_le_row r₂ ⟨c, hc₂⟩); omega
            rcases hle.eq_or_lt with hEq | hLt
            · have hr2r : r₂ = r :=
                hT.col_injective c r₂ r hc₂ hc ((Fin.ext hEq).trans hTr.symm)
              rw [hr2r] at hv₂; exact hlt.ne hv₂.symm
            · exact hcond (Or.inl hLt)
        have hmid : ∀ s : Fin n, r' < s → s < r → (s, c) ∉ sweepDiagram T t (c + 1) →
            ∀ c' : ℕ, c ≤ c' → (s, c') ∉ sweepDiagram T t (c + 1) := by
          intro s hr's hsr hsnot c' hcc' hc'
          rcases hcc'.eq_or_lt with rfl | hclt
          · exact hsnot hc'
          · rcases mem_sweepDiagram_iff.mp hc' with ⟨r₂, hc₂, hv₂⟩
            split_ifs at hv₂ with hcond
            · have h1 : s.val ≤ t := by rw [← hv₂]; omega
              have h2 : t < s.val := Fin.lt_def.mp hr's; omega
            · subst hv₂
              have hsc : c < β r₂ := lt_trans hclt hc₂
              have hs_moved : (T r₂ ⟨c, hsc⟩).val < t := by
                by_contra hge; push Not at hge
                exact hsnot (mem_sweepDiagram_iff.mpr ⟨r₂, hsc, by
                  have hneg : ¬ ((T r₂ ⟨c, hsc⟩).val < t ∨
                      ((T r₂ ⟨c, hsc⟩).val = t ∧ c + 1 ≤ c)) := by omega
                  simp only [hneg, ite_false]⟩)
              have hle := Fin.le_def.mp (hT.row_antitone r₂ ⟨c, hsc⟩ ⟨c', hc₂⟩ (le_of_lt hclt))
              exact hcond (Or.inl (lt_of_le_of_lt hle hs_moved))
        have hcas := kohnertReach_cascade hrm hlt hnot hmid
        have hmove : kohnertMove (sweepDiagram T t (c + 1)) r r' c = sweepDiagram T t c := by
          ext ⟨v, col⟩
          simp only [mem_kohnertMove_iff, mem_sweepDiagram_iff, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, hcol_eq⟩ | ⟨hne, r₀, hc₀, hv₀⟩)
            · subst hcol_eq
              refine ⟨r, hc, ?_⟩
              have hcond : (T r ⟨col, hc⟩).val < t ∨ ((T r ⟨col, hc⟩).val = t ∧ col ≤ col) :=
                Or.inr ⟨by rw [hTr], le_rfl⟩
              simp only [hcond, ite_true]; exact hTr
            · refine ⟨r₀, hc₀, ?_⟩
              by_cases hcol : col = c
              · subst hcol
                by_cases hT0 : (T r₀ ⟨col, hc₀⟩).val = t
                · have hr0_eq : r₀ = r :=
                    hT.col_injective col r₀ r hc₀ hc ((Fin.ext hT0).trans hTr.symm)
                  subst hr0_eq
                  have hneg : ¬ ((T r₀ ⟨col, hc₀⟩).val < t ∨
                      ((T r₀ ⟨col, hc₀⟩).val = t ∧ col + 1 ≤ col)) := by omega
                  simp only [hneg, ite_false] at hv₀
                  exact absurd (by rw [hv₀]) hne
                · have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col ≤ col)) ↔
                      ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧
                          col + 1 ≤ col)) := by
                    omega
                  simpa only [heq] using hv₀
              · have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c ≤ col)) ↔
                    ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c + 1 ≤ col)) := by
                        omega
                simpa only [heq] using hv₀
          · rintro ⟨r₀, hc₀, hv₀⟩
            by_cases hcol : col = c
            · subst hcol
              by_cases hT0 : (T r₀ ⟨col, hc₀⟩).val = t
              · have hr0_eq : r₀ = r :=
                  hT.col_injective col r₀ r hc₀ hc ((Fin.ext hT0).trans hTr.symm)
                subst hr0_eq
                have hcond : (T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col ≤ col) :=
                  Or.inr ⟨hT0, le_rfl⟩
                simp only [hcond, ite_true] at hv₀
                rw [hTr] at hv₀
                exact Or.inl ⟨hv₀.symm, rfl⟩
              · refine Or.inr ⟨?_, r₀, hc₀, ?_⟩
                · intro hpair
                  have hvr : v = r := (Prod.mk.inj hpair).1
                  subst hvr
                  by_cases hlt0 : (T r₀ ⟨col, hc₀⟩).val < t
                  · simp only [hlt0, true_or, ite_true] at hv₀
                    have : t < v.val := Fin.lt_def.mp hlt; rw [hv₀] at hlt0; omega
                  · have hneg : ¬ ((T r₀ ⟨col, hc₀⟩).val < t ∨
                        ((T r₀ ⟨col, hc₀⟩).val = t ∧ col ≤ col)) := by omega
                    simp only [hneg, ite_false] at hv₀
                    subst hv₀; rw [hTr] at hT0; exact hT0 rfl
                · have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧
                    col + 1 ≤ col)) ↔
                      ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col ≤ col)) := by
                    omega
                  simpa only [heq] using hv₀
            · refine Or.inr ⟨fun h ↦ hcol (Prod.mk.inj h).2, r₀, hc₀, ?_⟩
              have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c + 1 ≤ col)) ↔
                  ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c ≤ col)) := by omega
              simpa only [heq] using hv₀
        rwa [hmove] at hcas
    · have hsame : sweepDiagram T t (c + 1) = sweepDiagram T t c := by
        ext ⟨v, col⟩; rw [mem_sweepDiagram_iff, mem_sweepDiagram_iff]
        refine exists_congr fun r₀ ↦ exists_congr fun hc₀ ↦ ?_
        by_cases hcol : col = c
        · subst hcol
          have hne : (T r₀ ⟨col, hc₀⟩).val ≠ t := fun h ↦ hex ⟨r₀, hc₀, Fin.ext h⟩
          have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col + 1 ≤ col)) ↔
              ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ col ≤ col)) := by omega
          simp only [heq]
        · have heq : ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c + 1 ≤ col)) ↔
              ((T r₀ ⟨col, hc₀⟩).val < t ∨ ((T r₀ ⟨col, hc₀⟩).val = t ∧ c ≤ col)) := by omega
          simp only [heq]
      rw [hsame]; exact kohnertReach_refl _
  have hrow_step : ∀ t < n, KohnertReach (sweepDiagram T t M) (sweepDiagram T t 0) := by
    intro t ht
    suffices h : ∀ k ≤ M, KohnertReach (sweepDiagram T t M) (sweepDiagram T t (M - k)) by
      simpa using h M le_rfl
    intro k hk; induction k with
    | zero => simpa using kohnertReach_refl _
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hcol_step t (M - (k + 1)) ht
      have heq : M - (k + 1) + 1 = M - k := by omega
      rw [heq] at h2
      exact h1.trans h2
  have hfull : ∀ t ≤ n, KohnertReach (sweepDiagram T 0 M) (sweepDiagram T t M) := by
    intro t ht; induction t with
    | zero => exact kohnertReach_refl _
    | succ t ih =>
      have hlt : t < n := Nat.lt_of_succ_le ht
      exact (ih (le_of_lt hlt)).trans ((hrow_step t hlt).trans
        (by rw [hshift t]; exact kohnertReach_refl _))
  rw [← hstart, ← hend]
  have h1 := hfull n le_rfl
  have h2 : sweepDiagram T n M = sweepDiagram T n 0 := by
    ext ⟨v, col⟩; rw [mem_sweepDiagram_iff, mem_sweepDiagram_iff]
    refine exists_congr fun r ↦ exists_congr fun hc ↦ ?_
    simp [(T r ⟨col, hc⟩).isLt]
  rwa [h2] at h1

/-- Every quasi-key tableau `T` of shape `β ∈ lswap α` maps to a Kohnert diagram of `α`. -/
theorem diagramOfTableau_mem_kohnertDiagrams {α β : Fin n → ℕ} (hβ : β ∈ lswap α)
    {T : SkylineFilling β} (hT : IsQuasiKeyTableau β T) :
    diagramOfTableau T ∈ kohnertDiagrams α :=
  mem_kohnertDiagrams_iff.mpr
    ((kohnertReach_skylineDiagram_of_isLeftSwap (mem_lswap_iff.mp hβ)).trans
      (kohnertReach_diagramOfTableau hT))

end ForwardReach

end KeyPolynomial

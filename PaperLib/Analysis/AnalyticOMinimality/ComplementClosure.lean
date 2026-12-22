/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.FiberFiniteness

/-!
# Complement Closure for Speissegger's Class `ℰ_n(D)`

Proves the key closure-under-complements theorem `Real.IsProjOpenCompact.compl`:
for every `X ∈ ℰ_n(D)`, `closedCube n \ X ∈ ℰ_n(D)`.

Main steps following Speissegger (1999):
* `zero_volume_sdiff_aux` (`H(d, s)`): subtracting `X ∈ ℰ_{d + s}(D)` from a zero-volume
  cylinder `W × closedCube s` (`W ∈ ℋ_d(D)`, `volume W = 0`) stays in `ℰ_{d + s}(D)` assuming
  `P(k)` for `k < d + s`.
* `IsProjOpenCompact.compl` (`P(n)`): strong induction on `n`, decomposing `closedCube (r + 1) \ X`
  using the frontier zero-volume witness `Z ⊇ frontier X` and the fiber-finiteness locus `W`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

private lemma cc_splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    OMinimalStructure.splitLeft (p := p) (n := n) z i = z (Fin.castAdd n i) := rfl

private lemma cc_splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    OMinimalStructure.splitRight (p := p) (n := n) z j = z (Fin.natAdd p j) := rfl

/-! ### 1. 1D Finite Set Enumeration, StrictMono, and Open-Interval Partition Helpers -/

private lemma strictMono_eq_of_range_eq {k : ℕ} {t₁ t₂ : Fin k → ℝ}
    (h₁ : StrictMono t₁) (h₂ : StrictMono t₂) (heq : Set.range t₁ = Set.range t₂) :
    t₁ = t₂ := by
  by_contra hne
  have hex : ∃ i : Fin k, t₁ i ≠ t₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  classical
  let s : Finset (Fin k) := Finset.univ.filter (fun i ↦ t₁ i ≠ t₂ i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin k := s.min' hs
  have hi₀_ne : t₁ i₀ ≠ t₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hlt_eq : ∀ j : Fin k, j < i₀ → t₁ j = t₂ j := fun j hj ↦ by
    by_contra hne'
    have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
    exact not_le_of_gt hj (Finset.min'_le s j hmem)
  rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
  · have hmem : t₁ i₀ ∈ Set.range t₂ := heq ▸ Set.mem_range_self i₀
    obtain ⟨j, hj⟩ := hmem
    rcases lt_or_ge j i₀ with hji | hij
    · have : t₂ j = t₁ j := (hlt_eq j hji).symm
      linarith [h₁ hji]
    · have : t₂ i₀ ≤ t₂ j := h₂.monotone hij
      linarith
  · have hmem : t₂ i₀ ∈ Set.range t₁ := heq.symm ▸ Set.mem_range_self i₀
    obtain ⟨j, hj⟩ := hmem
    rcases lt_or_ge j i₀ with hji | hij
    · have : t₁ j = t₂ j := hlt_eq j hji
      linarith [h₂ hji]
    · have : t₁ i₀ ≤ t₁ j := h₁.monotone hij
      linarith

private lemma finite_and_ncard_le_of_not_exists_strictMono {S : Set ℝ} {N : ℕ}
    (h : ¬ ∃ t : Fin (N + 1) → ℝ, StrictMono t ∧ ∀ i, t i ∈ S) :
    S.Finite ∧ Set.ncard S ≤ N := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (N + 1)
    let e := s.orderEmbOfFin hs_card
    exact h ⟨fun i ↦ e i, e.strictMono, fun i ↦ hs_sub (s.orderEmbOfFin_mem hs_card i)⟩
  refine ⟨hfin, ?_⟩
  by_contra hgt
  push Not at hgt
  have hle : N + 1 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card S hfin]; omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
  let e := s.orderEmbOfFin hs_card
  exact h ⟨fun i ↦ e i, e.strictMono, fun i ↦
    (hfin.mem_toFinset).mp (hs_sub (s.orderEmbOfFin_mem hs_card i))⟩

private lemma exists_strictMono_range_eq_of_finite {S : Set ℝ} (hfin : S.Finite) :
    ∃ t : Fin (Set.ncard S) → ℝ, StrictMono t ∧ Set.range t = S := by
  let s := hfin.toFinset
  have hc : s.card = Set.ncard S := (Set.ncard_eq_toFinset_card S hfin).symm
  let e := s.orderEmbOfFin hc
  refine ⟨fun i ↦ e i, e.strictMono, ?_⟩
  ext x
  change x ∈ Set.range e ↔ x ∈ S
  rw [Finset.range_orderEmbOfFin]
  simp [s]


private def leftEnd {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  if h : i.val = 0 then -1 else t ⟨i.val - 1, by omega⟩

private def rightEnd {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  if h : i.val = k then 1 else t ⟨i.val, by omega⟩

private lemma exists_interval_mem_of_not_mem_range {k : ℕ} {t : Fin k → ℝ}
    {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hy_not : y ∉ Set.range t) :
    ∃ i : Fin (k + 1), leftEnd t i < y ∧ y < rightEnd t i := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter (fun j ↦ t j < y)
  by_cases hs : s.Nonempty
  · let j₀ : Fin k := s.max' hs
    have hj₀_lt : t j₀ < y := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    refine ⟨j₀.succ, ?_, ?_⟩
    · simp only [leftEnd, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      exact hj₀_lt
    · simp only [rightEnd, Fin.val_succ]
      split_ifs with hk
      · exact hy.2
      · let j₁ : Fin k := ⟨j₀.val + 1, by omega⟩
        have hj₁_not : j₁ ∉ s := fun hm ↦ by
          have hle := Finset.le_max' s j₁ hm
          change j₀.val + 1 ≤ j₀.val at hle
          omega
        have hge : y ≤ t j₁ := by
          by_contra hlt; push Not at hlt
          exact hj₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt⟩)
        have hne : y ≠ t j₁ := fun heq ↦ hy_not ⟨j₁, heq.symm⟩
        exact lt_of_le_of_ne hge hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨0, ?_, ?_⟩
    · simp only [leftEnd, Fin.val_zero, ↓reduceDIte]
      exact hy.1
    · simp only [rightEnd, Fin.val_zero]
      by_cases hk : (0 : ℕ) = k
      · simp only [hk, ↓reduceDIte]
        exact hy.2
      · simp only [hk, ↓reduceDIte]
        let j₀ : Fin k := ⟨0, by omega⟩
        have hj₀_not : j₀ ∉ s := by rw [hs]; exact Finset.notMem_empty _
        have hge : y ≤ t j₀ := by
          by_contra hlt; push Not at hlt
          exact hj₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩)
        have hne : y ≠ t j₀ := fun heq ↦ hy_not ⟨j₀, heq.symm⟩
        exact lt_of_le_of_ne hge hne

private lemma interval_subset_Ioo_diff_range {k : ℕ} {t : Fin k → ℝ}
    (ht : StrictMono t) (ht_cube : ∀ j, t j ∈ Set.Icc (-1 : ℝ) 1) (i : Fin (k + 1)) :
    Set.Ioo (leftEnd t i) (rightEnd t i) ⊆ Set.Ioo (-1 : ℝ) 1 \ Set.range t := by
  rintro y ⟨hlo, hhi⟩
  have h1 : -1 ≤ leftEnd t i := by
    simp only [leftEnd]
    split_ifs with h0
    · exact le_rfl
    · exact (ht_cube _).1
  have h2 : rightEnd t i ≤ 1 := by
    simp only [rightEnd]
    split_ifs with hk
    · exact le_rfl
    · exact (ht_cube _).2
  refine ⟨⟨h1.trans_lt hlo, hhi.trans_le h2⟩, ?_⟩
  rintro ⟨j, rfl⟩
  by_cases hji : j.val < i.val
  · have hi0 : i.val ≠ 0 := by omega
    simp only [leftEnd, hi0, ↓reduceDIte] at hlo
    have hle : j ≤ ⟨i.val - 1, by omega⟩ := by
      change j.val ≤ i.val - 1; omega
    linarith [ht.monotone hle]
  · have hik : i.val ≠ k := by omega
    simp only [rightEnd, hik, ↓reduceDIte] at hhi
    have hle : ⟨i.val, by omega⟩ ≤ j := by
      change i.val ≤ j.val; omega
    linarith [ht.monotone hle]

private lemma interval_dichotomy_of_frontier_disjoint {r : ℕ}
    {X Z : Set (Fin (r + 1) → ℝ)} (hfr : frontier X ⊆ Z) {x : Fin r → ℝ} {a b : ℝ}
    (hdisj : Disjoint (Set.Ioo a b) {t : ℝ | Fin.snoc x t ∈ Z}) :
    (∀ y ∈ Set.Ioo a b, Fin.snoc x y ∈ X) ∨ (∀ y ∈ Set.Ioo a b, Fin.snoc x y ∉ X) := by
  let g : ℝ → Fin (r + 1) → ℝ := fun y ↦ Fin.snoc x y
  have hg_cont : Continuous g := continuous_pi fun idx ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · have hEq : (fun y : ℝ ↦ g y (Fin.last r)) = id := by ext y; simp [g]
      rw [hEq]; exact continuous_id
    · have hEq : (fun y : ℝ ↦ g y j.castSucc) = fun _ ↦ x j := by ext y; simp [g]
      rw [hEq]; exact continuous_const
  let U₁ : Set ℝ := g ⁻¹' interior X
  let U₂ : Set ℝ := g ⁻¹' (closure X)ᶜ
  have hU₁ : IsOpen U₁ := isOpen_interior.preimage hg_cont
  have hU₂ : IsOpen U₂ := isClosed_closure.isOpen_compl.preimage hg_cont
  have hcov : Set.Ioo a b ⊆ U₁ ∪ U₂ := fun y hy ↦ by
    have hnotZ : g y ∉ Z := Set.disjoint_left.mp hdisj hy
    have hnotfr : g y ∉ frontier X := fun h ↦ hnotZ (hfr h)
    by_cases hcl : g y ∈ closure X
    · left
      by_contra hni
      exact hnotfr ⟨hcl, hni⟩
    · exact Or.inr hcl
  have hUdisj : ∀ y ∈ Set.Ioo a b, ¬ (y ∈ U₁ ∧ y ∈ U₂) := fun y _ ⟨h1, h2⟩ ↦
    h2 (subset_closure (interior_subset h1))
  by_cases hne1 : (Set.Ioo a b ∩ U₁).Nonempty
  · left
    have hno2 : ¬ (Set.Ioo a b ∩ U₂).Nonempty := fun hne2 ↦ by
      obtain ⟨y, hyI, hy1, hy2⟩ := isPreconnected_Ioo U₁ U₂ hU₁ hU₂ hcov hne1 hne2
      exact hUdisj y hyI ⟨hy1, hy2⟩
    intro y hy
    rcases hcov hy with hy1 | hy2
    · exact interior_subset hy1
    · exact False.elim (hno2 ⟨y, hy, hy2⟩)
  · right
    intro y hy
    rcases hcov hy with hy1 | hy2
    · exact False.elim (hne1 ⟨y, hy, hy1⟩)
    · exact fun hx ↦ hy2 (subset_closure hx)


/-! ### 4. Zero-Volume Cylinder Differences `H(d, s)` and Complement Closure `P(n)` -/

private theorem zero_volume_sdiff_aux {D : OMinimalStructure} {d : ℕ}
    (hP : ∀ k < d, ∀ {X : Set (Fin k → ℝ)}, IsProjOpenCompact D X →
      IsProjOpenCompact D (closedCube k \ X)) :
    ∀ {a b : ℕ}, a + b = d →
      ∀ {W : Set (Fin a → ℝ)} {X : Set (Fin (a + b) → ℝ)},
        IsCompactLimit D W → volume W = 0 → IsProjOpenCompact D X →
        IsProjOpenCompact D ({z : Fin (a + b) → ℝ |
          OMinimalStructure.splitLeft z ∈ W ∧
          OMinimalStructure.splitRight z ∈ closedCube b} \ X) := by
  intro a
  induction a with
  | zero =>
    intro b _ W X _ hWvol _
    have hW_empty : W = ∅ := by
      by_contra hne
      obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.mp hne
      have hWuniv : W = Set.univ := by
        ext w; simp only [Set.mem_univ, iff_true]
        have : w = w₀ := Subsingleton.elim w w₀
        rwa [this]
      rw [hWuniv] at hWvol
      have h1 : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
        simp [MeasureTheory.volume]
      rw [h1] at hWvol
      exact one_ne_zero hWvol
    have hEq : {z : Fin (0 + b) → ℝ |
        OMinimalStructure.splitLeft z ∈ W ∧
        OMinimalStructure.splitRight z ∈ closedCube b} \ X = ∅ := by
      rw [hW_empty]; ext z; simp
    rw [hEq]
    exact IsProjOpenCompact.empty D (0 + b)
  | succ d' ih =>
    intro b hdim W X hW hWvol hX
    obtain ⟨N, W', hW', hW'vol, hW'_fin⟩ := hW.exists_bad_closure_zero_volume hWvol
    -- Piece 1: `Fin.init (splitLeft z) ∈ W'`, handled by `ih` (`H(d', 1 + b)`).
    let eAssoc : Fin ((d' + 1) + b) ≃ Fin (d' + (1 + b)) := finCongr (by omega)
    let X_re : Set (Fin (d' + (1 + b)) → ℝ) := {w | w ∘ eAssoc ∈ X}
    have hX_re : IsProjOpenCompact D X_re := by
      have h1 := hX.cast_dim (show (d' + 1) + b = d' + (1 + b) by omega)
      exact h1
    have hih_res := ih (b := 1 + b) (by omega) hW' hW'vol hX_re
    let P1_raw : Set (Fin ((d' + 1) + b) → ℝ) :=
      {z | z ∘ eAssoc.symm ∈ {w : Fin (d' + (1 + b)) → ℝ |
        OMinimalStructure.splitLeft w ∈ W' ∧
        OMinimalStructure.splitRight w ∈ closedCube (1 + b)} \ X_re}
    have hP1_raw : IsProjOpenCompact D P1_raw :=
      hih_res.cast_dim (show d' + (1 + b) = (d' + 1) + b by omega)
    let CylW : Set (Fin ((d' + 1) + b) → ℝ) :=
      {z | OMinimalStructure.splitLeft z ∈ W ∧ OMinimalStructure.splitRight z ∈ closedCube b}
    have hCylW : IsProjOpenCompact D CylW :=
      IsProjOpenCompact.of_isCompactLimit (hW.prod_append (IsCompactLimit.of_closedCube D b))
    let P1 : Set (Fin ((d' + 1) + b) → ℝ) := CylW ∩ P1_raw
    have hP1 : IsProjOpenCompact D P1 := hCylW.inter hP1_raw
    -- Piece 2: `u := Fin.init (splitLeft z) ∈ closedCube d' \ W'`, stratified by `k = |W_u| ≤ N`.
    have hC_W' : IsProjOpenCompact D (closedCube d' \ W') :=
      hP d' (by omega) (IsProjOpenCompact.of_isCompactLimit hW')
    let E : ℕ → Set (Fin d' → ℝ) := fun k ↦
      {u | u ∈ closedCube d' ∧ ∃ t : Fin k → ℝ, StrictMono t ∧ ∀ i, Fin.snoc u (t i) ∈ W}
    have hE : ∀ k, IsProjOpenCompact D (E k) := fun k ↦ IsProjOpenCompact.at_least_card hW k
    let Dk : ℕ → Set (Fin d' → ℝ) := fun k ↦
      (closedCube d' \ W') ∩ E k ∩ (closedCube d' \ E (k + 1))
    have hDk : ∀ k, IsProjOpenCompact D (Dk k) := fun k ↦
      (hC_W'.inter (hE k)).inter (hP d' (by omega) (hE (k + 1)))
    -- Define `Y_{k, j} ∈ ℰ_{d' + b}` and `Piece_{k, j} ∈ ℰ_{(d' + 1) + b}`.
    let Y : (k : ℕ) → Fin k → Set (Fin (d' + b) → ℝ) := fun k j ↦
      {w | OMinimalStructure.splitLeft w ∈ Dk k ∧
        ∃ t : Fin k → ℝ, StrictMono t ∧
          (∀ i, Fin.snoc (OMinimalStructure.splitLeft w) (t i) ∈ W) ∧
          Fin.append (Fin.snoc (OMinimalStructure.splitLeft w) (t j))
            (OMinimalStructure.splitRight w) ∈ X}
    have hY : ∀ (k : ℕ) (j : Fin k), IsProjOpenCompact D (Y k j) := fun k j ↦ by
      -- Build in `Fin ((d' + b) + k) → ℝ` using `preimage_inj`!
      let fD : Fin d' → Fin ((d' + b) + k) := fun a ↦ Fin.castAdd k (Fin.castAdd b a)
      have hfD : Function.Injective fD := fun a₁ a₂ h' ↦ by
        ext; simpa [fD] using congrArg Fin.val h'
      let fW : Fin k → Fin (d' + 1) → Fin ((d' + b) + k) := fun i ↦
        Fin.lastCases (Fin.natAdd (d' + b) i) (fun a ↦ Fin.castAdd k (Fin.castAdd b a))
      have hfW : ∀ i, Function.Injective (fW i) := fun i a₁ a₂ ↦ by
        refine Fin.lastCases ?_ (fun x₁ ↦ ?_) a₁
        · refine Fin.lastCases (fun _ ↦ rfl) (fun x₂ h'' ↦ ?_) a₂
          exfalso; have hv := congrArg Fin.val h''; simp [fW] at hv; omega
        · refine Fin.lastCases (fun h'' ↦ ?_) (fun x₂ h'' ↦ ?_) a₂
          · exfalso; have hv := congrArg Fin.val h''; simp [fW] at hv; omega
          · have hv : x₁.val = x₂.val := by simpa [fW] using congrArg Fin.val h''
            exact congrArg Fin.castSucc (Fin.ext hv)
      let fX : Fin ((d' + 1) + b) → Fin ((d' + b) + k) :=
        Fin.addCases
          (Fin.lastCases (Fin.natAdd (d' + b) j) (fun a ↦ Fin.castAdd k (Fin.castAdd b a)))
          (fun c ↦ Fin.castAdd k (Fin.natAdd d' c))
      have hfX : Function.Injective fX := fun a₁ a₂ ↦ by
        refine Fin.addCases (fun l₁ ↦ ?_) (fun r₁ ↦ ?_) a₁
        · refine Fin.addCases (fun l₂ ↦ ?_) (fun r₂ ↦ ?_) a₂
          · intro h''
            have hl : l₁ = l₂ := hfW j (by simpa [fX, fW] using h'')
            rw [hl]
          · intro h''
            exfalso
            refine Fin.lastCases (fun h3 ↦ ?_) (fun x₁ h3 ↦ ?_) l₁ h''
            · have hv := congrArg Fin.val h3; simp [fX] at hv; omega
            · have hv := congrArg Fin.val h3; simp [fX] at hv; omega
        · refine Fin.addCases (fun l₂ ↦ ?_) (fun r₂ ↦ ?_) a₂
          · intro h''
            exfalso
            refine Fin.lastCases (fun h3 ↦ ?_) (fun x₂ h3 ↦ ?_) l₂ h''
            · have hv := congrArg Fin.val h3; simp [fX] at hv; omega
            · have hv := congrArg Fin.val h3; simp [fX] at hv; omega
          · intro h''
            have hv := congrArg Fin.val h''; simp [fX] at hv
            exact congrArg (Fin.natAdd (d' + 1)) (Fin.ext (by omega))
      have hAllW : IsCompactLimit D (closedCube ((d' + b) + k) ∩
          ⋂ i ∈ (Finset.univ : Finset (Fin k)),
            {q : Fin ((d' + b) + k) → ℝ | q ∈ closedCube ((d' + b) + k) ∧ q ∘ fW i ∈ W}) :=
        IsCompactLimit.biInter_finset Finset.univ fun i _ ↦ hW.preimage_inj (hfW i)
      obtain ⟨hUsm_def, hUsm_open⟩ := isDefinable_and_isOpen_strictMono_right D (d' + b) k
      let S_big : Set (Fin ((d' + b) + k) → ℝ) :=
        ({q | q ∈ closedCube ((d' + b) + k) ∧ q ∘ fD ∈ Dk k} ∩
          (closedCube ((d' + b) + k) ∩
            ⋂ i ∈ (Finset.univ : Finset (Fin k)),
              {q | q ∈ closedCube ((d' + b) + k) ∧ q ∘ fW i ∈ W}) ∩
          {q | q ∈ closedCube ((d' + b) + k) ∧ q ∘ fX ∈ X}) ∩
        {q | StrictMono (OMinimalStructure.splitRight (p := d' + b) (n := k) q)}
      have hS_big : IsProjOpenCompact D S_big :=
        ((((hDk k).preimage_inj hfD).inter (IsProjOpenCompact.of_isCompactLimit hAllW)).inter
          (hX.preimage_inj hfX)).inter_open_definable hUsm_def hUsm_open
      have hproj := hS_big.proj_splitLeft
      have hEq : OMinimalStructure.splitLeft (p := d' + b) (n := k) '' S_big = Y k j := by
        ext w
        simp only [Set.mem_image, S_big, Y, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
          forall_true_left, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, ⟨⟨⟨⟨_, hqD⟩, _, hqW⟩, _, hqX⟩, hqsm⟩, rfl⟩
          have hfD_eq : q ∘ fD = OMinimalStructure.splitLeft (p := d') (n := b)
              (OMinimalStructure.splitLeft (p := d' + b) (n := k) q) := by
            ext a; simp [fD, cc_splitLeft_apply]
          have hfW_eq : ∀ i, q ∘ fW i =
              Fin.snoc (OMinimalStructure.splitLeft (p := d') (n := b)
                (OMinimalStructure.splitLeft (p := d' + b) (n := k) q))
                (OMinimalStructure.splitRight (p := d' + b) (n := k) q i) := fun i ↦ by
            ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
            · simp [fW, cc_splitRight_apply]
            · simp [fW, cc_splitLeft_apply]
          have hfX_eq : q ∘ fX =
              Fin.append (Fin.snoc (OMinimalStructure.splitLeft (p := d') (n := b)
                (OMinimalStructure.splitLeft (p := d' + b) (n := k) q))
                (OMinimalStructure.splitRight (p := d' + b) (n := k) q j))
                (OMinimalStructure.splitRight (p := d') (n := b)
                  (OMinimalStructure.splitLeft (p := d' + b) (n := k) q)) := by
            ext idx; refine Fin.addCases (fun l ↦ ?_) (fun c ↦ ?_) idx
            · refine Fin.lastCases ?_ (fun a ↦ ?_) l
              · simp [fX, cc_splitRight_apply]
              · simp [fX, cc_splitLeft_apply]
            · simp [fX, cc_splitLeft_apply, cc_splitRight_apply]
          exact ⟨hfD_eq ▸ hqD, OMinimalStructure.splitRight (p := d' + b) (n := k) q, hqsm,
            fun i ↦ (hfW_eq i) ▸ (hqW i).2, hfX_eq ▸ hqX⟩
        · rintro ⟨hwD, t, htsm, htW, htX⟩
          let q : Fin ((d' + b) + k) → ℝ := Fin.append w t
          have hqc : q ∈ closedCube ((d' + b) + k) := by
            rw [mem_closedCube]; intro idx
            refine Fin.addCases (fun l ↦ ?_) (fun i ↦ ?_) idx
            · refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) l
              · have ha := (mem_closedCube.mp ((hDk k).subset_closedCube hwD)) a
                simpa [q, cc_splitLeft_apply] using ha
              · have hc := (mem_closedCube.mp (hX.subset_closedCube htX)) (Fin.natAdd (d' + 1) c)
                simpa [q, cc_splitRight_apply] using hc
            · have hi := (mem_closedCube.mp (hW.subset_closedCube (htW i))) (Fin.last d')
              simpa [q] using hi
          have hfD_eq : q ∘ fD = OMinimalStructure.splitLeft (p := d') (n := b) w := by
            ext a; simp [q, fD, cc_splitLeft_apply]
          have hfW_eq : ∀ i, q ∘ fW i =
              Fin.snoc (OMinimalStructure.splitLeft (p := d') (n := b) w) (t i) := fun i ↦ by
            ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
            · simp [q, fW]
            · simp [q, fW, cc_splitLeft_apply]
          have hfX_eq : q ∘ fX =
              Fin.append (Fin.snoc (OMinimalStructure.splitLeft (p := d') (n := b) w) (t j))
                (OMinimalStructure.splitRight (p := d') (n := b) w) := by
            ext idx; refine Fin.addCases (fun l ↦ ?_) (fun c ↦ ?_) idx
            · refine Fin.lastCases ?_ (fun a ↦ ?_) l
              · simp [q, fX]
              · simp [q, fX, cc_splitLeft_apply]
            · simp [q, fX, cc_splitRight_apply]
          refine ⟨q, ⟨⟨⟨⟨hqc, hfD_eq.symm ▸ hwD⟩, hqc, fun i ↦ ⟨hqc, (hfW_eq i).symm ▸ htW i⟩⟩,
            hqc, hfX_eq.symm ▸ htX⟩, ?_⟩, OMinimalStructure.splitLeft_append w t⟩
          simpa [q, OMinimalStructure.splitRight_append] using htsm
      rwa [hEq] at hproj
    let Piece : (k : ℕ) → Fin k → Set (Fin ((d' + 1) + b) → ℝ) := fun k j ↦
      {z | Fin.init (OMinimalStructure.splitLeft z) ∈ Dk k ∧
        Fin.append (Fin.init (OMinimalStructure.splitLeft z)) (OMinimalStructure.splitRight z) ∈
          closedCube (d' + b) \ Y k j ∧
        ∃ t : Fin k → ℝ, StrictMono t ∧
          (∀ i, Fin.snoc (Fin.init (OMinimalStructure.splitLeft z)) (t i) ∈ W) ∧
          t j = OMinimalStructure.splitLeft z (Fin.last d')}
    have hPiece : ∀ (k : ℕ) (j : Fin k), IsProjOpenCompact D (Piece k j) := fun k j ↦ by
      have hCY : IsProjOpenCompact D (closedCube (d' + b) \ Y k j) :=
        hP (d' + b) (by omega) (hY k j)
      let M := ((d' + 1) + b) + k
      let fD : Fin d' → Fin M := fun a ↦ Fin.castAdd k (Fin.castAdd b a.castSucc)
      have hfD : Function.Injective fD := fun a₁ a₂ h' ↦ by
        ext; simpa [fD] using congrArg Fin.val h'
      let fC : Fin (d' + b) → Fin M :=
        Fin.addCases (fun a ↦ Fin.castAdd k (Fin.castAdd b a.castSucc))
          (fun c ↦ Fin.castAdd k (Fin.natAdd (d' + 1) c))
      have hfC : Function.Injective fC := fun a₁ a₂ ↦ by
        refine Fin.addCases (fun x₁ ↦ ?_) (fun y₁ ↦ ?_) a₁
        · refine Fin.addCases (fun x₂ h'' ↦ ?_) (fun y₂ h'' ↦ ?_) a₂
          · have hv : x₁.val = x₂.val := by simpa [fC] using congrArg Fin.val h''
            exact congrArg (Fin.castAdd b) (Fin.ext hv)
          · exfalso; have hv := congrArg Fin.val h''; simp [fC] at hv; omega
        · refine Fin.addCases (fun x₂ h'' ↦ ?_) (fun y₂ h'' ↦ ?_) a₂
          · exfalso; have hv := congrArg Fin.val h''; simp [fC] at hv; omega
          · have hv := congrArg Fin.val h''; simp [fC] at hv
            exact congrArg (Fin.natAdd d') (Fin.ext (by omega))
      let fW : Fin k → Fin (d' + 1) → Fin M := fun i ↦
        Fin.lastCases (Fin.natAdd ((d' + 1) + b) i)
          (fun a ↦ Fin.castAdd k (Fin.castAdd b a.castSucc))
      have hfW : ∀ i, Function.Injective (fW i) := fun i a₁ a₂ ↦ by
        refine Fin.lastCases ?_ (fun x₁ ↦ ?_) a₁
        · refine Fin.lastCases (fun _ ↦ rfl) (fun x₂ h'' ↦ ?_) a₂
          exfalso; have hv := congrArg Fin.val h''; simp [fW] at hv; omega
        · refine Fin.lastCases (fun h'' ↦ ?_) (fun x₂ h'' ↦ ?_) a₂
          · exfalso; have hv := congrArg Fin.val h''; simp [fW] at hv; omega
          · have hv : x₁.val = x₂.val := by simpa [fW] using congrArg Fin.val h''
            exact congrArg Fin.castSucc (Fin.ext hv)
      have hAllW : IsCompactLimit D (closedCube M ∩
          ⋂ i ∈ (Finset.univ : Finset (Fin k)),
            {q : Fin M → ℝ | q ∈ closedCube M ∧ q ∘ fW i ∈ W}) :=
        IsCompactLimit.biInter_finset Finset.univ fun i _ ↦ hW.preimage_inj (hfW i)
      let Eq_t : Set (Fin M → ℝ) := {q | q ∈ closedCube M ∧
        q (Fin.natAdd ((d' + 1) + b) j) = q (Fin.castAdd k (Fin.castAdd b (Fin.last d')))}
      have hEq_t : IsCompactLimit D Eq_t :=
        IsCompactLimit.definable_closed
          ((isDefinable_closedCube D M).inter (OMinimalStructure.IsDefinable.eq_coord D _ _))
          (fun _ h ↦ h.1)
          ((isClosed_closedCube M).inter (isClosed_eq (continuous_apply _) (continuous_apply _)))
      obtain ⟨hUsm_def, hUsm_open⟩ := isDefinable_and_isOpen_strictMono_right D ((d' + 1) + b) k
      let S_big : Set (Fin M → ℝ) :=
        ({q | q ∈ closedCube M ∧ q ∘ fD ∈ Dk k} ∩
          {q | q ∈ closedCube M ∧ q ∘ fC ∈ closedCube (d' + b) \ Y k j} ∩
          (closedCube M ∩
            ⋂ i ∈ (Finset.univ : Finset (Fin k)),
              {q | q ∈ closedCube M ∧ q ∘ fW i ∈ W}) ∩
          Eq_t) ∩
        {q | StrictMono (OMinimalStructure.splitRight (p := (d' + 1) + b) (n := k) q)}
      have hS_big : IsProjOpenCompact D S_big :=
        (((((hDk k).preimage_inj hfD).inter (hCY.preimage_inj hfC)).inter
          (IsProjOpenCompact.of_isCompactLimit hAllW)).inter
          (IsProjOpenCompact.of_isCompactLimit hEq_t)).inter_open_definable hUsm_def hUsm_open
      have hproj := hS_big.proj_splitLeft
      have hEq : OMinimalStructure.splitLeft (p := (d' + 1) + b) (n := k) '' S_big = Piece k j := by
        ext z
        simp only [Set.mem_image, S_big, Piece, Eq_t, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, ⟨⟨⟨⟨⟨_, hqD⟩, _, hqC⟩, _, hqW⟩, _, hqeq⟩, hqsm⟩, rfl⟩
          have hfD_eq : q ∘ fD = Fin.init (OMinimalStructure.splitLeft
              (OMinimalStructure.splitLeft (p := (d' + 1) + b) (n := k) q)) := by
            ext a; simp [fD, cc_splitLeft_apply, Fin.init]
          have hfC_eq : q ∘ fC = Fin.append
              (Fin.init (OMinimalStructure.splitLeft
                (OMinimalStructure.splitLeft (p := (d' + 1) + b) (n := k) q)))
              (OMinimalStructure.splitRight
                (OMinimalStructure.splitLeft (p := (d' + 1) + b) (n := k) q)) := by
            ext idx; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) idx
            · simp [fC, cc_splitLeft_apply, Fin.init]
            · simp [fC, cc_splitLeft_apply, cc_splitRight_apply]
          have hfW_eq : ∀ i, q ∘ fW i =
              Fin.snoc (Fin.init (OMinimalStructure.splitLeft
                (OMinimalStructure.splitLeft (p := (d' + 1) + b) (n := k) q)))
                (OMinimalStructure.splitRight (p := (d' + 1) + b) (n := k) q i) := fun i ↦ by
            ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
            · simp [fW, cc_splitRight_apply]
            · simp [fW, cc_splitLeft_apply, Fin.init]
          exact ⟨hfD_eq ▸ hqD, hfC_eq ▸ hqC,
            OMinimalStructure.splitRight (p := (d' + 1) + b) (n := k) q, hqsm,
            fun i ↦ (hfW_eq i) ▸ (hqW i).2, by simpa [cc_splitLeft_apply, cc_splitRight_apply]
              using hqeq⟩
        · rintro ⟨hzD, hzC, t, htsm, htW, htj⟩
          let q : Fin M → ℝ := Fin.append z t
          have hqc : q ∈ closedCube M := by
            rw [mem_closedCube]; intro idx
            refine Fin.addCases (fun l ↦ ?_) (fun i ↦ ?_) idx
            · refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) l
              · refine Fin.lastCases ?_ (fun a' ↦ ?_) a
                · have hj := (mem_closedCube.mp (hW.subset_closedCube (htW j))) (Fin.last d')
                  have htj' : t j = z (Fin.castAdd b (Fin.last d')) := htj
                  simpa [q, ← htj'] using hj
                · have ha' := (mem_closedCube.mp ((hDk k).subset_closedCube hzD)) a'
                  simpa [q, cc_splitLeft_apply, Fin.init] using ha'
              · have hc := (mem_closedCube.mp hzC.1) (Fin.natAdd d' c)
                simpa [q, cc_splitRight_apply] using hc
            · have hi := (mem_closedCube.mp (hW.subset_closedCube (htW i))) (Fin.last d')
              simpa [q] using hi
          have hfD_eq : q ∘ fD = Fin.init (OMinimalStructure.splitLeft z) := by
            ext a; simp [q, fD, cc_splitLeft_apply, Fin.init]
          have hfC_eq : q ∘ fC =
              Fin.append (Fin.init (OMinimalStructure.splitLeft z))
                (OMinimalStructure.splitRight z) := by
            ext idx; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) idx
            · simp [q, fC, cc_splitLeft_apply, Fin.init]
            · simp [q, fC, cc_splitRight_apply]
          have hfW_eq : ∀ i, q ∘ fW i =
              Fin.snoc (Fin.init (OMinimalStructure.splitLeft z)) (t i) := fun i ↦ by
            ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
            · simp [q, fW]
            · simp [q, fW, cc_splitLeft_apply, Fin.init]
          refine ⟨q, ⟨⟨⟨⟨⟨hqc, hfD_eq.symm ▸ hzD⟩, hqc, hfC_eq.symm ▸ hzC⟩,
            hqc, fun i ↦ ⟨hqc, (hfW_eq i).symm ▸ htW i⟩⟩,
            hqc, by simpa [q, cc_splitLeft_apply] using htj⟩, ?_⟩,
            OMinimalStructure.splitLeft_append z t⟩
          change StrictMono (OMinimalStructure.splitRight (p := (d' + 1) + b) (n := k) q)
          simpa [q, OMinimalStructure.splitRight_append] using htsm
      rwa [hEq] at hproj
    let P2 : Set (Fin ((d' + 1) + b) → ℝ) :=
      ⋃ k ∈ (Finset.univ : Finset (Fin (N + 1))), ⋃ j ∈ (Finset.univ : Finset (Fin k.val)),
        Piece k.val j
    have hP2 : IsProjOpenCompact D P2 :=
      IsProjOpenCompact.biUnion_finset Finset.univ fun k _ ↦
        IsProjOpenCompact.biUnion_finset Finset.univ fun j _ ↦ hPiece k.val j
    have hUnion : CylW \ X = P1 ∪ P2 := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_union, P1, P1_raw, P2, CylW, X_re, Set.mem_inter_iff,
        Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, Piece]
      let u : Fin d' → ℝ := Fin.init (OMinimalStructure.splitLeft z)
      let y : ℝ := OMinimalStructure.splitLeft z (Fin.last d')
      let v : Fin b → ℝ := OMinimalStructure.splitRight z
      have hz_snoc : Fin.snoc u y = OMinimalStructure.splitLeft z := Fin.snoc_init_self _
      have hz_app : Fin.append (Fin.snoc u y) v = z := by
        rw [hz_snoc]; exact OMinimalStructure.append_splitLeft_splitRight z
      have heL : OMinimalStructure.splitLeft (p := d') (n := 1 + b) (z ∘ eAssoc.symm) = u := by
        ext a
        have hc : eAssoc.symm (Fin.castAdd (1 + b) a) = Fin.castAdd b a.castSucc := by
          ext; simp [eAssoc]
        simp [cc_splitLeft_apply, hc, u, Fin.init]
      have heR : ∀ z' : Fin ((d' + 1) + b) → ℝ,
          OMinimalStructure.splitRight (p := d') (n := 1 + b) (z' ∘ eAssoc.symm) ∈
            closedCube (1 + b) ↔
          OMinimalStructure.splitLeft z' (Fin.last d') ∈ Set.Icc (-1 : ℝ) 1 ∧
          OMinimalStructure.splitRight z' ∈ closedCube b := fun z' ↦ by
        simp only [mem_closedCube]
        constructor
        · intro hall
          refine ⟨?_, fun c ↦ ?_⟩
          · have h0 := hall (Fin.castAdd b (0 : Fin 1))
            have hc : eAssoc.symm (Fin.natAdd d' (Fin.castAdd b (0 : Fin 1))) =
                Fin.castAdd b (Fin.last d') := by ext; simp [eAssoc]
            simpa [cc_splitRight_apply, cc_splitLeft_apply, hc] using h0
          · have hc' := hall (Fin.natAdd 1 c)
            have hc : eAssoc.symm (Fin.natAdd d' (Fin.natAdd 1 c)) =
                Fin.natAdd (d' + 1) c := by ext; simp [eAssoc]; omega
            simpa [cc_splitRight_apply, hc] using hc'
        · rintro ⟨hy, hv⟩ idx
          refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) idx
          · have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
            have hc : eAssoc.symm (Fin.natAdd d' (Fin.castAdd b (0 : Fin 1))) =
                Fin.castAdd b (Fin.last d') := by ext; simp [eAssoc]
            simpa [cc_splitRight_apply, cc_splitLeft_apply, hc] using hy
          · have hc : eAssoc.symm (Fin.natAdd d' (Fin.natAdd 1 c)) =
                Fin.natAdd (d' + 1) c := by ext; simp [eAssoc]; omega
            simpa [cc_splitRight_apply, hc] using hv c
      have hecomp : (z ∘ eAssoc.symm) ∘ eAssoc = z := by ext i; simp
      constructor
      · rintro ⟨⟨hzW, hzv⟩, hzX⟩
        have hu_cube : u ∈ closedCube d' := by
          rw [mem_closedCube]; intro a
          exact (mem_closedCube.mp (hW.subset_closedCube hzW)) a.castSucc
        have hy_cube : y ∈ Set.Icc (-1 : ℝ) 1 :=
          (mem_closedCube.mp (hW.subset_closedCube hzW)) (Fin.last d')
        by_cases huW' : u ∈ W'
        · left
          refine ⟨⟨hzW, hzv⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [heL]; exact huW'
          · exact (heR z).mpr ⟨hy_cube, hzv⟩
          · rw [hecomp]; exact hzX
        · right
          have hfin_le := finite_and_ncard_le_of_not_exists_strictMono
            (S := {s : ℝ | Fin.snoc u s ∈ W}) (hW'_fin u ⟨hu_cube, huW'⟩)
          let k := Set.ncard {s : ℝ | Fin.snoc u s ∈ W}
          obtain ⟨t, ht_sm, ht_rng⟩ := exists_strictMono_range_eq_of_finite hfin_le.1
          have ht_W : ∀ i, Fin.snoc u (t i) ∈ W := fun i ↦ by
            have h : t i ∈ {s : ℝ | Fin.snoc u s ∈ W} := ht_rng ▸ Set.mem_range_self i
            exact h
          have hy_in : y ∈ Set.range t := by
            rw [ht_rng]; change Fin.snoc u y ∈ W; rwa [hz_snoc]
          obtain ⟨j, hj⟩ := hy_in
          have huDk : u ∈ Dk k := by
            refine ⟨⟨⟨hu_cube, huW'⟩, hu_cube, t, ht_sm, ht_W⟩, hu_cube, ?_⟩
            rintro ⟨_, t', ht'_sm, ht'_W⟩
            have hcard_le : (Finset.univ.image t').card ≤ hfin_le.1.toFinset.card :=
              Finset.card_le_card fun s hs ↦ by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
                exact hfin_le.1.mem_toFinset.mpr (ht'_W i)
            rw [Finset.card_image_of_injective _ ht'_sm.injective, Finset.card_univ,
              Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hfin_le.1] at hcard_le
            omega
          have huv_cube : Fin.append u v ∈ closedCube (d' + b) := by
            rw [mem_closedCube]; intro idx
            refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) idx
            · simpa using (mem_closedCube.mp hu_cube) a
            · simpa using (mem_closedCube.mp hzv) c
          have huv_notY : Fin.append u v ∉ Y k j := by
            rintro ⟨_, t', ht'_sm, ht'_W, ht'_X⟩
            simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
              at ht'_W ht'_X
            have hrng' : Set.range t' = {s : ℝ | Fin.snoc u s ∈ W} := by
              have hcard_eq : (Finset.univ.image t').card = hfin_le.1.toFinset.card := by
                rw [Finset.card_image_of_injective _ ht'_sm.injective, Finset.card_univ,
                  Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hfin_le.1]
              have hfeq : Finset.univ.image t' = hfin_le.1.toFinset :=
                Finset.eq_of_subset_of_card_le
                  (fun s hs ↦ by
                    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
                    exact hfin_le.1.mem_toFinset.mpr (ht'_W i))
                  hcard_eq.ge
              ext s
              rw [← hfin_le.1.mem_toFinset, ← hfeq]
              simp
            have ht_eq : t' = t := strictMono_eq_of_range_eq ht'_sm ht_sm (hrng'.trans ht_rng.symm)
            rw [ht_eq, hj] at ht'_X
            exact hzX (hz_app ▸ ht'_X)
          refine ⟨⟨k, Nat.lt_succ_of_le hfin_le.2⟩, j, huDk, ⟨huv_cube, huv_notY⟩, t, ht_sm,
            ht_W, hj⟩
      · rintro (⟨hCyl, _, hzX'⟩ | ⟨⟨k, _⟩, j, huDk, ⟨huv_cube, huv_notY⟩, t, ht_sm, htW, htj⟩)
        · exact ⟨hCyl, by rw [hecomp] at hzX'; exact hzX'⟩
        · refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [← hz_snoc]
            change Fin.snoc u (OMinimalStructure.splitLeft z (Fin.last d')) ∈ W
            rw [← htj]; exact htW j
          · rw [mem_closedCube]; intro c
            have hc := (mem_closedCube.mp huv_cube) (Fin.natAdd d' c)
            simpa using hc
          · intro hzX
            apply huv_notY
            refine ⟨by simpa [OMinimalStructure.splitLeft_append] using huDk, t, ht_sm,
              fun i ↦ by simpa [OMinimalStructure.splitLeft_append] using htW i, ?_⟩
            simpa [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append, htj,
              hz_app] using hzX
    rw [hUnion]
    exact hP1.union hP2

/-- **Complement Closure Theorem for `ℰ_n(D)`**: for every `X ∈ ℰ_n(D)`,
`closedCube n \ X ∈ ℰ_n(D)`. -/
theorem IsProjOpenCompact.compl {D : OMinimalStructure} {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsProjOpenCompact D X) :
    IsProjOpenCompact D (closedCube n \ X) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      by_cases hne : X.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hEq : closedCube 0 \ X = ∅ := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro _; rwa [Subsingleton.elim x x₀]
        rw [hEq]
        exact IsProjOpenCompact.empty D 0
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Set.sdiff_empty]
        exact IsProjOpenCompact.of_closedCube D 0
    | succ r =>
      obtain ⟨Z, hZ, hZ_fr, hZ_vol⟩ := hX.exists_frontier_subset_zero_volume
      obtain ⟨N, W, hW, hW_vol, hW_fin⟩ := hZ.exists_bad_closure_zero_volume hZ_vol
      -- Piece 1: `Z \ X ∈ ℰ_{r + 1}` via `H(r + 1, 0)`.
      have hP1 : IsProjOpenCompact D (Z \ X) := by
        let X0 : Set (Fin ((r + 1) + 0) → ℝ) := X
        have h0 := zero_volume_sdiff_aux (D := D) (d := r + 1) (fun k hk _ hY ↦ ih k hk hY)
          (a := r + 1) (b := 0) (Nat.add_zero _) hZ hZ_vol (X := X0) hX
        have hEq : {z : Fin ((r + 1) + 0) → ℝ |
            OMinimalStructure.splitLeft z ∈ Z ∧
            OMinimalStructure.splitRight z ∈ closedCube 0} \ X0 = Z \ X := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, X0]
          have hL : OMinimalStructure.splitLeft (p := r + 1) (n := 0) z = z := by
            ext i; rfl
          have hR : OMinimalStructure.splitRight (p := r + 1) (n := 0) z ∈ closedCube 0 := by
            rw [mem_closedCube]; intro i; exact Fin.elim0 i
          rw [hL]
          simp [hR]
        rwa [hEq] at h0
      -- Piece 2: `{z ∈ closedCube (r + 1) | Fin.init z ∈ W} \ X ∈ ℰ_{r + 1}` via `H(r, 1)`.
      let P2 : Set (Fin (r + 1) → ℝ) :=
        {z | OMinimalStructure.splitLeft (p := r) (n := 1) z ∈ W ∧
          OMinimalStructure.splitRight (p := r) (n := 1) z ∈ closedCube 1} \ X
      have hP2 : IsProjOpenCompact D P2 :=
        zero_volume_sdiff_aux (D := D) (d := r + 1) (fun k hk _ hY ↦ ih k hk hY)
          (a := r) (b := 1) rfl hW hW_vol hX
      -- Pieces 3 & 4: Bottom (`-1`) and top (`1`) faces
      -- `{z ∈ closedCube (r + 1) | z last = c} \ X`.
      have hFace : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 →
          IsProjOpenCompact D ({z : Fin (r + 1) → ℝ |
            z ∈ closedCube (r + 1) ∧ z (Fin.last r) = c} \ X) := fun c hc ↦ by
        let FaceC : Set (Fin (r + 1) → ℝ) :=
          {z | z ∈ closedCube (r + 1) ∧ z (Fin.last r) = c}
        have hFaceC : IsCompactLimit D FaceC :=
          IsCompactLimit.definable_closed
            ((isDefinable_closedCube D (r + 1)).inter
              (OMinimalStructure.IsDefinable.coord_eq_const D (Fin.last r) c))
            (fun _ h ↦ h.1)
            ((isClosed_closedCube (r + 1)).inter
              (isClosed_eq (continuous_apply _) continuous_const))
        let Xc : Set (Fin r → ℝ) := Fin.init '' (X ∩ FaceC)
        have hXc : IsProjOpenCompact D Xc :=
          (hX.inter (IsProjOpenCompact.of_isCompactLimit hFaceC)).proj_init
        have hCc : IsProjOpenCompact D (closedCube r \ Xc) := ih r (Nat.lt_succ_self r) hXc
        have hres : IsProjOpenCompact D ({z : Fin (r + 1) → ℝ |
            OMinimalStructure.splitLeft (p := r) (n := 1) z ∈ closedCube r \ Xc ∧
            OMinimalStructure.splitRight (p := r) (n := 1) z ∈ closedCube 1} ∩ FaceC) :=
          (hCc.prod_append (IsProjOpenCompact.of_closedCube D 1)).inter
            (IsProjOpenCompact.of_isCompactLimit hFaceC)
        have hEq : ({z : Fin (r + 1) → ℝ |
            OMinimalStructure.splitLeft (p := r) (n := 1) z ∈ closedCube r \ Xc ∧
            OMinimalStructure.splitRight (p := r) (n := 1) z ∈ closedCube 1} ∩ FaceC) =
            FaceC \ X := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, FaceC, Xc, Set.mem_image]
          have hinit_eq : OMinimalStructure.splitLeft (p := r) (n := 1) z = Fin.init z := by
            ext i; rfl
          constructor
          · rintro ⟨⟨⟨_, hnotXc⟩, _⟩, hzc, hzl⟩
            refine ⟨⟨hzc, hzl⟩, fun hzX ↦ hnotXc ⟨z, ⟨hzX, hzc, hzl⟩, hinit_eq.symm⟩⟩
          · rintro ⟨⟨hzc, hzl⟩, hnotX⟩
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hzc, hzl⟩
            · rw [mem_closedCube]; intro i
              exact (mem_closedCube.mp hzc) (Fin.castAdd 1 i)
            · rintro ⟨z', ⟨hz'X, _, hz'l⟩, hz'init⟩
              have hzz' : z' = z := by
                ext idx
                refine Fin.lastCases ?_ (fun a ↦ ?_) idx
                · rw [hz'l, hzl]
                · have ha := congrFun hz'init a
                  simp only [Fin.init, cc_splitLeft_apply] at ha
                  exact ha
              exact hnotX (hzz' ▸ hz'X)
            · rw [mem_closedCube]; intro a
              exact (mem_closedCube.mp hzc) (Fin.natAdd r a)
        rwa [hEq] at hres
      have hP3 := hFace (-1) (by norm_num)
      have hP4 := hFace 1 (by norm_num)
      -- Piece 5: Open interior intervals off `W` and `Z`, stratified by `k = |Z_x| ≤ N`.
      have hCW : IsProjOpenCompact D (closedCube r \ W) :=
        ih r (Nat.lt_succ_self r) (IsProjOpenCompact.of_isCompactLimit hW)
      let E : ℕ → Set (Fin r → ℝ) := fun k ↦
        {x | x ∈ closedCube r ∧ ∃ t : Fin k → ℝ, StrictMono t ∧ ∀ i, Fin.snoc x (t i) ∈ Z}
      have hE : ∀ k, IsProjOpenCompact D (E k) := fun k ↦ IsProjOpenCompact.at_least_card hZ k
      let Dk : ℕ → Set (Fin r → ℝ) := fun k ↦ (closedCube r \ W) ∩ E k ∩ (closedCube r \ E (k + 1))
      have hDk : ∀ k, IsProjOpenCompact D (Dk k) := fun k ↦
        (hCW.inter (hE k)).inter (ih r (Nat.lt_succ_self r) (hE (k + 1)))
      -- Helper open definable interval predicate on `Fin (p + k) → ℝ` given a `y`-coordinate index.
      have hIntOpenDef : ∀ (M : ℕ) (k : ℕ) (i : Fin (k + 1)) (yIdx : Fin M)
          (tIdx : Fin k → Fin M),
          D.IsDefinable {q : Fin M → ℝ | leftEnd (q ∘ tIdx) i < q yIdx ∧
            q yIdx < rightEnd (q ∘ tIdx) i} ∧
          IsOpen {q : Fin M → ℝ | leftEnd (q ∘ tIdx) i < q yIdx ∧
            q yIdx < rightEnd (q ∘ tIdx) i} := fun M k i yIdx tIdx ↦ by
        have hlo : D.IsDefinable {q : Fin M → ℝ | leftEnd (q ∘ tIdx) i < q yIdx} ∧
            IsOpen {q : Fin M → ℝ | leftEnd (q ∘ tIdx) i < q yIdx} := by
          by_cases h0 : i.val = 0
          · have hEq : {q : Fin M → ℝ | leftEnd (q ∘ tIdx) i < q yIdx} =
                {q | (-1 : ℝ) < q yIdx} := by ext q; simp [leftEnd, h0]
            rw [hEq]
            exact ⟨OMinimalStructure.IsDefinable.const_lt_coord D (-1) yIdx,
              isOpen_Ioi.preimage (continuous_apply yIdx)⟩
          · have hEq : {q : Fin M → ℝ | leftEnd (q ∘ tIdx) i < q yIdx} =
                {q | q (tIdx ⟨i.val - 1, by omega⟩) < q yIdx} := by ext q; simp [leftEnd, h0]
            rw [hEq]
            exact ⟨OMinimalStructure.IsDefinable.lt_coord D _ yIdx,
              isOpen_lt (continuous_apply _) (continuous_apply _)⟩
        have hhi : D.IsDefinable {q : Fin M → ℝ | q yIdx < rightEnd (q ∘ tIdx) i} ∧
            IsOpen {q : Fin M → ℝ | q yIdx < rightEnd (q ∘ tIdx) i} := by
          by_cases hk : i.val = k
          · have hEq : {q : Fin M → ℝ | q yIdx < rightEnd (q ∘ tIdx) i} =
                {q | q yIdx < (1 : ℝ)} := by ext q; simp [rightEnd, hk]
            rw [hEq]
            exact ⟨OMinimalStructure.IsDefinable.coord_lt_const D yIdx 1,
              isOpen_Iio.preimage (continuous_apply yIdx)⟩
          · have hEq : {q : Fin M → ℝ | q yIdx < rightEnd (q ∘ tIdx) i} =
                {q | q yIdx < q (tIdx ⟨i.val, by omega⟩)} := by ext q; simp [rightEnd, hk]
            rw [hEq]
            exact ⟨OMinimalStructure.IsDefinable.lt_coord D yIdx _,
              isOpen_lt (continuous_apply _) (continuous_apply _)⟩
        exact ⟨hlo.1.inter hhi.1, hlo.2.inter hhi.2⟩
      let Hit : (k : ℕ) → Fin (k + 1) → Set (Fin r → ℝ) := fun k i ↦
        {x | x ∈ Dk k ∧ ∃ (t : Fin k → ℝ) (y' : ℝ), StrictMono t ∧
          (∀ j, Fin.snoc x (t j) ∈ Z) ∧
          leftEnd t i < y' ∧ y' < rightEnd t i ∧ Fin.snoc x y' ∈ X}
      have hHit : ∀ (k : ℕ) (i : Fin (k + 1)), IsProjOpenCompact D (Hit k i) := fun k i ↦ by
        let M := r + (1 + k)
        let fD : Fin r → Fin M := fun a ↦ Fin.castAdd (1 + k) a
        have hfD : Function.Injective fD := fun a₁ a₂ h' ↦ by
          ext; simpa [fD] using congrArg Fin.val h'
        let fX : Fin (r + 1) → Fin M :=
          Fin.lastCases (Fin.natAdd r (Fin.castAdd k (0 : Fin 1))) (fun a ↦ Fin.castAdd (1 + k) a)
        have hfX : Function.Injective fX := fun a₁ a₂ ↦ by
          refine Fin.lastCases ?_ (fun x₁ ↦ ?_) a₁
          · refine Fin.lastCases (fun _ ↦ rfl) (fun x₂ h'' ↦ ?_) a₂
            exfalso; have hv := congrArg Fin.val h''; simp [fX] at hv; omega
          · refine Fin.lastCases (fun h'' ↦ ?_) (fun x₂ h'' ↦ ?_) a₂
            · exfalso; have hv := congrArg Fin.val h''; simp [fX] at hv; omega
            · have hv : x₁.val = x₂.val := by simpa [fX] using congrArg Fin.val h''
              exact congrArg Fin.castSucc (Fin.ext hv)
        let fZ : Fin k → Fin (r + 1) → Fin M := fun j ↦
          Fin.lastCases (Fin.natAdd r (Fin.natAdd 1 j)) (fun a ↦ Fin.castAdd (1 + k) a)
        have hfZ : ∀ j, Function.Injective (fZ j) := fun j a₁ a₂ ↦ by
          refine Fin.lastCases ?_ (fun x₁ ↦ ?_) a₁
          · refine Fin.lastCases (fun _ ↦ rfl) (fun x₂ h'' ↦ ?_) a₂
            exfalso; have hv := congrArg Fin.val h''; simp [fZ] at hv; omega
          · refine Fin.lastCases (fun h'' ↦ ?_) (fun x₂ h'' ↦ ?_) a₂
            · exfalso; have hv := congrArg Fin.val h''; simp [fZ] at hv; omega
            · have hv : x₁.val = x₂.val := by simpa [fZ] using congrArg Fin.val h''
              exact congrArg Fin.castSucc (Fin.ext hv)
        have hAllZ : IsCompactLimit D (closedCube M ∩
            ⋂ j ∈ (Finset.univ : Finset (Fin k)),
              {q : Fin M → ℝ | q ∈ closedCube M ∧ q ∘ fZ j ∈ Z}) :=
          IsCompactLimit.biInter_finset Finset.univ fun j _ ↦ hZ.preimage_inj (hfZ j)
        let tIdx : Fin k → Fin M := fun j ↦ Fin.natAdd r (Fin.natAdd 1 j)
        let yIdx : Fin M := Fin.natAdd r (Fin.castAdd k (0 : Fin 1))
        obtain ⟨hI_def, hI_open⟩ := hIntOpenDef M k i yIdx tIdx
        have hsm_def_open : D.IsDefinable {q : Fin M → ℝ | StrictMono (q ∘ tIdx)} ∧
            IsOpen {q : Fin M → ℝ | StrictMono (q ∘ tIdx)} := by
          cases k with
          | zero =>
            have hEq : {q : Fin M → ℝ | StrictMono (q ∘ tIdx)} = Set.univ := by
              ext q; simp [StrictMono]
            rw [hEq]; exact ⟨OMinimalStructure.IsDefinable.univ D M, isOpen_univ⟩
          | succ m =>
            have hEq : {q : Fin M → ℝ | StrictMono (q ∘ tIdx)} =
                ⋂ j : Fin m, {q : Fin M → ℝ | q (tIdx j.castSucc) < q (tIdx j.succ)} := by
              ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Fin.strictMono_iff_lt_succ,
                Function.comp_apply]
            rw [hEq]
            exact ⟨OMinimalStructure.IsDefinable.iInter_fin fun j ↦
                OMinimalStructure.IsDefinable.lt_coord D (tIdx j.castSucc) (tIdx j.succ),
              isOpen_iInter_of_finite fun j ↦
                isOpen_lt (continuous_apply _) (continuous_apply _)⟩
        let S_big : Set (Fin M → ℝ) :=
          (({q | q ∈ closedCube M ∧ q ∘ fD ∈ Dk k} ∩
            (closedCube M ∩
              ⋂ j ∈ (Finset.univ : Finset (Fin k)),
                {q | q ∈ closedCube M ∧ q ∘ fZ j ∈ Z}) ∩
            {q | q ∈ closedCube M ∧ q ∘ fX ∈ X}) ∩
          {q | StrictMono (q ∘ tIdx)}) ∩
          {q | leftEnd (q ∘ tIdx) i < q yIdx ∧ q yIdx < rightEnd (q ∘ tIdx) i}
        have hS_big : IsProjOpenCompact D S_big :=
          (((((hDk k).preimage_inj hfD).inter (IsProjOpenCompact.of_isCompactLimit hAllZ)).inter
            (hX.preimage_inj hfX)).inter_open_definable
            hsm_def_open.1 hsm_def_open.2).inter_open_definable
            hI_def hI_open
        have hproj := hS_big.proj_splitLeft
        have hEq : OMinimalStructure.splitLeft (p := r) (n := 1 + k) '' S_big = Hit k i := by
          ext x
          simp only [Set.mem_image, S_big, Hit, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
            forall_true_left, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨q, ⟨⟨⟨⟨⟨_, hqD⟩, _, hqZ⟩, _, hqX⟩, hqsm⟩, hqlo, hqhi⟩, rfl⟩
            have hfD_eq : q ∘ fD = OMinimalStructure.splitLeft (p := r) (n := 1 + k) q := by
              ext a; simp [fD, cc_splitLeft_apply]
            have hfX_eq : q ∘ fX =
                Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := 1 + k) q) (q yIdx) := by
              ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
              · simp [fX, yIdx]
              · simp [fX, cc_splitLeft_apply]
            have hfZ_eq : ∀ j, q ∘ fZ j =
                Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := 1 + k) q) ((q ∘ tIdx) j) :=
              fun j ↦ by
                ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
                · simp [fZ, tIdx]
                · simp [fZ, cc_splitLeft_apply]
            exact ⟨hfD_eq ▸ hqD, q ∘ tIdx, q yIdx, hqsm, fun j ↦ (hfZ_eq j) ▸ (hqZ j).2,
              hqlo, hqhi, hfX_eq ▸ hqX⟩
          · rintro ⟨hxD, t, y', htsm, htZ, hlo, hhi, hy'X⟩
            let q : Fin M → ℝ := Fin.append x (Fin.append (fun _ : Fin 1 ↦ y') t)
            have hqc : q ∈ closedCube M := by
              rw [mem_closedCube]; intro idx
              refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
              · simpa [q] using (mem_closedCube.mp ((hDk k).subset_closedCube hxD)) a
              · refine Fin.addCases (fun a0 ↦ ?_) (fun j ↦ ?_) b
                · have hyc := (mem_closedCube.mp (hX.subset_closedCube hy'X)) (Fin.last r)
                  simpa [q] using hyc
                · have hjc := (mem_closedCube.mp (hZ.subset_closedCube (htZ j))) (Fin.last r)
                  simpa [q] using hjc
            have hqt : q ∘ tIdx = t := by ext j; simp [q, tIdx]
            have hqy : q yIdx = y' := by simp [q, yIdx]
            have hfD_eq : q ∘ fD = x := by ext a; simp [q, fD]
            have hfX_eq : q ∘ fX = Fin.snoc x y' := by
              ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx <;> simp [q, fX]
            have hfZ_eq : ∀ j, q ∘ fZ j = Fin.snoc x (t j) := fun j ↦ by
              ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx <;> simp [q, fZ]
            refine ⟨q, ⟨⟨⟨⟨⟨hqc, hfD_eq.symm ▸ hxD⟩,
              hqc, fun j ↦ ⟨hqc, (hfZ_eq j).symm ▸ htZ j⟩⟩,
              hqc, hfX_eq.symm ▸ hy'X⟩, by change StrictMono (q ∘ tIdx); rwa [hqt]⟩,
              by change leftEnd (q ∘ tIdx) i < q yIdx ∧ q yIdx < rightEnd (q ∘ tIdx) i
                 rw [hqt, hqy]; exact ⟨hlo, hhi⟩⟩,
              OMinimalStructure.splitLeft_append _ _⟩
        rwa [hEq] at hproj
      let Miss : (k : ℕ) → Fin (k + 1) → Set (Fin r → ℝ) := fun k i ↦
        Dk k ∩ (closedCube r \ Hit k i)
      have hMiss : ∀ (k : ℕ) (i : Fin (k + 1)), IsProjOpenCompact D (Miss k i) := fun k i ↦
        (hDk k).inter (ih r (Nat.lt_succ_self r) (hHit k i))
      let Qki : (k : ℕ) → Fin (k + 1) → Set (Fin (r + 1) → ℝ) := fun k i ↦
        {z | Fin.init z ∈ Miss k i ∧ ∃ t : Fin k → ℝ, StrictMono t ∧
          (∀ j, Fin.snoc (Fin.init z) (t j) ∈ Z) ∧
          leftEnd t i < z (Fin.last r) ∧ z (Fin.last r) < rightEnd t i}
      have hQki : ∀ (k : ℕ) (i : Fin (k + 1)), IsProjOpenCompact D (Qki k i) := fun k i ↦ by
        let M := (r + 1) + k
        let fM : Fin r → Fin M := fun a ↦ Fin.castAdd k a.castSucc
        have hfM : Function.Injective fM := fun a₁ a₂ h' ↦ by
          ext; simpa [fM] using congrArg Fin.val h'
        let fZ : Fin k → Fin (r + 1) → Fin M := fun j ↦
          Fin.lastCases (Fin.natAdd (r + 1) j) (fun a ↦ Fin.castAdd k a.castSucc)
        have hfZ : ∀ j, Function.Injective (fZ j) := fun j a₁ a₂ ↦ by
          refine Fin.lastCases ?_ (fun x₁ ↦ ?_) a₁
          · refine Fin.lastCases (fun _ ↦ rfl) (fun x₂ h'' ↦ ?_) a₂
            exfalso; have hv := congrArg Fin.val h''; simp [fZ] at hv; omega
          · refine Fin.lastCases (fun h'' ↦ ?_) (fun x₂ h'' ↦ ?_) a₂
            · exfalso; have hv := congrArg Fin.val h''; simp [fZ] at hv; omega
            · have hv : x₁.val = x₂.val := by simpa [fZ] using congrArg Fin.val h''
              exact congrArg Fin.castSucc (Fin.ext hv)
        have hAllZ : IsCompactLimit D (closedCube M ∩
            ⋂ j ∈ (Finset.univ : Finset (Fin k)),
              {q : Fin M → ℝ | q ∈ closedCube M ∧ q ∘ fZ j ∈ Z}) :=
          IsCompactLimit.biInter_finset Finset.univ fun j _ ↦ hZ.preimage_inj (hfZ j)
        let tIdx : Fin k → Fin M := fun j ↦ Fin.natAdd (r + 1) j
        let yIdx : Fin M := Fin.castAdd k (Fin.last r)
        obtain ⟨hI_def, hI_open⟩ := hIntOpenDef M k i yIdx tIdx
        obtain ⟨hsm_def, hsm_open⟩ := isDefinable_and_isOpen_strictMono_right D (r + 1) k
        let S_big : Set (Fin M → ℝ) :=
          (({q | q ∈ closedCube M ∧ q ∘ fM ∈ Miss k i} ∩
            (closedCube M ∩
              ⋂ j ∈ (Finset.univ : Finset (Fin k)),
                {q | q ∈ closedCube M ∧ q ∘ fZ j ∈ Z})) ∩
          {q | StrictMono (OMinimalStructure.splitRight (p := r + 1) (n := k) q)}) ∩
          {q | leftEnd (q ∘ tIdx) i < q yIdx ∧ q yIdx < rightEnd (q ∘ tIdx) i}
        have hS_big : IsProjOpenCompact D S_big :=
          ((((hMiss k i).preimage_inj hfM).inter
            (IsProjOpenCompact.of_isCompactLimit hAllZ)).inter_open_definable
            hsm_def hsm_open).inter_open_definable hI_def hI_open
        have hproj := hS_big.proj_splitLeft
        have hEq : OMinimalStructure.splitLeft (p := r + 1) (n := k) '' S_big = Qki k i := by
          ext z
          simp only [Set.mem_image, S_big, Qki, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
            forall_true_left, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨q, ⟨⟨⟨⟨_, hqM⟩, _, hqZ⟩, hqsm⟩, hqlo, hqhi⟩, rfl⟩
            have hfM_eq : q ∘ fM =
                Fin.init (OMinimalStructure.splitLeft (p := r + 1) (n := k) q) := by
              ext a; simp [fM, cc_splitLeft_apply, Fin.init]
            have hfZ_eq : ∀ j, q ∘ fZ j =
                Fin.snoc (Fin.init (OMinimalStructure.splitLeft (p := r + 1) (n := k) q))
                  (OMinimalStructure.splitRight (p := r + 1) (n := k) q j) := fun j ↦ by
              ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx
              · simp [fZ, cc_splitRight_apply]
              · simp [fZ, cc_splitLeft_apply, Fin.init]
            have hqt : q ∘ tIdx = OMinimalStructure.splitRight (p := r + 1) (n := k) q := by
              ext j; simp [tIdx, cc_splitRight_apply]
            have hqy : q yIdx =
                OMinimalStructure.splitLeft (p := r + 1) (n := k) q (Fin.last r) := by
              simp [yIdx, cc_splitLeft_apply]
            rw [hqt, hqy] at hqlo hqhi
            exact ⟨hfM_eq ▸ hqM, OMinimalStructure.splitRight (p := r + 1) (n := k) q, hqsm,
              fun j ↦ (hfZ_eq j) ▸ (hqZ j).2, hqlo, hqhi⟩
          · rintro ⟨hzM, t, htsm, htZ, hlo, hhi⟩
            have ht_cube : ∀ j, t j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
              have h := (mem_closedCube.mp (hZ.subset_closedCube (htZ j))) (Fin.last r)
              simpa using h
            have hy_Ioo : z (Fin.last r) ∈ Set.Ioo (-1 : ℝ) 1 :=
              (interval_subset_Ioo_diff_range htsm ht_cube i ⟨hlo, hhi⟩).1
            let q : Fin M → ℝ := Fin.append z t
            have hqc : q ∈ closedCube M := by
              rw [mem_closedCube]; intro idx
              refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
              · refine Fin.lastCases ?_ (fun a' ↦ ?_) a
                · simpa [q] using Set.Ioo_subset_Icc_self hy_Ioo
                · simpa [q, Fin.init] using
                    (mem_closedCube.mp ((hMiss k i).subset_closedCube hzM)) a'
              · simpa [q] using ht_cube j
            have hfM_eq : q ∘ fM = Fin.init z := by ext a; simp [q, fM, Fin.init]
            have hfZ_eq : ∀ j, q ∘ fZ j = Fin.snoc (Fin.init z) (t j) := fun j ↦ by
              ext idx; refine Fin.lastCases ?_ (fun a ↦ ?_) idx <;> simp [q, fZ, Fin.init]
            have hqt : q ∘ tIdx = t := by ext j; simp [q, tIdx]
            have hqy : q yIdx = z (Fin.last r) := by simp [q, yIdx]
            refine ⟨q, ⟨⟨⟨⟨hqc, hfM_eq.symm ▸ hzM⟩,
              hqc, fun j ↦ ⟨hqc, (hfZ_eq j).symm ▸ htZ j⟩⟩, ?_⟩, ?_⟩,
              OMinimalStructure.splitLeft_append z t⟩
            · change StrictMono (OMinimalStructure.splitRight (p := r + 1) (n := k) q)
              simpa [q, OMinimalStructure.splitRight_append] using htsm
            · change leftEnd (q ∘ tIdx) i < q yIdx ∧ q yIdx < rightEnd (q ∘ tIdx) i
              rw [hqt, hqy]; exact ⟨hlo, hhi⟩
        rwa [hEq] at hproj
      let P5 : Set (Fin (r + 1) → ℝ) :=
        ⋃ k ∈ (Finset.univ : Finset (Fin (N + 1))), ⋃ i ∈ (Finset.univ : Finset (Fin (k.val + 1))),
          Qki k.val i
      have hP5 : IsProjOpenCompact D P5 :=
        IsProjOpenCompact.biUnion_finset Finset.univ fun k _ ↦
          IsProjOpenCompact.biUnion_finset Finset.univ fun i _ ↦ hQki k.val i
      -- Combine all 5 pieces: `closedCube (r + 1) \ X = P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5`!
      have hAll : closedCube (r + 1) \ X =
          (((Z \ X) ∪ P2) ∪
            ({z : Fin (r + 1) → ℝ | z ∈ closedCube (r + 1) ∧ z (Fin.last r) = -1} \ X)) ∪
            ({z : Fin (r + 1) → ℝ | z ∈ closedCube (r + 1) ∧ z (Fin.last r) = 1} \ X) ∪ P5 := by
        ext z
        let x : Fin r → ℝ := Fin.init z
        let y : ℝ := z (Fin.last r)
        have hz_snoc : Fin.snoc x y = z := Fin.snoc_init_self z
        have hinit_eq : OMinimalStructure.splitLeft (p := r) (n := 1) z = x := by ext i; rfl
        constructor
        · rintro ⟨hzc, hzX⟩
          by_cases hzZ : z ∈ Z
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hzZ, hzX⟩)))
          · by_cases hxW : x ∈ W
            · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨?_, ?_⟩, hzX⟩)))
              · rwa [hinit_eq]
              · rw [mem_closedCube]; intro a; exact (mem_closedCube.mp hzc) (Fin.natAdd r a)
            · by_cases hy1 : y = -1
              · exact Or.inl (Or.inl (Or.inr ⟨⟨hzc, hy1⟩, hzX⟩))
              · by_cases hy2 : y = 1
                · exact Or.inl (Or.inr ⟨⟨hzc, hy2⟩, hzX⟩)
                · right
                  have hx_cube : x ∈ closedCube r := by
                    rw [mem_closedCube]; intro a; exact (mem_closedCube.mp hzc) a.castSucc
                  have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := (mem_closedCube.mp hzc) (Fin.last r)
                  have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 :=
                    ⟨lt_of_le_of_ne hy_Icc.1 (Ne.symm hy1), lt_of_le_of_ne hy_Icc.2 hy2⟩
                  have hfin_le :=
                    finite_and_ncard_le_of_not_exists_strictMono
                      (S := {s : ℝ | Fin.snoc x s ∈ Z}) (hW_fin x ⟨hx_cube, hxW⟩)
                  let k := Set.ncard {s : ℝ | Fin.snoc x s ∈ Z}
                  obtain ⟨t, ht_sm, ht_rng⟩ := exists_strictMono_range_eq_of_finite hfin_le.1
                  have ht_Z : ∀ j, Fin.snoc x (t j) ∈ Z := fun j ↦ by
                    have h : t j ∈ {s : ℝ | Fin.snoc x s ∈ Z} := ht_rng ▸ Set.mem_range_self j
                    exact h
                  have hy_not : y ∉ Set.range t := by
                    rw [ht_rng]; intro h; change Fin.snoc x y ∈ Z at h; exact hzZ (hz_snoc ▸ h)
                  obtain ⟨i, hlo, hhi⟩ := exists_interval_mem_of_not_mem_range hy_Ioo hy_not
                  have hxDk : x ∈ Dk k := by
                    refine ⟨⟨⟨hx_cube, hxW⟩, hx_cube, t, ht_sm, ht_Z⟩, hx_cube, ?_⟩
                    rintro ⟨_, t', ht'_sm, ht'_Z⟩
                    have hcard_le : (Finset.univ.image t').card ≤ hfin_le.1.toFinset.card :=
                      Finset.card_le_card fun s hs ↦ by
                        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
                        exact hfin_le.1.mem_toFinset.mpr (ht'_Z j)
                    rw [Finset.card_image_of_injective _ ht'_sm.injective, Finset.card_univ,
                      Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hfin_le.1] at hcard_le
                    omega
                  have hx_notHit : x ∉ Hit k i := by
                    rintro ⟨_, t', y', ht'_sm, ht'_Z, hlo', hhi', hy'X⟩
                    have hrng' : Set.range t' = {s : ℝ | Fin.snoc x s ∈ Z} := by
                      have hcard_eq : (Finset.univ.image t').card = hfin_le.1.toFinset.card := by
                        rw [Finset.card_image_of_injective _ ht'_sm.injective, Finset.card_univ,
                          Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hfin_le.1]
                      have hfeq : Finset.univ.image t' = hfin_le.1.toFinset :=
                        Finset.eq_of_subset_of_card_le
                          (fun s hs ↦ by
                            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
                            exact hfin_le.1.mem_toFinset.mpr (ht'_Z j))
                          hcard_eq.ge
                      ext s; rw [← hfin_le.1.mem_toFinset, ← hfeq]; simp
                    have ht_eq : t' = t :=
                      strictMono_eq_of_range_eq ht'_sm ht_sm (hrng'.trans ht_rng.symm)
                    rw [ht_eq] at hlo' hhi'
                    have ht_cube : ∀ j, t j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
                      have hj := (mem_closedCube.mp (hZ.subset_closedCube (ht_Z j))) (Fin.last r)
                      simpa using hj
                    have hdisj : Disjoint (Set.Ioo (leftEnd t i) (rightEnd t i))
                        {s : ℝ | Fin.snoc x s ∈ Z} :=
                      Set.disjoint_left.mpr fun s hs hZmem ↦
                        (interval_subset_Ioo_diff_range ht_sm ht_cube i hs).2
                          (ht_rng.symm ▸ hZmem)
                    rcases interval_dichotomy_of_frontier_disjoint hZ_fr hdisj with hall | hnone
                    · exact hzX (hz_snoc ▸ hall y ⟨hlo, hhi⟩)
                    · exact hnone y' ⟨hlo', hhi'⟩ hy'X
                  simp only [P5, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Qki,
                    Set.mem_ofPred_eq]
                  exact ⟨⟨k, Nat.lt_succ_of_le hfin_le.2⟩, i, ⟨hxDk, hx_cube, hx_notHit⟩,
                    t, ht_sm, ht_Z, hlo, hhi⟩
        · rintro ((((⟨hzZ, hzX⟩ | ⟨⟨hzW, hzR⟩, hzX⟩) | ⟨⟨hzc, _⟩, hzX⟩) | ⟨⟨hzc, _⟩, hzX⟩) | hz5)
          · exact ⟨hZ.subset_closedCube hzZ, hzX⟩
          · refine ⟨?_, hzX⟩
            rw [mem_closedCube]; intro idx
            refine Fin.lastCases ?_ (fun a ↦ ?_) idx
            · have hlast : Fin.last r = Fin.natAdd r (0 : Fin 1) := by ext; simp
              rw [hlast]
              exact (mem_closedCube.mp hzR) (0 : Fin 1)
            · exact (mem_closedCube.mp (hW.subset_closedCube hzW)) a
          · exact ⟨hzc, hzX⟩
          · exact ⟨hzc, hzX⟩
          · simp only [P5, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Qki,
              Set.mem_ofPred_eq] at hz5
            obtain ⟨⟨k, _⟩, i, ⟨hxDk, _, hx_notHit⟩, t, ht_sm, htZ, hlo, hhi⟩ := hz5
            have ht_cube : ∀ j, t j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
              have hj := (mem_closedCube.mp (hZ.subset_closedCube (htZ j))) (Fin.last r)
              simpa using hj
            have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 :=
              (interval_subset_Ioo_diff_range ht_sm ht_cube i ⟨hlo, hhi⟩).1
            refine ⟨?_, fun hzX ↦ hx_notHit ⟨hxDk, t, y, ht_sm, htZ, hlo, hhi, hz_snoc.symm ▸ hzX⟩⟩
            rw [mem_closedCube]; intro idx
            refine Fin.lastCases ?_ (fun a ↦ ?_) idx
            · exact Set.Ioo_subset_Icc_self hy_Ioo
            · exact (mem_closedCube.mp ((hDk k).subset_closedCube hxDk)) a
      rw [hAll]
      exact (((hP1.union hP2).union hP3).union hP4).union hP5

end Real

module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyConeMeasure

/-!
# Kerckhoff–Veech Supermartingale Balancing and Rauzy–Veech Recurrence

This file proves the **Kerckhoff–Veech Inductive Balancing Lemma** and **Almost-Everywhere
Infinitely Often Return to Every Cylinder** (`ae_infinitely_often_rvCylinder` and its Lebesgue
equivalent `ae_infinitely_often_rvCylinder_volume`) using a pure elementary supermartingale on
finite Rauzy–Veech trees combined with deterministic contraction from `RauzyConeMeasure`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Dynamics

section SupermartingaleRecurrence

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma exists_snoc_of_ne_nil {α : Type*} {l : List α} (hne : l ≠ []) :
    ∃ (u : List α) (a : α), l = u ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton u a _ => exact ⟨u, a, rfl⟩

/-- A shortest path from `π` to a permutation having at least one right-end label outside a
proper subset `B` has length bounded by
`Fintype.card ((𝒜 ≃ Fin |𝒜|) × (𝒜 ≃ Fin |𝒜|))`. -/
private lemma exists_escape_path_from_subset [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {B : Finset 𝒜} (hBc : Bᶜ.Nonempty) :
    ∃ η : List Bool,
      η.length ≤
        Fintype.card ((𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜))) ∧
      (topRightLabel (fvPathPerm η π) ∉ B ∨ botRightLabel (fvPathPerm η π) ∉ B) ∧
      ∀ j < η.length,
        topRightLabel (fvPathPerm (η.take j) π) ∈ B ∧
        botRightLabel (fvPathPerm (η.take j) π) ∈ B := by
  classical
  obtain ⟨α₀, hα₀⟩ := hBc
  have hα₀' : α₀ ∉ B := Finset.mem_compl.mp hα₀
  have hex : ∃ n : ℕ, ∃ w : List Bool, w.length = n ∧
      (topRightLabel (fvPathPerm w π) ∉ B ∨ botRightLabel (fvPathPerm w π) ∉ B) := by
    obtain ⟨w, hw⟩ := exists_rvPath_rightEnd hπ hm α₀
    refine ⟨w.length, w, rfl, ?_⟩
    rcases hw with h | h
    · exact Or.inl (h ▸ hα₀')
    · exact Or.inr (h ▸ hα₀')
  obtain ⟨η, hη_len, hη_out⟩ := Nat.find_spec hex
  have hmin : ∀ j < η.length,
      topRightLabel (fvPathPerm (η.take j) π) ∈ B ∧
      botRightLabel (fvPathPerm (η.take j) π) ∈ B := by
    intro j hj
    by_contra hnot
    rw [not_and_or] at hnot
    exact Nat.find_min hex (hη_len ▸ hj) ⟨η.take j, List.length_take_of_le hj.le, hnot⟩
  have hlen_le : η.length ≤
      Fintype.card ((𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜))) := by
    by_contra hgt
    push Not at hgt
    let f : Fin (η.length + 1) →
        (𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜)) :=
      fun i ↦ ((fvPathPerm (η.take i) π).top, (fvPathPerm (η.take i) π).bot)
    have hcard :
        Fintype.card ((𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜))) <
        Fintype.card (Fin (η.length + 1)) := by rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm hfeq.symm (by omega)
    have hperm_eq : fvPathPerm (η.take i) π = fvPathPerm (η.take j) π := by
      have h1 := congrArg Prod.fst hfeq
      have h2 := congrArg Prod.snd hfeq
      ext α
      · exact congrArg Fin.val (congrFun (congrArg DFunLike.coe h1) α)
      · exact congrArg Fin.val (congrFun (congrArg DFunLike.coe h2) α)
    let η' := η.take i ++ η.drop j
    have hη'_len : η'.length < η.length := by
      simp only [η', List.length_append, List.length_take, List.length_drop]
      have := j.isLt; omega
    have hη'_perm : fvPathPerm η' π = fvPathPerm η π := by
      rw [fvPathPerm_append, hperm_eq, ← fvPathPerm_append, List.take_append_drop]
    exact Nat.find_min hex (hη_len ▸ hη'_len) ⟨η', rfl, by rwa [hη'_perm]⟩
  exact ⟨η, hlen_le, hη_out, hmin⟩

/-- **Single-Step Supermartingale Balancing**: starting from `γ₁` where `B ⊂ 𝒜` satisfies
`M ≤ q(β) ≤ K * M` (`β ∈ B`), `q(α) < M / 2` (`α ∉ B`), and a right-end label lies
outside `B`, there is a finite prefix-free family `G` of extensions of `γ₁` with total weight
`≥ (1 / 4) * rvCylWeight π γ₁` such that every `w ∈ G` promotes some `α ∉ B` into
`[M / 2, (2 * |𝒜| * K + 1) * M]` while keeping every `β ∈ B` in `[M, 2 * |𝒜| * K * M]`. -/
private lemma exists_good_stopping_family [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    (γ₁ : List Bool) (B : Finset 𝒜) {M K : ℝ} (hM : 0 < M) (hK : 1 ≤ K)
    (hB_lo : ∀ β ∈ B, M ≤ (fvColSum π γ₁ β : ℝ))
    (hB_hi : ∀ β ∈ B, (fvColSum π γ₁ β : ℝ) ≤ K * M)
    (hBc_hi : ∀ α ∉ B, (fvColSum π γ₁ α : ℝ) < M / 2)
    (hright : topRightLabel (fvPathPerm γ₁ π) ∉ B ∨
      botRightLabel (fvPathPerm γ₁ π) ∉ B) :
    ∃ G : Finset (List Bool),
      (∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → ¬ w₁ <+: w₂) ∧
      (1 / 4 : ℝ) * rvCylWeight π γ₁ ≤ ∑ w ∈ G, rvCylWeight π (γ₁ ++ w) ∧
      ∀ w ∈ G, ∃ α ∉ B,
        (∀ β ∈ insert α B, M / 2 ≤ (fvColSum π (γ₁ ++ w) β : ℝ)) ∧
        (∀ δ : 𝒜, (fvColSum π (γ₁ ++ w) δ : ℝ) ≤
          (2 * (Fintype.card 𝒜 : ℝ) * K + 1) * M) := by
  classical
  let d : ℝ := (Fintype.card 𝒜 : ℝ)
  have hd_ge : (1 : ℝ) ≤ d := by
    dsimp only [d]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := 𝒜))
  have hd_pos : (0 : ℝ) < d := by linarith
  let T : ℝ := 2 * d * K * M
  have hT_pos : 0 < T := by positivity
  let Sval : List Bool → ℝ := fun w ↦ ∑ β ∈ B, (fvColSum π (γ₁ ++ w) β : ℝ)
  let IsGood : List Bool → Prop := fun w ↦
    ∃ α ∉ B, M / 2 ≤ (fvColSum π (γ₁ ++ w) α : ℝ)
  let IsBad : List Bool → Prop := fun w ↦ ¬ IsGood w ∧ T ≤ Sval w
  let IsStop : List Bool → Prop := fun w ↦ IsGood w ∨ IsBad w
  let ActiveP : List Bool → Prop := fun w ↦ ∀ k ≤ w.length, ¬ IsStop (w.take k)
  let FirstStop : List Bool → Prop := fun w ↦
    IsStop w ∧ ∀ k < w.length, ¬ IsStop (w.take k)
  have hnil_not_good : ¬ IsGood [] := by
    rintro ⟨α, hα, hge⟩; simp only [List.append_nil] at hge; linarith [hBc_hi α hα]
  have hS0_le : Sval [] ≤ d * K * M := by
    simp only [Sval, List.append_nil]
    calc ∑ β ∈ B, (fvColSum π γ₁ β : ℝ)
        ≤ ∑ _β ∈ B, (K * M) := Finset.sum_le_sum fun β hβ ↦ hB_hi β hβ
      _ = (B.card : ℝ) * (K * M) := by simp
      _ ≤ d * (K * M) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_univ B)) (by positivity)
      _ = d * K * M := by ring
  have hnil_not_stop : ¬ IsStop [] := by
    rintro (hg | ⟨_, hb⟩)
    · exact hnil_not_good hg
    · have : d * K * M < T := by dsimp only [T]; nlinarith
      linarith
  -- Key invariant: every active word keeps at least one right-end label outside `B`.
  have hactive_inv : ∀ w : List Bool, ActiveP w →
      topRightLabel (fvPathPerm (γ₁ ++ w) π) ∉ B ∨
      botRightLabel (fvPathPerm (γ₁ ++ w) π) ∉ B := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro _; simpa using hright
    | append_singleton w t ih =>
      intro hact
      have hact_w : ActiveP w := fun k hk ↦ by
        have h := hact k (by simp; omega)
        rwa [List.take_append_of_le_length hk] at h
      have hnot_stop : ¬ IsStop (w ++ [t]) := by
        have h := hact (w ++ [t]).length le_rfl
        rwa [List.take_length] at h
      have hprev := ih hact_w
      set π' := fvPathPerm (γ₁ ++ w) π
      set u := fvStepWinner t π'
      set v := fvStepLoser t π'
      have hu_right : u = topRightLabel (fvPathPerm (γ₁ ++ (w ++ [t])) π) ∨
          u = botRightLabel (fvPathPerm (γ₁ ++ (w ++ [t])) π) := by
        rw [← List.append_assoc, fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil]
        cases t
        · left; simp [u, π', fvStepPerm_false, topRightLabel_def]
        · right; simp [u, π', fvStepPerm_true, botRightLabel_def]
      have hu_notB : u ∉ B := by
        intro huB
        have hv_notB : v ∉ B := by
          cases t
          · rcases hprev with h | h
            · exact (h huB).elim
            · exact h
          · rcases hprev with h | h
            · exact h
            · exact (h huB).elim
        apply hnot_stop
        left
        refine ⟨v, hv_notB, ?_⟩
        rw [← List.append_assoc, rvColSum_append_step hπ hm (γ₁ ++ w) t v]
        dsimp only [v, π']
        simp only [↓reduceIte, Nat.cast_add]
        have hu_ge : M ≤ (fvColSum π (γ₁ ++ w) u : ℝ) :=
          le_trans (hB_lo u huB) (Nat.cast_le.mpr (rvColSum_le_append hπ hm γ₁ w u))
        have hv_nonneg : (0 : ℝ) ≤ (fvColSum π (γ₁ ++ w) v : ℝ) := Nat.cast_nonneg _
        linarith
      rcases hu_right with h | h
      · exact Or.inl (h ▸ hu_notB)
      · exact Or.inr (h ▸ hu_notB)
  -- Active/Good/Bad finite sets at horizon `N`.
  let Act : ℕ → Finset (List Bool) := fun N ↦ (boolWords N).filter ActiveP
  let Good : ℕ → Finset (List Bool) := fun N ↦
    ((Finset.range (N + 1)).biUnion boolWords).filter fun w ↦ FirstStop w ∧ IsGood w
  let Bad : ℕ → Finset (List Bool) := fun N ↦
    ((Finset.range (N + 1)).biUnion boolWords).filter fun w ↦ FirstStop w ∧ IsBad w
  have htake_snoc : ∀ (w : List Bool) (t : Bool) (k : ℕ),
      k ≤ w.length → (w ++ [t]).take k = w.take k := fun w t k hk ↦
    List.take_append_of_le_length hk
  have hAct_snoc : ∀ w t, ActiveP (w ++ [t]) ↔ ActiveP w ∧ ¬ IsStop (w ++ [t]) := by
    intro w t; constructor
    · intro h
      have hlast : ¬ IsStop (w ++ [t]) := by
        have h1 := h (w ++ [t]).length le_rfl
        rwa [List.take_length] at h1
      refine ⟨fun k hk ↦ ?_, hlast⟩
      have h1 := h k (by simp; omega); rwa [htake_snoc w t k hk] at h1
    · rintro ⟨hw, hns⟩ k hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · have ht : (w ++ [t]).take (w.length + 1) = w ++ [t] := by
          have hl : (w ++ [t]).length = w.length + 1 := by simp
          rw [← hl, List.take_length]
        rwa [ht]
      · rw [htake_snoc w t k (Nat.le_of_lt_succ hlt)]; exact hw k (Nat.le_of_lt_succ hlt)
  have hFS_snoc : ∀ w t, FirstStop (w ++ [t]) ↔ ActiveP w ∧ IsStop (w ++ [t]) := by
    intro w t; constructor
    · rintro ⟨hs, hprev⟩
      refine ⟨fun k hk ↦ ?_, hs⟩
      have h1 := hprev k (by simp; omega); rwa [htake_snoc w t k hk] at h1
    · rintro ⟨hw, hs⟩
      refine ⟨hs, fun k hk ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hk
      rw [htake_snoc w t k (Nat.le_of_lt_succ hk)]; exact hw k (Nat.le_of_lt_succ hk)
  -- Sum decompositions from `N` to `N + 1`.
  have hsum_step : ∀ (f : List Bool → ℝ) (N : ℕ),
      ∑ w ∈ Act (N + 1), f w =
        ∑ w ∈ Act N, ((if ¬ IsStop (w ++ [false]) then f (w ++ [false]) else 0) +
          (if ¬ IsStop (w ++ [true]) then f (w ++ [true]) else 0)) := by
    intro f N
    dsimp only [Act]
    rw [Finset.sum_filter, sum_boolWords_succ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw_iff : ∀ u : List Bool, (∀ k ≤ u.length, ¬ IsStop (u.take k)) ↔ ActiveP u :=
      fun _ ↦ Iff.rfl
    simp_rw [hw_iff, hAct_snoc]
    by_cases hw : ActiveP w <;>
      simp only [hw, true_and, false_and, ↓reduceIte, add_zero]
  have hsum_Stop_step : ∀ (P : List Bool → Prop) [DecidablePred P],
      (∀ w, P w → IsStop w) →
      ∀ (f : List Bool → ℝ) (N : ℕ),
        ∑ w ∈ ((Finset.range (N + 2)).biUnion boolWords).filter (fun w ↦ FirstStop w ∧ P w), f w =
          ∑ w ∈ ((Finset.range (N + 1)).biUnion boolWords).filter (fun w ↦ FirstStop w ∧ P w),
            f w +
          ∑ w ∈ Act N, ((if P (w ++ [false]) then f (w ++ [false]) else 0) +
            (if P (w ++ [true]) then f (w ++ [true]) else 0)) := by
    intro P _ hP f N
    let S : ℕ → Finset (List Bool) := fun k ↦
      ((Finset.range (k + 1)).biUnion boolWords).filter fun w ↦ FirstStop w ∧ P w
    have hsplit : S (N + 1) = S N ∪ ((boolWords (N + 1)).filter fun w ↦ FirstStop w ∧ P w) := by
      ext w
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_range, mem_boolWords]
      constructor
      · rintro ⟨⟨k, hk, hlen⟩, hfs, hp⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
        · exact Or.inr ⟨hlen, hfs, hp⟩
        · exact Or.inl ⟨⟨k, hlt, hlen⟩, hfs, hp⟩
      · rintro (⟨⟨k, hk, hlen⟩, hfs, hp⟩ | ⟨hlen, hfs, hp⟩)
        · exact ⟨⟨k, Nat.lt_succ_of_lt hk, hlen⟩, hfs, hp⟩
        · exact ⟨⟨N + 1, Nat.lt_succ_self _, hlen⟩, hfs, hp⟩
    have hdisj : Disjoint (S N) ((boolWords (N + 1)).filter fun w ↦ FirstStop w ∧ P w) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
        mem_boolWords] at h1 h2
      obtain ⟨⟨k, hk, hlen⟩, _⟩ := h1
      omega
    change ∑ w ∈ S (N + 1), f w = ∑ w ∈ S N, f w + _
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    dsimp only [Act]
    rw [Finset.sum_filter, sum_boolWords_succ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [hFS_snoc]
    have h1 : ∀ t, ((ActiveP w ∧ IsStop (w ++ [t])) ∧ P (w ++ [t])) ↔
        ActiveP w ∧ P (w ++ [t]) :=
      fun t ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hP _ h.2⟩, h.2⟩⟩
    have hw_iff : (∀ k ≤ w.length, ¬ IsStop (w.take k)) ↔ ActiveP w := Iff.rfl
    simp_rw [h1, hw_iff]
    by_cases hw : ActiveP w <;>
      simp only [hw, true_and, false_and, ↓reduceIte, add_zero]
  have hsum_Good_step : ∀ (f : List Bool → ℝ) (N : ℕ),
      ∑ w ∈ Good (N + 1), f w = ∑ w ∈ Good N, f w +
        ∑ w ∈ Act N, ((if IsGood (w ++ [false]) then f (w ++ [false]) else 0) +
          (if IsGood (w ++ [true]) then f (w ++ [true]) else 0)) :=
    hsum_Stop_step IsGood (fun _ h ↦ Or.inl h)
  have hsum_Bad_step : ∀ (f : List Bool → ℝ) (N : ℕ),
      ∑ w ∈ Bad (N + 1), f w = ∑ w ∈ Bad N, f w +
        ∑ w ∈ Act N, ((if IsBad (w ++ [false]) then f (w ++ [false]) else 0) +
          (if IsBad (w ++ [true]) then f (w ++ [true]) else 0)) :=
    hsum_Stop_step IsBad (fun _ h ↦ Or.inr h)
  -- Partition of total weight `μ(γ₁) = Act(N) + Good(N) + Bad(N)`.
  have hpart : ∀ N,
      (∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w)) +
      (∑ w ∈ Good N, rvCylWeight π (γ₁ ++ w)) +
      (∑ w ∈ Bad N, rvCylWeight π (γ₁ ++ w)) = rvCylWeight π γ₁ := by
    intro N
    induction N with
    | zero =>
      have hA0 : Act 0 = {[]} := by
        ext w
        simp only [Act, Finset.mem_filter, mem_boolWords, List.length_eq_zero_iff,
          Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro rfl; exact ⟨rfl, fun _ _ ↦ by simp only [List.take_nil]; exact hnil_not_stop⟩
      have hG0 : Good 0 = ∅ := by
        ext w; simp only [Good, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨k, hk, hw⟩ hfs
        have hk0 : k = 0 := by omega
        subst hk0; rw [mem_boolWords] at hw
        have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
        subst hnil; exact (hnil_not_stop hfs.1).elim
      have hB0 : Bad 0 = ∅ := by
        ext w; simp only [Bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨k, hk, hw⟩ hfs
        have hk0 : k = 0 := by omega
        subst hk0; rw [mem_boolWords] at hw
        have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
        subst hnil; exact (hnil_not_stop hfs.1).elim
      rw [hA0, hG0, hB0]; simp
    | succ N ih =>
      rw [hsum_step _ N, hsum_Good_step _ N, hsum_Bad_step _ N]
      have hcomb : ∀ w : List Bool,
          ((if ¬ IsStop (w ++ [false]) then rvCylWeight π (γ₁ ++ (w ++ [false])) else 0) +
            (if ¬ IsStop (w ++ [true]) then rvCylWeight π (γ₁ ++ (w ++ [true])) else 0)) +
          ((if IsGood (w ++ [false]) then rvCylWeight π (γ₁ ++ (w ++ [false])) else 0) +
            (if IsGood (w ++ [true]) then rvCylWeight π (γ₁ ++ (w ++ [true])) else 0)) +
          ((if IsBad (w ++ [false]) then rvCylWeight π (γ₁ ++ (w ++ [false])) else 0) +
            (if IsBad (w ++ [true]) then rvCylWeight π (γ₁ ++ (w ++ [true])) else 0)) =
          rvCylWeight π (γ₁ ++ w) := by
        intro w
        have hbranch : ∀ t,
            (if ¬ IsStop (w ++ [t]) then rvCylWeight π (γ₁ ++ (w ++ [t])) else 0) +
            (if IsGood (w ++ [t]) then rvCylWeight π (γ₁ ++ (w ++ [t])) else 0) +
            (if IsBad (w ++ [t]) then rvCylWeight π (γ₁ ++ (w ++ [t])) else 0) =
            rvCylWeight π (γ₁ ++ (w ++ [t])) := by
          intro t
          by_cases hg : IsGood (w ++ [t])
          · have hs : IsStop (w ++ [t]) := Or.inl hg
            have hb : ¬ IsBad (w ++ [t]) := fun h ↦ h.1 hg
            simp [hg, hs, hb]
          · by_cases hb : IsBad (w ++ [t])
            · have hs : IsStop (w ++ [t]) := Or.inr hb
              simp [hg, hs, hb]
            · have hs : ¬ IsStop (w ++ [t]) := by rintro (h | h) <;> contradiction
              simp [hg, hs, hb]
        have hf := hbranch false
        have ht := hbranch true
        have hsp := rvCylWeight_split hπ hm (γ₁ ++ w)
        simp only [← List.append_assoc] at hf ht ⊢
        linarith
      have hsum_eq :
          (∑ w ∈ Act N,
            ((if ¬ IsStop (w ++ [false]) then rvCylWeight π (γ₁ ++ (w ++ [false])) else 0) +
             (if ¬ IsStop (w ++ [true]) then rvCylWeight π (γ₁ ++ (w ++ [true])) else 0))) +
          (∑ w ∈ Act N,
            ((if IsGood (w ++ [false]) then rvCylWeight π (γ₁ ++ (w ++ [false])) else 0) +
             (if IsGood (w ++ [true]) then rvCylWeight π (γ₁ ++ (w ++ [true])) else 0))) +
          (∑ w ∈ Act N,
            ((if IsBad (w ++ [false]) then rvCylWeight π (γ₁ ++ (w ++ [false])) else 0) +
             (if IsBad (w ++ [true]) then rvCylWeight π (γ₁ ++ (w ++ [true])) else 0))) =
          ∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ hcomb w
      linarith
  -- Finite-horizon supermartingale `E(N) = ∑_{Act N} μ S + ∑_{Bad N} μ S`.
  let E : ℕ → ℝ := fun N ↦
    (∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w) * Sval w) +
    (∑ w ∈ Bad N, rvCylWeight π (γ₁ ++ w) * Sval w)
  have hE_anti : ∀ N, E (N + 1) ≤ E N := by
    intro N
    dsimp only [E]
    rw [hsum_step _ N, hsum_Bad_step _ N]
    suffices hle :
        (∑ w ∈ Act N,
          ((if ¬ IsStop (w ++ [false]) then
              rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval (w ++ [false]) else 0) +
           (if ¬ IsStop (w ++ [true]) then
              rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval (w ++ [true]) else 0))) +
        (∑ w ∈ Act N,
          ((if IsBad (w ++ [false]) then
              rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval (w ++ [false]) else 0) +
           (if IsBad (w ++ [true]) then
              rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval (w ++ [true]) else 0))) ≤
        ∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w) * Sval w by linarith
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hact_w : ActiveP w := (Finset.mem_filter.mp hw).2
    have hterm : ∀ t,
        (if ¬ IsStop (w ++ [t]) then
            rvCylWeight π (γ₁ ++ (w ++ [t])) * Sval (w ++ [t]) else 0) +
        (if IsBad (w ++ [t]) then
            rvCylWeight π (γ₁ ++ (w ++ [t])) * Sval (w ++ [t]) else 0) =
        if ¬ IsGood (w ++ [t]) then
            rvCylWeight π (γ₁ ++ (w ++ [t])) * Sval (w ++ [t]) else 0 := by
      intro t
      by_cases hg : IsGood (w ++ [t])
      · have hs : IsStop (w ++ [t]) := Or.inl hg
        have hb : ¬ IsBad (w ++ [t]) := fun h ↦ h.1 hg
        simp [hg, hs, hb]
      · by_cases hb : IsBad (w ++ [t])
        · have hs : IsStop (w ++ [t]) := Or.inr hb
          simp [hg, hs, hb]
        · have hs : ¬ IsStop (w ++ [t]) := by rintro (h | h) <;> contradiction
          simp [hg, hs, hb]
    have hrearr :
        ((if ¬ IsStop (w ++ [false]) then
            rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval (w ++ [false]) else 0) +
         (if ¬ IsStop (w ++ [true]) then
            rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval (w ++ [true]) else 0)) +
        ((if IsBad (w ++ [false]) then
            rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval (w ++ [false]) else 0) +
         (if IsBad (w ++ [true]) then
            rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval (w ++ [true]) else 0)) =
        (if ¬ IsGood (w ++ [false]) then
            rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval (w ++ [false]) else 0) +
        (if ¬ IsGood (w ++ [true]) then
            rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval (w ++ [true]) else 0) := by
      linarith [hterm false, hterm true]
    rw [hrearr]
    set π' := fvPathPerm (γ₁ ++ w) π
    set a := topRightLabel π'
    set b := botRightLabel π'
    set qa := (fvColSum π (γ₁ ++ w) a : ℝ)
    set qb := (fvColSum π (γ₁ ++ w) b : ℝ)
    have hqa_pos : 0 < qa := Nat.cast_pos.mpr (rvColSum_pos hπ hm _ _)
    have hqb_pos : 0 < qb := Nat.cast_pos.mpr (rvColSum_pos hπ hm _ _)
    have hS_nonneg : 0 ≤ Sval w := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hS_upd : ∀ t, Sval (w ++ [t]) =
        Sval w + if fvStepLoser t π' ∈ B then
          (fvColSum π (γ₁ ++ w) (fvStepWinner t π') : ℝ) else 0 := by
      intro t
      dsimp only [Sval]
      have hterm_eq : ∀ β : 𝒜,
          ((fvColSum π (γ₁ ++ (w ++ [t])) β : ℕ) : ℝ) =
          (fvColSum π (γ₁ ++ w) β : ℝ) +
            if β = fvStepLoser t π' then
              (fvColSum π (γ₁ ++ w) (fvStepWinner t π') : ℝ) else 0 := by
        intro β
        rw [← List.append_assoc, rvColSum_append_step hπ hm (γ₁ ++ w) t β]
        dsimp only [π']
        split_ifs <;> simp
      trans ∑ β ∈ B, ((fvColSum π (γ₁ ++ w) β : ℝ) +
          if β = fvStepLoser t π' then
            (fvColSum π (γ₁ ++ w) (fvStepWinner t π') : ℝ) else 0)
      · exact Finset.sum_congr rfl fun β _ ↦ hterm_eq β
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hmu0 : rvCylWeight π (γ₁ ++ (w ++ [false])) =
        rvCylWeight π (γ₁ ++ w) * (qb / (qa + qb)) := by
      rw [← List.append_assoc, rvCylWeight_append_step hπ hm (γ₁ ++ w) false]
      simp [π', a, b, qa, qb]
    have hmu1 : rvCylWeight π (γ₁ ++ (w ++ [true])) =
        rvCylWeight π (γ₁ ++ w) * (qa / (qa + qb)) := by
      rw [← List.append_assoc, rvCylWeight_append_step hπ hm (γ₁ ++ w) true]
      simp [π', a, b, qa, qb, add_comm]
    have hmu_pos : 0 < rvCylWeight π (γ₁ ++ w) := rvCylWeight_pos hπ hm _
    by_cases haB : a ∈ B
    · have hb_notB : b ∉ B := by
        rcases hactive_inv w hact_w with h | h
        · exact (h haB).elim
        · exact h
      have hG0 : IsGood (w ++ [false]) := by
        refine ⟨b, hb_notB, ?_⟩
        rw [← List.append_assoc, rvColSum_append_step hπ hm (γ₁ ++ w) false b]
        dsimp only [b, π']
        simp only [fvStepLoser_false, fvStepWinner_false, ↓reduceIte, Nat.cast_add]
        have ha_ge : M ≤ qa :=
          le_trans (hB_lo a haB) (Nat.cast_le.mpr (rvColSum_le_append hπ hm γ₁ w a))
        dsimp only [qa, a, π'] at ha_ge
        linarith
      simp only [hG0, not_true_eq_false, ↓reduceIte, zero_add]
      split_ifs
      · exact mul_nonneg hmu_pos.le hS_nonneg
      · rw [hmu1, hS_upd true]
        have hlos : fvStepLoser true π' = a := fvStepLoser_true π'
        have hwin : fvStepWinner true π' = b := fvStepWinner_true π'
        rw [hlos, hwin]
        simp only [haB, ↓reduceIte]
        have hqa_le : qa ≤ Sval w :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) haB
        have hfrac : qa / (qa + qb) * (Sval w + qb) ≤ Sval w := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hqa_pos hqb_pos)]
          nlinarith
        nlinarith
    · by_cases hbB : b ∈ B
      · have hG1 : IsGood (w ++ [true]) := by
          refine ⟨a, haB, ?_⟩
          rw [← List.append_assoc, rvColSum_append_step hπ hm (γ₁ ++ w) true a]
          dsimp only [a, π']
          simp only [fvStepLoser_true, fvStepWinner_true, ↓reduceIte, Nat.cast_add]
          have hb_ge : M ≤ qb :=
            le_trans (hB_lo b hbB) (Nat.cast_le.mpr (rvColSum_le_append hπ hm γ₁ w b))
          dsimp only [qb, b, π'] at hb_ge
          linarith
        simp only [hG1, not_true_eq_false, ↓reduceIte, add_zero]
        split_ifs
        · exact mul_nonneg hmu_pos.le hS_nonneg
        · rw [hmu0, hS_upd false]
          have hlos : fvStepLoser false π' = b := fvStepLoser_false π'
          have hwin : fvStepWinner false π' = a := fvStepWinner_false π'
          rw [hlos, hwin]
          simp only [hbB, ↓reduceIte]
          have hqb_le : qb ≤ Sval w :=
            Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hbB
          have hfrac : qb / (qa + qb) * (Sval w + qa) ≤ Sval w := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hqa_pos hqb_pos)]
            nlinarith
          nlinarith
      · have hS0 : Sval (w ++ [false]) = Sval w := by
          rw [hS_upd false, fvStepLoser_false]; simp [b, hbB]
        have hS1 : Sval (w ++ [true]) = Sval w := by
          rw [hS_upd true, fvStepLoser_true]; simp [a, haB]
        have hle0 : (if ¬ IsGood (w ++ [false]) then
            rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval (w ++ [false]) else 0) ≤
            rvCylWeight π (γ₁ ++ (w ++ [false])) * Sval w := by
          rw [hS0]; split_ifs
          · exact mul_nonneg (rvCylWeight_pos hπ hm _).le hS_nonneg
          · exact le_rfl
        have hle1 : (if ¬ IsGood (w ++ [true]) then
            rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval (w ++ [true]) else 0) ≤
            rvCylWeight π (γ₁ ++ (w ++ [true])) * Sval w := by
          rw [hS1]; split_ifs
          · exact mul_nonneg (rvCylWeight_pos hπ hm _).le hS_nonneg
          · exact le_rfl
        have hsp := rvCylWeight_split hπ hm (γ₁ ++ w)
        simp only [← List.append_assoc] at hle0 hle1 ⊢
        have hsum_eq :
            rvCylWeight π (γ₁ ++ w ++ [false]) * Sval w +
            rvCylWeight π (γ₁ ++ w ++ [true]) * Sval w =
            rvCylWeight π (γ₁ ++ w) * Sval w := by
          rw [← add_mul, hsp]
        linarith
  have hE_le0 : ∀ N, E N ≤ rvCylWeight π γ₁ * (d * K * M) := by
    intro N
    induction N with
    | zero =>
      have hA0 : Act 0 = {[]} := by
        ext w
        simp only [Act, Finset.mem_filter, mem_boolWords, List.length_eq_zero_iff,
          Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro rfl; exact ⟨rfl, fun _ _ ↦ by simp only [List.take_nil]; exact hnil_not_stop⟩
      have hB0 : Bad 0 = ∅ := by
        ext w; simp only [Bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨k, hk, hw⟩ hfs
        have hk0 : k = 0 := by omega
        subst hk0; rw [mem_boolWords] at hw
        have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
        subst hnil; exact (hnil_not_stop hfs.1).elim
      dsimp only [E]
      rw [hA0, hB0, Finset.sum_singleton, Finset.sum_empty, add_zero, List.append_nil]
      exact mul_le_mul_of_nonneg_left hS0_le (rvCylWeight_pos hπ hm _).le
    | succ N ih => exact le_trans (hE_anti N) ih
  -- Therefore `∑_{Bad N} μ(w) ≤ (1 / 2) * μ(γ₁)` for ALL `N`.
  have hBad_le : ∀ N,
      ∑ w ∈ Bad N, rvCylWeight π (γ₁ ++ w) ≤ (1 / 2 : ℝ) * rvCylWeight π γ₁ := by
    intro N
    have h1 : T * ∑ w ∈ Bad N, rvCylWeight π (γ₁ ++ w) ≤ E N := by
      rw [Finset.mul_sum]
      calc ∑ w ∈ Bad N, T * rvCylWeight π (γ₁ ++ w)
          ≤ ∑ w ∈ Bad N, rvCylWeight π (γ₁ ++ w) * Sval w :=
            Finset.sum_le_sum fun w hw ↦ by
              have hbw := (Finset.mem_filter.mp hw).2.2.2
              have hpos := (rvCylWeight_pos hπ hm (γ₁ ++ w)).le
              nlinarith
        _ ≤ E N := by
            have hA_nn : 0 ≤ ∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w) * Sval w :=
              Finset.sum_nonneg fun w _ ↦ mul_nonneg (rvCylWeight_pos hπ hm _).le
                (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            dsimp only [E]
            linarith
    have h2 := le_trans h1 (hE_le0 N)
    have hT_eq : T = 2 * (d * K * M) := by dsimp only [T]; ring
    rw [hT_eq] at h2
    have hpos_dKM : 0 < d * K * M := by positivity
    nlinarith
  -- Show `∑_{Act N} μ(w) → 0` via `tendsto_measure_iInter_atTop` + deterministic contraction!
  let U : ℕ → Set (𝒜 → ℝ) := fun N ↦ ⋃ w ∈ Act N, rvCylinder π (γ₁ ++ w)
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N ↦
    Finset.measurableSet_biUnion (Act N) fun w _ ↦ rvCylinder_measurableSet hπ hm _
  have hU_anti : Antitone U := by
    refine antitone_nat_of_succ_le fun N y hy ↦ ?_
    simp only [U, Set.mem_iUnion] at hy ⊢
    obtain ⟨w, hw, hyw⟩ := hy
    have hlen : w.length = N + 1 := mem_boolWords.mp (Finset.mem_filter.mp hw).1
    have hact := (Finset.mem_filter.mp hw).2
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨u, b, rfl⟩ := exists_snoc_of_ne_nil hne
    have hu_len : u.length = N := by simp at hlen; omega
    have hu_act : ActiveP u := ((hAct_snoc u b).mp hact).1
    refine ⟨u, Finset.mem_filter.mpr ⟨mem_boolWords.mpr hu_len, hu_act⟩, ?_⟩
    rw [← List.append_assoc] at hyw
    exact rvCylinder_append_subset hπ hm (γ₁ ++ u) [b] hyw
  have hU_meas_eq : ∀ N, rvConeMeasure 𝒜 (U N) =
      ENNReal.ofReal (∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w)) := by
    intro N
    rw [measure_biUnion_finset]
    · simp_rw [rvConeMeasure_rvCylinder hπ hm]
      rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ (rvCylWeight_pos hπ hm _).le]
    · intro w₁ hw₁ w₂ hw₂ hne
      dsimp only [Function.onFun]
      have hlen1 := mem_boolWords.mp (Finset.mem_filter.mp hw₁).1
      have hlen2 := mem_boolWords.mp (Finset.mem_filter.mp hw₂).1
      exact rvCylinder_disjoint hπ hm (by simp [hlen1, hlen2])
        (fun h ↦ hne (List.append_cancel_left h))
    · intro w _; exact rvCylinder_measurableSet hπ hm _
  have hdK_ge : 1 ≤ d * K := one_le_mul_of_one_le_of_one_le hd_ge hK
  have hU_inter_zero : rvConeMeasure 𝒜 (⋂ N, U N) = 0 := by
    have hsub : (⋂ N, U N) ⊆ {ℓ | ¬ IsInfinitelyRauzyInducible π ℓ} := by
      intro ℓ hℓ hinf
      have htot_pos : 0 < ietTotalLength ℓ := hinf.1.ietTotalLength_pos
      have hcol_bdd : ∀ N, ∀ δ : 𝒜,
          (fvColSum π (rvOrbitWord π ℓ (γ₁.length + N)) δ : ℝ) ≤ T := by
        intro N δ
        have hℓN := Set.mem_iInter.mp hℓ N
        simp only [U, Set.mem_iUnion] at hℓN
        obtain ⟨w, hw, hℓw⟩ := hℓN
        have hw_len : w.length = N := mem_boolWords.mp (Finset.mem_filter.mp hw).1
        have hw_act := (Finset.mem_filter.mp hw).2
        have hword_eq : rvOrbitWord π ℓ (γ₁.length + N) = γ₁ ++ w := by
          obtain ⟨x, hx, rfl⟩ := hℓw
          have hiter := (rvIter_of_mulVec_rvPathMat hπ hm (γ₁ ++ w) hx).2.2.2.2
          simpa [List.length_append, hw_len] using hiter
        rw [hword_eq]
        have hnot_stop : ¬ IsStop w := by
          have h1 := hw_act w.length le_rfl; rwa [List.take_length] at h1
        have hnot_g : ¬ IsGood w := fun h ↦ hnot_stop (Or.inl h)
        have hnot_b : ¬ IsBad w := fun h ↦ hnot_stop (Or.inr h)
        by_cases hδB : δ ∈ B
        · have hSlt : Sval w < T := by
            by_contra hge; push Not at hge; exact hnot_b ⟨hnot_g, hge⟩
          exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hδB) hSlt.le
        · have hlt : (fvColSum π (γ₁ ++ w) δ : ℝ) < M / 2 := by
            by_contra hge; push Not at hge; exact hnot_g ⟨δ, hδB, hge⟩
          have : M / 2 ≤ T := by dsimp only [T]; nlinarith
          linarith
      have htot_le : ∀ N, ietTotalLength ℓ ≤
          T * ietTotalLength (rauzyVeechLenIter (γ₁.length + N) π ℓ) := by
        intro N
        set k := γ₁.length + N
        have hmul : (fvPathMat (rvOrbitWord π ℓ k) π).map (Int.cast : ℤ → ℝ) *ᵥ
            rauzyVeechLenIter k π ℓ = ℓ := by
          rw [(rvOrbitWord_perm_mat hinf k).2]
          simpa using hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le k)
        have hsum_eq : ietTotalLength ℓ =
            ∑ δ : 𝒜, (fvColSum π (rvOrbitWord π ℓ k) δ : ℝ) *
              rauzyVeechLenIter k π ℓ δ := by
          conv_lhs => rw [← hmul]
          simp only [ietTotalLength_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [← Finset.sum_mul]
          congr 1
          have hc := rvColSum_cast π (rvOrbitWord π ℓ k) δ
          have hcR : (fvColSum π (rvOrbitWord π ℓ k) δ : ℝ) =
              ∑ α : 𝒜, ((fvPathMat (rvOrbitWord π ℓ k) π α δ : ℤ) : ℝ) := by
            exact_mod_cast hc
          exact hcR.symm
        rw [hsum_eq, ietTotalLength_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun δ _ ↦
          mul_le_mul_of_nonneg_right (hcol_bdd N δ) (hinf.isPosLengthVec hπ hm k δ).le
      have htend :
          Tendsto (fun N ↦ T * ietTotalLength (rauzyVeechLenIter (γ₁.length + N) π ℓ))
            atTop (𝓝 0) := by
        have hshift : Tendsto (fun N ↦ γ₁.length + N) atTop atTop :=
          (tendsto_add_atTop_nat γ₁.length).congr fun N ↦ Nat.add_comm N γ₁.length
        simpa using (tendsto_const_nhds (x := T)).mul
          ((tendsto_ietTotalLength_rauzyVeechLenIter_zero hπ hm hinf).comp hshift)
      have hle0 : ietTotalLength ℓ ≤ 0 :=
        ge_of_tendsto htend (Eventually.of_forall htot_le)
      linarith
    exact measure_mono_null hsub (ae_iff.mp (ae_isInfinitelyRauzyInducible_rvConeMeasure hπ hm))
  have hAct_tend : Tendsto (fun N ↦ rvConeMeasure 𝒜 (U N)) atTop (𝓝 0) := by
    rw [← hU_inter_zero]
    exact tendsto_measure_iInter_atTop (fun N ↦ (hU_meas N).nullMeasurableSet) hU_anti
      ⟨0, ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [rvConeMeasure_univ hπ hm]; exact ENNReal.one_lt_top))⟩
  have hAct_small :
      ∃ N, ∑ w ∈ Act N, rvCylWeight π (γ₁ ++ w) ≤
        (1 / 4 : ℝ) * rvCylWeight π γ₁ := by
    have hpos_q : 0 < ENNReal.ofReal ((1 / 4 : ℝ) * rvCylWeight π γ₁) :=
      ENNReal.ofReal_pos.mpr (by linarith [rvCylWeight_pos hπ hm γ₁])
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hAct_tend) _ hpos_q
    refine ⟨N, ?_⟩
    have hle := hN N le_rfl
    rw [hU_meas_eq N] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [rvCylWeight_pos hπ hm γ₁])).mp hle
  obtain ⟨N, hAct_N⟩ := hAct_small
  refine ⟨Good N, ?_, ?_, ?_⟩
  · -- Pairwise prefix-free
    intro w₁ hw₁ w₂ hw₂ hne hpref
    obtain ⟨u, rfl⟩ := hpref
    have hu_ne : u ≠ [] := fun h ↦ hne (by simp [h])
    have hlt : w₁.length < (w₁ ++ u).length := by
      simp [List.length_pos_iff_ne_nil.mpr hu_ne]
    have hfs1 := (Finset.mem_filter.mp hw₁).2.1
    have hfs2 := (Finset.mem_filter.mp hw₂).2.1
    have hnot := hfs2.2 w₁.length hlt
    rw [List.take_left] at hnot
    exact hnot hfs1.1
  · -- Total weight `≥ (1 / 4) * rvCylWeight π γ₁`
    linarith [hpart N, hBad_le N, hAct_N]
  · -- Every `w ∈ Good N` promotes some `α ∉ B` into the balanced window!
    intro w hw
    obtain ⟨⟨hstop, hprev⟩, ⟨α, hα_notB, hα_ge⟩⟩ := (Finset.mem_filter.mp hw).2
    have hw_ne : w ≠ [] := fun h ↦ hnil_not_stop (h ▸ hstop)
    obtain ⟨u, t, rfl⟩ := exists_snoc_of_ne_nil hw_ne
    have hu_not_stop : ¬ IsStop u := by
      have h1 := hprev u.length (by simp)
      rwa [List.take_left] at h1
    have hu_not_g : ¬ IsGood u := fun h ↦ hu_not_stop (Or.inl h)
    have hu_not_b : ¬ IsBad u := fun h ↦ hu_not_stop (Or.inr h)
    have hu_Slt : Sval u < T := by
      by_contra hge; push Not at hge; exact hu_not_b ⟨hu_not_g, hge⟩
    have hu_all_lt : ∀ δ : 𝒜, (fvColSum π (γ₁ ++ u) δ : ℝ) ≤ T := by
      intro δ
      by_cases hδB : δ ∈ B
      · exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hδB) hu_Slt.le
      · have hlt : (fvColSum π (γ₁ ++ u) δ : ℝ) < M / 2 := by
          by_contra hge; push Not at hge; exact hu_not_g ⟨δ, hδB, hge⟩
        have : M / 2 ≤ T := by dsimp only [T]; nlinarith
        linarith
    have hα_loser : α = fvStepLoser t (fvPathPerm (γ₁ ++ u) π) := by
      by_contra hne
      have heq : fvColSum π (γ₁ ++ (u ++ [t])) α = fvColSum π (γ₁ ++ u) α := by
        rw [← List.append_assoc, rvColSum_append_step hπ hm (γ₁ ++ u) t α]
        simp [hne]
      rw [heq] at hα_ge
      exact hu_not_g ⟨α, hα_notB, hα_ge⟩
    refine ⟨α, hα_notB, ?_, ?_⟩
    · intro β hβ
      rcases Finset.mem_insert.mp hβ with rfl | hβB
      · exact hα_ge
      · have hge := le_trans (hB_lo β hβB)
          (Nat.cast_le.mpr (rvColSum_le_append hπ hm γ₁ (u ++ [t]) β))
        linarith
    · intro δ
      rw [← List.append_assoc, rvColSum_append_step hπ hm (γ₁ ++ u) t δ]
      split_ifs with hδl
      · have hδα : δ = α := hδl.trans hα_loser.symm
        rw [hδα]
        have hα_prev : (fvColSum π (γ₁ ++ u) α : ℝ) < M / 2 := by
          by_contra hge; push Not at hge; exact hu_not_g ⟨α, hα_notB, hge⟩
        have hw_prev := hu_all_lt (fvStepWinner t (fvPathPerm (γ₁ ++ u) π))
        rw [Nat.cast_add]
        dsimp only [T, d] at hw_prev ⊢
        linarith
      · have hle := hu_all_lt δ
        dsimp only [T, d] at hle ⊢
        linarith

private lemma prefix_or_symm_of_append_prefix {α : Type*} {a₁ a₂ b₁ b₂ : List α}
    (h : a₁ ++ b₁ <+: a₂ ++ b₂) : a₁ <+: a₂ ∨ a₂ <+: a₁ := by
  obtain ⟨r, hr⟩ := h
  rw [List.append_assoc] at hr
  rcases le_total a₁.length a₂.length with hle | hle
  · left
    have htake := congrArg (List.take a₁.length) hr
    rw [List.take_left, List.take_append_of_le_length hle] at htake
    have h1 := List.take_append_drop a₁.length a₂
    rw [← htake] at h1
    exact ⟨a₂.drop a₁.length, h1⟩
  · right
    have htake := congrArg (List.take a₂.length) hr
    rw [List.take_append_of_le_length hle, List.take_left] at htake
    have h1 := List.take_append_drop a₂.length a₁
    rw [htake] at h1
    exact ⟨a₁.drop a₂.length, h1⟩

/-- **Full Inductive Balancing**: for any `m : ℕ` and balance factor `K ≥ 1`, there exist
universal constants `K' ≥ 1` and `p > 0` (depending only on `𝒜`, `m`, `K`) such that whenever
`B ⊆ 𝒜` satisfies `B.Nonempty`, `Fintype.card 𝒜 - B.card ≤ m`, `∀ δ, q(δ) ≤ K * M`, and
`∀ β ∈ B, M ≤ q(β)` (`M > 0`), there is a finite prefix-free family `F` of extensions of `γ` with
total weight `≥ p * rvCylWeight π γ` so every `u ∈ F` is `K'`-balanced on `𝒜` and has column
sums bounded by `K' * M`. -/
private lemma exists_balanced_family {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    ∀ (m : ℕ) (K : ℝ), 1 ≤ K →
      ∃ K' p : ℝ, 1 ≤ K' ∧ 0 < p ∧
        ∀ (γ : List Bool) (B : Finset 𝒜) (M : ℝ),
          B.Nonempty → Fintype.card 𝒜 - B.card ≤ m → 0 < M →
          (∀ β ∈ B, M ≤ (fvColSum π γ β : ℝ)) →
          (∀ δ : 𝒜, (fvColSum π γ δ : ℝ) ≤ K * M) →
          ∃ F : Finset (List Bool),
            (∀ u₁ ∈ F, ∀ u₂ ∈ F, u₁ ≠ u₂ → ¬ u₁ <+: u₂) ∧
            p * rvCylWeight π γ ≤ ∑ u ∈ F, rvCylWeight π (γ ++ u) ∧
            (∀ u ∈ F, ∀ α β : 𝒜,
              (fvColSum π (γ ++ u) α : ℝ) ≤ K' * (fvColSum π (γ ++ u) β : ℝ)) ∧
            ∀ u ∈ F, ∀ δ : 𝒜, (fvColSum π (γ ++ u) δ : ℝ) ≤ K' * M := by
  classical
  intro m
  induction m with
  | zero =>
    intro K hK
    refine ⟨K, 1, hK, one_pos, fun γ B M _ hcard hM hlo hhi ↦ ?_⟩
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B
      (le_antisymm (Finset.card_le_univ B) (by omega))
    refine ⟨{[]}, fun u₁ h₁ u₂ h₂ hne ↦ by
      simp at h₁ h₂; exact (hne (h₁.trans h₂.symm)).elim,
      by simp, fun u hu α β ↦ ?_, fun u hu δ ↦ ?_⟩
    · simp only [Finset.mem_singleton] at hu; subst hu
      rw [List.append_nil]
      have hβ : M ≤ (fvColSum π γ β : ℝ) := hlo β (hBuniv ▸ Finset.mem_univ β)
      have hα : (fvColSum π γ α : ℝ) ≤ K * M := hhi α
      nlinarith
    · simp only [Finset.mem_singleton] at hu; subst hu
      rw [List.append_nil]; exact hhi δ
  | succ m ih =>
    intro K hK
    let Lmax : ℕ :=
      Fintype.card ((𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜)))
    let Ktilde : ℝ := (2 : ℝ) ^ Lmax * K
    have hKtilde : 1 ≤ Ktilde := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Lmax := one_le_pow₀ (by norm_num)
      dsimp only [Ktilde]; nlinarith
    let Knext : ℝ := 2 * (2 * (Fintype.card 𝒜 : ℝ) * Ktilde + 1)
    have hKnext : 1 ≤ Knext := by
      have hd : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := 𝒜)
      dsimp only [Knext]; nlinarith
    obtain ⟨K', p1, hK', hp1, hIH⟩ := ih Knext hKnext
    let c_esc : ℝ := (1 / (1 + Ktilde)) ^ Lmax
    have hc_esc : 0 < c_esc := pow_pos (div_pos one_pos (by linarith)) _
    have hKnext_ge_2K : 2 * K ≤ Knext := by
      have hd : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := 𝒜)
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Lmax := one_le_pow₀ (by norm_num)
      dsimp only [Knext, Ktilde]; nlinarith
    refine ⟨K', min p1 ((1 / 4 : ℝ) * c_esc * p1), hK', lt_min hp1 (by positivity), ?_⟩
    intro γ B M hBne hcard hM hlo hhi
    by_cases hBuniv : B = Finset.univ
    · obtain ⟨F, hpf, hwt, hbal, hup⟩ :=
        hIH γ B M hBne (by rw [hBuniv, Finset.card_univ]; omega) hM hlo
          (fun δ ↦ le_trans (hhi δ) (mul_le_mul_of_nonneg_right (by linarith) hM.le))
      exact ⟨F, hpf, le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (rvCylWeight_pos hπ hm _).le) hwt, hbal, hup⟩
    · have hBc : Bᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro h; apply hBuniv
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx; have : x ∈ Bᶜ := Finset.mem_compl.mpr hx; rw [h] at this; simp at this
      by_cases hex_big : ∃ α ∉ B, M / 2 ≤ (fvColSum π γ α : ℝ)
      · obtain ⟨α, hα_notB, hα_ge⟩ := hex_big
        have hcard' : Fintype.card 𝒜 - (insert α B).card ≤ m := by
          rw [Finset.card_insert_of_notMem hα_notB]
          have hle : B.card < Fintype.card 𝒜 := by
            have := Finset.card_le_univ (insert α B)
            rw [Finset.card_insert_of_notMem hα_notB] at this; omega
          omega
        obtain ⟨F, hpf, hwt, hbal, hup⟩ := hIH γ (insert α B) (M / 2)
          ⟨α, Finset.mem_insert_self _ _⟩ hcard' (by linarith)
          (fun β hβ ↦ by
            rcases Finset.mem_insert.mp hβ with rfl | hβB
            · exact hα_ge
            · linarith [hlo β hβB])
          (fun δ ↦ by
            have h1 := hhi δ
            have h2 : K * M ≤ Knext * (M / 2) := by
              linarith [mul_le_mul_of_nonneg_right hKnext_ge_2K hM.le]
            linarith)
        exact ⟨F, hpf, le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (rvCylWeight_pos hπ hm _).le) hwt, hbal,
          fun u hu δ ↦ le_trans (hup u hu δ) (by nlinarith)⟩
      · push Not at hex_big
        have hπγ := isIrred_fvPathPerm hπ hm γ
        obtain ⟨η, hη_len, hη_out, hη_in⟩ := exists_escape_path_from_subset hπγ hm hBc
        have hη_props : ∀ j ≤ η.length,
            (∀ α ∉ B, (fvColSum π (γ ++ η.take j) α : ℝ) = (fvColSum π γ α : ℝ)) ∧
            (∀ β ∈ B, M ≤ (fvColSum π (γ ++ η.take j) β : ℝ) ∧
              (fvColSum π (γ ++ η.take j) β : ℝ) ≤ (2 : ℝ) ^ j * K * M) ∧
            ((1 / (1 + Ktilde)) ^ j * rvCylWeight π γ ≤ rvCylWeight π (γ ++ η.take j)) := by
          intro j hj
          induction j with
          | zero =>
            simp only [List.take_zero, List.append_nil, pow_zero, one_mul]
            exact ⟨fun _ _ ↦ trivial, fun β hβ ↦ ⟨hlo β hβ, hhi β⟩, le_rfl⟩
          | succ j ihj =>
            obtain ⟨hBc_j, hB_j, hwt_j⟩ := ihj (Nat.le_of_succ_le hj)
            have htake_eq : η.take (j + 1) = η.take j ++ [η[j]'hj] :=
              List.take_succ_eq_append_getElem hj
            set t := η[j]'hj
            have hbothB := hη_in j hj
            rw [← fvPathPerm_append] at hbothB
            have hwinB : fvStepWinner t (fvPathPerm (γ ++ η.take j) π) ∈ B := by
              cases t
              · exact hbothB.1
              · exact hbothB.2
            have hloseB : fvStepLoser t (fvPathPerm (γ ++ η.take j) π) ∈ B := by
              cases t
              · exact hbothB.2
              · exact hbothB.1
            rw [htake_eq, ← List.append_assoc]
            refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_, ?_⟩
            · rw [rvColSum_append_step hπ hm (γ ++ η.take j) t α]
              have hne : α ≠ fvStepLoser t (fvPathPerm (γ ++ η.take j) π) :=
                fun h ↦ hα (h ▸ hloseB)
              simp only [hne, ↓reduceIte]
              exact hBc_j α hα
            · rw [rvColSum_append_step hπ hm (γ ++ η.take j) t β]
              have hKM : 0 ≤ K * M := by positivity
              have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
              split_ifs
              · rw [Nat.cast_add]
                have h1 := hB_j β hβ
                have h2 := hB_j _ hwinB
                constructor
                · linarith
                · rw [pow_succ]; nlinarith
              · exact ⟨(hB_j β hβ).1,
                  le_trans (hB_j β hβ).2 (by rw [pow_succ]; nlinarith)⟩
            · rw [rvCylWeight_append_step hπ hm (γ ++ η.take j) t]
              have hwl_lo := (hB_j _ hloseB).1
              have hww_hi := (hB_j _ hwinB).2
              have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ Lmax :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hKM : 0 ≤ K * M := by positivity
              have hww_le : (fvColSum π (γ ++ η.take j) (fvStepWinner t
                  (fvPathPerm (γ ++ η.take j) π)) : ℝ) ≤ Ktilde * M := by
                have hmul_le : (2 : ℝ) ^ j * (K * M) ≤ (2 : ℝ) ^ Lmax * (K * M) :=
                  mul_le_mul_of_nonneg_right hpow_le hKM
                dsimp only [Ktilde]; linarith
              have hratio : 1 / (1 + Ktilde) ≤
                  (fvColSum π (γ ++ η.take j)
                    (fvStepLoser t (fvPathPerm (γ ++ η.take j) π)) : ℝ) /
                  ((fvColSum π (γ ++ η.take j)
                    (fvStepWinner t (fvPathPerm (γ ++ η.take j) π)) : ℝ) +
                   (fvColSum π (γ ++ η.take j)
                    (fvStepLoser t (fvPathPerm (γ ++ η.take j) π)) : ℝ)) := by
                have hden : 0 < (fvColSum π (γ ++ η.take j) (fvStepWinner t
                    (fvPathPerm (γ ++ η.take j) π)) : ℝ) +
                    (fvColSum π (γ ++ η.take j) (fvStepLoser t
                      (fvPathPerm (γ ++ η.take j) π)) : ℝ) :=
                  add_pos (Nat.cast_pos.mpr (rvColSum_pos hπ hm _ _))
                    (Nat.cast_pos.mpr (rvColSum_pos hπ hm _ _))
                rw [div_le_div_iff₀ (by linarith) hden]
                nlinarith
              have hmul : (1 / (1 + Ktilde)) ^ (j + 1) * rvCylWeight π γ =
                  ((1 / (1 + Ktilde)) ^ j * rvCylWeight π γ) * (1 / (1 + Ktilde)) := by
                rw [pow_succ]; ring
              rw [hmul]
              exact mul_le_mul hwt_j hratio (by positivity) (rvCylWeight_pos hπ hm _).le
        obtain ⟨hBc_η, hB_η, hwt_η⟩ := hη_props η.length le_rfl
        rw [List.take_length] at hBc_η hB_η hwt_η
        have hwt_esc : c_esc * rvCylWeight π γ ≤ rvCylWeight π (γ ++ η) := by
          have hpow : c_esc ≤ (1 / (1 + Ktilde)) ^ η.length :=
            pow_le_pow_of_le_one (by positivity)
              (div_le_one_of_le₀ (by linarith) (by linarith)) hη_len
          exact le_trans (mul_le_mul_of_nonneg_right hpow (rvCylWeight_pos hπ hm _).le) hwt_η
        have hB_η_hi : ∀ β ∈ B,
            (fvColSum π (γ ++ η) β : ℝ) ≤ Ktilde * M := fun β hβ ↦ by
          have hpow : (2 : ℝ) ^ η.length ≤ (2 : ℝ) ^ Lmax :=
            pow_le_pow_right₀ (by norm_num) hη_len
          have hKM : 0 ≤ K * M := by positivity
          have hmul_le : (2 : ℝ) ^ η.length * (K * M) ≤ (2 : ℝ) ^ Lmax * (K * M) :=
            mul_le_mul_of_nonneg_right hpow hKM
          have h2 := (hB_η β hβ).2
          dsimp only [Ktilde]; linarith
        have hη_out' : topRightLabel (fvPathPerm (γ ++ η) π) ∉ B ∨
            botRightLabel (fvPathPerm (γ ++ η) π) ∉ B := by
          rwa [fvPathPerm_append]
        obtain ⟨G, hG_pf, hG_wt, hG_prom⟩ := exists_good_stopping_family hπ hm (γ ++ η) B hM
          hKtilde (fun β hβ ↦ (hB_η β hβ).1) hB_η_hi
          (fun α hα ↦ by rw [hBc_η α hα]; exact hex_big α hα) hη_out'
        have hsub_ex : ∀ w : List Bool, ∃ Fw : Finset (List Bool),
            w ∈ G →
            (∀ u₁ ∈ Fw, ∀ u₂ ∈ Fw, u₁ ≠ u₂ → ¬ u₁ <+: u₂) ∧
            p1 * rvCylWeight π (γ ++ η ++ w) ≤
              ∑ u ∈ Fw, rvCylWeight π (γ ++ η ++ w ++ u) ∧
            (∀ u ∈ Fw, ∀ α β : 𝒜,
              (fvColSum π (γ ++ η ++ w ++ u) α : ℝ) ≤
                K' * (fvColSum π (γ ++ η ++ w ++ u) β : ℝ)) ∧
            ∀ u ∈ Fw, ∀ δ : 𝒜,
              (fvColSum π (γ ++ η ++ w ++ u) δ : ℝ) ≤ K' * (M / 2) := by
          intro w
          by_cases hw : w ∈ G
          · obtain ⟨α, hα_notB, hlo', hhi'⟩ := hG_prom w hw
            have hcard' : Fintype.card 𝒜 - (insert α B).card ≤ m := by
              rw [Finset.card_insert_of_notMem hα_notB]
              have hle : B.card < Fintype.card 𝒜 := by
                have := Finset.card_le_univ (insert α B)
                rw [Finset.card_insert_of_notMem hα_notB] at this; omega
              omega
            obtain ⟨Fw, hpf', hwt', hbal', hup'⟩ := hIH (γ ++ η ++ w) (insert α B) (M / 2)
              ⟨α, Finset.mem_insert_self _ _⟩ hcard' (by linarith) hlo'
              (fun δ ↦ by
                have h1 := hhi' δ
                have h2 : Knext * (M / 2) = (2 * (Fintype.card 𝒜 : ℝ) * Ktilde + 1) * M := by
                  dsimp only [Knext]; ring
                linarith)
            exact ⟨Fw, fun _ ↦ ⟨hpf', hwt', hbal', hup'⟩⟩
          · exact ⟨∅, fun h ↦ (hw h).elim⟩
        choose Fw hFw using hsub_ex
        let F : Finset (List Bool) := G.biUnion fun w ↦ (Fw w).image fun u ↦ η ++ w ++ u
        refine ⟨F, ?_, ?_, ?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ hne hpref
          simp only [F, Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
          obtain ⟨w₁, hw₁, u₁, hu₁, rfl⟩ := hx₁
          obtain ⟨w₂, hw₂, u₂, hu₂, rfl⟩ := hx₂
          have hpref' : w₁ ++ u₁ <+: w₂ ++ u₂ := by
            obtain ⟨r, hr⟩ := hpref
            refine ⟨r, ?_⟩
            simp only [List.append_assoc] at hr ⊢
            exact List.append_cancel_left hr
          by_cases hw_eq : w₁ = w₂
          · subst hw_eq
            have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by simp [h])
            have hu_pref : u₁ <+: u₂ := by
              obtain ⟨r, hr⟩ := hpref'
              exact ⟨r, by rw [List.append_assoc] at hr; exact List.append_cancel_left hr⟩
            exact (hFw w₁ hw₁).1 u₁ hu₁ u₂ hu₂ hu_ne hu_pref
          · rcases prefix_or_symm_of_append_prefix hpref' with hp | hp
            · exact hG_pf w₁ hw₁ w₂ hw₂ hw_eq hp
            · exact hG_pf w₂ hw₂ w₁ hw₁ (Ne.symm hw_eq) hp
        · have hdisj_G : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ →
              Disjoint ((Fw w₁).image fun u ↦ η ++ w₁ ++ u)
                ((Fw w₂).image fun u ↦ η ++ w₂ ++ u) := by
            intro w₁ hw₁ w₂ hw₂ hne
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_image] at h1 h2
            obtain ⟨u₁, _, rfl⟩ := h1
            obtain ⟨u₂, _, heq⟩ := h2
            have heq' : w₁ ++ u₁ = w₂ ++ u₂ := by
              simp only [List.append_assoc] at heq
              exact (List.append_cancel_left heq).symm
            rcases prefix_or_symm_of_append_prefix ⟨[], by simpa using heq'⟩ with hp | hp
            · exact hG_pf w₁ hw₁ w₂ hw₂ hne hp
            · exact hG_pf w₂ hw₂ w₁ hw₁ (Ne.symm hne) hp
          have hsum_F : ∑ x ∈ F, rvCylWeight π (γ ++ x) =
              ∑ w ∈ G, ∑ u ∈ Fw w, rvCylWeight π (γ ++ η ++ w ++ u) := by
            rw [Finset.sum_biUnion
              (fun w₁ h₁ w₂ h₂ hne ↦ hdisj_G w₁ h₁ w₂ h₂ hne)]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun u _ ↦ by simp [List.append_assoc]
            · intro u₁ _ u₂ _ h
              exact List.append_cancel_left h
          rw [hsum_F]
          calc min p1 ((1 / 4 : ℝ) * c_esc * p1) * rvCylWeight π γ
              ≤ (1 / 4 : ℝ) * c_esc * p1 * rvCylWeight π γ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (rvCylWeight_pos hπ hm _).le
            _ = p1 * ((1 / 4 : ℝ) * (c_esc * rvCylWeight π γ)) := by ring
            _ ≤ p1 * ((1 / 4 : ℝ) * rvCylWeight π (γ ++ η)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hwt_esc (by norm_num)) hp1.le
            _ ≤ p1 * ∑ w ∈ G, rvCylWeight π (γ ++ η ++ w) :=
                mul_le_mul_of_nonneg_left hG_wt hp1.le
            _ = ∑ w ∈ G, p1 * rvCylWeight π (γ ++ η ++ w) := Finset.mul_sum _ _ _
            _ ≤ ∑ w ∈ G, ∑ u ∈ Fw w, rvCylWeight π (γ ++ η ++ w ++ u) :=
                Finset.sum_le_sum fun w hw ↦ (hFw w hw).2.1
        · intro x hx α β
          simp only [F, Finset.mem_biUnion, Finset.mem_image] at hx
          obtain ⟨w, hw, u, hu, rfl⟩ := hx
          simpa only [List.append_assoc] using (hFw w hw).2.2.1 u hu α β
        · intro x hx δ
          simp only [F, Finset.mem_biUnion, Finset.mem_image] at hx
          obtain ⟨w, hw, u, hu, rfl⟩ := hx
          have hle := (hFw w hw).2.2.2 u hu δ
          rw [List.append_assoc, List.append_assoc] at hle
          have hle' : (fvColSum π (γ ++ (η ++ w ++ u)) δ : ℝ) ≤ K' * (M / 2) := by
            simpa only [List.append_assoc] using hle
          nlinarith

/-- **Uniform Hitting Probability with Controlled Column-Sum Growth**: for any irreducible `π`
and any target path `γ₀`, there exist `p₀ ∈ (0, 1]` and `R₀ ≥ 1` such that from EVERY cylinder
`γ`, a finite prefix-free family `H` of extensions returns to `π` and follows `γ₀` (at time
`≥ γ.length + 1`) with total weight `≥ p₀ * rvCylWeight π γ` and every column sum of `γ ++ u`
bounded by `R₀` times the maximum column sum of `γ`. -/
theorem exists_uniform_hit_family {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    ∃ p₀ R₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ 1 ≤ R₀ ∧
      ∀ γ : List Bool, ∃ H : Finset (List Bool),
        (∀ u₁ ∈ H, ∀ u₂ ∈ H, u₁ ≠ u₂ → ¬ u₁ <+: u₂) ∧
        p₀ * rvCylWeight π γ ≤ ∑ u ∈ H, rvCylWeight π (γ ++ u) ∧
        (∀ u ∈ H, ∃ σ : List Bool,
          1 ≤ σ.length ∧ u = σ ++ γ₀ ∧ fvPathPerm (γ ++ σ) π = π) ∧
        ∀ u ∈ H, ∀ δ : 𝒜, ∃ α : 𝒜,
          (fvColSum π (γ ++ u) δ : ℝ) ≤ R₀ * (fvColSum π γ α : ℝ) := by
  classical
  obtain ⟨K', p', hK', hp', hBal⟩ := exists_balanced_family hπ hm (Fintype.card 𝒜) 1 le_rfl
  let Ptype := (𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜))
  let toPair : PermPair 𝒜 → Ptype := fun p ↦ (p.top, p.bot)
  let fromPair : Ptype → PermPair 𝒜 := fun p ↦ ⟨p.1, p.2⟩
  have hret_ex : ∀ p : Ptype, ∃ σ : List Bool,
      (∃ η : List Bool, fvPathPerm η π = fromPair p) →
      1 ≤ σ.length ∧ fvPathPerm σ (fromPair p) = π := by
    intro p
    by_cases hreach : ∃ η : List Bool, fvPathPerm η π = fromPair p
    · obtain ⟨η, hη⟩ := hreach
      obtain ⟨σ₁, hσ₁⟩ := exists_rvReturnPath hπ hm η
      rw [fvPathPerm_append, hη] at hσ₁
      let r := Fintype.card 𝒜 - 1 - (π.bot (topRightLabel π) : ℕ)
      have hr : 1 ≤ r := by
        have := bot_lt_card_sub_one_iff.mpr (hπ.topRightLabel_ne_botRightLabel hm); omega
      refine ⟨σ₁ ++ List.replicate r false, fun _ ↦ ⟨by simp; omega, ?_⟩⟩
      rw [fvPathPerm_append, hσ₁]
      exact rvPathPerm_replicate_false π
    · exact ⟨[], fun h ↦ (hreach h).elim⟩
  choose σOf hσOf using hret_ex
  let colMax : Ptype → ℕ := fun p ↦
    Finset.univ.sup fun β ↦ fvColSum (fromPair p) (σOf p ++ γ₀) β
  let Cmax : ℕ := max 1 ((Finset.univ : Finset Ptype).sup colMax)
  have hCmax_ge : (1 : ℝ) ≤ (Cmax : ℝ) := by exact_mod_cast le_max_left 1 _
  have hCmax_pos : (0 : ℝ) < (Cmax : ℝ) := by linarith
  let c_ret : ℝ := (1 / (K' * (Cmax : ℝ))) ^ Fintype.card 𝒜
  have hc_ret_pos : 0 < c_ret := pow_pos (div_pos one_pos (by positivity)) _
  let p₀ : ℝ := min 1 (p' * c_ret)
  let R₀ : ℝ := K' * (Cmax : ℝ) * K'
  have hR₀ : 1 ≤ R₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK' hCmax_ge) hK'
  refine ⟨p₀, R₀, lt_min one_pos (mul_pos hp' hc_ret_pos), min_le_left _ _, hR₀, fun γ ↦ ?_⟩
  obtain ⟨β₀, _, hβ₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun β : 𝒜 ↦ (fvColSum π γ β : ℝ)) Finset.univ_nonempty
  set M := (fvColSum π γ β₀ : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr (rvColSum_pos hπ hm γ β₀)
  obtain ⟨F, hF_pf, hF_wt, hF_bal, hF_up⟩ := hBal γ {β₀} M (Finset.singleton_nonempty β₀)
    (by omega) hM (fun β hβ ↦ by rw [Finset.mem_singleton.mp hβ])
    (fun δ ↦ by simpa [one_mul] using hβ₀_max δ (Finset.mem_univ δ))
  let extOf : List Bool → List Bool := fun u ↦ σOf (toPair (fvPathPerm (γ ++ u) π)) ++ γ₀
  let H : Finset (List Bool) := F.image fun u ↦ u ++ extOf u
  have hcol_le : ∀ u ∈ F, ∀ β : 𝒜,
      (fvColSum π (γ ++ u ++ extOf u) β : ℝ) ≤
        K' * (Cmax : ℝ) * (fvColSum π (γ ++ u) β : ℝ) := by
    intro u hu β
    set πu := fvPathPerm (γ ++ u) π
    set p := toPair πu
    have hfp : fromPair p = πu := rfl
    have hq_exp : (fvColSum π (γ ++ u ++ extOf u) β : ℝ) =
        ∑ δ : 𝒜, (fvColSum π (γ ++ u) δ : ℝ) *
          ((fvPathMat (extOf u) πu δ β : ℤ) : ℝ) := by
      have hc1 : (fvColSum π (γ ++ u ++ extOf u) β : ℝ) =
          ∑ α : 𝒜, ((fvPathMat (γ ++ u ++ extOf u) π α β : ℤ) : ℝ) := by
        exact_mod_cast rvColSum_cast π (γ ++ u ++ extOf u) β
      rw [hc1, fvPathMat_append (γ ++ u) (extOf u) π]
      simp_rw [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      have hc2 : (fvColSum π (γ ++ u) δ : ℝ) =
          ∑ α : 𝒜, ((fvPathMat (γ ++ u) π α δ : ℤ) : ℝ) := by
        exact_mod_cast rvColSum_cast π (γ ++ u) δ
      exact hc2.symm
    rw [hq_exp]
    calc ∑ δ : 𝒜,
          (fvColSum π (γ ++ u) δ : ℝ) * ((fvPathMat (extOf u) πu δ β : ℤ) : ℝ)
        ≤ ∑ δ : 𝒜, (K' * (fvColSum π (γ ++ u) β : ℝ)) *
            ((fvPathMat (extOf u) πu δ β : ℤ) : ℝ) :=
          Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_right (hF_bal u hu δ β)
            (by exact_mod_cast rvPathMat_entry_nonneg (extOf u) πu δ β)
      _ = K' * (fvColSum π (γ ++ u) β : ℝ) *
            ∑ δ : 𝒜, ((fvPathMat (extOf u) πu δ β : ℤ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ = K' * (fvColSum π (γ ++ u) β : ℝ) * (fvColSum πu (extOf u) β : ℝ) := by
          congr 1; exact_mod_cast (rvColSum_cast πu (extOf u) β).symm
      _ ≤ K' * (fvColSum π (γ ++ u) β : ℝ) * (Cmax : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle1 : fvColSum πu (extOf u) β ≤ colMax p := by
            rw [← hfp]; exact Finset.le_sup (Finset.mem_univ β)
          have hle2 : colMax p ≤ Cmax :=
            le_trans (Finset.le_sup (Finset.mem_univ p)) (le_max_right _ _)
          exact_mod_cast le_trans hle1 hle2
      _ = K' * (Cmax : ℝ) * (fvColSum π (γ ++ u) β : ℝ) := by ring
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hne hpref
    simp only [H, Finset.mem_image] at hx₁ hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := hx₁
    obtain ⟨u₂, hu₂, rfl⟩ := hx₂
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by subst h; rfl)
    rcases prefix_or_symm_of_append_prefix hpref with hp | hp
    · exact hF_pf u₁ hu₁ u₂ hu₂ hu_ne hp
    · exact hF_pf u₂ hu₂ u₁ hu₁ (Ne.symm hu_ne) hp
  · have hsum_H : ∑ x ∈ H, rvCylWeight π (γ ++ x) =
        ∑ u ∈ F, rvCylWeight π (γ ++ u ++ extOf u) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u _ ↦ by simp [List.append_assoc]
      · intro u₁ hu₁ u₂ hu₂ heq
        by_contra hne
        rcases prefix_or_symm_of_append_prefix ⟨[], by simpa using heq⟩ with hp | hp
        · exact hF_pf u₁ hu₁ u₂ hu₂ hne hp
        · exact hF_pf u₂ hu₂ u₁ hu₁ (Ne.symm hne) hp
    rw [hsum_H]
    have hstep_wt : ∀ u ∈ F, c_ret * rvCylWeight π (γ ++ u) ≤
        rvCylWeight π (γ ++ u ++ extOf u) := by
      intro u hu
      rw [rvCylWeight_def, rvCylWeight_def]
      have hc_eq : c_ret = ∏ _β : 𝒜, (1 / (K' * (Cmax : ℝ))) := by simp [c_ret]
      rw [hc_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun β _ ↦ by positivity) fun β _ ↦ ?_
      have hpos1 : 0 < (fvColSum π (γ ++ u ++ extOf u) β : ℝ) :=
        Nat.cast_pos.mpr (rvColSum_pos hπ hm _ _)
      have hpos2 : 0 < K' * (Cmax : ℝ) * (fvColSum π (γ ++ u) β : ℝ) :=
        mul_pos (by positivity) (Nat.cast_pos.mpr (rvColSum_pos hπ hm _ _))
      calc (1 / (K' * (Cmax : ℝ))) * (fvColSum π (γ ++ u) β : ℝ)⁻¹
          = (K' * (Cmax : ℝ) * (fvColSum π (γ ++ u) β : ℝ))⁻¹ := by
            field_simp [hK', hCmax_pos.ne',
              (Nat.cast_pos.mpr (rvColSum_pos hπ hm (γ ++ u) β)).ne']
        _ ≤ (fvColSum π (γ ++ u ++ extOf u) β : ℝ)⁻¹ :=
            (inv_le_inv₀ hpos2 hpos1).mpr (hcol_le u hu β)
    calc p₀ * rvCylWeight π γ
        ≤ p' * c_ret * rvCylWeight π γ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (rvCylWeight_pos hπ hm _).le
      _ = c_ret * (p' * rvCylWeight π γ) := by ring
      _ ≤ c_ret * ∑ u ∈ F, rvCylWeight π (γ ++ u) :=
          mul_le_mul_of_nonneg_left hF_wt hc_ret_pos.le
      _ = ∑ u ∈ F, c_ret * rvCylWeight π (γ ++ u) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ F, rvCylWeight π (γ ++ u ++ extOf u) :=
          Finset.sum_le_sum fun u hu ↦ hstep_wt u hu
  · intro x hx
    simp only [H, Finset.mem_image] at hx
    obtain ⟨u, _, rfl⟩ := hx
    set πu := fvPathPerm (γ ++ u) π
    set p := toPair πu
    have hfp : fromPair p = πu := rfl
    have hret := hσOf p ⟨γ ++ u, by rw [hfp]⟩
    refine ⟨u ++ σOf p, by simp; omega, by simp [extOf, p, πu, List.append_assoc], ?_⟩
    rw [← List.append_assoc, fvPathPerm_append]
    simpa [hfp] using hret.2
  · intro x hx δ
    simp only [H, Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨β₀, ?_⟩
    have h1 := hcol_le u hu δ
    have h2 := hF_up u hu δ
    have h3 : (fvColSum π (γ ++ (u ++ extOf u)) δ : ℝ) ≤
        K' * (Cmax : ℝ) * (fvColSum π (γ ++ u) δ : ℝ) := by
      simpa only [List.append_assoc] using h1
    calc (fvColSum π (γ ++ (u ++ extOf u)) δ : ℝ)
        ≤ K' * (Cmax : ℝ) * (fvColSum π (γ ++ u) δ : ℝ) := h3
      _ ≤ K' * (Cmax : ℝ) * (K' * M) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = R₀ * (fvColSum π γ β₀ : ℝ) := by dsimp only [R₀, M]; ring

/-- **Almost-Everywhere Infinitely Often Return to Any Cylinder**: for any irreducible
permutation pair `π` (`2 ≤ |𝒜|`) and any combinatorial path `γ₀`, for `rvConeMeasure 𝒜`-almost
every length vector `ℓ`, the orbit returns infinitely often to `(π, rvCylinder π γ₀)`. -/
theorem ae_infinitely_often_rvCylinder {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    ∀ᵐ ℓ ∂(rvConeMeasure 𝒜),
      ∀ N : ℕ, ∃ n ≥ N,
        rauzyVeechPermIter n π ℓ = π ∧
        rauzyVeechLenIter n π ℓ ∈ rvCylinder π γ₀ := by
  classical
  obtain ⟨p₀, R₀, hp₀_pos, hp₀_le, _, hHit⟩ := exists_uniform_hit_family hπ hm γ₀
  rw [ae_all_iff]
  intro N
  let Hit : List Bool → Prop := fun w ↦
    ∃ n, N ≤ n ∧ n + γ₀.length ≤ w.length ∧
      fvPathPerm (w.take n) π = π ∧ (w.drop n).take γ₀.length = γ₀
  let Miss : ℕ → Finset (List Bool) := fun L ↦ (boolWords L).filter fun w ↦ ¬ Hit w
  have hHit_mono : ∀ w v, Hit w → Hit (w ++ v) := by
    rintro w v ⟨n, hnN, hnlen, hp, hd⟩
    refine ⟨n, hnN, by simp; omega, ?_, ?_⟩
    · rwa [List.take_append_of_le_length (by omega)]
    · rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
      exact hd
  have hstep : ∀ L ≥ N, ∃ L' > L,
      ∑ z ∈ Miss L', rvCylWeight π z ≤ (1 - p₀) * ∑ w ∈ Miss L, rvCylWeight π w := by
    intro L hLN
    have hH_ex : ∀ w : List Bool, ∃ H : Finset (List Bool),
        (∀ u₁ ∈ H, ∀ u₂ ∈ H, u₁ ≠ u₂ → ¬ u₁ <+: u₂) ∧
        p₀ * rvCylWeight π w ≤ ∑ u ∈ H, rvCylWeight π (w ++ u) ∧
        ∀ u ∈ H, ∃ σ : List Bool,
          1 ≤ σ.length ∧ u = σ ++ γ₀ ∧ fvPathPerm (w ++ σ) π = π :=
      fun w ↦ by
        obtain ⟨H, h1, h2, h3, _⟩ := hHit w
        exact ⟨H, h1, h2, h3⟩
    choose Hof hHof using hH_ex
    let Mmax : ℕ := max 1 ((Miss L).sup fun w ↦ (Hof w).sup List.length)
    let L' := L + Mmax
    refine ⟨L', by dsimp only [L', Mmax]; omega, ?_⟩
    have hsum_L' : ∑ z ∈ Miss L', rvCylWeight π z ≤
        ∑ w ∈ Miss L, ∑ v ∈ (boolWords Mmax).filter (fun v ↦ ¬ Hit (w ++ v)),
          rvCylWeight π (w ++ v) := by
      have hsub : Miss L' ⊆ (Miss L).biUnion fun w ↦
          ((boolWords Mmax).filter fun v ↦ ¬ Hit (w ++ v)).image fun v ↦ w ++ v := by
        intro z hz
        obtain ⟨hzlen, hz_not⟩ := Finset.mem_filter.mp hz
        rw [mem_boolWords] at hzlen
        refine Finset.mem_biUnion.mpr ⟨z.take L, ?_, Finset.mem_image.mpr ⟨z.drop L, ?_,
          List.take_append_drop L z⟩⟩
        · refine Finset.mem_filter.mpr
            ⟨mem_boolWords.mpr (List.length_take_of_le (by omega)), ?_⟩
          intro hhit
          have hhit' := hHit_mono (z.take L) (z.drop L) hhit
          rw [List.take_append_drop] at hhit'
          exact hz_not hhit'
        · refine Finset.mem_filter.mpr ⟨mem_boolWords.mpr (by simp [hzlen, L']), ?_⟩
          simpa [List.take_append_drop] using hz_not
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ (rvCylWeight_pos hπ hm _).le) ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ List.append_cancel_left h)]
      · intro w₁ hw₁ w₂ hw₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨v₁, _, rfl⟩ := h1
        obtain ⟨v₂, _, heq⟩ := h2
        have hlen1 := mem_boolWords.mp (Finset.mem_filter.mp hw₁).1
        have hlen2 := mem_boolWords.mp (Finset.mem_filter.mp hw₂).1
        exact hne (List.append_inj_left heq.symm (hlen1.trans hlen2.symm))
    refine le_trans hsum_L' ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw_len : w.length = L := mem_boolWords.mp (Finset.mem_filter.mp hw).1
    obtain ⟨hH_pf, hH_wt, hH_ret⟩ := hHof w
    let hitExt : Finset (List Bool) :=
      (Hof w).biUnion fun u ↦ (boolWords (Mmax - u.length)).image fun r ↦ u ++ r
    have hhit_sub : hitExt ⊆ (boolWords Mmax).filter (fun v ↦ Hit (w ++ v)) := by
      intro v hv
      simp only [hitExt, Finset.mem_biUnion, Finset.mem_image, mem_boolWords] at hv
      obtain ⟨u, hu, r, hr, rfl⟩ := hv
      have hu_le : u.length ≤ Mmax := le_trans (Finset.le_sup hu)
        (le_trans (Finset.le_sup (f := fun w ↦ (Hof w).sup List.length) hw) (le_max_right _ _))
      refine Finset.mem_filter.mpr ⟨mem_boolWords.mpr (by simp [hr]; omega), ?_⟩
      obtain ⟨σ, hσ_pos, rfl, hσ_ret⟩ := hH_ret u hu
      refine ⟨L + σ.length, by omega, by simp [hw_len, hr]; omega, ?_, ?_⟩
      · have hassoc : w ++ (σ ++ γ₀ ++ r) = (w ++ σ) ++ (γ₀ ++ r) := by simp [List.append_assoc]
        rw [hassoc, List.take_left' (by simp [hw_len])]
        exact hσ_ret
      · have hassoc : w ++ (σ ++ γ₀ ++ r) = (w ++ σ) ++ (γ₀ ++ r) := by simp [List.append_assoc]
        rw [hassoc, List.drop_left' (by simp [hw_len]), List.take_left]
    have hhit_wt : p₀ * rvCylWeight π w ≤ ∑ v ∈ hitExt, rvCylWeight π (w ++ v) := by
      rw [Finset.sum_biUnion]
      · refine le_trans hH_wt (Finset.sum_le_sum fun u _ ↦ ?_)
        rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ List.append_cancel_left h)]
        simp_rw [← List.append_assoc]
        rw [sum_boolWords_rvCylWeight hπ hm (w ++ u)]
      · intro u₁ hu₁ u₂ hu₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨r₁, _, rfl⟩ := h1
        obtain ⟨r₂, _, heq⟩ := h2
        rcases le_total u₁.length u₂.length with hle | hle
        · apply hH_pf u₁ hu₁ u₂ hu₂ hne
          have htake := congrArg (List.take u₁.length) heq
          rw [List.take_append_of_le_length hle, List.take_left] at htake
          have h1 := List.take_append_drop u₁.length u₂
          rw [htake] at h1
          exact ⟨u₂.drop u₁.length, h1⟩
        · apply hH_pf u₂ hu₂ u₁ hu₁ (Ne.symm hne)
          have htake := congrArg (List.take u₂.length) heq
          rw [List.take_left, List.take_append_of_le_length hle] at htake
          have h1 := List.take_append_drop u₂.length u₁
          rw [← htake] at h1
          exact ⟨u₁.drop u₂.length, h1⟩
    have hsplit_v :
        (∑ v ∈ (boolWords Mmax).filter (fun v ↦ ¬ Hit (w ++ v)), rvCylWeight π (w ++ v)) +
        (∑ v ∈ (boolWords Mmax).filter (fun v ↦ Hit (w ++ v)), rvCylWeight π (w ++ v)) =
        rvCylWeight π w := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not,
        sum_boolWords_rvCylWeight hπ hm w Mmax]
    have hhit_le : ∑ v ∈ hitExt, rvCylWeight π (w ++ v) ≤
        ∑ v ∈ (boolWords Mmax).filter (fun v ↦ Hit (w ++ v)), rvCylWeight π (w ++ v) :=
      Finset.sum_le_sum_of_subset_of_nonneg hhit_sub fun _ _ _ ↦ (rvCylWeight_pos hπ hm _).le
    linarith
  have hseq : ∀ k : ℕ, ∃ L ≥ N, ∑ z ∈ Miss L, rvCylWeight π z ≤ (1 - p₀) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨N, le_rfl, ?_⟩
      calc ∑ z ∈ Miss N, rvCylWeight π z
          ≤ ∑ z ∈ boolWords N, rvCylWeight π z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ (rvCylWeight_pos hπ hm _).le
        _ = 1 := by simpa [rvCylWeight_nil] using sum_boolWords_rvCylWeight hπ hm [] N
        _ = (1 - p₀) ^ 0 := by simp
    | succ k ih =>
      obtain ⟨L, hLN, hle⟩ := ih
      obtain ⟨L', hL', hstep'⟩ := hstep L hLN
      refine ⟨L', by omega, ?_⟩
      calc ∑ z ∈ Miss L', rvCylWeight π z
          ≤ (1 - p₀) * ∑ z ∈ Miss L, rvCylWeight π z := hstep'
        _ ≤ (1 - p₀) * (1 - p₀) ^ k := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = (1 - p₀) ^ (k + 1) := by rw [pow_succ']
  choose Lseq hLseq_ge hLseq_le using hseq
  let BadSet : Set (𝒜 → ℝ) :=
    {ℓ | ¬ ∃ n ≥ N, rauzyVeechPermIter n π ℓ = π ∧
      rauzyVeechLenIter n π ℓ ∈ rvCylinder π γ₀}
  rw [ae_iff]
  change rvConeMeasure 𝒜 BadSet = 0
  have hsub_k : ∀ k, BadSet ∩ {ℓ | IsInfinitelyRauzyInducible π ℓ} ⊆
      ⋃ z ∈ Miss (Lseq k), rvCylinder π z := by
    intro k ℓ ⟨hbad, hinf⟩
    refine Set.mem_iUnion₂.mpr ⟨rvOrbitWord π ℓ (Lseq k), ?_,
      mem_rvCylinder_rvOrbitWord hπ hm hinf (Lseq k)⟩
    refine Finset.mem_filter.mpr
      ⟨mem_boolWords.mpr (rvOrbitWord_length π ℓ (Lseq k)), ?_⟩
    rintro ⟨n, hnN, hnlen, hperm, hdrop⟩
    apply hbad
    refine ⟨n, hnN, ?_, ?_⟩
    · have htake : (rvOrbitWord π ℓ (Lseq k)).take n = rvOrbitWord π ℓ n :=
        rvOrbitWord_take π ℓ (by rw [rvOrbitWord_length] at hnlen; omega)
      rw [← (rvOrbitWord_perm_mat hinf n).1, ← htake, hperm]
    · have htake_full : rvOrbitWord π ℓ (n + γ₀.length) = rvOrbitWord π ℓ n ++ γ₀ := by
        have hlen_le : n + γ₀.length ≤ Lseq k := by
          rw [rvOrbitWord_length] at hnlen; omega
        rw [← rvOrbitWord_take π ℓ hlen_le,
          ← rvOrbitWord_take π ℓ (by omega : n ≤ Lseq k)]
        have hsplit := List.take_add (l := rvOrbitWord π ℓ (Lseq k)) (i := n) (j := γ₀.length)
        rw [hsplit, hdrop]
      have hperm_n : rauzyVeechPermIter n π ℓ = π := by
        have htake : (rvOrbitWord π ℓ (Lseq k)).take n = rvOrbitWord π ℓ n :=
          rvOrbitWord_take π ℓ (by rw [rvOrbitWord_length] at hnlen; omega)
        rw [← (rvOrbitWord_perm_mat hinf n).1, ← htake, hperm]
      have hlen_n_eq : rauzyVeechLenIter n π ℓ =
          (fvPathMat γ₀ π).map (Int.cast : ℤ → ℝ) *ᵥ
            rauzyVeechLenIter (n + γ₀.length) π ℓ := by
        have hcoc1 := hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le n)
        have hcoc2 := hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le (n + γ₀.length))
        simp only [rauzyVeechLenIter_zero] at hcoc1 hcoc2
        have hmat1 := (rvOrbitWord_perm_mat hinf n).2
        have hmat2 := (rvOrbitWord_perm_mat hinf (n + γ₀.length)).2
        rw [← hmat1] at hcoc1
        rw [← hmat2, htake_full, fvPathMat_append,
          (rvOrbitWord_perm_mat hinf n).1, hperm_n] at hcoc2
        have hmap :
            (fvPathMat (rvOrbitWord π ℓ n) π *
              fvPathMat γ₀ π).map (Int.cast : ℤ → ℝ) =
            (fvPathMat (rvOrbitWord π ℓ n) π).map (Int.cast : ℤ → ℝ) *
            (fvPathMat γ₀ π).map (Int.cast : ℤ → ℝ) := by
          ext i j; simp [Matrix.mul_apply]
        rw [hmap, ← Matrix.mulVec_mulVec] at hcoc2
        set A := (fvPathMat (rvOrbitWord π ℓ n) π).map (Int.cast : ℤ → ℝ)
        have hdet : A.det = 1 := by
          have h1 : A.det = ((fvPathMat (rvOrbitWord π ℓ n) π).det : ℝ) := by
            simpa [A] using (RingHom.map_det (Int.castRingHom ℝ)
              (fvPathMat (rvOrbitWord π ℓ n) π)).symm
          rw [h1, det_fvPathMat hπ hm _, Int.cast_one]
        have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hdet]; exact isUnit_one)
        have heq := congrArg (A⁻¹ *ᵥ ·) (hcoc1.trans hcoc2.symm)
        simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv] using heq
      exact ⟨rauzyVeechLenIter (n + γ₀.length) π ℓ,
        hinf.isPosLengthVec hπ hm (n + γ₀.length), hlen_n_eq.symm⟩
  have hgood_zero :
      rvConeMeasure 𝒜 (BadSet ∩ {ℓ | IsInfinitelyRauzyInducible π ℓ}) = 0 := by
    have hle_k : ∀ k,
        rvConeMeasure 𝒜 (BadSet ∩ {ℓ | IsInfinitelyRauzyInducible π ℓ}) ≤
          ENNReal.ofReal ((1 - p₀) ^ k) := by
      intro k
      calc rvConeMeasure 𝒜 (BadSet ∩ {ℓ | IsInfinitelyRauzyInducible π ℓ})
          ≤ rvConeMeasure 𝒜 (⋃ z ∈ Miss (Lseq k), rvCylinder π z) :=
            measure_mono (hsub_k k)
        _ ≤ ∑ z ∈ Miss (Lseq k), rvConeMeasure 𝒜 (rvCylinder π z) :=
            measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal (∑ z ∈ Miss (Lseq k), rvCylWeight π z) := by
            simp_rw [rvConeMeasure_rvCylinder hπ hm]
            rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ (rvCylWeight_pos hπ hm z).le]
        _ ≤ ENNReal.ofReal ((1 - p₀) ^ k) := ENNReal.ofReal_le_ofReal (hLseq_le k)
    have htend : Tendsto (fun k ↦ ENNReal.ofReal ((1 - p₀) ^ k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle_k))
  have hcompl_zero :
      rvConeMeasure 𝒜 (BadSet ∩ {ℓ | ¬ IsInfinitelyRauzyInducible π ℓ}) = 0 :=
    measure_mono_null Set.inter_subset_right
      (ae_iff.mp (ae_isInfinitelyRauzyInducible_rvConeMeasure hπ hm))
  have hunion : BadSet = (BadSet ∩ {ℓ | IsInfinitelyRauzyInducible π ℓ}) ∪
      (BadSet ∩ {ℓ | ¬ IsInfinitelyRauzyInducible π ℓ}) := by
    ext ℓ
    constructor
    · intro hb
      by_cases h : IsInfinitelyRauzyInducible π ℓ
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  rw [hunion]
  exact measure_union_null hgood_zero hcompl_zero

/-- Lebesgue-measure version of `ae_infinitely_often_rvCylinder` on `{x | IsPosLengthVec x}`. -/
theorem ae_infinitely_often_rvCylinder_volume {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
      ∀ N : ℕ, ∃ n ≥ N,
        rauzyVeechPermIter n π ℓ = π ∧
        rauzyVeechLenIter n π ℓ ∈ rvCylinder π γ₀ :=
  volume_restrict_posLengthSet_ac_rvConeMeasure.ae_le
    (ae_infinitely_often_rvCylinder hπ hm γ₀)

end SupermartingaleRecurrence

end Dynamics

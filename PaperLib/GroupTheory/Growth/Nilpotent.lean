module

public import PaperLib.GroupTheory.Growth.Basic
public import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.MarkedGroup.Orderable

/-!
# Nilpotent Word Growth, Wolf's Polynomial Growth Theorem, and Bass–Guivarc'h Archetypes

Lower-central commutator filtration via Hall's three-subgroups lemma, Wolf's polynomial growth
theorem (1968) via weighted Hall–Bass commutator collection, exact degree-`d` polynomial growth of
`(Fin d → Multiplicative ℤ)`, and exact homogeneous quartic growth `n ^ 4` of
`TauCeti.HeisenbergGroup ℤ` (Bass–Guivarc'h degree `1 * 2 + 2 * 1 = 4 > 3`).

## Main declarations

* `Subgroup.commutatorElement_mem_lowerCentralSeries_add`: element-level three-subgroups commutator
  filtration on the zero-indexed lower central series.
* `Group.exists_wordGrowth_le_pow_of_lowerCentralSeries_eq_bot`,
  `Group.instHasPolynomialGrowthOfFGOfIsNilpotent`, `Group.HasPolynomialGrowth.of_fg_isNilpotent`,
  `Group.HasSubexponentialGrowth.of_fg_isNilpotent`: Wolf's polynomial word-growth theorem via
  weighted Hall–Bass commutator collection.
* `Group.freeAbelianStdGenFinset`, `Group.growthEquiv_wordGrowth_freeAbelianStdGenFinset`,
  `Group.growthEquiv_wordGrowth_freeAbelianStdGenFinset_iff`: exact degree-`d` polynomial growth of
  `(Fin d → Multiplicative ℤ)`.
* `TauCeti.HeisenbergGroup.stdGenFinset`, `TauCeti.HeisenbergGroup.stdGenX_ne_one`,
  `TauCeti.HeisenbergGroup.nontrivial_int`, `TauCeti.HeisenbergGroup.instFGInt`,
  `TauCeti.HeisenbergGroup.growthEquiv_wordGrowth_stdGenFinset`,
  `TauCeti.HeisenbergGroup.not_growthEquiv_wordGrowth_stdGenFinset_pow`,
  `TauCeti.HeisenbergGroup.exists_nontrivial_nonabelian_nilpotent_hasPolynomialGrowth`: exact
  homogeneous quartic word growth `n ^ 4` and `[Nontrivial]` non-abelian nilpotent witness
  `TauCeti.HeisenbergGroup ℤ`.

## References

* Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu, *The nonexistence of expansive actions on
  Suslinian continua by groups of subexponential growth*, arXiv:2104.06156 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise

namespace Subgroup
/-! ### Three-Subgroups Commutator Filtration of the Lower Central Series -/
section LowerCentralFiltration
variable {G : Type*} [Group G]
/-- Element-level lower-central commutator filtration: if `x ∈ γ_i(G)` and `y ∈ γ_j(G)`, then
`⁅x, y⁆ ∈ γ_{i + j + 1}(G)`. -/
theorem commutatorElement_mem_lowerCentralSeries_add {i j : ℕ} {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries j) :
    ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) :=
  commutator_lowerCentralSeries_le ⊤ i j (commutator_mem_commutator hx hy)
end LowerCentralFiltration
end Subgroup

namespace Group
/-! ### Wolf's Polynomial Growth Theorem via Hall–Bass Weighted Commutator Collection -/
section DecidableHallBass
variable {G : Type*} [Group G] [DecidableEq G]
private def hallBassWeightFinset (S : Finset G) : ℕ → Finset G
  | 0 => ∅
  | 1 => symmUnitFinset S
  | w + 2 =>
    (Finset.Icc 1 (w + 1)).attach.biUnion fun ⟨p, hp⟩ ↦
      have _hp_lt : p < w + 2 := by have := (Finset.mem_Icc.mp hp).2; omega
      have _hq_lt : w + 2 - p < w + 2 := by have := (Finset.mem_Icc.mp hp).1; omega
      (hallBassWeightFinset S p ×ˢ hallBassWeightFinset S (w + 2 - p)).biUnion fun xy ↦
        {⁅xy.1, xy.2⁆, ⁅xy.1, xy.2⁆⁻¹}
termination_by w => w

private lemma hallBassWeightFinset_add_two (S : Finset G) (w : ℕ) :
    hallBassWeightFinset S (w + 2) = (Finset.Icc 1 (w + 1)).biUnion fun p ↦
      (hallBassWeightFinset S p ×ˢ hallBassWeightFinset S (w + 2 - p)).biUnion fun xy ↦
        {⁅xy.1, xy.2⁆, ⁅xy.1, xy.2⁆⁻¹} := by
  rw [hallBassWeightFinset]
  ext x; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩⟩

private lemma commutatorElement_mem_hallBassWeightFinset {S : Finset G} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {x y : G}
    (hx : x ∈ hallBassWeightFinset S p) (hy : y ∈ hallBassWeightFinset S q) :
    ⁅x, y⁆ ∈ hallBassWeightFinset S (p + q) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p + q = k + 2 := ⟨p + q - 2, by omega⟩
  rw [hk, hallBassWeightFinset_add_two]
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp, by omega⟩,
    Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, ?_⟩, by simp⟩⟩
  rwa [show k + 2 - p = q by omega]

private lemma inv_mem_hallBassWeightFinset {S : Finset G} :
    ∀ {w : ℕ} {x : G}, x ∈ hallBassWeightFinset S w → x⁻¹ ∈ hallBassWeightFinset S w
  | 0, _, hx => by rw [hallBassWeightFinset] at hx; simp at hx
  | 1, _, hx => by
    rw [hallBassWeightFinset] at hx ⊢; rw [← inv_symmUnitFinset]; exact Finset.inv_mem_inv hx
  | w + 2, _, hx => by
    rw [hallBassWeightFinset_add_two] at hx ⊢
    obtain ⟨p, hp, hxy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨xy, hprod, hpair⟩ := Finset.mem_biUnion.mp hxy
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨xy, hprod, ?_⟩⟩
    rcases Finset.mem_insert.mp hpair with rfl | hinv
    · simp
    · rw [Finset.mem_singleton.mp hinv, inv_inv]; simp

private lemma mem_lowerCentralSeries_of_mem_hallBassWeightFinset {S : Finset G} :
    ∀ {w : ℕ}, 1 ≤ w → ∀ {x : G}, x ∈ hallBassWeightFinset S w →
      x ∈ (⊤ : Subgroup G).lowerCentralSeries (w - 1) := by
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw x hx; rcases w with _ | _ | w
    · omega
    · simp
    · rw [hallBassWeightFinset_add_two] at hx
      obtain ⟨p, hp_mem, hxy⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hp1, hpw⟩ := Finset.mem_Icc.mp hp_mem
      obtain ⟨⟨u, v⟩, hprod, hpair⟩ := Finset.mem_biUnion.mp hxy
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hprod
      have hcomm : ⁅u, v⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (w + 1) := by
        have hmem := Subgroup.commutatorElement_mem_lowerCentralSeries_add
          (ih p (by omega) hp1 hu) (ih (w + 2 - p) (by omega) (by omega) hv)
        rwa [show p - 1 + (w + 2 - p - 1) + 1 = w + 1 by omega] at hmem
      change x ∈ (⊤ : Subgroup G).lowerCentralSeries (w + 1)
      exact (Finset.mem_insert.mp hpair).elim (fun h ↦ h ▸ hcomm)
        (fun hinv ↦ Finset.mem_singleton.mp hinv ▸ Subgroup.inv_mem _ hcomm)

private lemma commute_of_mem_hallBassWeightFinset_of_gt {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hgt : c < p + q) {x y : G}
    (hx : x ∈ hallBassWeightFinset S p) (hy : y ∈ hallBassWeightFinset S q) :
    x * y = y * x := by
  have hcomm := Subgroup.commutatorElement_mem_lowerCentralSeries_add
    (mem_lowerCentralSeries_of_mem_hallBassWeightFinset hp hx)
    (mem_lowerCentralSeries_of_mem_hallBassWeightFinset hq hy)
  have hbot : ⁅x, y⁆ ∈ (⊥ : Subgroup G) :=
    hc ▸ Subgroup.lowerCentralSeries_antitone ⊤ (by omega) hcomm
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hbot)

private noncomputable def hallBassLetters (S : Finset G) (c : ℕ) : List (G × ℕ) :=
  (List.range c).flatMap fun k ↦ (hallBassWeightFinset S (k + 1)).toList.map fun g ↦ (g, k + 1)

private lemma mem_hallBassLetters_iff {S : Finset G} {c : ℕ} {p : G × ℕ} :
    p ∈ hallBassLetters S c ↔ 1 ≤ p.2 ∧ p.2 ≤ c ∧ p.1 ∈ hallBassWeightFinset S p.2 := by
  rcases p with ⟨g, w⟩
  simp only [hallBassLetters, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hkc, x, hx, rfl, rfl⟩; exact ⟨by omega, by omega, hx⟩
  · rintro ⟨hw1, hwc, hg⟩
    exact ⟨w - 1, by omega, g, by rwa [show w - 1 + 1 = w by omega], rfl, by omega⟩

private lemma hallBassLetters_weight_bounds {S : Finset G} {c : ℕ}
    (idx : Fin (hallBassLetters S c).length) :
    1 ≤ ((hallBassLetters S c).get idx).2 ∧ ((hallBassLetters S c).get idx).2 ≤ c ∧
      ((hallBassLetters S c).get idx).1 ∈
        hallBassWeightFinset S ((hallBassLetters S c).get idx).2 :=
  mem_hallBassLetters_iff.mp (List.get_mem (hallBassLetters S c) idx)

private lemma lt_of_weight_lt_hallBassLetters {S : Finset G} {c : ℕ}
    {i j : Fin (hallBassLetters S c).length}
    (hw : ((hallBassLetters S c).get i).2 < ((hallBassLetters S c).get j).2) : i < j := by
  have hpw : List.Pairwise (fun a b : G × ℕ ↦ a.2 ≤ b.2) (hallBassLetters S c) := by
    have haux : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
        List.Pairwise (fun a b : G × ℕ ↦ a.2 ≤ b.2)
          (l.flatMap fun k ↦ (hallBassWeightFinset S (k + 1)).toList.map fun g ↦ (g, k + 1)) := by
      intro l hl; induction hl with
      | nil => simp
      | @cons k _ hrel _ ih =>
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl), ih,
          fun a ha b hb ↦ ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨k', hk', hb'⟩ := List.mem_flatMap.mp hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'
        exact Nat.succ_le_succ (hrel k' hk')
    exact haux (List.range c) (List.pairwise_lt_range.imp le_of_lt)
  by_contra! hge
  exact (lt_or_eq_of_le hge).elim (fun hlt ↦ hw.not_ge (List.pairwise_iff_get.mp hpw j i hlt))
    (fun heq ↦ lt_irrefl _ (heq ▸ hw))

private lemma exists_fin_hallBassLetters {S : Finset G} {c w : ℕ} {g : G}
    (hw1 : 1 ≤ w) (hwc : w ≤ c) (hg : g ∈ hallBassWeightFinset S w) :
    ∃ idx : Fin (hallBassLetters S c).length, (hallBassLetters S c).get idx = (g, w) :=
  List.mem_iff_get.mp (mem_hallBassLetters_iff.mpr ⟨hw1, hwc, hg⟩)
end DecidableHallBass

section FormalWords
private def weightCount {α : Type*} (L : List (α × ℕ)) (w : ℕ) (W : List (Fin L.length)) : ℕ :=
  W.countP fun idx ↦ (L.get idx).2 == w

private lemma weightCount_cons {α : Type*} (L : List (α × ℕ)) (w : ℕ) (idx : Fin L.length)
    (W : List (Fin L.length)) :
    weightCount L w (idx :: W) = weightCount L w W + if (L.get idx).2 = w then 1 else 0 := by
  simp only [weightCount, List.countP_cons, beq_iff_eq]

private lemma weightCount_append {α : Type*} (L : List (α × ℕ)) (w : ℕ)
    (W₁ W₂ : List (Fin L.length)) :
    weightCount L w (W₁ ++ W₂) = weightCount L w W₁ + weightCount L w W₂ := by
  simp [weightCount, List.countP_append]

private lemma count_le_weightCount {α : Type*} (L : List (α × ℕ)) (t : Fin L.length)
    (W : List (Fin L.length)) : W.count t ≤ weightCount L (L.get t).2 W := by
  induction W with
  | nil => simp [weightCount]
  | cons idx W ih =>
    rw [List.count_cons, weightCount_cons]
    by_cases h : idx = t
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · rw [beq_false_of_ne h]
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
        ih.trans (Nat.le_add_right _ _)

private lemma split_at_first_occurrence {α : Type*} (t : α) :
    ∀ W : List α, t ∈ W → ∃ pref suff : List α, W = pref ++ t :: suff ∧ ∀ x ∈ pref, x ≠ t
  | [], h => (List.not_mem_nil h).elim
  | x :: xs, h => by
    classical
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], xs, rfl, fun _ hy ↦ (List.not_mem_nil hy).elim⟩
    · obtain ⟨pref, suff, rfl, hne⟩ :=
        split_at_first_occurrence t xs ((List.mem_cons.mp h).resolve_left (Ne.symm hxt))
      exact ⟨x :: pref, suff, rfl, fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hxt) (hne y)⟩

private def evalFormalWord {G : Type*} [Group G] (L : List (G × ℕ))
    (W : List (Fin L.length)) : G := (W.map fun idx ↦ (L.get idx).1).prod

private lemma evalFormalWord_cons {G : Type*} [Group G] (L : List (G × ℕ)) (idx : Fin L.length)
    (W : List (Fin L.length)) :
    evalFormalWord L (idx :: W) = (L.get idx).1 * evalFormalWord L W := by
  simp [evalFormalWord]

private lemma evalFormalWord_append {G : Type*} [Group G] (L : List (G × ℕ))
    (W₁ W₂ : List (Fin L.length)) :
    evalFormalWord L (W₁ ++ W₂) = evalFormalWord L W₁ * evalFormalWord L W₂ := by
  simp [evalFormalWord]

private def nextWeightBound (K : ℕ → ℕ) (wt : ℕ) : ℕ → ℕ
  | w =>
    if hw : w ≤ wt ∨ wt = 0 then K w
    else
      have _hdec : w - wt < w := by omega
      K w + K wt * nextWeightBound K wt (w - wt)
termination_by w => w

private lemma weightCount_seq_le_nextWeightBound {α : Type*} (L : List (α × ℕ))
    {wt k n : ℕ} (hwt : 1 ≤ wt) {K : ℕ → ℕ} (hk : k ≤ K wt * n ^ wt)
    (seq : Fin (k + 1) → List (Fin L.length))
    (h0 : ∀ w : ℕ, 1 ≤ w → weightCount L w (seq 0) ≤ K w * n ^ w)
    (hlow : ∀ j : Fin k, ∀ w : ℕ, w ≤ wt →
      weightCount L w (seq j.succ) ≤ weightCount L w (seq j.castSucc))
    (hhigh : ∀ j : Fin k, ∀ w : ℕ, wt < w →
      weightCount L w (seq j.succ) ≤
        weightCount L w (seq j.castSucc) + weightCount L (w - wt) (seq j.castSucc)) :
    ∀ w : ℕ, 1 ≤ w → ∀ i : Fin (k + 1),
      weightCount L w (seq i) ≤ nextWeightBound K wt w * n ^ w := by
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw1 i; by_cases hle : w ≤ wt
    · rw [nextWeightBound, dite_eq_left (Or.inl hle)]
      exact Fin.induction (h0 w hw1) (fun j hj ↦ (hlow j w hle).trans hj) i
    · push Not at hle
      have hnot : ¬ (w ≤ wt ∨ wt = 0) := by omega
      rw [nextWeightBound, dite_eq_right hnot]
      have hprev : ∀ j : Fin k,
          weightCount L (w - wt) (seq j.castSucc) ≤ nextWeightBound K wt (w - wt) * n ^ (w - wt) :=
        fun j ↦ ih (w - wt) (by omega) (by omega) j.castSucc
      have hstep : ∀ i : Fin (k + 1), weightCount L w (seq i) ≤
          K w * n ^ w + (i : ℕ) * (nextWeightBound K wt (w - wt) * n ^ (w - wt)) :=
        Fin.induction (by simpa using h0 w hw1) fun j hj ↦
          (hhigh j w hle).trans ((Nat.add_le_add hj (hprev j)).trans_eq
            (by rw [Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, Nat.add_assoc]))
      have hi_le : (i : ℕ) ≤ K wt * n ^ wt := (Nat.le_of_lt_succ i.isLt).trans hk
      have hpow_eq : n ^ wt * n ^ (w - wt) = n ^ w := by rw [← pow_add, Nat.add_sub_of_le hle.le]
      exact (hstep i).trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) _).trans_eq
        ((by ring : K w * n ^ w + (K wt * n ^ wt) * (nextWeightBound K wt (w - wt) * n ^ (w - wt)) =
          K w * n ^ w + (K wt * nextWeightBound K wt (w - wt)) * (n ^ wt * n ^ (w - wt))).trans
          (by rw [hpow_eq, Nat.add_mul])))
end FormalWords

section CollectionPulls
variable {G : Type*} [Group G] [DecidableEq G]
private lemma single_pull_prefix {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (t : Fin (hallBassLetters S c).length) :
    ∀ pref : List (Fin (hallBassLetters S c).length), (∀ idx ∈ pref, t < idx) →
      ∃ pref' : List (Fin (hallBassLetters S c).length),
        evalFormalWord (hallBassLetters S c) pref * ((hallBassLetters S c).get t).1 =
          ((hallBassLetters S c).get t).1 * evalFormalWord (hallBassLetters S c) pref' ∧
        (∀ idx ∈ pref', t < idx) ∧
        (∀ w : ℕ, w ≤ ((hallBassLetters S c).get t).2 →
          weightCount (hallBassLetters S c) w pref' ≤ weightCount (hallBassLetters S c) w pref) ∧
        (∀ w : ℕ, ((hallBassLetters S c).get t).2 < w →
          weightCount (hallBassLetters S c) w pref' ≤ weightCount (hallBassLetters S c) w pref +
            weightCount (hallBassLetters S c) (w - ((hallBassLetters S c).get t).2) pref)
  | [], _ => ⟨[], by simp [evalFormalWord], fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [weightCount]⟩
  | s :: rest, hlt => by
    have hs_gt : t < s := hlt s List.mem_cons_self
    obtain ⟨rest', heval_rest, hgt_rest, hle_low, hle_high⟩ :=
      single_pull_prefix hc t rest fun idx hidx ↦ hlt idx (List.mem_cons_of_mem s hidx)
    obtain ⟨ws1, _, hgs⟩ := hallBassLetters_weight_bounds s
    obtain ⟨wt1, _, hgt_mem⟩ := hallBassLetters_weight_bounds t
    by_cases hsum : ((hallBassLetters S c).get s).2 + ((hallBassLetters S c).get t).2 ≤ c
    · obtain ⟨r, hr⟩ := exists_fin_hallBassLetters (by omega) hsum
        (commutatorElement_mem_hallBassWeightFinset ws1 wt1
          (inv_mem_hallBassWeightFinset hgs) (inv_mem_hallBassWeightFinset hgt_mem))
      have hr2 := congrArg Prod.snd hr
      have hr_gt : t < r := lt_of_weight_lt_hallBassLetters (by omega)
      refine ⟨s :: r :: rest', ?_, ?_, ?_, ?_⟩
      · have hcomm_id : ∀ u v : G, u * v = v * u * ⁅u⁻¹, v⁻¹⁆ := fun u v ↦ by
          simp [commutatorElement_def, mul_assoc]
        rw [evalFormalWord_cons, mul_assoc, heval_rest, ← mul_assoc,
          hcomm_id ((hallBassLetters S c).get s).1 ((hallBassLetters S c).get t).1,
          evalFormalWord_cons, evalFormalWord_cons, congrArg Prod.fst hr]
        simp only [mul_assoc]
      · exact fun idx hidx ↦ (List.mem_cons.mp hidx).elim (fun h ↦ h ▸ hs_gt) fun h1 ↦
          (List.mem_cons.mp h1).elim (fun h ↦ h ▸ hr_gt) (hgt_rest idx)
      · intro w hw; rw [weightCount_cons, weightCount_cons, weightCount_cons, hr2]
        have := hle_low w hw; split_ifs <;> omega
      · intro w hw
        rw [weightCount_cons, weightCount_cons, weightCount_cons, weightCount_cons, hr2]
        have := hle_high w hw; split_ifs <;> omega
    · push Not at hsum
      have hcommute : ((hallBassLetters S c).get s).1 * ((hallBassLetters S c).get t).1 =
          ((hallBassLetters S c).get t).1 * ((hallBassLetters S c).get s).1 := by
        have h1 := congrArg Inv.inv (commute_of_mem_hallBassWeightFinset_of_gt hc ws1 wt1 hsum
          (inv_mem_hallBassWeightFinset hgs) (inv_mem_hallBassWeightFinset hgt_mem))
        simpa only [mul_inv_rev, inv_inv] using h1.symm
      refine ⟨s :: rest', ?_, ?_, ?_, ?_⟩
      · rw [evalFormalWord_cons, mul_assoc, heval_rest, ← mul_assoc, hcommute,
          evalFormalWord_cons, mul_assoc]
      · exact fun idx hidx ↦ (List.mem_cons.mp hidx).elim (fun h ↦ h ▸ hs_gt) (hgt_rest idx)
      · intro w hw; rw [weightCount_cons, weightCount_cons]
        exact Nat.add_le_add_right (hle_low w hw) _
      · intro w hw; rw [weightCount_cons, weightCount_cons, weightCount_cons]
        have := hle_high w hw; split_ifs <;> omega

private lemma single_pull_word {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (t : Fin (hallBassLetters S c).length)
    (W : List (Fin (hallBassLetters S c).length)) (hge : ∀ idx ∈ W, t ≤ idx) (hmem : t ∈ W) :
    ∃ W' : List (Fin (hallBassLetters S c).length),
      evalFormalWord (hallBassLetters S c) W =
        ((hallBassLetters S c).get t).1 * evalFormalWord (hallBassLetters S c) W' ∧
      (∀ idx ∈ W', t ≤ idx) ∧ W'.count t + 1 = W.count t ∧
      (∀ w : ℕ, w ≤ ((hallBassLetters S c).get t).2 →
        weightCount (hallBassLetters S c) w W' ≤ weightCount (hallBassLetters S c) w W) ∧
      (∀ w : ℕ, ((hallBassLetters S c).get t).2 < w →
        weightCount (hallBassLetters S c) w W' ≤ weightCount (hallBassLetters S c) w W +
          weightCount (hallBassLetters S c) (w - ((hallBassLetters S c).get t).2) W) := by
  obtain ⟨pref, suff, rfl, hne⟩ := split_at_first_occurrence t W hmem
  obtain ⟨pref', heval, hgt_pref', hlow, hhigh⟩ := single_pull_prefix hc t pref fun idx hidx ↦
    lt_of_le_of_ne (hge idx (List.mem_append_left _ hidx)) (hne idx hidx).symm
  refine ⟨pref' ++ suff, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalFormalWord_append, evalFormalWord_cons, ← mul_assoc, heval, mul_assoc,
      evalFormalWord_append]
  · exact fun idx hidx ↦ (List.mem_append.mp hidx).elim (fun hp ↦ (hgt_pref' idx hp).le)
      (fun hs ↦ hge idx (List.mem_append_right _ (List.mem_cons_of_mem t hs)))
  · have hp0 : pref.count t = 0 := List.count_eq_zero.mpr fun ht ↦ hne t ht rfl
    have hp0' : pref'.count t = 0 := List.count_eq_zero.mpr fun ht ↦ (hgt_pref' t ht).ne' rfl
    rw [List.count_append, List.count_append, List.count_cons_self, hp0, hp0']; omega
  · intro w hw; rw [weightCount_append, weightCount_append, weightCount_cons]
    have := hlow w hw; split_ifs <;> omega
  · intro w hw
    rw [weightCount_append, weightCount_append, weightCount_append, weightCount_cons,
      weightCount_cons]
    have := hhigh w hw; split_ifs <;> omega

private lemma collect_index_aux {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (t : Fin (hallBassLetters S c).length) :
    ∀ (k : ℕ) (W : List (Fin (hallBassLetters S c).length)),
      W.count t = k → (∀ idx ∈ W, t ≤ idx) →
      ∃ seq : Fin (k + 1) → List (Fin (hallBassLetters S c).length),
        seq 0 = W ∧
        evalFormalWord (hallBassLetters S c) W = ((hallBassLetters S c).get t).1 ^ k *
          evalFormalWord (hallBassLetters S c) (seq (Fin.last k)) ∧
        (∀ idx ∈ seq (Fin.last k), t < idx) ∧
        (∀ j : Fin k, ∀ w : ℕ, w ≤ ((hallBassLetters S c).get t).2 →
          weightCount (hallBassLetters S c) w (seq j.succ) ≤
            weightCount (hallBassLetters S c) w (seq j.castSucc)) ∧
        (∀ j : Fin k, ∀ w : ℕ, ((hallBassLetters S c).get t).2 < w →
          weightCount (hallBassLetters S c) w (seq j.succ) ≤
            weightCount (hallBassLetters S c) w (seq j.castSucc) +
              weightCount (hallBassLetters S c)
                (w - ((hallBassLetters S c).get t).2) (seq j.castSucc))
  | 0, W, hcnt, hge => ⟨fun _ ↦ W, rfl, by simp, fun idx hidx ↦ lt_of_le_of_ne (hge idx hidx)
      (fun heq ↦ List.count_eq_zero.mp hcnt (heq ▸ hidx)), fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | k + 1, W, hcnt, hge => by
    obtain ⟨W', heval1, hge', hcnt', hlow1, hhigh1⟩ :=
      single_pull_word hc t W hge (List.count_pos_iff.mp (by omega))
    obtain ⟨seq', hseq0, heval_k, hgt_last, hlow_k, hhigh_k⟩ :=
      collect_index_aux hc t k W' (by omega) hge'
    have hlast_eq : @Fin.cons (k + 1) (fun _ ↦ List (Fin (hallBassLetters S c).length))
        W seq' (Fin.last (k + 1)) = seq' (Fin.last k) := by rw [← Fin.succ_last k, Fin.cons_succ]
    refine ⟨Fin.cons W seq', rfl, by rw [heval1, heval_k, pow_succ', mul_assoc, hlast_eq],
      hlast_eq ▸ hgt_last, fun j w hw ↦ ?_, fun j w hw ↦ ?_⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hseq0] using hlow1 w hw
      · simpa only [Fin.cons_succ, Fin.castSucc_succ] using hlow_k i w hw
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hseq0] using hhigh1 w hw
      · simpa only [Fin.cons_succ, Fin.castSucc_succ] using hhigh_k i w hw

private lemma collect_from_step (S : Finset G) {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) :
    ∀ m : ℕ, m ≤ (hallBassLetters S c).length →
      ∀ K : ℕ → ℕ, ∃ C_exp : Fin (hallBassLetters S c).length → ℕ,
        ∀ (n : ℕ) (W : List (Fin (hallBassLetters S c).length)),
          (∀ idx ∈ W, (hallBassLetters S c).length - m ≤ (idx : ℕ)) →
          (∀ w : ℕ, 1 ≤ w → weightCount (hallBassLetters S c) w W ≤ K w * n ^ w) →
          ∃ e : Fin (hallBassLetters S c).length → ℕ,
            (∀ i : Fin (hallBassLetters S c).length,
              (hallBassLetters S c).length - m ≤ (i : ℕ) →
                e i ≤ C_exp i * n ^ ((hallBassLetters S c).get i).2) ∧
            evalFormalWord (hallBassLetters S c) W =
              ((List.finRange (hallBassLetters S c).length).drop
                ((hallBassLetters S c).length - m) |>.map
                  fun i ↦ ((hallBassLetters S c).get i).1 ^ e i).prod
  | 0, _, _ => by
    refine ⟨fun _ ↦ 0, fun _ W hge _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_le _, ?_⟩⟩
    cases W with
    | nil => simp [evalFormalWord]
    | cons idx _ => exact absurd (hge idx List.mem_cons_self) (by have := idx.isLt; omega)
  | m + 1, hm, K => by
    let M : ℕ := (hallBassLetters S c).length
    let t : Fin M := ⟨M - (m + 1), by omega⟩
    let wt : ℕ := ((hallBassLetters S c).get t).2
    obtain ⟨wt1, _, _⟩ := hallBassLetters_weight_bounds t
    obtain ⟨C_tail, htail⟩ := collect_from_step S hc m (Nat.le_of_succ_le hm) (nextWeightBound K wt)
    let C_exp : Fin M → ℕ := fun i ↦ if i = t then K wt else C_tail i
    refine ⟨C_exp, fun n W hge hbd ↦ ?_⟩
    have het_le : W.count t ≤ K wt * n ^ wt :=
      (count_le_weightCount (hallBassLetters S c) t W).trans (hbd wt wt1)
    obtain ⟨seq, hseq0, heval_t, hgt_t, hlow, hhigh⟩ :=
      collect_index_aux hc t (W.count t) W rfl fun idx hidx ↦ Fin.le_def.mpr (hge idx hidx)
    let W' := seq (Fin.last (W.count t))
    have hbd' : ∀ w : ℕ, 1 ≤ w →
        weightCount (hallBassLetters S c) w W' ≤ nextWeightBound K wt w * n ^ w :=
      fun w hw1 ↦ weightCount_seq_le_nextWeightBound (hallBassLetters S c) wt1 het_le seq
        (fun w' hw' ↦ by rw [hseq0]; exact hbd w' hw') hlow hhigh w hw1 (Fin.last (W.count t))
    obtain ⟨e_tail, hetail_bd, heval_tail⟩ := htail n W'
      (fun idx hidx ↦ by
        have hlt : M - (m + 1) < (idx : ℕ) := hgt_t idx hidx; omega) hbd'
    let e : Fin M → ℕ := fun i ↦ if i = t then W.count t else e_tail i
    refine ⟨e, fun i hi ↦ ?_, ?_⟩
    · by_cases hit : i = t
      · subst hit; simpa only [e, C_exp, ↓reduceIte] using het_le
      · simp only [e, C_exp, hit, ↓reduceIte]
        exact hetail_bd i (by have : (i : ℕ) ≠ M - (m + 1) := fun h ↦ hit (Fin.ext h); omega)
    · have hdrop : (List.finRange M).drop (M - (m + 1)) = t :: (List.finRange M).drop (M - m) := by
        have hlt : M - (m + 1) < (List.finRange M).length := by simp; omega
        rw [List.drop_eq_getElem_cons hlt, show M - (m + 1) + 1 = M - m by omega]; simp [t]
      have hmap_eq : List.map (fun i ↦ ((hallBassLetters S c).get i).1 ^ e i)
          ((List.finRange M).drop (M - m)) =
          List.map (fun i ↦ ((hallBassLetters S c).get i).1 ^ e_tail i)
          ((List.finRange M).drop (M - m)) := List.map_congr_left fun i hi ↦ by
        obtain ⟨k, _, heq⟩ := List.mem_iff_getElem.mp hi
        rw [List.getElem_drop, List.getElem_finRange] at heq
        have hit : i ≠ t := fun h ↦ by
          have hi_val : (i : ℕ) = M - m + k := (congrArg Fin.val heq).symm
          have ht_val : (i : ℕ) = M - (m + 1) := congrArg Fin.val h
          omega
        simp [e, hit]
      rw [heval_t, heval_tail, hdrop, List.map_cons, List.prod_cons, hmap_eq]
      simp only [e, ↓reduceIte]; rfl

private lemma exists_formalWord_of_mem_wordBall {S : Finset G} {c : ℕ} (hc1 : 1 ≤ c) :
    ∀ {n : ℕ} {g : G}, g ∈ wordBall S n → ∃ W : List (Fin (hallBassLetters S c).length),
      evalFormalWord (hallBassLetters S c) W = g ∧ W.length = n ∧
      ∀ idx ∈ W, ((hallBassLetters S c).get idx).2 = 1
  | 0, g, hg => by
    rw [wordBall_zero, Finset.mem_singleton] at hg; subst hg
    exact ⟨[], rfl, rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | n + 1, _, hg => by
    rw [wordBall_add, wordBall_one] at hg
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨Wu, heval_u, hlen_u, hw_u⟩ := exists_formalWord_of_mem_wordBall hc1 hu
    obtain ⟨idx_v, hidx_v⟩ :=
      exists_fin_hallBassLetters le_rfl hc1 (by rwa [hallBassWeightFinset] : v ∈ _)
    refine ⟨Wu ++ [idx_v], ?_, by simp [hlen_u], fun idx hidx ↦ ?_⟩
    · rw [evalFormalWord_append, evalFormalWord_cons]
      change evalFormalWord _ Wu * (((hallBassLetters S c).get idx_v).1 * 1) = u * v
      rw [mul_one, heval_u, congrArg Prod.fst hidx_v]
    · exact (List.mem_append.mp hidx).elim (hw_u idx)
        (fun hv_m ↦ List.mem_singleton.mp hv_m ▸ congrArg Prod.snd hidx_v)
end CollectionPulls

section WolfMainTheorem
private lemma prod_add_one_mul_pow_le {ι : Type*} (s : Finset ι) (C w : ι → ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∏ i ∈ s, (C i * n ^ w i + 1) ≤ (∏ i ∈ s, (C i + 1)) * n ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    have hfactor : C a * n ^ w a + 1 ≤ (C a + 1) * n ^ w a :=
      (Nat.add_le_add_left (Nat.one_le_pow (w a) n hn) _).trans_eq (by ring)
    exact (Nat.mul_le_mul hfactor ih).trans_eq (by ring)

/-- **Wolf's polynomial upper bound**: if `(⊤ : Subgroup G).lowerCentralSeries c = ⊥`, then for
every `S : Finset G` there exist `C ≥ 1` and `D` with `wordGrowth S n ≤ C * n ^ D` (`n ≥ 1`). -/
theorem exists_wordGrowth_le_pow_of_lowerCentralSeries_eq_bot {G : Type*} [Group G] {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (S : Finset G) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → wordGrowth S n ≤ C * n ^ D := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have htop : (⊤ : Subgroup G) = ⊥ := by simpa using hc
    have : Subsingleton G := ⟨fun x y ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top x)).trans
      (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top y)).symm⟩
    refine ⟨1, 0, le_rfl, fun n _ ↦ ?_⟩
    rw [pow_zero, mul_one, ← card_wordBall]
    exact Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
  · let L := hallBassLetters S c
    let M : ℕ := L.length
    obtain ⟨C_exp, hcollect⟩ :=
      collect_from_step S hc M le_rfl (fun w ↦ if w = 1 then 1 else 0)
    refine ⟨∏ i : Fin M, (C_exp i + 1), ∑ i : Fin M, (L.get i).2,
      Finset.one_le_prod fun i _ ↦ Nat.succ_pos (C_exp i), fun n hn ↦ ?_⟩
    let box : Finset (Fin M → ℕ) :=
      Fintype.piFinset fun i : Fin M ↦ Finset.range (C_exp i * n ^ (L.get i).2 + 1)
    let evalTuple : (Fin M → ℕ) → G := fun e ↦
      ((List.finRange M).map fun i ↦ (L.get i).1 ^ e i).prod
    have hsub : wordBall S n ⊆ box.image evalTuple := fun g hg ↦ by
      obtain ⟨W, rfl, hlen, hw1⟩ := exists_formalWord_of_mem_wordBall hc_pos hg
      have hbd0 : ∀ w : ℕ, 1 ≤ w → weightCount L w W ≤ (if w = 1 then 1 else 0) * n ^ w := by
        intro w _; by_cases hw_eq : w = 1
        · subst hw_eq; simp only [↓reduceIte, pow_one, one_mul]
          exact List.countP_le_length.trans_eq hlen
        · have h0 : weightCount L w W = 0 := by
            simp only [weightCount, List.countP_eq_zero, beq_iff_eq]
            exact fun idx hidx ↦ hw1 idx hidx ▸ Ne.symm hw_eq
          simp [hw_eq, h0]
      obtain ⟨e, he_bd, heval⟩ :=
        hcollect n W (fun _ _ ↦ by rw [Nat.sub_self]; exact Nat.zero_le _) hbd0
      refine Finset.mem_image.mpr ⟨e, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr (he_bd i (by rw [Nat.sub_self]; exact Nat.zero_le _))), ?_⟩
      simpa only [evalTuple, M, L, Nat.sub_self, List.drop_zero] using heval.symm
    rw [← card_wordBall]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by simpa [box, Fintype.card_piFinset] using
        prod_add_one_mul_pow_le Finset.univ C_exp (fun i ↦ (L.get i).2) hn))

/-- **Wolf's Polynomial Growth Theorem (1968)**: finitely generated nilpotent groups have
polynomial word growth. -/
instance (priority := 100) instHasPolynomialGrowthOfFGOfIsNilpotent {G : Type*} [Group G]
    [hFG : Group.FG G] [hNil : Group.IsNilpotent G] : HasPolynomialGrowth G := by
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hNil
  obtain ⟨C, D, hC, hbd⟩ := exists_wordGrowth_le_pow_of_lowerCentralSeries_eq_bot hc S
  exact hasPolynomialGrowth_iff_exists_bound.mpr ⟨S, hS, C, D, hC, hbd⟩

/-- Named constructor of `Group.HasPolynomialGrowth` for finitely generated nilpotent groups. -/
theorem HasPolynomialGrowth.of_fg_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : HasPolynomialGrowth G := inferInstance

/-- Every finitely generated nilpotent group has subexponential word growth. -/
theorem HasSubexponentialGrowth.of_fg_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : HasSubexponentialGrowth G := inferInstance
end WolfMainTheorem
/-! ### Exact Degree-`d` Polynomial Growth of Free Abelian Groups -/
section FreeAbelianGrowth
/-- Standard basis finset `{e₁, …, e_d}` of `(Fin d → Multiplicative ℤ)`. -/
def freeAbelianStdGenFinset (d : ℕ) : Finset (Fin d → Multiplicative ℤ) :=
  Finset.univ.image fun i : Fin d ↦ Pi.mulSingle i (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `Group.freeAbelianStdGenFinset`. -/
theorem freeAbelianStdGenFinset_def (d : ℕ) :
    freeAbelianStdGenFinset d =
      Finset.univ.image fun i : Fin d ↦ Pi.mulSingle i (.ofAdd 1) := by rfl

@[simp, grind =] theorem mem_freeAbelianStdGenFinset_iff {d : ℕ} {v : Fin d → Multiplicative ℤ} :
    v ∈ freeAbelianStdGenFinset d ↔ ∃ i : Fin d, Pi.mulSingle i (.ofAdd 1) = v := by
  simp [freeAbelianStdGenFinset_def]

/-- The standard basis finset `freeAbelianStdGenFinset d` generates `(Fin d → Multiplicative ℤ)`. -/
theorem closure_freeAbelianStdGenFinset_eq_top (d : ℕ) :
    Subgroup.closure (freeAbelianStdGenFinset d : Set (Fin d → Multiplicative ℤ)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hprod : (∏ i : Fin d, Pi.mulSingle i (Multiplicative.ofAdd 1) ^ (v i).toAdd) = v := by
    ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp [← ofAdd_zsmul]
    · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij.symm]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  exact hprod ▸ Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _
    (Subgroup.subset_closure (Finset.mem_coe.mpr (mem_freeAbelianStdGenFinset_iff.mpr ⟨i, rfl⟩))) _

private lemma abs_toAdd_le_of_mem_wordBall_freeAbelianStdGenFinset (d : ℕ) :
    ∀ {n : ℕ} {v : Fin d → Multiplicative ℤ},
      v ∈ wordBall (freeAbelianStdGenFinset d) n → ∀ i : Fin d, |(v i).toAdd| ≤ (n : ℤ)
  | 0, v, hv, i => by rw [wordBall_zero, Finset.mem_singleton] at hv; subst hv; simp
  | n + 1, _, hv, i => by
    rw [wordBall_add, wordBall_one] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hv
    have hx_le := abs_toAdd_le_of_mem_wordBall_freeAbelianStdGenFinset d hx i
    have hy_le : |(y i).toAdd| ≤ 1 := by
      rcases mem_symmUnitFinset_iff.mp hy with hyS | hyinv | rfl
      · obtain ⟨j, rfl⟩ := mem_freeAbelianStdGenFinset_iff.mp hyS
        by_cases hij : i = j <;> simp [hij]
      · obtain ⟨j, hj⟩ := mem_freeAbelianStdGenFinset_iff.mp hyinv
        have hy_eq : y = (Pi.mulSingle j (Multiplicative.ofAdd 1))⁻¹ :=
          inv_injective (by rw [inv_inv, hj])
        subst hy_eq; by_cases hij : i = j <;> simp [hij]
      · simp
    rw [Pi.mul_apply, toAdd_mul, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (add_le_add hx_le hy_le)

private lemma mulSingle_zpow_mem_wordBall_freeAbelianStdGenFinset {d : ℕ} (i : Fin d) (z : ℤ) :
    Pi.mulSingle i (Multiplicative.ofAdd z) ∈
      wordBall (freeAbelianStdGenFinset d) z.natAbs := by
  let e : Fin d → Multiplicative ℤ := Pi.mulSingle i (Multiplicative.ofAdd 1)
  have he1 : e ∈ wordBall (freeAbelianStdGenFinset d) 1 := by
    rw [wordBall_one]; exact subset_symmUnitFinset _ (mem_freeAbelianStdGenFinset_iff.mpr ⟨i, rfl⟩)
  have he_inv1 : e⁻¹ ∈ wordBall (freeAbelianStdGenFinset d) 1 := by
    rw [wordBall_one]
    exact mem_symmUnitFinset_iff.mpr (Or.inr (Or.inl
      (by simpa only [inv_inv] using mem_freeAbelianStdGenFinset_iff.mpr ⟨i, rfl⟩)))
  have he_pow : e ^ z = Pi.mulSingle i (Multiplicative.ofAdd z) := by
    ext j; by_cases hji : j = i
    · subst hji; simp [e, ← ofAdd_zsmul]
    · simp [e, Pi.mulSingle_eq_of_ne hji]
  have haux : ∀ k : ℕ, e ^ (k : ℤ) ∈ wordBall (freeAbelianStdGenFinset d) k ∧
      e ^ (-(k : ℤ)) ∈ wordBall (freeAbelianStdGenFinset d) k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, zpow_add_one, wordBall_add]
        exact Finset.mul_mem_mul ih.1 he1
      · rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) by omega, zpow_add, zpow_neg_one,
          wordBall_add]
        exact Finset.mul_mem_mul ih.2 he_inv1
  rw [← he_pow]
  rcases Int.natAbs_eq z with hz | hz
  · have hmem := (haux z.natAbs).1; rwa [← hz] at hmem
  · have hmem := (haux z.natAbs).2; rwa [← hz] at hmem

private lemma mem_wordBall_freeAbelianStdGenFinset_of_sum_natAbs_le {d n : ℕ}
    {v : Fin d → Multiplicative ℤ} (hsum : ∑ i : Fin d, (v i).toAdd.natAbs ≤ n) :
    v ∈ wordBall (freeAbelianStdGenFinset d) n := by
  have hprod_mem : ∀ s : Finset (Fin d), (∏ i ∈ s, Pi.mulSingle i (v i)) ∈
      wordBall (freeAbelianStdGenFinset d) (∑ i ∈ s, (v i).toAdd.natAbs) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem_wordBall _ 0
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, wordBall_add]
      exact Finset.mul_mem_mul (by simpa only [ofAdd_toAdd] using
        mulSingle_zpow_mem_wordBall_freeAbelianStdGenFinset a (v a).toAdd) ih
  have hv_eq : (∏ i ∈ Finset.univ, Pi.mulSingle i (v i)) = v := by
    ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij.symm]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  have hmem := hprod_mem Finset.univ; rw [hv_eq] at hmem; exact wordBall_mono hsum hmem

/-- Upper bound $\gamma_{S_d}(n) \le (2n + 1)^d$ on `(Fin d → Multiplicative ℤ)`. -/
theorem wordGrowth_freeAbelianStdGenFinset_le (d n : ℕ) :
    wordGrowth (freeAbelianStdGenFinset d) n ≤ (2 * n + 1) ^ d := by
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) n
  let emb : (Fin d → ℤ) ↪ (Fin d → Multiplicative ℤ) :=
    ⟨fun f i ↦ Multiplicative.ofAdd (f i), fun _ _ h ↦ funext fun i ↦
      Multiplicative.ofAdd.injective (congrFun h i)⟩
  have hsub : wordBall (freeAbelianStdGenFinset d) n ⊆ box.map emb := fun v hv ↦
    Finset.mem_map.mpr ⟨fun i ↦ (v i).toAdd, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr
      (abs_le.mp (abs_toAdd_le_of_mem_wordBall_freeAbelianStdGenFinset d hv i)),
      funext fun i ↦ ofAdd_toAdd (v i)⟩
  rw [← card_wordBall]
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Int.card_Icc]; omega

/-- Lower bound $(2 \lfloor n / d \rfloor + 1)^d \le \gamma_{S_d}(n)$ for `1 ≤ d`. -/
theorem pow_le_wordGrowth_freeAbelianStdGenFinset {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (2 * (n / d) + 1) ^ d ≤ wordGrowth (freeAbelianStdGenFinset d) n := by
  have hdm : d * (n / d) ≤ n := by
    have := Nat.div_add_mod n d; have := Nat.mod_lt n hd; omega
  let m : ℕ := n / d
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) m
  let emb : (Fin d → ℤ) ↪ (Fin d → Multiplicative ℤ) :=
    ⟨fun f i ↦ Multiplicative.ofAdd (f i), fun _ _ h ↦ funext fun i ↦
      Multiplicative.ofAdd.injective (congrFun h i)⟩
  have hsub : box.map emb ⊆ wordBall (freeAbelianStdGenFinset d) n := fun v hv ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hv
    refine mem_wordBall_freeAbelianStdGenFinset_of_sum_natAbs_le ?_
    have hcoord : ∀ i : Fin d, ((emb f i).toAdd).natAbs ≤ m := fun i ↦ by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i); change (f i).natAbs ≤ m; omega
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans
      ((by simp : (∑ _ : Fin d, m) = d * m).le.trans hdm)
  have hcard : (box.map emb).card = (2 * m + 1) ^ d := by
    rw [Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; rw [Int.card_Icc]; omega
  rw [← card_wordBall, ← hcard]; exact Finset.card_le_card hsub

/-- **Exact degree-`d` polynomial growth of $\mathbb{Z}^d$**: word growth over
`freeAbelianStdGenFinset d` is growth-equivalent to `n ↦ n ^ d`. -/
theorem growthEquiv_wordGrowth_freeAbelianStdGenFinset (d : ℕ) :
    GrowthEquiv (wordGrowth (freeAbelianStdGenFinset d)) (fun n ↦ n ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [growthEquiv_iff]
    exact ⟨GrowthLe.of_le fun n _ ↦ by simpa using wordGrowth_freeAbelianStdGenFinset_le 0 n,
      GrowthLe.of_le fun n _ ↦ by simpa using one_le_wordGrowth (freeAbelianStdGenFinset 0) n⟩
  · rw [growthEquiv_iff]
    refine ⟨(GrowthLe.of_le fun n _ ↦ wordGrowth_freeAbelianStdGenFinset_le d n).trans
        (growthEquiv_iff.mp (growthEquiv_two_mul_add_one_pow d)).1,
      growthLe_iff.mpr ⟨d, hd, fun n _ ↦ ?_⟩⟩
    calc
      n ^ d ≤ (2 * n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = (2 * (d * n / d) + 1) ^ d := by rw [Nat.mul_div_right n hd]
      _ ≤ wordGrowth (freeAbelianStdGenFinset d) (d * n) :=
          pow_le_wordGrowth_freeAbelianStdGenFinset hd (d * n)
      _ ≤ d * wordGrowth (freeAbelianStdGenFinset d) (d * n) := Nat.le_mul_of_pos_left _ hd

/-- **Growth-degree uniqueness**: `wordGrowth (freeAbelianStdGenFinset d₁)` and
`wordGrowth (freeAbelianStdGenFinset d₂)` are growth-equivalent iff `d₁ = d₂`. -/
@[simp high] theorem growthEquiv_wordGrowth_freeAbelianStdGenFinset_iff {d₁ d₂ : ℕ} :
    GrowthEquiv (wordGrowth (freeAbelianStdGenFinset d₁))
      (wordGrowth (freeAbelianStdGenFinset d₂)) ↔ d₁ = d₂ :=
  ⟨fun h ↦ growthEquiv_pow_iff.mp (((growthEquiv_wordGrowth_freeAbelianStdGenFinset d₁).symm.trans
      h).trans (growthEquiv_wordGrowth_freeAbelianStdGenFinset d₂)),
    fun h ↦ h ▸ GrowthEquiv.refl _⟩
end FreeAbelianGrowth
end Group

namespace TauCeti.HeisenbergGroup
/-! ### Exact Homogeneous Quartic Growth of the Integer Heisenberg Group -/
section HeisenbergQuarticGrowth
/-- Coordinatewise `DecidableEq` instance on `HeisenbergGroup R` when `[DecidableEq R]`. -/
instance instDecidableEq {R : Type*} [DecidableEq R] : DecidableEq (HeisenbergGroup R) :=
  fun a b ↦ decidable_of_iff (equivProd a = equivProd b) equivProd.injective.eq_iff

/-- First standard generator `X = (1, 0, 0)` of `HeisenbergGroup ℤ`. -/
def stdGenX : HeisenbergGroup ℤ := ⟨1, 0, 0⟩

/-- Second standard generator `Y = (0, 1, 0)` of `HeisenbergGroup ℤ`. -/
def stdGenY : HeisenbergGroup ℤ := ⟨0, 1, 0⟩

/-- Central commutator generator `Z = (0, 0, 1)` of `HeisenbergGroup ℤ`. -/
def stdGenZ : HeisenbergGroup ℤ := ⟨0, 0, 1⟩

/-- Standard two-element generating finset `{X, Y}` of `HeisenbergGroup ℤ`. -/
def stdGenFinset : Finset (HeisenbergGroup ℤ) := {stdGenX, stdGenY}

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.stdGenX`. -/
theorem stdGenX_def : stdGenX = (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) := by rfl

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.stdGenY`. -/
theorem stdGenY_def : stdGenY = (⟨0, 1, 0⟩ : HeisenbergGroup ℤ) := by rfl

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.stdGenZ`. -/
theorem stdGenZ_def : stdGenZ = (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) := by rfl

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.stdGenFinset`. -/
theorem stdGenFinset_def : stdGenFinset = ({stdGenX, stdGenY} : Finset _) := by rfl

/-- The standard generator `stdGenX` of `HeisenbergGroup ℤ` is nontrivial (`stdGenX ≠ 1`). -/
theorem stdGenX_ne_one : stdGenX ≠ 1 := fun h ↦ by
  have hx := congrArg HeisenbergGroup.x h
  simp [stdGenX_def] at hx

/-- Non-vacuity witness showing that `HeisenbergGroup ℤ` is nontrivial. -/
theorem nontrivial_int : Nontrivial (HeisenbergGroup ℤ) :=
  ⟨⟨stdGenX, 1, stdGenX_ne_one⟩⟩

@[simp, grind =] theorem stdGenX_x : stdGenX.x = 1 := by rfl

@[simp, grind =] theorem stdGenX_y : stdGenX.y = 0 := by rfl

@[simp, grind =] theorem stdGenX_z : stdGenX.z = 0 := by rfl

@[simp, grind =] theorem stdGenY_x : stdGenY.x = 0 := by rfl

@[simp, grind =] theorem stdGenY_y : stdGenY.y = 1 := by rfl

@[simp, grind =] theorem stdGenY_z : stdGenY.z = 0 := by rfl

@[simp, grind =] theorem stdGenZ_x : stdGenZ.x = 0 := by rfl

@[simp, grind =] theorem stdGenZ_y : stdGenZ.y = 0 := by rfl

@[simp, grind =] theorem stdGenZ_z : stdGenZ.z = 1 := by rfl

@[simp, grind =] theorem mem_stdGenFinset_iff {g : HeisenbergGroup ℤ} :
    g ∈ stdGenFinset ↔ g = stdGenX ∨ g = stdGenY := by simp [stdGenFinset_def]

/-- Commutator identity `⁅X, Y⁆ = Z` in `HeisenbergGroup ℤ`. -/
@[simp, grind =] theorem commutatorElement_stdGenX_stdGenY : ⁅stdGenX, stdGenY⁆ = stdGenZ := by
  rw [commutatorElement_eq]; ext <;> simp

/-- The two-element finset `{X, Y}` generates the integer Heisenberg group `HeisenbergGroup ℤ`. -/
theorem closure_stdGenFinset_eq_top :
    Subgroup.closure (stdGenFinset : Set (HeisenbergGroup ℤ)) = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hX : stdGenX ∈ Subgroup.closure (stdGenFinset : Set (HeisenbergGroup ℤ)) :=
    Subgroup.subset_closure (Finset.mem_coe.mpr (mem_stdGenFinset_iff.mpr (Or.inl rfl)))
  have hY : stdGenY ∈ Subgroup.closure (stdGenFinset : Set (HeisenbergGroup ℤ)) :=
    Subgroup.subset_closure (Finset.mem_coe.mpr (mem_stdGenFinset_iff.mpr (Or.inr rfl)))
  have hZ : stdGenZ ∈ Subgroup.closure (stdGenFinset : Set (HeisenbergGroup ℤ)) := by
    rw [← commutatorElement_stdGenX_stdGenY, commutatorElement_def]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ hX hY) (Subgroup.inv_mem _ hX))
      (Subgroup.inv_mem _ hY)
  have hprod : stdGenY ^ g.y * stdGenX ^ g.x * stdGenZ ^ g.z = g := by
    rw [zpow_of_mul_xy_eq_zero (by simp), zpow_of_mul_xy_eq_zero (by simp),
      zpow_of_mul_xy_eq_zero (by simp)]; ext <;> simp
  exact hprod ▸ Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hY g.y) (Subgroup.zpow_mem _ hX g.x))
    (Subgroup.zpow_mem _ hZ g.z)

/-- The integer Heisenberg group `HeisenbergGroup ℤ` is finitely generated. -/
instance instFGInt : Group.FG (HeisenbergGroup ℤ) :=
  Group.fg_iff'.mpr ⟨stdGenFinset.card, stdGenFinset, rfl, closure_stdGenFinset_eq_top⟩

/-- Coordinate box bound on `HeisenbergGroup ℤ`: every `g ∈ Group.wordBall stdGenFinset n`
satisfies `|g.x| ≤ n`, `|g.y| ≤ n`, and `|g.z| ≤ n ^ 2`. -/
theorem abs_coords_le_of_mem_wordBall_stdGenFinset :
    ∀ {n : ℕ} {g : HeisenbergGroup ℤ},
      g ∈ Group.wordBall stdGenFinset n →
        |g.x| ≤ (n : ℤ) ∧ |g.y| ≤ (n : ℤ) ∧ |g.z| ≤ (n : ℤ) ^ 2
  | 0, g, hg => by rw [Group.wordBall_zero, Finset.mem_singleton] at hg; subst hg; simp
  | n + 1, _, hg => by
    rw [Group.wordBall_add, Group.wordBall_one] at hg
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨hux, huy, huz⟩ := abs_coords_le_of_mem_wordBall_stdGenFinset hu
    have hstep : |v.x| ≤ 1 ∧ |v.y| ≤ 1 ∧ v.z = 0 ∧ (v.y = 0 ∨ |v.y| = 1) := by
      rcases Group.mem_symmUnitFinset_iff.mp hv with hvS | hvinv | rfl
      · rcases mem_stdGenFinset_iff.mp hvS with rfl | rfl <;> simp
      · rcases mem_stdGenFinset_iff.mp hvinv with hx | hy
        · have hv_eq : v = stdGenX⁻¹ := inv_injective (by rw [inv_inv, hx]); subst hv_eq; simp
        · have hv_eq : v = stdGenY⁻¹ := inv_injective (by rw [inv_inv, hy]); subst hv_eq; simp
      · simp
    obtain ⟨hvx, hvy, hvz, hvy_cases⟩ := hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_x, Nat.cast_add, Nat.cast_one]; exact (abs_add_le _ _).trans (add_le_add hux hvx)
    · rw [mul_y, Nat.cast_add, Nat.cast_one]; exact (abs_add_le _ _).trans (add_le_add huy hvy)
    · rw [mul_z, hvz, add_zero, Nat.cast_add, Nat.cast_one]
      have hprod_le : |u.x * v.y| ≤ (n : ℤ) := by
        rw [abs_mul]
        exact hvy_cases.elim (fun hy0 ↦ by rw [hy0, abs_zero, mul_zero]; exact Nat.cast_nonneg n)
          (fun hy1 ↦ by rw [hy1, mul_one]; exact hux)
      exact (abs_add_le _ _).trans
        ((add_le_add huz hprod_le).trans (by nlinarith : (n : ℤ) ^ 2 + n ≤ (n + 1) ^ 2))

/-- Quartic upper bound $\gamma_{\{X, Y\}}(n) \le (2n + 1)^2 (2n^2 + 1)$ on `HeisenbergGroup ℤ`. -/
theorem wordGrowth_stdGenFinset_le (n : ℕ) :
    Group.wordGrowth stdGenFinset n ≤ (2 * n + 1) ^ 2 * (2 * n ^ 2 + 1) := by
  let boxX : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  let boxZ : Finset ℤ := Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2)
  let box : Finset (ℤ × ℤ × ℤ) := boxX ×ˢ (boxX ×ˢ boxZ)
  let emb : (ℤ × ℤ × ℤ) ↪ HeisenbergGroup ℤ := equivProd.symm.toEmbedding
  have hsub : Group.wordBall stdGenFinset n ⊆ box.map emb := fun g hg ↦ by
    obtain ⟨hx, hy, hz⟩ := abs_coords_le_of_mem_wordBall_stdGenFinset hg
    refine Finset.mem_map.mpr ⟨(g.x, g.y, g.z), ?_, by ext <;> simp [emb]⟩
    simp only [box, boxX, boxZ, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp hx, abs_le.mp hy, abs_le.mp hz⟩
  rw [← Group.card_wordBall]
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_map, Finset.card_product, Finset.card_product]
  have hX : boxX.card = 2 * n + 1 := by simp only [boxX, Int.card_Icc]; omega
  have hZ : boxZ.card = 2 * n ^ 2 + 1 := by
    have hcast : ((n : ℤ) ^ 2) + 1 - (-((n : ℤ) ^ 2)) = ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    simp only [boxZ, Int.card_Icc, hcast, Int.toNat_natCast]
  rw [hX, hZ]; ring

private lemma pow_mem_wordBall_of_mem_stdGenFinset {g : HeisenbergGroup ℤ}
    (hg : g ∈ stdGenFinset) :
    ∀ k : ℕ, g ^ k ∈ Group.wordBall stdGenFinset k ∧ (g ^ k)⁻¹ ∈ Group.wordBall stdGenFinset k
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hk, hkinv⟩ := pow_mem_wordBall_of_mem_stdGenFinset hg k
    have hg1 : g ∈ Group.wordBall stdGenFinset 1 := by
      rw [Group.wordBall_one]; exact Group.subset_symmUnitFinset _ hg
    have hginv1 : g⁻¹ ∈ Group.wordBall stdGenFinset 1 := by
      rw [Group.wordBall_one]
      exact Group.mem_symmUnitFinset_iff.mpr (Or.inr (Or.inl (by simpa only [inv_inv] using hg)))
    exact ⟨by rw [pow_succ, Group.wordBall_add]; exact Finset.mul_mem_mul hk hg1,
      by rw [pow_succ', mul_inv_rev, Group.wordBall_add]; exact Finset.mul_mem_mul hkinv hginv1⟩

private lemma commutator_pow_stdGenX_stdGenY_mem_wordBall (p q : ℕ) :
    ⁅stdGenX ^ p, stdGenY ^ q⁆ ∈ Group.wordBall stdGenFinset (2 * p + 2 * q) := by
  have hX := pow_mem_wordBall_of_mem_stdGenFinset (mem_stdGenFinset_iff.mpr (Or.inl rfl)) p
  have hY := pow_mem_wordBall_of_mem_stdGenFinset (mem_stdGenFinset_iff.mpr (Or.inr rfl)) q
  rw [commutatorElement_def, show 2 * p + 2 * q = p + q + p + q by omega,
    Group.wordBall_add, Group.wordBall_add, Group.wordBall_add]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mul_mem_mul hX.1 hY.1) hX.2) hY.2

/-- Euclidean commutator-shortcut inclusion: for `1 ≤ n` and `a, b ≤ n`, `c ≤ n ^ 2`, the triple
`⟨a, b, c⟩ : HeisenbergGroup ℤ` belongs to `Group.wordBall stdGenFinset (8 * n)`. -/
theorem mk_mem_wordBall_stdGenFinset_eight_mul {n a b c : ℕ} (hn : 1 ≤ n)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n ^ 2) :
    (⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ : HeisenbergGroup ℤ) ∈
      Group.wordBall stdGenFinset (8 * n) := by
  obtain ⟨q, r, hq_le, hr_le, hc_eq⟩ : ∃ q r : ℕ, q ≤ n ∧ r + 1 ≤ n ∧ c = q * n + r := by
    by_cases htop : c = n ^ 2
    · exact ⟨n, 0, le_rfl, hn, by rw [htop, sq, add_zero]⟩
    · have hlt : c < n * n := by rw [← sq]; omega
      have hmod := Nat.div_add_mod c n
      have hr_lt := Nat.mod_lt c hn
      have hq_lt : c / n < n := by by_contra! hge; have := Nat.mul_le_mul_left n hge; omega
      exact ⟨c / n, c % n, hq_lt.le, hr_lt, by rw [mul_comm (c / n) n]; omega⟩
  have hYb : stdGenY ^ b ∈ Group.wordBall stdGenFinset n := Group.wordBall_mono hb
    (pow_mem_wordBall_of_mem_stdGenFinset (mem_stdGenFinset_iff.mpr (Or.inr rfl)) b).1
  have hXa : stdGenX ^ a ∈ Group.wordBall stdGenFinset n := Group.wordBall_mono ha
    (pow_mem_wordBall_of_mem_stdGenFinset (mem_stdGenFinset_iff.mpr (Or.inl rfl)) a).1
  have hcomm1 : ⁅stdGenX ^ q, stdGenY ^ n⁆ ∈ Group.wordBall stdGenFinset (4 * n) :=
    Group.wordBall_mono (by omega) (commutator_pow_stdGenX_stdGenY_mem_wordBall q n)
  have hcomm2 : ⁅stdGenX ^ r, stdGenY ^ 1⁆ ∈ Group.wordBall stdGenFinset (2 * n) :=
    Group.wordBall_mono (by omega) (commutator_pow_stdGenX_stdGenY_mem_wordBall r 1)
  have hprod_eq :
      stdGenY ^ b * stdGenX ^ a * ⁅stdGenX ^ q, stdGenY ^ n⁆ * ⁅stdGenX ^ r, stdGenY ^ 1⁆ =
        (⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ : HeisenbergGroup ℤ) := by
    have hXp : ∀ k : ℕ, stdGenX ^ k = ⟨(k : ℤ), 0, 0⟩ := fun k ↦ by
      simpa using zpow_of_mul_xy_eq_zero (g := stdGenX) (by simp) k
    have hYp : ∀ k : ℕ, stdGenY ^ k = ⟨0, (k : ℤ), 0⟩ := fun k ↦ by
      simpa using zpow_of_mul_xy_eq_zero (g := stdGenY) (by simp) k
    rw [hYp b, hXp a, hXp q, hYp n, hXp r, hYp 1, commutatorElement_eq, commutatorElement_eq]
    refine HeisenbergGroup.ext (by simp) (by simp) ?_
    simp only [mul_z, mul_x, add_zero, zero_add, mul_zero, sub_zero, hc_eq]; push_cast; ring
  rw [← hprod_eq, show 8 * n = n + n + 4 * n + 2 * n by omega,
    Group.wordBall_add, Group.wordBall_add, Group.wordBall_add]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mul_mem_mul hYb hXa) hcomm1) hcomm2

/-- Quartic lower bound $(n + 1)^2 (n^2 + 1) \le \gamma_{\{X, Y\}}(8 n)$ for `1 ≤ n`. -/
theorem le_wordGrowth_stdGenFinset_eight_mul {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) ^ 2 * (n ^ 2 + 1) ≤ Group.wordGrowth stdGenFinset (8 * n) := by
  let box : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n ^ 2 + 1))
  let emb : (ℕ × ℕ × ℕ) ↪ HeisenbergGroup ℤ :=
    ⟨fun t ↦ ⟨(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)⟩, fun t₁ t₂ h ↦
      Prod.ext (Int.ofNat.inj (congrArg HeisenbergGroup.x h))
        (Prod.ext (Int.ofNat.inj (congrArg HeisenbergGroup.y h))
          (Int.ofNat.inj (congrArg HeisenbergGroup.z h)))⟩
  have hsub : box.map emb ⊆ Group.wordBall stdGenFinset (8 * n) := fun g hg ↦ by
    obtain ⟨⟨a, b, c⟩, hmem, rfl⟩ := Finset.mem_map.mp hg
    simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hmem
    exact mk_mem_wordBall_stdGenFinset_eight_mul hn hmem.1 hmem.2.1 hmem.2.2
  have hcard : (box.map emb).card = (n + 1) ^ 2 * (n ^ 2 + 1) := by
    simp only [box, Finset.card_map, Finset.card_product, Finset.card_range, sq, mul_assoc]
  rw [← Group.card_wordBall, ← hcard]; exact Finset.card_le_card hsub

/-- **Exact homogeneous quartic growth of $H_3(\mathbb{Z})$**: `wordGrowth stdGenFinset` on
`HeisenbergGroup ℤ` is growth-equivalent to `n ↦ n ^ 4`. -/
theorem growthEquiv_wordGrowth_stdGenFinset :
    Group.GrowthEquiv (Group.wordGrowth stdGenFinset) (fun n ↦ n ^ 4) := by
  rw [Group.growthEquiv_iff]
  refine ⟨Group.growthLe_pow_iff_exists_const_mul.mpr ⟨27, by decide, fun n hn ↦ ?_⟩,
    Group.growthLe_iff.mpr ⟨8, by decide, fun n hn ↦ ?_⟩⟩
  · have hsq1 : (2 * n + 1) ^ 2 ≤ 9 * n ^ 2 :=
      (Nat.pow_le_pow_left (by omega : 2 * n + 1 ≤ 3 * n) 2).trans_eq (by ring)
    exact (wordGrowth_stdGenFinset_le n).trans
      ((Nat.mul_le_mul hsq1 (by nlinarith : 2 * n ^ 2 + 1 ≤ 3 * n ^ 2)).trans_eq (by ring))
  · calc
      n ^ 4 = n ^ 2 * n ^ 2 := by ring
      _ ≤ (n + 1) ^ 2 * (n ^ 2 + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) 2) (Nat.le_succ _)
      _ ≤ Group.wordGrowth stdGenFinset (8 * n) := le_wordGrowth_stdGenFinset_eight_mul hn
      _ ≤ 8 * Group.wordGrowth stdGenFinset (8 * n) := Nat.le_mul_of_pos_left _ (by decide)

/-- For every `d ≠ 4` (in particular for the Hirsch length `d = 3`), the word growth of
`HeisenbergGroup ℤ` is not growth-equivalent to `n ↦ n ^ d`. -/
theorem not_growthEquiv_wordGrowth_stdGenFinset_pow {d : ℕ} (hd : d ≠ 4) :
    ¬ Group.GrowthEquiv (Group.wordGrowth stdGenFinset) (fun n ↦ n ^ d) := fun h ↦
  hd (Group.growthEquiv_pow_iff.mp (h.symm.trans growthEquiv_wordGrowth_stdGenFinset))

/-- Domain-authentic `[Nontrivial]` non-abelian nilpotent witness for Wolf's polynomial growth
theorem (`HeisenbergGroup ℤ`). -/
theorem exists_nontrivial_nonabelian_nilpotent_hasPolynomialGrowth :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      ¬ IsMulCommutative G ∧ Group.IsNilpotent G ∧ Group.HasPolynomialGrowth G :=
  ⟨HeisenbergGroup ℤ, inferInstance, nontrivial_int,
    fun hcomm ↦ by
      have hcomm1 : ⁅stdGenX, stdGenY⁆ = 1 := by
        rw [commutatorElement_def, mul_comm' stdGenX stdGenY, mul_inv_cancel_right, mul_inv_cancel]
      rw [commutatorElement_stdGenX_stdGenY] at hcomm1
      have hz := congrArg HeisenbergGroup.z hcomm1
      simp at hz,
    inferInstance, inferInstance⟩
end HeisenbergQuarticGrowth
end TauCeti.HeisenbergGroup

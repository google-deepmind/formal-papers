module

public import PaperLib.Analysis.SpecialFunctions.BinaryTower
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Nat.Choose.Bounds
import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Multicolor Hypergraph Ramsey Tower Bounds

This module establishes the Erdős–Rado tower-type upper bound for multicolor uniform hypergraph
Ramsey numbers `Finset.hypergraphRamsey r (fun _ : Fin k ↦ s)` in terms of the `1`-indexed binary
exponential tower `Real.binaryTower`:

1. **Multinomial domination and arity-`2` power bound**:
   `Nat.multinomial s g ≤ s.card ^ ∑ i ∈ s, g i` and the resulting arity-`2` bounds
   `hypergraphRamsey 2 k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1)` and
   `hypergraphRamsey 2 (fun _ : Fin k ↦ s) ≤ k ^ (k * (s - 1))`.
2. **One-step Erdős–Rado greedy ordering bound**: for `1 ≤ r`, `1 ≤ k`, and `1 ≤ s`,
   `hypergraphRamsey (r + 1) (fun _ : Fin k ↦ s) ≤ 2 ^ M * k ^ (M ^ r)` where
   `M = hypergraphRamsey r (fun _ : Fin k ↦ s - 1)`, proved via greedy vertex ordering and
   pigeonhole over `(r - 1)`-element link colorings.
3. **Erdős–Rado binary tower upper bound**: for `2 ≤ r` and `2 ≤ s`, there exists `c ≥ 1` such
   that `hypergraphRamsey r (fun _ : Fin k ↦ s) ≤ Real.iterExpTwo (r - 1) (c * k * Real.logb 2 k)`
   (equivalently `Real.binaryTower r (c * k * Real.logb 2 k)`) for all `2 ≤ k`.
4. **Concrete evaluations and hypothesis-sharpness witnesses**: concrete bounds at
   `(r, k, s) = (2, 2, 3)` and `(3, 2, 4)`, together with counterexamples showing necessity of
   `2 ≤ k` and `2 ≤ r`.

## Main declarations

- `Nat.multinomial_le_card_pow`: multinomial coefficient domination by `s.card ^ ∑ i ∈ s, g i`.
- `Finset.hypergraphRamsey_two_le_multinomial`: arity-`2` multicolor multinomial upper bound.
- `Finset.hypergraphRamsey_two_const_le_pow`: uniform arity-`2` power bound `k ^ (k * (s - 1))`.
- `Finset.hypergraphRamsey_succ_le_two_pow_mul`: one-step Erdős–Rado greedy ordering recurrence.
- `Finset.hypergraphRamsey_const_le_iterExpTwo`: Erdős–Rado iterated base-`2` exponential bound.
- `Finset.hypergraphRamsey_const_le_binaryTower`: Erdős–Rado `1`-indexed binary tower bound.
- `Finset.hypergraphRamsey_two_three_le_sixteen`, `Finset.hypergraphRamsey_three_four_two_le`:
  concrete upper bounds.
- `Finset.not_hypergraphRamsey_three_le_binaryTower_one`,
  `Finset.not_hypergraphRamsey_one_le_binaryTower_two`: hypothesis-sharpness witnesses at `k = 1`
  and `r = 1`.

## References

* Anurag Bishnoi, Gaurav Kucheriya, *Multicolor vector space Ramsey numbers over the binary
  field*, arXiv:2607.17263 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-- Every multinomial coefficient `Nat.multinomial s g` is bounded above by the power
`s.card ^ (∑ i ∈ s, g i)`. -/
theorem multinomial_le_card_pow {α : Type*} (s : Finset α) (g : α → ℕ) :
    Nat.multinomial s g ≤ s.card ^ (∑ i ∈ s, g i) := by
  classical
  let g' : α → ℕ := fun i ↦ if i ∈ s then g i else 0
  have hmem : g' ∈ s.piAntidiag (∑ i ∈ s, g i) := by
    rw [Finset.mem_piAntidiag]
    refine ⟨Finset.sum_congr rfl fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [g', hi, ite_true]
    · by_contra his
      simp only [g', his, ite_false] at hi
      exact hi rfl
  have hcongr : Nat.multinomial s g = Nat.multinomial s g' :=
    Nat.multinomial_congr fun i hi ↦ by simp only [g', hi, ite_true]
  have hle := Finset.single_le_sum (f := fun k ↦ Nat.multinomial s k * ∏ i ∈ s, (1 : ℕ) ^ k i)
    (fun _ _ ↦ Nat.zero_le _) hmem
  have hpow := Finset.sum_pow_eq_sum_piAntidiag s (fun _ ↦ (1 : ℕ)) (∑ i ∈ s, g i)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, one_pow, Finset.prod_const_one] at hpow hle
  rw [hcongr, hpow]
  exact hle

end Nat

namespace Finset

/-! ### 1. Arity-2 Multinomial and Power Bounds -/

/-- Multicolor arity-`2` hypergraph Ramsey multinomial upper bound: over any nontrivial finite
palette `κ`, if `1 ≤ k i` for all `i : κ`, then
`hypergraphRamsey 2 k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1)`. -/
theorem hypergraphRamsey_two_le_multinomial {κ : Type*} [Fintype κ] [Nontrivial κ]
    {k : κ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    hypergraphRamsey 2 k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1) := by
  rw [hypergraphRamsey_two_eq_edgeRamseyNumber, ← SimpleGraph.multicolorCliqueRamsey_def]
  exact SimpleGraph.multicolorCliqueRamsey_le_multinomial hk

/-- Uniform arity-`2` power upper bound: for `2 ≤ k` and `1 ≤ s`,
`hypergraphRamsey 2 (fun _ : Fin k ↦ s) ≤ k ^ (k * (s - 1))`. -/
theorem hypergraphRamsey_two_const_le_pow {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    hypergraphRamsey 2 (fun _ : Fin k ↦ s) ≤ k ^ (k * (s - 1)) := by
  have hnt : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  refine (hypergraphRamsey_two_le_multinomial fun _ ↦ hs).trans ?_
  simpa [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] using
    Nat.multinomial_le_card_pow (Finset.univ : Finset (Fin k)) (fun _ ↦ s - 1)

/-! ### 2. One-Step Erdős–Rado Greedy Ordering Bound -/

private def extendEmb {l N : ℕ} (v : Fin l ↪ Fin N) (v_l : Fin N)
    (hv : ∀ j : Fin l, v j ≠ v_l) : Fin (l + 1) ↪ Fin N where
  toFun := Fin.snoc v v_l
  inj' a b hab := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hv b hab.symm).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact (hv a hab).elim
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (v.injective hab)

private lemma extendEmb_castSucc {l N : ℕ} (v : Fin l ↪ Fin N) (v_l : Fin N)
    (hv : ∀ j : Fin l, v j ≠ v_l) (j : Fin l) :
    extendEmb v v_l hv j.castSucc = v j :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin N) v_l v j

private lemma extendEmb_last {l N : ℕ} (v : Fin l ↪ Fin N) (v_l : Fin N)
    (hv : ∀ j : Fin l, v j ≠ v_l) :
    extendEmb v v_l hv (Fin.last l) = v_l :=
  Fin.snoc_last (α := fun _ ↦ Fin N) v_l v

private lemma map_extendEmb_castSucc {l N : ℕ} (v : Fin l ↪ Fin N) (v_l : Fin N)
    (hv : ∀ j : Fin l, v j ≠ v_l) (e : Finset (Fin l)) :
    (e.map Fin.castSuccEmb).map (extendEmb v v_l hv) = e.map v := by
  ext x
  simp [extendEmb_castSucc]

private lemma card_subtype_finset_card {l m : ℕ} :
    Fintype.card {e : Finset (Fin l) // e.card = m} = l.choose m := by
  classical
  let eEquiv : {e : Finset (Fin l) // e.card = m} ≃
      (Finset.univ : Finset (Fin l)).powersetCard m :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, (mem_powersetCard.mp he).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

private lemma subset_castSucc_of_notMem_last {l : ℕ} (e : Finset (Fin (l + 1)))
    (hle : Fin.last l ∉ e) :
    ∃ e₀ : Finset (Fin l), e₀.map Fin.castSuccEmb = e ∧ e₀.card = e.card := by
  classical
  let e₀ : Finset (Fin l) := Finset.univ.filter (fun x ↦ x.castSucc ∈ e)
  have hmap : e₀.map Fin.castSuccEmb = e := by
    ext y
    simp only [e₀, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx, fun hy ↦ ?_⟩
    induction y using Fin.lastCases with
    | last => exact (hle hy).elim
    | cast x => exact ⟨x, hy, rfl⟩
  refine ⟨e₀, hmap, ?_⟩
  rw [← hmap, card_map]

private lemma subset_castSucc_of_forall_lt {l : ℕ} (e : Finset (Fin (l + 1)))
    (j : Fin (l + 1)) (hjl : j ≠ Fin.last l) (hlt : ∀ a ∈ e, a < j) :
    ∃ (e₀ : Finset (Fin l)) (j₀ : Fin l),
      j = j₀.castSucc ∧ e₀.map Fin.castSuccEmb = e ∧ e₀.card = e.card ∧ ∀ a ∈ e₀, a < j₀ := by
  have hj_lt : j < Fin.last l := lt_of_le_of_ne (Fin.le_last j) hjl
  let j₀ : Fin l := ⟨j.val, hj_lt⟩
  have hj_eq : j = j₀.castSucc := Fin.ext rfl
  have hnot : Fin.last l ∉ e := fun hmem ↦ (lt_asymm (hlt _ hmem) hj_lt).elim
  obtain ⟨e₀, hmap, hcard⟩ := subset_castSucc_of_notMem_last e hnot
  refine ⟨e₀, j₀, hj_eq, hmap, hcard, fun a ha ↦ ?_⟩
  have ha_mem : a.castSucc ∈ e := by rw [← hmap]; exact mem_map_of_mem _ ha
  have halt := hlt a.castSucc ha_mem
  rw [hj_eq] at halt
  exact Fin.castSucc_lt_castSucc_iff.mp halt

private lemma greedyOrdering_step_const {r k N l : ℕ} (hr : 1 ≤ r)
    {c : {e : Finset (Fin N) // e.card = r + 1} → Fin k}
    {v : Fin l ↪ Fin N} {U : Finset (Fin N)} {v_l : Fin N} (hv_ne : ∀ j : Fin l, v j ≠ v_l)
    (hvU : ∀ j : Fin l, v j ∉ U)
    (hUc : ∀ (e : Finset (Fin l)) (he : e.card = r),
      ∀ (w₁ w₂ : Fin N), w₁ ∈ U → w₂ ∈ U →
        ∀ (h₁ : w₁ ∉ e.map v) (h₂ : w₂ ∉ e.map v),
          c ⟨(e.map v).cons w₁ h₁, by rw [card_cons, card_map, he]⟩ =
            c ⟨(e.map v).cons w₂ h₂, by rw [card_cons, card_map, he]⟩)
    {i₀ : {e : Finset (Fin l) // e.card = r - 1} → Fin k}
    (U' : Finset (Fin N)) (hU'mem : ∀ {w}, w ∈ U' → w ∈ U.erase v_l)
    (hU'eq : ∀ {w} (hw : w ∈ U') (e : {e : Finset (Fin l) // e.card = r - 1}),
      c ⟨((e.val.map v).cons v_l (fun h ↦ by
            obtain ⟨j, -, hj⟩ := mem_map.mp h; exact hv_ne j hj)).cons w
          (by rw [mem_cons, not_or]; exact ⟨(mem_erase.mp (hU'mem hw)).1, fun h ↦ by
            obtain ⟨j, -, hj⟩ := mem_map.mp h; exact hvU j (hj ▸ (mem_erase.mp (hU'mem hw)).2)⟩),
        by rw [card_cons, card_cons, card_map, e.property]; omega⟩ = i₀ e)
    {e' : Finset (Fin (l + 1))} (he' : e'.card = r)
    {w₁ w₂ : Fin N} (hw₁ : w₁ ∈ U') (hw₂ : w₂ ∈ U')
    (h₁ : w₁ ∉ e'.map (extendEmb v v_l hv_ne)) (h₂ : w₂ ∉ e'.map (extendEmb v v_l hv_ne)) :
    c ⟨(e'.map (extendEmb v v_l hv_ne)).cons w₁ h₁, by rw [card_cons, card_map, he']⟩ =
      c ⟨(e'.map (extendEmb v v_l hv_ne)).cons w₂ h₂, by rw [card_cons, card_map, he']⟩ := by
  let v' := extendEmb v v_l hv_ne
  by_cases hlast : Fin.last l ∈ e'
  · have he'_erase : (e'.erase (Fin.last l)).card = r - 1 := by
      have := card_erase_add_one hlast
      omega
    have hnot_last : Fin.last l ∉ e'.erase (Fin.last l) := notMem_erase _ _
    obtain ⟨e₀, he₀_map, he₀_card⟩ := subset_castSucc_of_notMem_last _ hnot_last
    have he₀_card' : e₀.card = r - 1 := by omega
    have hvl_not : v_l ∉ e₀.map v := fun h ↦ by
      obtain ⟨j, -, hj⟩ := mem_map.mp h
      exact hv_ne j hj
    have hmap_eq : e'.map v' = (e₀.map v).cons v_l hvl_not := by
      ext x
      simp only [mem_map, mem_cons]
      constructor
      · rintro ⟨a, ha, rfl⟩
        induction a using Fin.lastCases with
        | last => exact Or.inl (extendEmb_last v v_l hv_ne)
        | cast a₀ =>
          right
          have ha' : a₀.castSucc ∈ e'.erase (Fin.last l) :=
            mem_erase.mpr ⟨Fin.castSucc_ne_last a₀, ha⟩
          rw [← he₀_map, mem_map] at ha'
          obtain ⟨b, hb, hba⟩ := ha'
          exact ⟨b, hb, by rw [Fin.castSucc_inj.mp hba, extendEmb_castSucc]⟩
      · rintro (hx | ⟨b, hb, rfl⟩)
        · rw [hx]
          exact ⟨Fin.last l, hlast, extendEmb_last v v_l hv_ne⟩
        · have hb' : b.castSucc ∈ e' :=
            erase_subset _ _ (he₀_map ▸ mem_map_of_mem Fin.castSuccEmb hb)
          exact ⟨b.castSucc, hb', extendEmb_castSucc v v_l hv_ne b⟩
    have hφ₁ := hU'eq hw₁ ⟨e₀, he₀_card'⟩
    have hφ₂ := hU'eq hw₂ ⟨e₀, he₀_card'⟩
    have hw₁_not : w₁ ∉ (e₀.map v).cons v_l hvl_not := by rwa [← hmap_eq]
    have hw₂_not : w₂ ∉ (e₀.map v).cons v_l hvl_not := by rwa [← hmap_eq]
    have hsub₁ : (((e'.map v').cons w₁ h₁ : Finset (Fin N)) =
        ((e₀.map v).cons v_l hvl_not).cons w₁ hw₁_not) := by simp [hmap_eq]
    have hsub₂ : (((e'.map v').cons w₂ h₂ : Finset (Fin N)) =
        ((e₀.map v).cons v_l hvl_not).cons w₂ hw₂_not) := by simp [hmap_eq]
    calc c ⟨(e'.map v').cons w₁ h₁, _⟩
        = c ⟨((e₀.map v).cons v_l hvl_not).cons w₁ hw₁_not, _⟩ :=
          congrArg c (Subtype.ext hsub₁)
      _ = i₀ ⟨e₀, he₀_card'⟩ := hφ₁
      _ = c ⟨((e₀.map v).cons v_l hvl_not).cons w₂ hw₂_not, _⟩ := hφ₂.symm
      _ = c ⟨(e'.map v').cons w₂ h₂, _⟩ := congrArg c (Subtype.ext hsub₂.symm)
  · obtain ⟨e₀, he₀_map, he₀_card⟩ := subset_castSucc_of_notMem_last e' hlast
    have hmap_eq : e'.map v' = e₀.map v := by rw [← he₀_map, map_extendEmb_castSucc]
    have hw₁' : w₁ ∉ e₀.map v := by rwa [← hmap_eq]
    have hw₂' : w₂ ∉ e₀.map v := by rwa [← hmap_eq]
    have hsub₁ : (e'.map v').cons w₁ h₁ = (e₀.map v).cons w₁ hw₁' := by simp [hmap_eq]
    have hsub₂ : (e'.map v').cons w₂ h₂ = (e₀.map v).cons w₂ hw₂' := by simp [hmap_eq]
    have hw₁U : w₁ ∈ U := (erase_subset _ U) (hU'mem hw₁)
    have hw₂U : w₂ ∈ U := (erase_subset _ U) (hU'mem hw₂)
    calc c ⟨(e'.map v').cons w₁ h₁, _⟩
        = c ⟨(e₀.map v).cons w₁ hw₁', _⟩ := congrArg c (Subtype.ext hsub₁)
      _ = c ⟨(e₀.map v).cons w₂ hw₂', _⟩ := hUc e₀ (by omega) w₁ w₂ hw₁U hw₂U hw₁' hw₂'
      _ = c ⟨(e'.map v').cons w₂ h₂, _⟩ := congrArg c (Subtype.ext hsub₂.symm)

private lemma greedyOrdering_step_ord {r k N l : ℕ}
    {c : {e : Finset (Fin N) // e.card = r + 1} → Fin k}
    {v : Fin l ↪ Fin N} {U : Finset (Fin N)} {v_l : Fin N} (hv_ne : ∀ j : Fin l, v j ≠ v_l)
    (hv_lU : v_l ∈ U)
    (hUc : ∀ (e : Finset (Fin l)) (he : e.card = r),
      ∀ (w₁ w₂ : Fin N), w₁ ∈ U → w₂ ∈ U →
        ∀ (h₁ : w₁ ∉ e.map v) (h₂ : w₂ ∉ e.map v),
          c ⟨(e.map v).cons w₁ h₁, by rw [card_cons, card_map, he]⟩ =
            c ⟨(e.map v).cons w₂ h₂, by rw [card_cons, card_map, he]⟩)
    (hUd : ∀ (e : Finset (Fin l)) (he : e.card = r) (j : Fin l), (∀ a ∈ e, a < j) →
      ∀ (w : Fin N), w ∈ U →
        ∀ (h₁ : v j ∉ e.map v) (h₂ : w ∉ e.map v),
          c ⟨(e.map v).cons (v j) h₁, by rw [card_cons, card_map, he]⟩ =
            c ⟨(e.map v).cons w h₂, by rw [card_cons, card_map, he]⟩)
    {e' : Finset (Fin (l + 1))} (he' : e'.card = r) (j' : Fin (l + 1)) (hlt : ∀ a ∈ e', a < j')
    {w : Fin N} (hw : w ∈ U) (h₁ : extendEmb v v_l hv_ne j' ∉ e'.map (extendEmb v v_l hv_ne))
    (h₂ : w ∉ e'.map (extendEmb v v_l hv_ne)) :
    c ⟨(e'.map (extendEmb v v_l hv_ne)).cons (extendEmb v v_l hv_ne j') h₁,
        by rw [card_cons, card_map, he']⟩ =
      c ⟨(e'.map (extendEmb v v_l hv_ne)).cons w h₂, by rw [card_cons, card_map, he']⟩ := by
  let v' := extendEmb v v_l hv_ne
  by_cases hjl : j' = Fin.last l
  · subst hjl
    have hnot_last : Fin.last l ∉ e' := fun hmem ↦ (lt_irrefl _ (hlt _ hmem)).elim
    obtain ⟨e₀, he₀_map, he₀_card⟩ := subset_castSucc_of_notMem_last e' hnot_last
    have hmap_eq : e'.map v' = e₀.map v := by rw [← he₀_map, map_extendEmb_castSucc]
    have hlast_eq : v' (Fin.last l) = v_l := extendEmb_last v v_l hv_ne
    have hvl' : v_l ∉ e₀.map v := fun h ↦ by
      obtain ⟨j, -, hj⟩ := mem_map.mp h
      exact hv_ne j hj
    have hw' : w ∉ e₀.map v := by rwa [← hmap_eq]
    have hsub₁ : (e'.map v').cons (v' (Fin.last l)) h₁ = (e₀.map v).cons v_l hvl' := by
      simp [hmap_eq, hlast_eq]
    have hsub₂ : (e'.map v').cons w h₂ = (e₀.map v).cons w hw' := by simp [hmap_eq]
    calc c ⟨(e'.map v').cons (v' (Fin.last l)) h₁, _⟩
        = c ⟨(e₀.map v).cons v_l hvl', _⟩ := congrArg c (Subtype.ext hsub₁)
      _ = c ⟨(e₀.map v).cons w hw', _⟩ := hUc e₀ (by omega) v_l w hv_lU hw hvl' hw'
      _ = c ⟨(e'.map v').cons w h₂, _⟩ := congrArg c (Subtype.ext hsub₂.symm)
  · obtain ⟨e₀, j₀, hj_eq, he₀_map, he₀_card, hlt₀⟩ :=
      subset_castSucc_of_forall_lt e' j' hjl hlt
    have hmap_eq : e'.map v' = e₀.map v := by rw [← he₀_map, map_extendEmb_castSucc]
    have hvj_eq : v' j' = v j₀ := by rw [hj_eq]; exact extendEmb_castSucc v v_l hv_ne j₀
    have hvj' : v j₀ ∉ e₀.map v := by rw [← hmap_eq, ← hvj_eq]; exact h₁
    have hw' : w ∉ e₀.map v := by rw [← hmap_eq]; exact h₂
    have hsub₁ : (e'.map v').cons (v' j') h₁ = (e₀.map v).cons (v j₀) hvj' := by
      simp [hmap_eq, hvj_eq]
    have hsub₂ : (e'.map v').cons w h₂ = (e₀.map v).cons w hw' := by simp [hmap_eq]
    calc c ⟨(e'.map v').cons (v' j') h₁, _⟩
        = c ⟨(e₀.map v).cons (v j₀) hvj', _⟩ := congrArg c (Subtype.ext hsub₁)
      _ = c ⟨(e₀.map v).cons w hw', _⟩ := hUd e₀ (by omega) j₀ hlt₀ w hw hvj' hw'
      _ = c ⟨(e'.map v').cons w h₂, _⟩ := congrArg c (Subtype.ext hsub₂.symm)

private lemma greedyOrdering_step {r k M N l : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hlM : l + 1 ≤ M)
    (c : {e : Finset (Fin N) // e.card = r + 1} → Fin k)
    (v : Fin l ↪ Fin N) (U : Finset (Fin N)) (hvU : ∀ j : Fin l, v j ∉ U)
    (hUcard : (2 * k ^ (M ^ (r - 1))) ^ (M - l) ≤ U.card)
    (hUc : ∀ (e : Finset (Fin l)) (he : e.card = r),
      ∀ (w₁ w₂ : Fin N), w₁ ∈ U → w₂ ∈ U →
        ∀ (h₁ : w₁ ∉ e.map v) (h₂ : w₂ ∉ e.map v),
          c ⟨(e.map v).cons w₁ h₁, by rw [card_cons, card_map, he]⟩ =
            c ⟨(e.map v).cons w₂ h₂, by rw [card_cons, card_map, he]⟩)
    (hUd : ∀ (e : Finset (Fin l)) (he : e.card = r) (j : Fin l), (∀ a ∈ e, a < j) →
      ∀ (w : Fin N), w ∈ U →
        ∀ (h₁ : v j ∉ e.map v) (h₂ : w ∉ e.map v),
          c ⟨(e.map v).cons (v j) h₁, by rw [card_cons, card_map, he]⟩ =
            c ⟨(e.map v).cons w h₂, by rw [card_cons, card_map, he]⟩) :
    ∃ (v' : Fin (l + 1) ↪ Fin N) (U' : Finset (Fin N)),
      (∀ j : Fin (l + 1), v' j ∉ U') ∧
      (2 * k ^ (M ^ (r - 1))) ^ (M - (l + 1)) ≤ U'.card ∧
      (∀ (e : Finset (Fin (l + 1))) (he : e.card = r),
        ∀ (w₁ w₂ : Fin N), w₁ ∈ U' → w₂ ∈ U' →
          ∀ (h₁ : w₁ ∉ e.map v') (h₂ : w₂ ∉ e.map v'),
            c ⟨(e.map v').cons w₁ h₁, by rw [card_cons, card_map, he]⟩ =
              c ⟨(e.map v').cons w₂ h₂, by rw [card_cons, card_map, he]⟩) ∧
      (∀ (e : Finset (Fin (l + 1))) (he : e.card = r) (j : Fin (l + 1)), (∀ a ∈ e, a < j) →
        ∀ (w : Fin N), w ∈ U' →
          ∀ (h₁ : v' j ∉ e.map v') (h₂ : w ∉ e.map v'),
            c ⟨(e.map v').cons (v' j) h₁, by rw [card_cons, card_map, he]⟩ =
              c ⟨(e.map v').cons w h₂, by rw [card_cons, card_map, he]⟩) := by
  classical
  set B : ℕ := k ^ (M ^ (r - 1))
  set q : ℕ := (2 * B) ^ (M - (l + 1))
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hk
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by omega)
  have hU_ge : 2 * B * q ≤ U.card := by
    have hsub : M - l = (M - (l + 1)) + 1 := by omega
    calc 2 * B * q = (2 * B) ^ ((M - (l + 1)) + 1) := by rw [pow_succ, mul_comm q]
      _ = (2 * B) ^ (M - l) := by rw [hsub]
      _ ≤ U.card := hUcard
  have hUne : U.Nonempty := by
    rw [← card_pos]
    have : 2 ≤ 2 * B * q := by nlinarith
    omega
  obtain ⟨v_l, hv_lU⟩ := hUne
  have hv_ne : ∀ j : Fin l, v j ≠ v_l := fun j h ↦ hvU j (h ▸ hv_lU)
  let v' := extendEmb v v_l hv_ne
  let U₁ := U.erase v_l
  have hU₁card : 2 * B * q - 1 ≤ U₁.card := by rw [card_erase_of_mem hv_lU]; omega
  let ι := {e : Finset (Fin l) // e.card = r - 1}
  let φ : Fin N → (ι → Fin k) := fun w e ↦
    if hw : w ∈ U₁ then
      c ⟨((e.val.map v).cons v_l (fun h ↦ by
            obtain ⟨j, -, hj⟩ := mem_map.mp h; exact hv_ne j hj)).cons w
          (by rw [mem_cons, not_or]; exact ⟨(mem_erase.mp hw).1, fun h ↦ by
            obtain ⟨j, -, hj⟩ := mem_map.mp h; exact hvU j (hj ▸ (mem_erase.mp hw).2)⟩),
        by rw [card_cons, card_cons, card_map, e.property]; omega⟩
    else ⟨0, hk⟩
  let I : Finset (ι → Fin k) := Finset.univ
  have hIcard : I.card ≤ B := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, card_subtype_finset_card]
    refine Nat.pow_le_pow_right hk ?_
    calc l.choose (r - 1) ≤ l ^ (r - 1) := Nat.choose_le_pow l (r - 1)
      _ ≤ M ^ (r - 1) := Nat.pow_le_pow_left (by omega) (r - 1)
  have hsum_lt : ∑ _i ∈ I, (q - 1) < ∑ i ∈ I, (U₁.filter (fun w ↦ φ w = i)).card := by
    rw [← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _), sum_const, smul_eq_mul]
    have hBq : B * (q - 1) + B = B * q := by rw [← mul_add_one, Nat.sub_add_cancel hq1]
    have hBq_pos : 0 < B * q := Nat.mul_pos hB1 hq1
    have h2Bq : 2 * B * q = B * q + B * q := by ring
    have hmul_le : I.card * (q - 1) ≤ B * (q - 1) := Nat.mul_le_mul_right _ hIcard
    omega
  obtain ⟨i₀, -, hi₀⟩ := exists_lt_of_sum_lt hsum_lt
  let U' := U₁.filter (fun w ↦ φ w = i₀)
  have hU'subU : U' ⊆ U := (filter_subset _ U₁).trans (erase_subset _ U)
  refine ⟨v', U', ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjU : v' j ∈ U := hU'subU hj
    induction j using Fin.lastCases with
    | last => rw [extendEmb_last] at hj; exact (mem_erase.mp (mem_filter.mp hj).1).1 rfl
    | cast j₀ => rw [extendEmb_castSucc] at hjU; exact hvU j₀ hjU
  · have hq_succ : q = (q - 1) + 1 := (Nat.sub_add_cancel hq1).symm
    rw [hq_succ]
    exact Nat.succ_le_of_lt hi₀
  · intro e' he' w₁ w₂ hw₁ hw₂ h₁ h₂
    refine greedyOrdering_step_const (i₀ := i₀) hr hv_ne hvU hUc U'
      (fun hw ↦ (mem_filter.mp hw).1) (fun {w} hw e ↦ ?_) he' hw₁ hw₂ h₁ h₂
    have hφ := congrFun (mem_filter.mp hw).2 e
    dsimp only [φ] at hφ
    rw [dite_eq_left_of_eq_true (eq_true (mem_filter.mp hw).1)] at hφ
    exact hφ
  · intro e' he' j' hlt w hw h₁ h₂
    exact greedyOrdering_step_ord hv_ne hv_lU hUc hUd he' j' hlt (hU'subU hw) h₁ h₂

private lemma exists_greedyOrdering {r k M : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (c : {e : Finset (Fin ((2 * k ^ (M ^ (r - 1))) ^ M)) // e.card = r + 1} → Fin k) :
    ∀ l : ℕ, l ≤ M →
      ∃ (v : Fin l ↪ Fin ((2 * k ^ (M ^ (r - 1))) ^ M))
        (U : Finset (Fin ((2 * k ^ (M ^ (r - 1))) ^ M))),
        (∀ j : Fin l, v j ∉ U) ∧
        (2 * k ^ (M ^ (r - 1))) ^ (M - l) ≤ U.card ∧
        (∀ (e : Finset (Fin l)) (he : e.card = r),
          ∀ (w₁ w₂ : Fin ((2 * k ^ (M ^ (r - 1))) ^ M)), w₁ ∈ U → w₂ ∈ U →
            ∀ (h₁ : w₁ ∉ e.map v) (h₂ : w₂ ∉ e.map v),
              c ⟨(e.map v).cons w₁ h₁, by rw [card_cons, card_map, he]⟩ =
                c ⟨(e.map v).cons w₂ h₂, by rw [card_cons, card_map, he]⟩) ∧
        (∀ (e : Finset (Fin l)) (he : e.card = r) (j : Fin l), (∀ a ∈ e, a < j) →
          ∀ (w : Fin ((2 * k ^ (M ^ (r - 1))) ^ M)), w ∈ U →
            ∀ (h₁ : v j ∉ e.map v) (h₂ : w ∉ e.map v),
              c ⟨(e.map v).cons (v j) h₁, by rw [card_cons, card_map, he]⟩ =
                c ⟨(e.map v).cons w h₂, by rw [card_cons, card_map, he]⟩) := by
  intro l hlM
  induction l with
  | zero =>
    refine ⟨⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩, Finset.univ, fun j ↦ Fin.elim0 j, ?_, ?_, ?_⟩
    · simp
    · intro e he
      have he0 : e.card = 0 := by simpa using card_le_univ e
      omega
    · intro _ _ j
      exact Fin.elim0 j
  | succ l ih =>
    obtain ⟨v, U, hvU, hUcard, hUc, hUd⟩ := ih (Nat.le_of_succ_le hlM)
    exact greedyOrdering_step hr hk hlM c v U hvU hUcard hUc hUd

/-- **One-step Erdős–Rado greedy ordering bound.** For `1 ≤ r`, `1 ≤ k`, and `1 ≤ s`,
`hypergraphRamsey (r + 1) (fun _ : Fin k ↦ s) ≤ 2 ^ M * k ^ (M ^ r)` where
`M = hypergraphRamsey r (fun _ : Fin k ↦ s - 1)`. -/
theorem hypergraphRamsey_succ_le_two_pow_mul {r k s : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hs : 1 ≤ s) :
    hypergraphRamsey (r + 1) (fun _ : Fin k ↦ s) ≤
      2 ^ hypergraphRamsey r (fun _ : Fin k ↦ s - 1) *
        k ^ (hypergraphRamsey r (fun _ : Fin k ↦ s - 1) ^ r) := by
  classical
  set M : ℕ := hypergraphRamsey r (fun _ : Fin k ↦ s - 1)
  set B : ℕ := k ^ (M ^ (r - 1))
  set N : ℕ := (2 * B) ^ M
  have hN_eq : N = 2 ^ M * k ^ (M ^ r) := by
    calc N = (2 * k ^ (M ^ (r - 1))) ^ M := rfl
      _ = 2 ^ M * (k ^ (M ^ (r - 1))) ^ M := mul_pow _ _ _
      _ = 2 ^ M * k ^ (M ^ (r - 1) * M) := by rw [← pow_mul]
      _ = 2 ^ M * k ^ (M ^ r) := by rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [← hN_eq, hypergraphRamsey_le_iff, isHypergraphRamsey_iff]
  intro c
  obtain ⟨v, U, hvU, hUcard, _, hUd⟩ := exists_greedyOrdering hr hk c M le_rfl
  rw [Nat.sub_self, pow_zero] at hUcard
  obtain ⟨v_M, hv_MU⟩ := card_pos.mp (by omega : 0 < U.card)
  let c' : {e : Finset (Fin M) // e.card = r} → Fin k := fun e ↦
    have hvM_not : v_M ∉ e.val.map v := fun h ↦ by
      obtain ⟨j, -, hj⟩ := mem_map.mp h
      exact hvU j (hj ▸ hv_MU)
    c ⟨(e.val.map v).cons v_M hvM_not, by rw [card_cons, card_map, e.property]⟩
  obtain ⟨i, S', hS'card, hS'mono⟩ :=
    isHypergraphRamsey_iff.mp (isHypergraphRamsey_hypergraphRamsey r (fun _ : Fin k ↦ s - 1)) c'
  have hvM_notS : v_M ∉ S'.map v := fun h ↦ by
    obtain ⟨j, -, hj⟩ := mem_map.mp h
    exact hvU j (hj ▸ hv_MU)
  let S : Finset (Fin N) := (S'.map v).cons v_M hvM_notS
  refine ⟨i, S, ?_, ?_⟩
  · rw [card_cons, card_map, hS'card]
    exact Nat.sub_add_cancel hs
  · rw [isUniformMono_iff]
    intro f hf hfS
    by_cases hvMf : v_M ∈ f
    · have hf_sub : f.erase v_M ⊆ S'.map v := fun x hx ↦ by
        obtain ⟨hxne, hxf⟩ := mem_erase.mp hx
        rcases mem_cons.mp (hfS hxf) with rfl | hxS
        · exact (hxne rfl).elim
        · exact hxS
      let f' : Finset (Fin M) := S'.filter (fun a ↦ v a ∈ f.erase v_M)
      have hf'map : f'.map v = f.erase v_M := by
        ext x
        simp only [f', mem_map, mem_filter]
        refine ⟨fun ⟨a, ⟨_, ha⟩, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
        obtain ⟨a, haS', rfl⟩ := mem_map.mp (hf_sub hx)
        exact ⟨a, ⟨haS', hx⟩, rfl⟩
      have hf'card : f'.card = r := by
        have h1 := card_erase_add_one hvMf
        rw [← card_map v, hf'map]
        omega
      have hc'f' : c' ⟨f', hf'card⟩ = i :=
        isUniformMono_iff.mp hS'mono f' hf'card (filter_subset _ S')
      have hcons_eq : (f'.map v).cons v_M (by rw [hf'map]; exact notMem_erase _ _) = f := by
        rw [cons_eq_insert, hf'map, insert_erase hvMf]
      exact (congrArg c (Subtype.ext hcons_eq.symm)).trans hc'f'
    · have hf_sub : f ⊆ S'.map v := fun x hxf ↦ by
        rcases mem_cons.mp (hfS hxf) with rfl | hxS
        · exact (hvMf hxf).elim
        · exact hxS
      let f' : Finset (Fin M) := S'.filter (fun a ↦ v a ∈ f)
      have hf'map : f'.map v = f := by
        ext x
        simp only [f', mem_map, mem_filter]
        refine ⟨fun ⟨a, ⟨_, ha⟩, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
        obtain ⟨a, haS', rfl⟩ := mem_map.mp (hf_sub hx)
        exact ⟨a, ⟨haS', hx⟩, rfl⟩
      have hf'card : f'.card = r + 1 := by rw [← card_map v, hf'map, hf]
      have hf'ne : f'.Nonempty := card_pos.mp (by omega)
      let j : Fin M := f'.max' hf'ne
      let e : Finset (Fin M) := f'.erase j
      have hjf' : j ∈ f' := max'_mem f' hf'ne
      have he_card : e.card = r := by
        dsimp only [e]
        have h1 := card_erase_add_one hjf'
        omega
      have he_sub : e ⊆ S' := (erase_subset j f').trans (filter_subset _ S')
      have he_lt : ∀ a ∈ e, a < j := fun a ha ↦ by
        obtain ⟨hne, haf'⟩ := mem_erase.mp ha
        exact lt_of_le_of_ne (le_max' f' a haf') hne
      have hvj_not : v j ∉ e.map v := fun h ↦ by
        obtain ⟨a, ha, haj⟩ := mem_map.mp h
        exact (ne_of_lt (he_lt a ha)) (v.injective haj)
      have hvM_not : v_M ∉ e.map v := fun h ↦ by
        obtain ⟨a, -, ha⟩ := mem_map.mp h
        exact hvU a (ha ▸ hv_MU)
      have hcons_f : (e.map v).cons (v j) hvj_not = f := by
        rw [← hf'map, ← map_cons (ha := notMem_erase j f'), cons_eq_insert, insert_erase hjf']
      calc c ⟨f, hf⟩
          = c ⟨(e.map v).cons (v j) hvj_not, by rw [card_cons, card_map, he_card]⟩ :=
            congrArg c (Subtype.ext hcons_f.symm)
        _ = c ⟨(e.map v).cons v_M hvM_not, by rw [card_cons, card_map, he_card]⟩ :=
            hUd e he_card j he_lt v_M hv_MU hvj_not hvM_not
        _ = c' ⟨e, he_card⟩ := rfl
        _ = i := isUniformMono_iff.mp hS'mono e he_card he_sub

/-! ### 3. Erdős–Rado Binary Tower Upper Bound -/

/-- **Erdős–Rado iterated base-`2` exponential bound.** For every `r ≥ 2` and `s ≥ 2`, there
exists `c ≥ 1` such that for every `k ≥ 2`,
`(hypergraphRamsey r (fun _ : Fin k ↦ s) : ℝ) ≤ Real.iterExpTwo (r - 1) (c * k * Real.logb 2 k)`. -/
theorem hypergraphRamsey_const_le_iterExpTwo {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {k : ℕ}, 2 ≤ k →
        (hypergraphRamsey r (fun _ : Fin k ↦ s) : ℝ) ≤
          Real.iterExpTwo (r - 1) (c * k * Real.logb 2 k) := by
  suffices hmain : ∀ r : ℕ, 2 ≤ r → ∀ s : ℕ, 2 ≤ s →
      ∃ c : ℝ, 1 ≤ c ∧ ∀ {k : ℕ}, 2 ≤ k →
        (hypergraphRamsey r (fun _ : Fin k ↦ s) : ℝ) ≤
          Real.iterExpTwo (r - 1) (c * k * Real.logb 2 k) from
    hmain r hr s hs
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro s hs
    refine ⟨((s - 1 : ℕ) : ℝ), Nat.one_le_cast.mpr (by omega), fun {k} hk ↦ ?_⟩
    have hnat := hypergraphRamsey_two_const_le_pow hk (by omega : 1 ≤ s)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hpow : (k : ℝ) ^ (k * (s - 1) : ℕ) =
        Real.iterExpTwo 1 (((s - 1 : ℕ) : ℝ) * (k : ℝ) * Real.logb 2 k) := by
      rw [Real.iterExpTwo_one]
      conv_lhs => rw [← Real.rpow_logb zero_lt_two (by norm_num) hk_pos]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1
      push_cast
      ring
    calc (hypergraphRamsey 2 (fun _ : Fin k ↦ s) : ℝ)
        ≤ ((k ^ (k * (s - 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      _ = (k : ℝ) ^ (k * (s - 1) : ℕ) := by push_cast; rfl
      _ = Real.iterExpTwo (2 - 1) (((s - 1 : ℕ) : ℝ) * k * Real.logb 2 k) := hpow
  | succ r hr ih =>
    intro s hs
    by_cases hs2 : s = 2
    · subst hs2
      refine ⟨1, le_rfl, fun {k} hk ↦ ?_⟩
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      have hR : hypergraphRamsey (r + 1) (fun _ : Fin k ↦ 2) = 2 := by
        rw [hypergraphRamsey_eq_inf'_of_exists_lt ⟨⟨0, by omega⟩, by omega⟩]
        exact inf'_const univ_nonempty 2
      have hlog1 : 1 ≤ Real.logb 2 k := by
        rw [← Real.logb_self_eq_one one_lt_two]
        exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hk)
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hx1 : 1 ≤ 1 * (k : ℝ) * Real.logb 2 k := by nlinarith
      rw [hR, Nat.add_sub_cancel]
      simpa using Real.two_le_iterExpTwo (by omega : 1 ≤ r) hx1
    · obtain ⟨c', hc'1, ih'⟩ := ih (s - 1) (by omega)
      refine ⟨((r + 2 : ℕ) : ℝ) * c', ?_, fun {k} hk ↦ ?_⟩
      · have hr2 : (1 : ℝ) ≤ (r + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ r + 2)
        nlinarith
      · set M : ℕ := hypergraphRamsey r (fun _ : Fin k ↦ s - 1)
        set x : ℝ := c' * (k : ℝ) * Real.logb 2 k
        set Y : ℝ := Real.iterExpTwo (r - 1) x
        have hlog1 : 1 ≤ Real.logb 2 k := by
          rw [← Real.logb_self_eq_one one_lt_two]
          exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hk)
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hck1 : 1 ≤ c' * (k : ℝ) := by nlinarith
        have hx1 : 1 ≤ x := by nlinarith
        have hr1 : 1 ≤ r - 1 := by omega
        have hY2 : 2 ≤ Y := Real.two_le_iterExpTwo hr1 hx1
        have hMY : (M : ℝ) ≤ Y := ih' hk
        have hlog_le_x : Real.logb 2 k ≤ x := by
          have hlog0 : 0 ≤ Real.logb 2 k := by linarith
          nlinarith
        have hx_le_Y : x ≤ Y := by
          simpa [Real.iterExpTwo_zero] using Real.iterExpTwo_le_of_le (Nat.zero_le (r - 1)) x
        have hlog_le_Y : Real.logb 2 k ≤ Y := hlog_le_x.trans hx_le_Y
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        have hlog0 : 0 ≤ Real.logb 2 k := by linarith
        have hY1 : 1 ≤ Y := by linarith
        have hpow_le : (M : ℝ) ^ r ≤ Y ^ r := pow_le_pow_left₀ hM0 hMY r
        have hexp_le : (M : ℝ) + Real.logb 2 k * (M : ℝ) ^ r ≤ Y ^ (r + 2) := by
          have hY_le_pow : Y ≤ Y ^ (r + 1) := le_self_pow₀ hY1 (by omega)
          calc (M : ℝ) + Real.logb 2 k * (M : ℝ) ^ r
              ≤ Y + Y * Y ^ r :=
                add_le_add hMY (mul_le_mul hlog_le_Y hpow_le (by positivity) (by linarith))
            _ = Y + Y ^ (r + 1) := by rw [pow_succ']
            _ ≤ Y ^ (r + 1) + Y ^ (r + 1) := add_le_add_left hY_le_pow _
            _ = 2 * Y ^ (r + 1) := by ring
            _ ≤ Y * Y ^ (r + 1) := mul_le_mul_of_nonneg_right hY2 (pow_nonneg (by linarith) _)
            _ = Y ^ (r + 2) := by rw [← pow_succ']
        have hYpow : Y ^ (r + 2) ≤
            Real.iterExpTwo (r - 1) (((r + 2 : ℕ) : ℝ) * c' * (k : ℝ) * Real.logb 2 k) := by
          have hmul_eq : ((r + 2 : ℕ) : ℝ) * c' * (k : ℝ) * Real.logb 2 k =
              ((r + 2 : ℕ) : ℝ) * x := by ring
          rw [hmul_eq]
          exact Real.pow_le_iterExpTwo_mul hr1 (by omega : 1 ≤ r + 2) hx1
        have hnat := hypergraphRamsey_succ_le_two_pow_mul (by omega : 1 ≤ r) (by omega : 1 ≤ k)
          (by omega : 1 ≤ s)
        have hcast : (hypergraphRamsey (r + 1) (fun _ : Fin k ↦ s) : ℝ) ≤
            (2 : ℝ) ^ ((M : ℝ) + Real.logb 2 k * (M : ℝ) ^ r) := by
          have hk_pos : (0 : ℝ) < k := by linarith
          calc (hypergraphRamsey (r + 1) (fun _ : Fin k ↦ s) : ℝ)
              ≤ ((2 ^ M * k ^ (M ^ r) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
            _ = (2 : ℝ) ^ M * (k : ℝ) ^ (M ^ r) := by push_cast; rfl
            _ = (2 : ℝ) ^ (M : ℝ) * (k : ℝ) ^ ((M ^ r : ℕ) : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_natCast]
            _ = (2 : ℝ) ^ (M : ℝ) * (k : ℝ) ^ ((M : ℝ) ^ r) := by
                push_cast; rfl
            _ = (2 : ℝ) ^ (M : ℝ) * ((2 : ℝ) ^ Real.logb 2 k) ^ ((M : ℝ) ^ r) := by
                rw [Real.rpow_logb zero_lt_two (by norm_num) hk_pos]
            _ = (2 : ℝ) ^ (M : ℝ) * (2 : ℝ) ^ (Real.logb 2 k * (M : ℝ) ^ r) := by
                rw [← Real.rpow_mul zero_le_two]
            _ = (2 : ℝ) ^ ((M : ℝ) + Real.logb 2 k * (M : ℝ) ^ r) := by
                rw [← Real.rpow_add zero_lt_two]
        have hrsub : (r + 1) - 1 = (r - 1) + 1 := by omega
        rw [hrsub, Real.iterExpTwo_succ]
        exact hcast.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (hexp_le.trans hYpow))

/-- **Erdős–Rado binary tower upper bound.** For every `r ≥ 2` and `s ≥ 2`, there exists
`c ≥ 1` such that for every `k ≥ 2`,
`(hypergraphRamsey r (fun _ : Fin k ↦ s) : ℝ) ≤ Real.binaryTower r (c * k * Real.logb 2 k)`. -/
theorem hypergraphRamsey_const_le_binaryTower {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {k : ℕ}, 2 ≤ k →
        (hypergraphRamsey r (fun _ : Fin k ↦ s) : ℝ) ≤
          Real.binaryTower r (c * k * Real.logb 2 k) := by
  simpa only [Real.binaryTower_def] using hypergraphRamsey_const_le_iterExpTwo hr hs

/-! ### 4. Concrete Evaluations and Hypothesis-Sharpness Witnesses -/

/-- Concrete arity-`2` bound `hypergraphRamsey 2 (fun _ : Fin 2 ↦ 3) ≤ 16`. -/
theorem hypergraphRamsey_two_three_le_sixteen :
    hypergraphRamsey 2 (fun _ : Fin 2 ↦ 3) ≤ 16 := by
  simpa using hypergraphRamsey_two_const_le_pow (k := 2) (s := 3) (by decide) (by decide)

/-- Concrete arity-`3` greedy bound `hypergraphRamsey 3 (fun _ : Fin 2 ↦ 4) ≤ 2 ^ 42`, obtained
from `hypergraphRamsey 2 (fun _ : Fin 2 ↦ 3) = 6`. -/
theorem hypergraphRamsey_three_four_two_le :
    hypergraphRamsey 3 (fun _ : Fin 2 ↦ 4) ≤ 2 ^ 42 := by
  have hM : hypergraphRamsey 2 (fun _ : Fin 2 ↦ 3) = 6 := by
    rw [hypergraphRamsey_two_eq_edgeRamseyNumber, ← SimpleGraph.multicolorCliqueRamsey_def,
      SimpleGraph.multicolorCliqueRamsey_fin_two, SimpleGraph.cliqueRamsey_three_three]
  have hstep := hypergraphRamsey_succ_le_two_pow_mul (r := 2) (k := 2) (s := 4)
    (by decide) (by decide) (by decide)
  change hypergraphRamsey 3 (fun _ : Fin 2 ↦ 4) ≤
      2 ^ hypergraphRamsey 2 (fun _ : Fin 2 ↦ 3) *
        2 ^ (hypergraphRamsey 2 (fun _ : Fin 2 ↦ 3) ^ 2) at hstep
  rw [hM] at hstep
  simpa using hstep

/-- Sharpness witness for `2 ≤ k` in `Finset.hypergraphRamsey_const_le_binaryTower`: at `k = 1`,
`hypergraphRamsey 3 (fun _ : Fin 1 ↦ 3) = 3 > 2 = Real.binaryTower 3 (c * 1 * Real.logb 2 1)`
for every `c : ℝ`. -/
theorem not_hypergraphRamsey_three_le_binaryTower_one :
    ∀ c : ℝ, ¬ ((hypergraphRamsey 3 (fun _ : Fin 1 ↦ 3) : ℝ) ≤
      Real.binaryTower 3 (c * 1 * Real.logb 2 1)) := by
  intro c
  have hR : hypergraphRamsey 3 (fun _ : Fin 1 ↦ 3) = 3 :=
    hypergraphRamsey_eq_self_of_forall_eq (fun _ ↦ rfl)
  rw [hR, Real.logb_one, mul_zero, Real.binaryTower_def]
  norm_num [Real.iterExpTwo_succ, Real.iterExpTwo_zero]

/-- Sharpness witness for `2 ≤ r` in `Finset.hypergraphRamsey_const_le_binaryTower`: at `r = 1`,
`hypergraphRamsey 1 (fun _ : Fin 2 ↦ 3) = 5 > 2 = Real.binaryTower 1 (1 * 2 * Real.logb 2 2)`. -/
theorem not_hypergraphRamsey_one_le_binaryTower_two :
    ¬ ((hypergraphRamsey 1 (fun _ : Fin 2 ↦ 3) : ℝ) ≤
      Real.binaryTower 1 (1 * 2 * Real.logb 2 2)) := by
  have hR : hypergraphRamsey 1 (fun _ : Fin 2 ↦ 3) = 5 := by
    rw [hypergraphRamsey_one (fun _ ↦ by decide)]
    decide
  rw [hR, Real.logb_self_eq_one one_lt_two, Real.binaryTower_one]
  norm_num

end Finset

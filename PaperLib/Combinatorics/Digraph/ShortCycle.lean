module

public import PaperLib.Combinatorics.Digraph.BipartiteCycle
public import PaperLib.Combinatorics.Digraph.Copy

/-!
# Directed Cycle Blowups and the Chvátal–Szemerédi Short Cycle Theorem

This module develops two foundational tools in extremal directed graph theory around the
Caccetta–Häggkvist conjecture (`Digraph.CaccettaHaggkvistConjecture`):

1. **Directed cycle blowups `C_ℓ[b]`**: the lexicographic product
   `Digraph.directedCycleBlowup ℓ b := (directedCycle ℓ).lexProd (⊥ : Digraph (Fin b))` on
   `Fin ℓ × Fin b`, its adjacency characterization, looplessness (`2 ≤ ℓ`), orientation
   (`3 ≤ ℓ`, with negative witness at `ℓ = 2`), uniform outdegrees, indegrees, and minimum
   semidegree `b` (`1 ≤ ℓ`), cycle-length lower bound `ℓ`, and the homomorphism/copy size
   bound `ℓ * H.minSemidegree ≤ Fintype.card W` for any digraph `H` mapping homomorphically
   into `directedCycle ℓ` or admitting a copy in `directedCycleBlowup ℓ b`.
2. **Chvátal–Szemerédi (1983) short cycle theorem** (proved under standard Lean axioms):
   every nonempty finite loopless digraph `D` with positive minimum outdegree `D.minOutDegree`
   contains a directed cycle (`D.IndexedCycle t`) of length `t ≥ 2` satisfying
   `t * D.minOutDegree < 2 * Fintype.card V`, together with the real-density corollary
   `t < 2 / α` when `α * Fintype.card V ≤ D.minOutDegree` (`0 < α`), proved via strong induction
   on `|V|`, `caccettaHaggkvistConjectureAt_two`, layered out-ball expansion, and minimal
   closed-chain cycle extraction.
3. **Non-vacuity and sharpness witnesses**: concrete verifications on `Fin 3`,
   `directedCycleBlowup 3 2`, and `directedCycleBlowup 2 1`.

## Main declarations

- `Digraph.directedCycleBlowup`, `Digraph.directedCycleBlowup_def`,
  `Digraph.directedCycleBlowup_adj`, `Digraph.isLoopless_directedCycleBlowup`,
  `Digraph.isOriented_directedCycleBlowup`, `Digraph.not_isOriented_directedCycleBlowup_two`
- `Digraph.outDegree_directedCycleBlowup`, `Digraph.inDegree_directedCycleBlowup`,
  `Digraph.minOutDegree_directedCycleBlowup`, `Digraph.minInDegree_directedCycleBlowup`,
  `Digraph.minSemidegree_directedCycleBlowup`,
  `Digraph.not_hasDirectedCycleOfLengthLe_directedCycleBlowup`,
  `Digraph.nonempty_indexedCycle_directedCycleBlowup`
- `Digraph.minOutDegree_mul_le_card_of_hom_directedCycle`,
  `Digraph.minSemidegree_mul_le_card_of_hom_directedCycle`,
  `Digraph.Copy.minSemidegree_mul_le_card_directedCycleBlowup`
- `Digraph.exists_indexedCycle_mul_lt_two_mul_card`,
  `Digraph.exists_indexedCycle_lt_two_div_of_real_le_minOutDegree`
- `Digraph.shortCycle_fin3_witness`, `Digraph.directedCycleBlowup_three_two_and_two_one_witness`

## References

* Andrzej Grzesik, Vojtěch Rödl, Jan Volec, *Subgraphs with a positive minimum semidegree in
  digraphs with large outdegree*, arXiv:2408.06015 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

section DirectedCycleBlowup

/-- The directed cycle blowup `C_ℓ[b]` on `Fin ℓ × Fin b`, obtained as the lexicographic product
of the directed `ℓ`-cycle with the empty digraph on `Fin b`. -/
def directedCycleBlowup (ℓ b : ℕ) : Digraph (Fin ℓ × Fin b) :=
  (directedCycle ℓ).lexProd (⊥ : Digraph (Fin b))

/-- Definitional unfolding of `Digraph.directedCycleBlowup`. -/
lemma directedCycleBlowup_def (ℓ b : ℕ) :
    directedCycleBlowup ℓ b = (directedCycle ℓ).lexProd (⊥ : Digraph (Fin b)) := rfl

/-- Adjacency characterization in `Digraph.directedCycleBlowup`: `(p, q)` is an arc if and only if
`(p.1.val + 1) % ℓ = q.1.val`. -/
@[simp, grind =] theorem directedCycleBlowup_adj (ℓ b : ℕ) (p q : Fin ℓ × Fin b) :
    (directedCycleBlowup ℓ b).Adj p q ↔ (p.1.val + 1) % ℓ = q.1.val := by
  rw [directedCycleBlowup_def, lexProd_adj, directedCycle_adj, bot_adj]
  simp

/-- Adjacency in `directedCycleBlowup ℓ b` is decidable. -/
instance instDecidableRelDirectedCycleBlowupAdj (ℓ b : ℕ) :
    DecidableRel (directedCycleBlowup ℓ b).Adj := fun p q ↦
  decidable_of_iff ((p.1.val + 1) % ℓ = q.1.val) (directedCycleBlowup_adj ℓ b p q).symm

/-- For `2 ≤ ℓ`, the directed cycle blowup `directedCycleBlowup ℓ b` is loopless. -/
theorem isLoopless_directedCycleBlowup {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    (directedCycleBlowup ℓ b).IsLoopless := fun p hp ↦
  isLoopless_directedCycle hℓ p.1
    ((directedCycle_adj _ _).mpr ((directedCycleBlowup_adj _ _ _ _).mp hp))

/-- For `3 ≤ ℓ`, the directed cycle blowup `directedCycleBlowup ℓ b` is oriented (asymmetric). -/
theorem isOriented_directedCycleBlowup {ℓ b : ℕ} (hℓ : 3 ≤ ℓ) :
    (directedCycleBlowup ℓ b).IsOriented := by
  intro p q hpq hqp
  rw [directedCycleBlowup_adj] at hpq hqp
  by_cases hp : p.1.val + 1 = ℓ <;> by_cases hq : q.1.val + 1 = ℓ
  · rw [hp, Nat.mod_self] at hpq; omega
  · rw [hp, Nat.mod_self] at hpq
    rw [Nat.mod_eq_of_lt (by omega)] at hqp
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hpq
    rw [hq, Nat.mod_self] at hqp
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hpq hqp
    omega

/-- For `1 ≤ b`, `directedCycleBlowup 2 b` is not oriented because `(0, 0)` and `(1, 0)` form a
bidirectional pair. -/
theorem not_isOriented_directedCycleBlowup_two_of_pos {b : ℕ} (hb : 1 ≤ b) :
    ¬ (directedCycleBlowup 2 b).IsOriented := fun hor ↦
  hor (u := (⟨0, by decide⟩, ⟨0, hb⟩)) (v := (⟨1, by decide⟩, ⟨0, hb⟩))
    ((directedCycleBlowup_adj _ _ _ _).mpr (by simp))
    ((directedCycleBlowup_adj _ _ _ _).mpr (by simp))

/-- Negative witness on `Fin 2 × Fin 1`: `directedCycleBlowup 2 1` is not oriented. -/
theorem not_isOriented_directedCycleBlowup_two : ¬ (directedCycleBlowup 2 1).IsOriented :=
  not_isOriented_directedCycleBlowup_two_of_pos le_rfl

/-- For `1 ≤ ℓ`, every vertex of `directedCycleBlowup ℓ b` has outdegree `b`. -/
theorem outDegree_directedCycleBlowup {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) (p : Fin ℓ × Fin b) :
    (directedCycleBlowup ℓ b).outDegree p = b := by
  rw [outDegree_eq_card_filter]
  let j₀ : Fin ℓ := ⟨(p.1.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
  refine Finset.card_bij (fun q _ ↦ q.2)
    (fun q _ ↦ mem_univ q.2)
    (fun q₁ hq₁ q₂ hq₂ hsnd ↦ by
      have h1 : j₀.val = q₁.1.val := (directedCycleBlowup_adj ℓ b p q₁).mp (mem_filter.mp hq₁).2
      have h2 : j₀.val = q₂.1.val := (directedCycleBlowup_adj ℓ b p q₂).mp (mem_filter.mp hq₂).2
      exact Prod.ext (Fin.ext (h1.symm.trans h2)) hsnd)
    (fun y _ ↦ ⟨(j₀, y), mem_filter.mpr
      ⟨mem_univ _, (directedCycleBlowup_adj ℓ b p (j₀, y)).mpr rfl⟩, rfl⟩) |>.trans
    (Fintype.card_fin b)

/-- For `1 ≤ ℓ`, every vertex of `directedCycleBlowup ℓ b` has indegree `b`. -/
theorem inDegree_directedCycleBlowup {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) (p : Fin ℓ × Fin b) :
    (directedCycleBlowup ℓ b).inDegree p = b := by
  rw [inDegree_eq_card_filter]
  let i₀ : Fin ℓ := ⟨(p.1.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ⟩
  have hi₀ : (i₀.val + 1) % ℓ = p.1.val := by
    change ((p.1.val + (ℓ - 1)) % ℓ + 1) % ℓ = p.1.val
    rw [Nat.mod_add_mod, show p.1.val + (ℓ - 1) + 1 = p.1.val + ℓ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt p.1.isLt]
  refine Finset.card_bij (fun q _ ↦ q.2)
    (fun q _ ↦ mem_univ q.2)
    (fun q₁ hq₁ q₂ hq₂ hsnd ↦ by
      have h1 : (q₁.1.val + 1) % ℓ = p.1.val :=
        (directedCycleBlowup_adj ℓ b q₁ p).mp (mem_filter.mp hq₁).2
      have h2 : (q₂.1.val + 1) % ℓ = p.1.val :=
        (directedCycleBlowup_adj ℓ b q₂ p).mp (mem_filter.mp hq₂).2
      have hfst : q₁.1.val = q₂.1.val := by
        have hq1_lt := q₁.1.isLt
        have hq2_lt := q₂.1.isLt
        by_cases ha : q₁.1.val + 1 = ℓ <;> by_cases hb : q₂.1.val + 1 = ℓ
        · omega
        · rw [ha, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; rw [hb, Nat.mod_self] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1 h2; omega
      exact Prod.ext (Fin.ext hfst) hsnd)
    (fun y _ ↦ ⟨(i₀, y), mem_filter.mpr
      ⟨mem_univ _, (directedCycleBlowup_adj ℓ b (i₀, y) p).mpr hi₀⟩, rfl⟩) |>.trans
    (Fintype.card_fin b)

/-- For `1 ≤ ℓ`, the minimum outdegree of `directedCycleBlowup ℓ b` is `b`. -/
theorem minOutDegree_directedCycleBlowup {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) :
    (directedCycleBlowup ℓ b).minOutDegree = b := by
  by_cases hb : b = 0
  · subst hb
    have hE : IsEmpty (Fin ℓ × Fin 0) := inferInstance
    rw [minOutDegree_def, Set.range_eq_empty_iff.mpr hE, Nat.sInf_empty]
  · have : Nonempty (Fin ℓ × Fin b) := ⟨(⟨0, hℓ⟩, ⟨0, Nat.pos_of_ne_zero hb⟩)⟩
    apply le_antisymm
    · exact (minOutDegree_le _ (Classical.arbitrary _)).trans
        (outDegree_directedCycleBlowup hℓ _).le
    · exact le_minOutDegree_iff.mpr fun p ↦ (outDegree_directedCycleBlowup hℓ p).ge

/-- For `1 ≤ ℓ`, the minimum indegree of `directedCycleBlowup ℓ b` is `b`. -/
theorem minInDegree_directedCycleBlowup {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) :
    (directedCycleBlowup ℓ b).minInDegree = b := by
  by_cases hb : b = 0
  · subst hb
    have hE : IsEmpty (Fin ℓ × Fin 0) := inferInstance
    rw [minInDegree_def, Set.range_eq_empty_iff.mpr hE, Nat.sInf_empty]
  · have : Nonempty (Fin ℓ × Fin b) := ⟨(⟨0, hℓ⟩, ⟨0, Nat.pos_of_ne_zero hb⟩)⟩
    apply le_antisymm
    · exact (minInDegree_le _ (Classical.arbitrary _)).trans
        (inDegree_directedCycleBlowup hℓ _).le
    · exact le_minInDegree_iff.mpr fun p ↦ (inDegree_directedCycleBlowup hℓ p).ge

/-- For `1 ≤ ℓ`, the minimum semidegree of `directedCycleBlowup ℓ b` is `b`. -/
theorem minSemidegree_directedCycleBlowup {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) :
    (directedCycleBlowup ℓ b).minSemidegree = b := by
  rw [minSemidegree_def, minOutDegree_directedCycleBlowup hℓ,
    minInDegree_directedCycleBlowup hℓ, min_self]

/-- For `2 ≤ ℓ`, `directedCycleBlowup ℓ b` contains no directed cycle of length at most `ℓ - 1`. -/
theorem not_hasDirectedCycleOfLengthLe_directedCycleBlowup {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ (directedCycleBlowup ℓ b).HasDirectedCycleOfLengthLe (ℓ - 1) := by
  rintro ⟨t, ht1, htl, ⟨C⟩⟩
  have hstep : ∀ m : ℕ, m ≤ t →
      ((C.vertex ⟨0, ht1⟩).1.val + m) % ℓ = (C.vertex ⟨m % t, Nat.mod_lt _ ht1⟩).1.val := by
    intro m hm
    induction m with
    | zero => simp [Nat.mod_eq_of_lt (C.vertex ⟨0, ht1⟩).1.isLt]
    | succ r ih =>
      have hr : r < t := by omega
      have hih := ih hr.le
      have hr_eq : (⟨r % t, Nat.mod_lt _ ht1⟩ : Fin t) = ⟨r, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
      rw [hr_eq] at hih
      have hadj := (directedCycleBlowup_adj ℓ b _ _).mp (C.adj_step ⟨r, hr⟩)
      rw [← hih, Nat.mod_add_mod, Nat.add_assoc] at hadj
      exact hadj
  have ht_eq := hstep t le_rfl
  have ht_mod : (⟨t % t, Nat.mod_lt t ht1⟩ : Fin t) = ⟨0, ht1⟩ := Fin.ext (Nat.mod_self t)
  rw [ht_mod] at ht_eq
  have hlt0 : (C.vertex ⟨0, ht1⟩).1.val < ℓ := (C.vertex ⟨0, ht1⟩).1.isLt
  by_cases hwrap : (C.vertex ⟨0, ht1⟩).1.val + t < ℓ
  · rw [Nat.mod_eq_of_lt hwrap] at ht_eq; omega
  · have hwrap2 : (C.vertex ⟨0, ht1⟩).1.val + t - ℓ < ℓ := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hwrap2] at ht_eq
    omega

/-- For `1 ≤ b`, `directedCycleBlowup ℓ b` admits a directed `ℓ`-cycle. -/
theorem nonempty_indexedCycle_directedCycleBlowup {ℓ b : ℕ} (hb : 1 ≤ b) :
    Nonempty ((directedCycleBlowup ℓ b).IndexedCycle ℓ) :=
  ⟨{ vertex := fun i ↦ (i, ⟨0, hb⟩)
     injective := fun _ _ h ↦ congrArg Prod.fst h
     adj_step := fun _ ↦ (directedCycleBlowup_adj ℓ b _ _).mpr rfl }⟩

/-- Any digraph `H` on a nonempty finite vertex set `W` admitting a homomorphism to
`directedCycle ℓ` (`1 ≤ ℓ`) satisfies `ℓ * H.minOutDegree ≤ Fintype.card W`. -/
theorem minOutDegree_mul_le_card_of_hom_directedCycle {W : Type*} [Fintype W] [Nonempty W]
    {H : Digraph W} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (φ : H.Hom (directedCycle ℓ)) :
    ℓ * H.minOutDegree ≤ Fintype.card W := by
  classical
  let fiber : Fin ℓ → Finset W := fun i ↦ Finset.univ.filter (fun w ↦ φ w = i)
  let finSucc : Fin ℓ → Fin ℓ := fun i ↦ ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
  have hfiber_sub : ∀ i : Fin ℓ, ∀ w ∈ fiber i,
      Finset.univ.filter (H.Adj w) ⊆ fiber (finSucc i) := by
    intro i w hw u hu
    have hwi : φ w = i := (mem_filter.mp hw).2
    have hadj : (directedCycle ℓ).Adj (φ w) (φ u) := φ.map_rel (mem_filter.mp hu).2
    rw [directedCycle_adj, hwi] at hadj
    exact mem_filter.mpr ⟨mem_univ u, Fin.ext hadj.symm⟩
  by_cases hempty : ∃ i : Fin ℓ, fiber i = ∅
  · obtain ⟨i₁, hi₁⟩ := hempty
    obtain ⟨w₀⟩ := ‹Nonempty W›
    let i₀ : Fin ℓ := φ w₀
    let step : ℕ → Fin ℓ := fun k ↦ ⟨(i₀.val + k) % ℓ, Nat.mod_lt _ hℓ⟩
    have hex : ∃ k : ℕ, fiber (step k) = ∅ := by
      let k : ℕ := (i₁.val + ℓ - i₀.val) % ℓ
      refine ⟨k, ?_⟩
      have hstep_eq : step k = i₁ := by
        apply Fin.ext
        change (i₀.val + (i₁.val + ℓ - i₀.val) % ℓ) % ℓ = i₁.val
        rw [Nat.add_mod_mod, show i₀.val + (i₁.val + ℓ - i₀.val) = i₁.val + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
      rwa [hstep_eq]
    set k₀ := Nat.find hex
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      have hspec : fiber (step k₀) = ∅ := Nat.find_spec hex
      rw [hk0] at hspec
      have hstep0 : step 0 = i₀ := Fin.ext (by simp [step, Nat.mod_eq_of_lt i₀.isLt])
      rw [hstep0] at hspec
      have hw₀ : w₀ ∈ fiber i₀ := mem_filter.mpr ⟨mem_univ w₀, rfl⟩
      rw [hspec] at hw₀
      exact notMem_empty w₀ hw₀
    have hprev_ne : fiber (step (k₀ - 1)) ≠ ∅ := Nat.find_min hex (by omega)
    obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hprev_ne
    have hsucc_eq : finSucc (step (k₀ - 1)) = step k₀ := by
      apply Fin.ext
      change ((i₀.val + (k₀ - 1)) % ℓ + 1) % ℓ = (i₀.val + k₀) % ℓ
      rw [Nat.mod_add_mod, show i₀.val + (k₀ - 1) + 1 = i₀.val + k₀ by omega]
    have hsub := hfiber_sub (step (k₀ - 1)) w hw
    rw [hsucc_eq, Nat.find_spec hex] at hsub
    have hout0 : H.outDegree w = 0 := by
      rw [H.outDegree_eq_card_filter, Finset.subset_empty.mp hsub, card_empty]
    have hmin0 : H.minOutDegree = 0 := Nat.eq_zero_of_le_zero ((H.minOutDegree_le w).trans hout0.le)
    simp [hmin0]
  · push Not at hempty
    have hle_fiber : ∀ j : Fin ℓ, H.minOutDegree ≤ #(fiber j) := by
      intro j
      let i : Fin ℓ := ⟨(j.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ⟩
      have hisucc : finSucc i = j := by
        apply Fin.ext
        change ((j.val + (ℓ - 1)) % ℓ + 1) % ℓ = j.val
        rw [Nat.mod_add_mod, show j.val + (ℓ - 1) + 1 = j.val + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      obtain ⟨w, hw⟩ := hempty i
      have hcard := card_le_card (hfiber_sub i w hw)
      rw [← H.outDegree_eq_card_filter, hisucc] at hcard
      exact (H.minOutDegree_le w).trans hcard
    calc
      ℓ * H.minOutDegree = ∑ _j : Fin ℓ, H.minOutDegree := by simp
      _ ≤ ∑ j : Fin ℓ, #(fiber j) := Finset.sum_le_sum fun j _ ↦ hle_fiber j
      _ = Fintype.card W := by
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦
          hij ((mem_filter.mp hwi).2.symm.trans (mem_filter.mp hwj).2))]
        congr 1
        ext w
        simp [fiber]

/-- Any digraph `H` on a nonempty finite vertex set `W` admitting a homomorphism to
`directedCycle ℓ` (`1 ≤ ℓ`) satisfies `ℓ * H.minSemidegree ≤ Fintype.card W`. -/
theorem minSemidegree_mul_le_card_of_hom_directedCycle {W : Type*} [Fintype W] [Nonempty W]
    {H : Digraph W} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (φ : H.Hom (directedCycle ℓ)) :
    ℓ * H.minSemidegree ≤ Fintype.card W := by
  have hle : H.minSemidegree ≤ H.minOutDegree := by
    rw [minSemidegree_def]; exact min_le_left _ _
  exact (Nat.mul_le_mul_left ℓ hle).trans (minOutDegree_mul_le_card_of_hom_directedCycle hℓ φ)

/-- If a finite nonempty digraph `H` embeds as a copy inside the directed cycle blowup
`directedCycleBlowup ℓ b` (`1 ≤ ℓ`), then `ℓ * H.minSemidegree ≤ Fintype.card W`. -/
theorem Copy.minSemidegree_mul_le_card_directedCycleBlowup {W : Type*} [Fintype W] [Nonempty W]
    {H : Digraph W} {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) (f : H.Copy (directedCycleBlowup ℓ b)) :
    ℓ * H.minSemidegree ≤ Fintype.card W := by
  let proj : (directedCycleBlowup ℓ b).Hom (directedCycle ℓ) :=
    ⟨Prod.fst, fun h ↦ (directedCycle_adj _ _).mpr ((directedCycleBlowup_adj ℓ b _ _).mp h)⟩
  exact minSemidegree_mul_le_card_of_hom_directedCycle hℓ (proj.comp f.toHom)

end DirectedCycleBlowup

section ChvatalSzemeredi

private lemma iso_minOutDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.minOutDegree = D.minOutDegree := by
  rw [minOutDegree_def, minOutDegree_def]
  congr 1; ext d
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨φ v, (φ.outDegree_eq v).trans hv⟩⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact ⟨v, (φ.outDegree_eq v).symm.trans hw⟩

private noncomputable def outBall {V : Type*} [Fintype V] (D : Digraph V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | m + 1 => by
      classical
      exact outBall D x m ∪ (outBall D x m).biUnion (fun u ↦ Finset.univ.filter (D.Adj u))

private noncomputable def outLayer {V : Type*} [Fintype V] (D : Digraph V) (x : V) (m : ℕ) :
    Finset V := by
  classical exact outBall D x m \ outBall D x (m - 1)

private lemma mem_outBall_succ_iff {V : Type*} [Fintype V] {D : Digraph V} {x y : V} {m : ℕ} :
    y ∈ outBall D x (m + 1) ↔ y ∈ outBall D x m ∨ ∃ u ∈ outBall D x m, D.Adj u y := by
  classical
  change y ∈ outBall D x m ∪ (outBall D x m).biUnion (fun u ↦ Finset.univ.filter (D.Adj u)) ↔ _
  simp [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]

private lemma outBall_subset_succ {V : Type*} [Fintype V] (D : Digraph V) (x : V) (m : ℕ) :
    outBall D x m ⊆ outBall D x (m + 1) := fun _ hy ↦
  mem_outBall_succ_iff.mpr (.inl hy)

private lemma outBall_mono {V : Type*} [Fintype V] (D : Digraph V) (x : V) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : outBall D x m₁ ⊆ outBall D x m₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (outBall_subset_succ D x _)

private lemma self_mem_outBall {V : Type*} [Fintype V] (D : Digraph V) (x : V) (m : ℕ) :
    x ∈ outBall D x m :=
  outBall_mono D x (Nat.zero_le m) (by simp [outBall])

private lemma card_outBall_succ {V : Type*} [Fintype V] (D : Digraph V) (x : V) (m : ℕ) :
    #(outBall D x (m + 1)) = #(outBall D x m) + #(outLayer D x (m + 1)) := by
  classical
  have hsub := outBall_subset_succ D x m
  have heq : outLayer D x (m + 1) = outBall D x (m + 1) \ outBall D x m := rfl
  rw [heq]
  exact (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)

private lemma card_outBall_one {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (x : V) : #(outBall D x 1) = 1 + D.outDegree x := by
  classical
  have h1 : outBall D x 1 = insert x (Finset.univ.filter (D.Adj x)) := by
    ext y
    rw [mem_outBall_succ_iff]
    simp [outBall, Finset.mem_insert, Finset.mem_filter, eq_comm]
  have hx : x ∉ Finset.univ.filter (D.Adj x) := by simp [hD.not_adj_self x]
  rw [h1, Finset.card_insert_of_notMem hx, D.outDegree_eq_card_filter, add_comm]

private lemma outDegree_le_induce_outBall_add_outLayer {V : Type*} [Fintype V]
    (D : Digraph V) (x : V) (m : ℕ) (u : (outBall D x m : Set V)) :
    D.outDegree u.val ≤
        (D.induce (outBall D x m : Set V)).outDegree u + #(outLayer D x (m + 1)) := by
  classical
  rw [D.outDegree_eq_card_filter, (D.induce (outBall D x m : Set V)).outDegree_eq_card_filter]
  have hbind : #(Finset.univ.filter (fun v : (outBall D x m : Set V) ↦
      (D.induce (outBall D x m : Set V)).Adj u v)) =
      #((outBall D x m).filter (D.Adj u.val)) := by
    refine Finset.card_bij (fun v _ ↦ v.val)
      (fun v hv ↦ mem_filter.mpr ⟨Finset.mem_coe.mp v.property, induce_adj.mp (mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.mem_coe.mpr (mem_filter.mp hv).1⟩,
        mem_filter.mpr ⟨mem_univ _, induce_adj.mpr (mem_filter.mp hv).2⟩, rfl⟩)
  rw [hbind]
  have hsub : Finset.univ.filter (D.Adj u.val) ⊆
      (outBall D x m).filter (D.Adj u.val) ∪ outLayer D x (m + 1) := by
    intro v hv
    have huv : D.Adj u.val v := (mem_filter.mp hv).2
    by_cases hvm : v ∈ outBall D x m
    · exact mem_union_left _ (mem_filter.mpr ⟨hvm, huv⟩)
    · refine mem_union_right _ ?_
      change v ∈ outBall D x (m + 1) \ outBall D x m
      exact mem_sdiff.mpr ⟨mem_outBall_succ_iff.mpr
          (.inr ⟨u.val, Finset.mem_coe.mp u.property, huv⟩), hvm⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma minOutDegree_sub_card_outLayer_le_induce {V : Type*} [Fintype V]
    (D : Digraph V) (x : V) (m : ℕ) :
    D.minOutDegree - #(outLayer D x (m + 1)) ≤
      (D.induce (outBall D x m : Set V)).minOutDegree := by
  have : Nonempty (outBall D x m : Set V) := ⟨⟨x, Finset.mem_coe.mpr (self_mem_outBall D x m)⟩⟩
  rw [le_minOutDegree_iff]
  intro u
  have h1 := D.minOutDegree_le u.val
  have h2 := outDegree_le_induce_outBall_add_outLayer D x m u
  omega

private lemma exists_chain_of_mem_outBall {V : Type*} [Fintype V] {D : Digraph V} {x y : V}
    {m : ℕ} (hy : y ∈ outBall D x m) :
    ∃ L : List V, L ≠ [] ∧ L.head? = some x ∧ L.getLast? = some y ∧
      L.IsChain D.Adj ∧ L.length ≤ m + 1 := by
  induction m generalizing y with
  | zero =>
    have hyx : y = x := by simpa [outBall] using hy
    rw [hyx]
    exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton x, le_rfl⟩
  | succ r ih =>
    rcases mem_outBall_succ_iff.mp hy with hyr | ⟨u, hu, huy⟩
    · obtain ⟨L, hne, hhead, hlast, hchain, hlen⟩ := ih hyr
      exact ⟨L, hne, hhead, hlast, hchain, by omega⟩
    · obtain ⟨L, hne, hhead, hlast, hchain, hlen⟩ := ih hu
      refine ⟨L ++ [y], by simp, ?_, ?_, ?_, by simp; omega⟩
      · rw [List.head?_append_of_ne_nil _ hne, hhead]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
        have ha' : u = a := by simpa [hlast] using ha
        have hb' : y = b := by simpa using hb
        rw [← ha', ← hb']; exact huy

private lemma exists_closed_chain_of_mem_outBall_both {V : Type*} [Fintype V] {D : Digraph V}
    {x y : V} {k : ℕ} (hne : x ≠ y) (hy : y ∈ outBall D x k) (hx : x ∈ outBall D y k) :
    ∃ c : List V, 3 ≤ c.length ∧ c.length ≤ 2 * k + 1 ∧ c.IsChain D.Adj ∧
      ∃ v : V, c.head? = some v ∧ c.getLast? = some v := by
  obtain ⟨P, hPne, hPhead, hPlast, hPchain, hPlen⟩ := exists_chain_of_mem_outBall hy
  obtain ⟨Q, hQne, hQhead, hQlast, hQchain, hQlen⟩ := exists_chain_of_mem_outBall hx
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have hP1 : P.length = 1 := by have := List.length_pos_iff.mpr hPne; omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hP1
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hPhead hPlast
    exact hne (hPhead.symm.trans hPlast)
  cases Q with
  | nil => exact absurd rfl hQne
  | cons q₀ qt =>
    have hq₀ : q₀ = y := by simpa using hQhead
    subst q₀
    cases qt with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hQlast
      exact absurd hQlast hne.symm
    | cons q₁ qt' =>
      have hQchain' : D.Adj y q₁ ∧ (q₁ :: qt').IsChain D.Adj := by
        simpa [List.isChain_cons_cons] using hQchain
      have hqt_last : (q₁ :: qt').getLast? = some x := by
        simpa [List.getLast?_cons_cons] using hQlast
      refine ⟨P ++ (q₁ :: qt'), ?_, ?_, ?_, x, ?_, ?_⟩
      · simp; omega
      · simp only [List.length_cons] at hQlen; simp; omega
      · rw [List.isChain_append]
        refine ⟨hPchain, hQchain'.2, fun a ha b hb ↦ ?_⟩
        have ha' : y = a := by simpa [hPlast] using ha
        have hb' : q₁ = b := by simpa using hb
        rw [← ha', ← hb']; exact hQchain'.1
      · rw [List.head?_append_of_ne_nil _ hPne, hPhead]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), hqt_last]

private lemma exists_indexedCycle_of_closed_chain {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    {c₀ : List V} {B : ℕ} (hc₀_3 : 3 ≤ c₀.length) (hc₀_B : c₀.length ≤ B)
    (hc₀_chain : c₀.IsChain D.Adj)
    (hc₀_closed : ∃ v : V, c₀.head? = some v ∧ c₀.getLast? = some v) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ B - 1 ∧ Nonempty (D.IndexedCycle t) := by
  have hex : ∃ m : ℕ, 3 ≤ m ∧ ∃ c : List V, c.length = m ∧ c.IsChain D.Adj ∧
      ∃ v : V, c.head? = some v ∧ c.getLast? = some v :=
    ⟨c₀.length, hc₀_3, c₀, rfl, hc₀_chain, hc₀_closed⟩
  classical
  let m := Nat.find hex
  have hm_le : m ≤ B := (Nat.find_min' hex ⟨hc₀_3, c₀, rfl, hc₀_chain, hc₀_closed⟩).trans hc₀_B
  obtain ⟨hm3, c, hclen, hcchain, v, hchead, hclast⟩ := Nat.find_spec hex
  have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_drop_len : c.dropLast.length = m - 1 := by rw [List.length_dropLast, hclen]
  have hnd : c.dropLast.Nodup := by
    by_contra hnot
    have hinj : ¬ Function.Injective (fun i : Fin c.dropLast.length ↦ c.dropLast[i.val]) := by
      intro h; exact hnot (List.nodup_iff_injective_getElem.mpr h)
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨i₀, j₀, heq, hne⟩ := hinj
    have hlt_or : i₀.val < j₀.val ∨ j₀.val < i₀.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    obtain ⟨i, j, hij, hi_lt, hj_lt, hdrop_eq⟩ :
        ∃ i j : ℕ, i < j ∧ ∃ (hi : i < c.dropLast.length) (hj : j < c.dropLast.length),
          c.dropLast[i]'hi = c.dropLast[j]'hj := by
      rcases hlt_or with hlt | hlt
      · exact ⟨i₀.val, j₀.val, hlt, i₀.isLt, j₀.isLt, heq⟩
      · exact ⟨j₀.val, i₀.val, hlt, j₀.isLt, i₀.isLt, heq.symm⟩
    have hci_eq : c[i]'(by omega) = c[j]'(by omega) :=
      (List.getElem_dropLast hi_lt).symm.trans (hdrop_eq.trans (List.getElem_dropLast hj_lt))
    have hcongr : ∀ a b (ha : a < c.length) (hb : b < c.length),
        a = b → c[a]'ha = c[b]'hb := fun _ _ _ _ h ↦ by subst h; rfl
    have hij2 : i + 2 ≤ j := by
      by_contra hstep
      have hj_eq : j = i + 1 := by omega
      have hadj := List.isChain_iff_getElem.mp hcchain i (by omega)
      have hself : D.Adj (c[i]'(by omega)) (c[i]'(by omega)) := by
        nth_rw 2 [hci_eq]
        simpa [hj_eq] using hadj
      exact hD.not_adj_self _ hself
    let c' : List V := (c.drop i).take (j - i + 1)
    have hc'len : c'.length = j - i + 1 := by
      simp only [c', List.length_take, List.length_drop]; omega
    have hc'ne : c' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc'head : c'.head? = some (c[i]'(by omega)) := by
      rw [List.head?_eq_some_head hc'ne, List.head_eq_getElem_zero]
      congr 1
      simp [c']
    have hc'last : c'.getLast? = some (c[i]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hc'ne, List.getLast_eq_getElem]
      congr 1
      simp only [c', hc'len, List.getElem_take, List.getElem_drop]
      exact (hcongr _ _ _ _ (by omega)).trans hci_eq.symm
    exact Nat.find_min hex (show c'.length < m by omega)
      ⟨by omega, c', rfl, (hcchain.drop i).take (j - i + 1), c[i]'(by omega), hc'head, hc'last⟩
  let t := c.dropLast.length
  refine ⟨t, by omega, by omega, ⟨⟨fun i ↦ c.dropLast[i.val],
    fun i j hij ↦ Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) hij)),
    fun i ↦ ?_⟩⟩⟩
  have hi_eq : c.dropLast[i.val] = c[i.val]'(by omega) := List.getElem_dropLast i.isLt
  rw [hi_eq]
  by_cases hlast : i.val + 1 < t
  · have hs_eq : c.dropLast[(i.val + 1) % t]'(Nat.mod_lt _ (by omega)) =
        c[i.val + 1]'(by omega) := by
      rw [List.getElem_dropLast]; congr 1; exact Nat.mod_eq_of_lt hlast
    rw [hs_eq]
    exact List.isChain_iff_getElem.mp hcchain i.val (by omega)
  · have hit : i.val + 1 = t := by omega
    have hs_eq : c.dropLast[(i.val + 1) % t]'(Nat.mod_lt _ (by omega)) = c[0]'(by omega) := by
      rw [List.getElem_dropLast]; congr 1; simp [hit]
    have hhead_v : c[0]'(by omega) = v := by
      rw [← List.head_eq_getElem_zero hcne]
      exact Option.some.inj ((List.head?_eq_some_head hcne).symm.trans hchead)
    have hlast_v : c[t]'(by omega) = v := by
      have hct : c[t]'(by omega) = c[c.length - 1]'(by omega) := by congr 1; omega
      rw [hct, ← List.getLast_eq_getElem hcne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hcne).symm.trans hclast)
    rw [hs_eq, hhead_v, ← hlast_v]
    have hadj := List.isChain_iff_getElem.mp hcchain i.val (by omega)
    simpa [hit] using hadj

private lemma exists_indexedCycle_of_induce_fin {n : ℕ} {D : Digraph (Fin n)} {S : Finset (Fin n)}
    (ih : ∀ m < n, 0 < m → ∀ E : Digraph (Fin m), E.IsLoopless → 0 < E.minOutDegree →
      ∃ t : ℕ, 2 ≤ t ∧ t * E.minOutDegree < 2 * m ∧ Nonempty (E.IndexedCycle t))
    (hD : D.IsLoopless) (hS_pos : 0 < #S) (hS_lt : #S < n)
    (hd' : 0 < (D.induce (S : Set (Fin n))).minOutDegree) :
    ∃ t : ℕ, 2 ≤ t ∧ t * (D.induce (S : Set (Fin n))).minOutDegree < 2 * #S ∧
      Nonempty (D.IndexedCycle t) := by
  let e : (S : Set (Fin n)) ≃ Fin (#S) := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let E : Digraph (Fin (#S)) := ⟨fun i j ↦ (D.induce (S : Set (Fin n))).Adj (e.symm i) (e.symm j)⟩
  let φ : (D.induce (S : Set (Fin n))).Iso E := ⟨e, fun {u v} ↦ by simp [E]⟩
  have hE_loop : E.IsLoopless := φ.isLoopless_iff.mp (hD.induce _)
  have hE_deg : E.minOutDegree = (D.induce (S : Set (Fin n))).minOutDegree := iso_minOutDegree_eq φ
  obtain ⟨t, ht2, htmul, ⟨C⟩⟩ := ih (#S) hS_lt hS_pos E hE_loop (hE_deg ▸ hd')
  let C_ind := (φ.indexedCycleEquiv t).symm C
  exact ⟨t, ht2, hE_deg ▸ htmul, ⟨⟨fun i ↦ (C_ind.vertex i).val,
    Subtype.val_injective.comp C_ind.injective, fun i ↦ induce_adj.mp (C_ind.adj_step i)⟩⟩⟩

private lemma exists_pair_outBall_both_of_growth {n k : ℕ} (hn : 0 < n) (D : Digraph (Fin n))
    (hball_k : ∀ x : Fin n, n + 2 ≤ 2 * #(outBall D x k)) :
    ∃ x y : Fin n, x ≠ y ∧ y ∈ outBall D x k ∧ x ∈ outBall D y k := by
  classical
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧ p.2 ∈ outBall D p.1 k)
  have hS_card : n * n ≤ 2 * #S := by
    have hS_sum : #S = ∑ x : Fin n, #((outBall D x k).erase x) := by
      have heq : S = Finset.univ.biUnion
          (fun x : Fin n ↦ ((outBall D x k).erase x).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        ext ⟨x, y⟩
        simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_map, mem_erase]
        exact ⟨fun ⟨hxy, hy⟩ ↦ ⟨x, y, ⟨hxy.symm, hy⟩, rfl⟩,
          fun ⟨a, b, ⟨hba, hb⟩, hab⟩ ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
            exact ⟨hba.symm, hb⟩⟩
      have hdisj_fib : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
          (fun x : Fin n ↦ ((outBall D x k).erase x).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        intro x _ x' _ hxx'
        refine Finset.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ ?_
        simp only [mem_map] at ha hb
        obtain ⟨y, _, hy⟩ := ha
        obtain ⟨y', _, hy'⟩ := hb
        exact hxx' ((congrArg Prod.fst hy).trans (congrArg Prod.fst hy').symm)
      rw [heq, Finset.card_biUnion hdisj_fib]
      simp only [Finset.card_map]
    rw [hS_sum, Finset.mul_sum]
    calc
      n * n = ∑ _x : Fin n, n := by simp
      _ ≤ ∑ x : Fin n, 2 * #((outBall D x k).erase x) := Finset.sum_le_sum fun x _ ↦ by
        have hballx := hball_k x
        have her := Finset.card_erase_of_mem (self_mem_outBall D x k)
        omega
  have hnot_disj : ¬ Disjoint S (S.image Prod.swap) := by
    intro hdisj
    have hsub : S ∪ S.image Prod.swap ⊆ Finset.univ.offDiag := by
      intro p hp
      rcases mem_union.mp hp with hpS | hpSw
      · exact Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_filter.mp hpS).2.1⟩
      · obtain ⟨q, hqS, rfl⟩ := mem_image.mp hpSw
        exact Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_filter.mp hqS).2.1.symm⟩
    have hcard_union : 2 * #S ≤ #(Finset.univ (α := Fin n)).offDiag := by
      calc
        2 * #S = #S + #(S.image Prod.swap) := by
          rw [Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
        _ = #(S ∪ S.image Prod.swap) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(Finset.univ (α := Fin n)).offDiag := card_le_card hsub
    rw [Finset.offDiag_card, card_univ, Fintype.card_fin] at hcard_union
    have hlt : n * n - n < n * n := Nat.sub_lt (Nat.mul_pos hn hn) hn
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨⟨x, y⟩, hxyS, hxySw⟩ := hnot_disj
  obtain ⟨hxy_ne, hy_ball⟩ := (mem_filter.mp hxyS).2
  obtain ⟨⟨x', y'⟩, hqS, hswap⟩ := mem_image.mp hxySw
  have hxy_swap : x' = y ∧ y' = x := by
    simpa [Prod.swap, and_comm] using hswap
  have hx_ball : x ∈ outBall D y k := by
    rw [← hxy_swap.1, ← hxy_swap.2]
    exact (mem_filter.mp hqS).2.2
  exact ⟨x, y, hxy_ne, hy_ball, hx_ball⟩

private lemma exists_indexedCycle_mul_lt_two_mul_card_fin :
    ∀ n : ℕ, 0 < n → ∀ D : Digraph (Fin n), D.IsLoopless → 0 < D.minOutDegree →
      ∃ t : ℕ, 2 ≤ t ∧ t * D.minOutDegree < 2 * n ∧ Nonempty (D.IndexedCycle t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn D hD hd
    set d := D.minOutDegree
    have hd_le_out : ∀ v : Fin n, d ≤ D.outDegree v := D.minOutDegree_le
    have hloop_bound : ∀ v : Fin n, D.outDegree v ≤ n - 1 := fun v ↦ by
      classical
      rw [D.outDegree_eq_card_filter]
      calc
        #(Finset.univ.filter (D.Adj v)) ≤ #(Finset.univ.erase v) := card_le_card fun w hw ↦
          mem_erase.mpr ⟨(hD.ne_of_adj (mem_filter.mp hw).2).symm, mem_univ w⟩
        _ = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hd_le_n1 : d ≤ n - 1 := (hd_le_out ⟨0, hn⟩).trans (hloop_bound ⟨0, hn⟩)
    by_cases hle2d : n ≤ 2 * d
    · have hratio : D.HasMinOutDegreeRatio 2 := fun v ↦ by
        rw [Fintype.card_fin]; exact hle2d.trans (Nat.mul_le_mul_left 2 (hd_le_out v))
      obtain ⟨t, ht1, ht2, ⟨C⟩⟩ := caccettaHaggkvistConjectureAt_two n hn (by omega) D hD hratio
      have ht_ge2 : 2 ≤ t := hD.two_le_of_indexedCycle ht1 C
      have ht_eq : t = 2 := by omega
      subst ht_eq
      exact ⟨2, ht_ge2, by omega, ⟨C⟩⟩
    · have h2d_lt : 2 * d < n := by omega
      set k := (n - 1) / d
      have hk2 : 2 ≤ k := by
        rw [Nat.le_div_iff_mul_le hd]; omega
      have hkd_le : k * d ≤ n - 1 := Nat.div_mul_le_self (n - 1) d
      have hn_le_k1d : n ≤ (k + 1) * d := by
        have hlt : n - 1 < (k + 1) * d := by
          simpa [k, Nat.mul_comm] using Nat.lt_mul_div_succ (n - 1) hd
        omega
      by_cases hcaseA : ∃ x : Fin n, ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧
          2 * #(outBall D x (m - 1)) ≤ n ∧ 2 * #(outLayer D x m) ≤ d
      · obtain ⟨x, m, hm1, -, hB_le, hL_le⟩ := hcaseA
        let S := outBall D x (m - 1)
        have hS_pos : 0 < #S := Finset.card_pos.mpr ⟨x, self_mem_outBall D x (m - 1)⟩
        have hS_lt : #S < n := by change #(outBall D x (m - 1)) < n; omega
        have hd'_ge : d - #(outLayer D x m) ≤ (D.induce (S : Set (Fin n))).minOutDegree := by
          simpa [S, show (m - 1) + 1 = m by omega] using
            minOutDegree_sub_card_outLayer_le_induce D x (m - 1)
        have hd'_pos : 0 < (D.induce (S : Set (Fin n))).minOutDegree := by omega
        obtain ⟨t, ht2, htmul, hC⟩ := exists_indexedCycle_of_induce_fin ih hD hS_pos hS_lt hd'_pos
        have hd_le_2d' : d ≤ 2 * (D.induce (S : Set (Fin n))).minOutDegree := by omega
        have htd : t * d < 2 * n := calc
          t * d ≤ t * (2 * (D.induce (S : Set (Fin n))).minOutDegree) :=
            Nat.mul_le_mul_left t hd_le_2d'
          _ = 2 * (t * (D.induce (S : Set (Fin n))).minOutDegree) := by ring
          _ < 2 * (2 * #S) := Nat.mul_lt_mul_of_pos_left htmul (by omega)
          _ ≤ 2 * n := Nat.mul_le_mul_left 2 hB_le
        exact ⟨t, ht2, htd, hC⟩
      · by_cases hcaseB : ∃ x : Fin n, ∃ m : ℕ, 1 ≤ m ∧ m < k ∧
            2 * #(outBall D x m) = n + 1 ∧ #(outLayer D x (m + 1)) = 0
        · obtain ⟨x, m, -, -, hB_eq, hL_eq⟩ := hcaseB
          let S := outBall D x m
          have hS_pos : 0 < #S := Finset.card_pos.mpr ⟨x, self_mem_outBall D x m⟩
          have hS_lt : #S < n := by change #(outBall D x m) < n; omega
          have hd'_ge : d ≤ (D.induce (S : Set (Fin n))).minOutDegree := by
            have h := minOutDegree_sub_card_outLayer_le_induce D x m
            rw [hL_eq, Nat.sub_zero] at h
            exact h
          have hd'_pos : 0 < (D.induce (S : Set (Fin n))).minOutDegree := by omega
          obtain ⟨t, ht2, htmul, hC⟩ := exists_indexedCycle_of_induce_fin ih hD hS_pos hS_lt hd'_pos
          have htd : t * d < 2 * n := calc
            t * d ≤ t * (D.induce (S : Set (Fin n))).minOutDegree := Nat.mul_le_mul_left t hd'_ge
            _ < 2 * #S := htmul
            _ = n + 1 := hB_eq
            _ < 2 * n := by omega
          exact ⟨t, ht2, htd, hC⟩
        · have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ x : Fin n,
              n + 2 ≤ 2 * #(outBall D x i) ∨ (i + 1) * d + i + 1 ≤ 2 * #(outBall D x i) := by
            intro i hi1 hik
            induction i with
            | zero => omega
            | succ r ih_r =>
              intro x
              by_cases hr0 : r = 0
              · subst hr0
                right
                have h1 : #(outBall D x (0 + 1)) = 1 + D.outDegree x := card_outBall_one hD x
                have hxout : d ≤ D.outDegree x := hd_le_out x
                omega
              · have hr1 : 1 ≤ r := by omega
                have hrk : r ≤ k := by omega
                have hball_eq := card_outBall_succ D x r
                rcases ih_r hr1 hrk x with hlarge | hgrow
                · left; omega
                · by_cases hn2 : n + 2 ≤ 2 * #(outBall D x r)
                  · left; omega
                  · by_cases hn1 : 2 * #(outBall D x r) = n + 1
                    · have hL_pos : 1 ≤ #(outLayer D x (r + 1)) := by
                        by_contra h0
                        exact hcaseB ⟨x, r, hr1, by omega, hn1, by omega⟩
                      left; omega
                    · have hB_le : 2 * #(outBall D x r) ≤ n := by omega
                      have hL_ge : d + 1 ≤ 2 * #(outLayer D x (r + 1)) := by
                        by_contra hleL
                        exact hcaseA ⟨x, r + 1, by omega, hik, hB_le, by omega⟩
                      right
                      have hmul : (r + 1 + 1) * d = (r + 1) * d + d := by ring
                      omega
          have hball_k : ∀ x : Fin n, n + 2 ≤ 2 * #(outBall D x k) := fun x ↦ by
            rcases hstep k (by omega) le_rfl x with h | h
            · exact h
            · omega
          obtain ⟨x, y, hxy_ne, hy_ball, hx_ball⟩ :=
            exists_pair_outBall_both_of_growth hn D hball_k
          obtain ⟨c₀, hc₀_3, hc₀_len, hc₀_chain, hc₀_closed⟩ :=
            exists_closed_chain_of_mem_outBall_both hxy_ne hy_ball hx_ball
          obtain ⟨t, ht2, ht_le, hC⟩ :=
            exists_indexedCycle_of_closed_chain hD hc₀_3 hc₀_len hc₀_chain hc₀_closed
          have ht2k : t ≤ 2 * k := by omega
          have htd : t * d < 2 * n := calc
            t * d ≤ (2 * k) * d := Nat.mul_le_mul_right d ht2k
            _ = 2 * (k * d) := by ring
            _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hkd_le
            _ < 2 * n := by omega
          exact ⟨t, ht2, htd, hC⟩

/-- **Chvátal–Szemerédi (1983) short cycle theorem**: every nonempty finite loopless digraph `D`
with positive minimum outdegree `D.minOutDegree` contains a directed cycle (`D.IndexedCycle t`)
of length `t ≥ 2` satisfying `t * D.minOutDegree < 2 * Fintype.card V`. -/
theorem exists_indexedCycle_mul_lt_two_mul_card {V : Type*} [Fintype V] (D : Digraph V)
    (hD : D.IsLoopless) (hd : 0 < D.minOutDegree) [Nonempty V] :
    ∃ t : ℕ, 2 ≤ t ∧ t * D.minOutDegree < 2 * Fintype.card V ∧ Nonempty (D.IndexedCycle t) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let E : Digraph (Fin n) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  let φ : D.Iso E := ⟨e, fun {u v} ↦ by simp [E]⟩
  have hE_loop : E.IsLoopless := φ.isLoopless_iff.mp hD
  have hE_deg : E.minOutDegree = D.minOutDegree := iso_minOutDegree_eq φ
  obtain ⟨t, ht2, htmul, ⟨C⟩⟩ :=
    exists_indexedCycle_mul_lt_two_mul_card_fin n Fintype.card_pos E hE_loop (hE_deg ▸ hd)
  exact ⟨t, ht2, hE_deg ▸ htmul, ⟨(φ.indexedCycleEquiv t).symm C⟩⟩

/-- **Chvátal–Szemerédi (1983) density corollary**: if a nonempty finite loopless digraph `D`
satisfies `α * Fintype.card V ≤ D.minOutDegree` for some `0 < α`, then `D` contains a directed
cycle (`D.IndexedCycle t`) of length `t ≥ 2` with `(t : ℝ) < 2 / α`. -/
theorem exists_indexedCycle_lt_two_div_of_real_le_minOutDegree {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) (hD : D.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ)) :
    ∃ t : ℕ, 2 ≤ t ∧ (t : ℝ) < 2 / α ∧ Nonempty (D.IndexedCycle t) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hd_pos_real : (0 : ℝ) < (D.minOutDegree : ℝ) := lt_of_lt_of_le (mul_pos hα hcard_pos) hdeg
  have hd_pos : 0 < D.minOutDegree := by exact_mod_cast hd_pos_real
  obtain ⟨t, ht2, htmul, hC⟩ := exists_indexedCycle_mul_lt_two_mul_card D hD hd_pos
  have htmul_real : (t : ℝ) * (D.minOutDegree : ℝ) < 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast htmul
  have ht_mul_α : (t : ℝ) * α * (Fintype.card V : ℝ) < 2 * (Fintype.card V : ℝ) := by
    calc
      (t : ℝ) * α * (Fintype.card V : ℝ) = (t : ℝ) * (α * (Fintype.card V : ℝ)) := by ring
      _ ≤ (t : ℝ) * (D.minOutDegree : ℝ) :=
        mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg t)
      _ < 2 * (Fintype.card V : ℝ) := htmul_real
  have htα_lt : (t : ℝ) * α < 2 := lt_of_mul_lt_mul_right ht_mul_α hcard_pos.le
  exact ⟨t, ht2, (lt_div_iff₀ hα).mpr htα_lt, hC⟩

end ChvatalSzemeredi

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on `Fin 3`: `directedCycle 3` is loopless,
oriented, satisfies `1 / 3 * card ≤ minOutDegree`, and realizes
`exists_indexedCycle_mul_lt_two_mul_card` with `t = 3` (while having no cycle of length `≤ 2`),
whereas `(⊥ : Digraph (Fin 3))` has `minOutDegree = 0` and no directed cycle. -/
theorem shortCycle_fin3_witness :
    ((directedCycle 3).IsLoopless ∧ (directedCycle 3).IsOriented ∧
      (directedCycle 3).minOutDegree = 1 ∧
      ((1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤ ((directedCycle 3).minOutDegree : ℝ)) ∧
      3 * (directedCycle 3).minOutDegree < 2 * Fintype.card (Fin 3) ∧
      Nonempty ((directedCycle 3).IndexedCycle 3) ∧
      ¬ (directedCycle 3).HasDirectedCycleOfLengthLe 2) ∧
    ((⊥ : Digraph (Fin 3)).minOutDegree = 0 ∧
      ¬ (⊥ : Digraph (Fin 3)).HasDirectedCycleOfLengthLe 3) := by
  have hout : ∀ v : Fin 3, (directedCycle 3).outDegree v = 1 := by
    classical
    intro v
    rw [outDegree_eq_card_filter]
    have heq : Finset.univ.filter ((directedCycle 3).Adj v) =
        {⟨(v.val + 1) % 3, Nat.mod_lt _ (by decide)⟩} := by
      ext w
      simp [directedCycle_adj, Fin.ext_iff, eq_comm]
    rw [heq, card_singleton]
  have hmin : (directedCycle 3).minOutDegree = 1 := by
    apply le_antisymm
    · exact (minOutDegree_le _ 0).trans (hout 0).le
    · exact le_minOutDegree_iff.mpr fun v ↦ (hout v).ge
  have hor : (directedCycle 3).IsOriented := by
    intro u v huv hvu
    rw [directedCycle_adj] at huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  have hno2 : ¬ (directedCycle 3).HasDirectedCycleOfLengthLe 2 := by
    rintro ⟨t, ht1, ht2, ⟨C⟩⟩
    have ht_eq : t = 2 := by
      have := (isLoopless_directedCycle (by decide)).two_le_of_indexedCycle ht1 C
      omega
    subst ht_eq
    have h0 : ((C.vertex 0).val + 1) % 3 = (C.vertex 1).val := by
      simpa [directedCycle_adj] using C.adj_step 0
    have h1 : ((C.vertex 1).val + 1) % 3 = (C.vertex 0).val := by
      simpa [directedCycle_adj] using C.adj_step 1
    omega
  let C₃ : (directedCycle 3).IndexedCycle 3 :=
    ⟨id, injective_id, fun _ ↦ (directedCycle_adj _ _).mpr rfl⟩
  refine ⟨⟨isLoopless_directedCycle (by decide), hor, hmin, ?_, ?_, ⟨C₃⟩, hno2⟩,
    minOutDegree_bot, not_hasDirectedCycleOfLengthLe_bot 3⟩
  · rw [hmin, Fintype.card_fin]; norm_num
  · rw [hmin, Fintype.card_fin]; omega

/-- Sharpness and contrast witness between `directedCycleBlowup 3 2` (oriented, 6 vertices,
minimum semidegree `2`, sharp `3 * 2 = 6` in `Copy.minSemidegree_mul_le_card_directedCycleBlowup`,
cycle-free below length `3`) and `directedCycleBlowup 2 1` (loopless, non-oriented, 2 vertices,
minimum semidegree `1`, directed `2`-cycle). -/
theorem directedCycleBlowup_three_two_and_two_one_witness :
    ((directedCycleBlowup 3 2).IsLoopless ∧ (directedCycleBlowup 3 2).IsOriented ∧
      (directedCycleBlowup 3 2).minSemidegree = 2 ∧
      3 * (directedCycleBlowup 3 2).minSemidegree = Fintype.card (Fin 3 × Fin 2) ∧
      3 * (directedCycleBlowup 3 2).minOutDegree < 2 * Fintype.card (Fin 3 × Fin 2) ∧
      Nonempty ((directedCycleBlowup 3 2).IndexedCycle 3) ∧
      ¬ (directedCycleBlowup 3 2).HasDirectedCycleOfLengthLe 2) ∧
    ((directedCycleBlowup 2 1).IsLoopless ∧ ¬ (directedCycleBlowup 2 1).IsOriented ∧
      (directedCycleBlowup 2 1).minSemidegree = 1 ∧
      2 * (directedCycleBlowup 2 1).minOutDegree < 2 * Fintype.card (Fin 2 × Fin 1) ∧
      Nonempty ((directedCycleBlowup 2 1).IndexedCycle 2)) := by
  refine ⟨⟨isLoopless_directedCycleBlowup (by decide), isOriented_directedCycleBlowup (by decide),
      minSemidegree_directedCycleBlowup (by decide), ?_, ?_,
      nonempty_indexedCycle_directedCycleBlowup (by decide),
      not_hasDirectedCycleOfLengthLe_directedCycleBlowup (by decide)⟩,
    ⟨isLoopless_directedCycleBlowup (by decide), not_isOriented_directedCycleBlowup_two,
      minSemidegree_directedCycleBlowup (by decide), ?_,
      nonempty_indexedCycle_directedCycleBlowup (by decide)⟩⟩
  · rw [minSemidegree_directedCycleBlowup (by decide), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  · rw [minOutDegree_directedCycleBlowup (by decide), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    omega
  · rw [minOutDegree_directedCycleBlowup (by decide), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    omega

end Witnesses

end Digraph

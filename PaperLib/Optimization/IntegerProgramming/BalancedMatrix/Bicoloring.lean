module

public import PaperLib.Optimization.IntegerProgramming.BalancedMatrix.Defs

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Berge's Bicoloring and Good `k`-Coloring Theorems for Balanced Matrices

This module proves Berge's bicoloring theorem (`Matrix.IsBalanced.exists_bicoloring`) and Berge's
good `k`-coloring theorem (`Matrix.IsBalanced.exists_goodColoring`) for finite balanced zero–one
integer matrices.

## Main declarations

- `Matrix.IsBalanced.exists_bicoloring`: every balanced integer matrix with a finite column
  index set admits a `Bool`-coloring of its columns making every row of weight at least `2`
  dichromatic.
- `Matrix.IsBalanced.exists_goodColoring`: for every `k > 0`, every balanced integer matrix admits
  a `Fin k`-coloring assigning `min k (weight i)` distinct colors to row `i`.

## References

* G. Ravindra, Sanghita Ghosh, Abraham V. M, *Odd sun-free Triangulated Graphs are $S$-perfect*,
  arXiv:2305.03540 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Berge's bicoloring theorem and good `k`-coloring theorem -/

section BergeColoring

private def weightTwoGraph {m n : Type*} (A : Matrix m n ℤ) : SimpleGraph n where
  Adj u v := u ≠ v ∧ ∃ i : m, ∀ j : n, A i j = 1 ↔ j = u ∨ j = v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hi j ↦ (hi j).trans or_comm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma exists_closed_subwalk_of_not_nodup {α : Type*} {G : SimpleGraph α} {a b : α}
    (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : α) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c _h r ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons _h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih (fun hr ↦ hnodup ⟨hxr, hr⟩)
      exact ⟨z, .cons _h r₁, r₂, r₃, hr₂, by simp⟩

private lemma exists_odd_closed_walk_nodup_tail {α : Type*} {G : SimpleGraph α} :
    ∀ len : ℕ, ∀ {u : α} (w : G.Walk u u), w.length = len → Odd w.length →
      ∃ (v x : α), G.Adj v x ∧ ∃ q : G.Walk x v,
        Odd (q.length + 1) ∧ 3 ≤ q.length + 1 ∧ q.support.Nodup := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro u w hlen hodd
    cases w with
    | nil => simp at hodd
    | @cons _ x _ hadj q =>
      by_cases hnd : q.support.Nodup
      · have hne1 : q.length + 1 ≠ 1 := by
          intro h1
          have hq0 : q.length = 0 := by omega
          cases q with
          | nil => exact G.loopless.irrefl u hadj
          | cons _ _ => simp at hq0
        have hlen3 : 3 ≤ q.length + 1 := by
          obtain ⟨t, ht⟩ := hodd
          simp only [SimpleGraph.Walk.length_cons] at ht
          omega
        exact ⟨u, x, hadj, q, by simpa using hodd, hlen3, hnd⟩
      · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup q hnd
        let w₁ : G.Walk u u := .cons hadj (q₁.append q₃)
        have hsum : w₁.length + q₂.length = len := by
          subst hlen
          simp only [w₁, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
          omega
        have hodd_or : Odd w₁.length ∨ Odd q₂.length := by
          by_contra! hneven
          exact (Nat.not_even_iff_odd.mpr (hlen ▸ hodd)) (hsum ▸ hneven.1.add hneven.2)
        rcases hodd_or with hw₁ | hq₂
        · exact ih w₁.length (by omega) w₁ rfl hw₁
        · exact ih q₂.length (by
            have : 0 < w₁.length := by simp [w₁]
            omega) q₂ rfl hq₂

private lemma weightTwoGraph_exists_bicoloring {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsBalanced) :
    ∃ φ : n → Bool, ∀ u v : n, (weightTwoGraph A).Adj u v → φ u ≠ φ v := by
  classical
  have hbip : (weightTwoGraph A).IsBipartite := by
    rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
    intro u w
    rw [← Nat.not_odd_iff_even]
    intro hodd
    obtain ⟨v, x, hadj, q, hodd', hk3, hnd⟩ :=
      exists_odd_closed_walk_nodup_tail w.length w rfl hodd
    let k := q.length + 1
    let g : Fin k → n := fun t ↦ q.getVert t.val
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hnd
    have hg_inj : Function.Injective g := fun t₁ t₂ heq ↦ Fin.ext <|
      hq_path.getVert_injOn (by change t₁.val ≤ q.length; omega)
        (by change t₂.val ≤ q.length; omega) heq
    have hadj_step : ∀ t : Fin k,
        (weightTwoGraph A).Adj (g t) (g ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      by_cases hlast : t.val + 1 = k
      · have hk1 : t.val = q.length := by omega
        have hmod : (t.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        change (weightTwoGraph A).Adj (q.getVert t.val) (q.getVert ((t.val + 1) % k))
        rw [hmod, hk1, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        exact hadj
      · have hlt : t.val + 1 < k := by omega
        have hlt_q : t.val < q.length := by omega
        change (weightTwoGraph A).Adj (q.getVert t.val) (q.getVert ((t.val + 1) % k))
        rw [Nat.mod_eq_of_lt hlt]
        exact q.adj_getVert_succ hlt_q
    choose _ hf_row using fun t : Fin k ↦ hadj_step t
    let f : Fin k → m := fun t ↦ (hf_row t).choose
    have hf_spec (t : Fin k) (j : n) :
        A (f t) j = 1 ↔ j = g t ∨ j = g ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
      (hf_row t).choose_spec j
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      have h1 : A (f t₂) (g t₁) = 1 := heq ▸ (hf_spec t₁ (g t₁)).mpr (Or.inl rfl)
      have h2 : A (f t₂) (g ⟨(t₁.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = 1 :=
        heq ▸ (hf_spec t₁ _).mpr (Or.inr rfl)
      rw [hf_spec] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact hg_inj h1a
      · exact Fin.ext (Fin.val_eq_of_eq (hg_inj h1a))
      · have ha : t₁.val = (t₂.val + 1) % k := Fin.val_eq_of_eq (hg_inj h1b)
        have hb : (t₁.val + 1) % k = t₂.val := Fin.val_eq_of_eq (hg_inj h2a)
        by_cases ht1 : t₁.val + 1 = k <;> by_cases ht2 : t₂.val + 1 = k
        · omega
        · rw [ht1, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt (by omega)] at ha; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hb; rw [ht2, Nat.mod_self] at ha; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at ha hb; omega
      · have hb : (t₁.val + 1) % k = (t₂.val + 1) % k := Fin.val_eq_of_eq (hg_inj h2b)
        by_cases ht1 : t₁.val + 1 = k <;> by_cases ht2 : t₂.val + 1 = k
        · exact Fin.ext (by omega)
        · rw [ht1, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
        · rw [ht2, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hb
          exact Fin.ext (by omega)
    refine hA.2 k f g ⟨hodd', hk3, hf_inj, hg_inj, fun i j ↦ ?_⟩
    split_ifs with hcond
    · refine (hf_spec i (g j)).mpr ?_
      rcases hcond with rfl | hsucc
      · exact Or.inl rfl
      · right; congr 1; exact Fin.ext hsucc
    · rcases hA.isZeroOne (f i) (g j) with h0 | h1
      · exact h0
      · exfalso
        apply hcond
        rcases (hf_spec i (g j)).mp h1 with heq | heq
        · exact Or.inl (hg_inj heq)
        · exact Or.inr (Fin.val_eq_of_eq (hg_inj heq))
  obtain ⟨C⟩ := hbip
  exact ⟨fun v ↦ decide (C v = 0), fun u v huv hdec ↦
    C.valid huv (by
      have h0 : C u = 0 ↔ C v = 0 := by simpa using hdec
      fin_omega)⟩

private lemma not_exists_two_in_bipartite_class {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsBalanced) {φ : n → Bool}
    (hφ : ∀ u v : n, (weightTwoGraph A).Adj u v → φ u ≠ φ v)
    {u₀ : n} (b : Bool) (r : m)
    (hmiss : ∀ y ∈ ((weightTwoGraph A).connectedComponentMk u₀).supp, φ y = !b → A r y ≠ 1) :
    ¬ ∃ x₁ ∈ ((weightTwoGraph A).connectedComponentMk u₀).supp,
      ∃ x₂ ∈ ((weightTwoGraph A).connectedComponentMk u₀).supp,
        x₁ ≠ x₂ ∧ φ x₁ = b ∧ φ x₂ = b ∧ A r x₁ = 1 ∧ A r x₂ = 1 := by
  classical
  rintro ⟨x₁, hx₁, x₂, hx₂, hne, hφ1, hφ2, hr1, hr2⟩
  let K := ((weightTwoGraph A).connectedComponentMk u₀).supp
  have hreach : (weightTwoGraph A).Reachable x₁ x₂ :=
    (SimpleGraph.ConnectedComponent.eq.mp hx₁).trans
      (SimpleGraph.ConnectedComponent.eq.mp hx₂).symm
  obtain ⟨P, hP_path⟩ := hreach.exists_isPath
  have hL_pos : 0 < P.length := by
    by_contra hlen
    have h0 : P.length = 0 := by omega
    exact hne (P.eq_of_length_eq_zero h0)
  have hmem_K (t : ℕ) (ht : t ≤ P.length) : P.getVert t ∈ K := by
    have hrx : (weightTwoGraph A).Reachable x₁ (P.getVert t) :=
      SimpleGraph.Walk.reachable_of_mem_support P.start_mem_support (P.getVert_mem_support t)
    exact SimpleGraph.ConnectedComponent.eq.mpr
      (hrx.symm.trans (SimpleGraph.ConnectedComponent.eq.mp hx₁))
  have hφ_alt (t : ℕ) (ht : t ≤ P.length) : φ (P.getVert t) = if Even t then b else !b := by
    induction t with
    | zero => simp [hφ1]
    | succ t ih =>
      have hadj : (weightTwoGraph A).Adj (P.getVert t) (P.getVert (t + 1)) :=
        P.adj_getVert_succ (by omega)
      have hne_φ := hφ _ _ hadj
      rw [ih (by omega)] at hne_φ
      cases b <;> cases h_next : φ (P.getVert (t + 1)) <;> by_cases hev : Even t <;>
        simp_all [Nat.even_add_one]
  let pairs : Finset (Fin (P.length + 1) × Fin (P.length + 1)) :=
    Finset.univ.filter fun p ↦
      p.1.val < p.2.val ∧ A r (P.getVert p.1.val) = 1 ∧ A r (P.getVert p.2.val) = 1
  have hp_ne : pairs.Nonempty := ⟨(⟨0, Nat.zero_lt_succ _⟩, ⟨P.length, Nat.lt_succ_self _⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_pos, by simpa using hr1, by simpa using hr2⟩⟩
  obtain ⟨⟨a, b₀⟩, hmin_mem, hmin⟩ := pairs.exists_min_image (fun p ↦ p.2.val - p.1.val) hp_ne
  obtain ⟨hab_lt, hra, hrb⟩ := (Finset.mem_filter.mp hmin_mem).2
  have h_even_a : Even a.val := by
    by_contra hodd_a
    have hfa : φ (P.getVert a.val) = !b := by
      simp [hφ_alt a.val (by omega), hodd_a]
    exact hmiss (P.getVert a.val) (hmem_K a.val (by omega)) hfa hra
  have h_even_b : Even b₀.val := by
    by_contra hodd_b
    have hfb : φ (P.getVert b₀.val) = !b := by
      simp [hφ_alt b₀.val (by omega), hodd_b]
    exact hmiss (P.getVert b₀.val) (hmem_K b₀.val (by omega)) hfb hrb
  have h_no_mid : ∀ t : ℕ, a.val < t → t < b₀.val → A r (P.getVert t) ≠ 1 := by
    intro t hat htb hrt
    have ht_mem : (a, ⟨t, by omega⟩) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat, hra, hrt⟩
    have hle := hmin _ ht_mem
    dsimp at hle
    omega
  let k := b₀.val - a.val + 1
  have hk_odd : Odd k := by
    obtain ⟨ea, hea⟩ := h_even_a
    obtain ⟨eb, heb⟩ := h_even_b
    exact ⟨eb - ea, by omega⟩
  have hk3 : 3 ≤ k := by
    have hlt' : a.val < b₀.val := hab_lt
    obtain ⟨ea, hea⟩ := h_even_a
    obtain ⟨eb, heb⟩ := h_even_b
    omega
  let g : Fin k → n := fun s ↦ P.getVert (a.val + s.val)
  have hg_inj : Function.Injective g := fun s₁ s₂ heq ↦ Fin.ext <| by
    have h1 := hP_path.getVert_injOn (by change a.val + s₁.val ≤ P.length; omega)
      (by change a.val + s₂.val ≤ P.length; omega) heq
    omega
  have hadj_sub (t : ℕ) (ht : t + 1 < k) :
      (weightTwoGraph A).Adj (P.getVert (a.val + t)) (P.getVert (a.val + t + 1)) := by
    simpa [Nat.add_assoc] using P.adj_getVert_succ (by omega : a.val + t < P.length)
  let edgeRow (t : Fin k) : m :=
    if ht : t.val + 1 < k then (hadj_sub t.val ht).2.choose else r
  have hedge_spec (t : Fin k) (ht : t.val + 1 < k) (j : n) :
      A (edgeRow t) j = 1 ↔ j = P.getVert (a.val + t.val) ∨ j = P.getVert (a.val + t.val + 1) := by
    simp only [edgeRow, ht, ↓reduceDIte]
    exact (hadj_sub t.val ht).2.choose_spec j
  have hf_lt_ne : ∀ t₁ t₂ : Fin k, t₁ < t₂ → edgeRow t₁ ≠ edgeRow t₂ := by
    intro t₁ t₂ hlt heq
    have ht1 : t₁.val + 1 < k := by omega
    by_cases ht2 : t₂.val + 1 < k
    · have hmem2 : A (edgeRow t₂) (g ⟨t₁.val + 1, by omega⟩) = 1 :=
        heq ▸ (hedge_spec t₁ ht1 _).mpr (Or.inr rfl)
      rw [hedge_spec t₂ ht2] at hmem2
      rcases hmem2 with h2a | h2b
      · change g ⟨t₁.val + 1, by omega⟩ = g t₂ at h2a
        have hs := Fin.val_eq_of_eq (hg_inj h2a)
        have hmem_t1 : A (edgeRow t₂) (g t₁) = 1 :=
          heq ▸ (hedge_spec t₁ ht1 _).mpr (Or.inl rfl)
        rw [hedge_spec t₂ ht2] at hmem_t1
        rcases hmem_t1 with h1a | h1b
        · change g t₁ = g t₂ at h1a
          have h1' := Fin.val_eq_of_eq (hg_inj h1a)
          omega
        · change g t₁ = g ⟨t₂.val + 1, ht2⟩ at h1b
          have h1' := Fin.val_eq_of_eq (hg_inj h1b)
          dsimp at h1'
          omega
      · change g ⟨t₁.val + 1, by omega⟩ = g ⟨t₂.val + 1, ht2⟩ at h2b
        have h2' := Fin.val_eq_of_eq (hg_inj h2b)
        dsimp at h2'
        omega
    · have hr_eq : edgeRow t₂ = r := by simp [edgeRow, ht2]
      by_cases ht1_0 : t₁.val = 0
      · have hmem : A r (P.getVert (a.val + 1)) = 1 := by
          rw [← hr_eq, ← heq]
          exact (hedge_spec t₁ ht1 _).mpr (Or.inr (by simp [ht1_0]))
        exact h_no_mid (a.val + 1) (by omega) (by omega) hmem
      · have hmem : A r (P.getVert (a.val + t₁.val)) = 1 := by
          rw [← hr_eq, ← heq]
          exact (hedge_spec t₁ ht1 _).mpr (Or.inl rfl)
        exact h_no_mid (a.val + t₁.val) (by omega) (by omega) hmem
  have hf_inj : Function.Injective edgeRow := fun t₁ t₂ heq ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (hf_lt_ne t₁ t₂ hlt)
    · rfl
    · exact absurd heq.symm (hf_lt_ne t₂ t₁ hgt)
  refine hA.2 k edgeRow g ⟨hk_odd, hk3, hf_inj, hg_inj, fun i j ↦ ?_⟩
  by_cases hi : i.val + 1 < k
  · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
    split_ifs with hcond
    · refine (hedge_spec i hi _).mpr ?_
      rcases hcond with rfl | hsucc
      · exact Or.inl rfl
      · right; simp [g, hsucc, hmod, Nat.add_assoc]
    · rcases hA.isZeroOne (edgeRow i) (g j) with h0 | h1
      · exact h0
      · exfalso; apply hcond
        rcases (hedge_spec i hi _).mp h1 with heq | heq
        · exact Or.inl (hg_inj heq)
        · change g j = g ⟨i.val + 1, hi⟩ at heq
          exact Or.inr (by simpa [hmod] using Fin.val_eq_of_eq (hg_inj heq))
  · have hi_last : i.val + 1 = k := by omega
    have hmod : (i.val + 1) % k = 0 := by rw [hi_last, Nat.mod_self]
    have hr_eq : edgeRow i = r := by simp [edgeRow, hi]
    rw [hr_eq]
    split_ifs with hcond
    · rcases hcond with hj_eq | hsucc
      · dsimp [g]; rw [hj_eq, show a.val + i.val = b₀.val by omega]; exact hrb
      · dsimp [g]; rw [hmod] at hsucc; rw [hsucc, add_zero]; exact hra
    · rcases hA.isZeroOne r (g j) with h0 | h1
      · exact h0
      · exfalso; apply hcond
        have hj0 : j.val ≠ 0 := fun hj0 ↦ hcond (Or.inr (by rw [hj0, hmod]))
        have hji : j.val ≠ i.val := fun hji ↦ hcond (Or.inl (Fin.ext hji))
        exact False.elim (h_no_mid (a.val + j.val) (by omega) (by omega) h1)

/-- **Berge's bicoloring theorem.** Every balanced zero–one integer matrix `A : Matrix m n ℤ`
with finite column type `n` admits a `Bool`-coloring of its columns such that every row of
weight at least `2` receives both colors. -/
theorem IsBalanced.exists_bicoloring {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsBalanced) :
    ∃ c : n → Bool, ∀ i : m,
      2 ≤ (Finset.univ.filter fun j ↦ A i j = 1).card →
        (∃ j₀, A i j₀ = 1 ∧ c j₀ = false) ∧ (∃ j₁, A i j₁ = 1 ∧ c j₁ = true) := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ {n' : Type _} [Fintype n'], Fintype.card n' ≤ N →
      ∀ B : Matrix m n' ℤ, B.IsBalanced →
        ∃ c : n' → Bool, ∀ i : m,
          2 ≤ (Finset.univ.filter fun j ↦ B i j = 1).card →
            (∃ j₀, B i j₀ = 1 ∧ c j₀ = false) ∧ (∃ j₁, B i j₁ = 1 ∧ c j₁ = true) from
    hmain (Fintype.card n) le_rfl A hA
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n' _ hcard B hB
    by_cases h1 : Fintype.card n' ≤ 1
    · refine ⟨fun _ ↦ false, fun i hi ↦ ?_⟩
      have hle : (Finset.univ.filter fun j ↦ B i j = 1).card ≤ Fintype.card n' :=
        Finset.card_filter_le _ _ |>.trans (by simp)
      omega
    · have hcard2 : 2 ≤ Fintype.card n' := by omega
      by_cases hedge : ∃ u₀ v₀ : n', (weightTwoGraph B).Adj u₀ v₀
      · obtain ⟨u₀, v₀, hadj⟩ := hedge
        obtain ⟨φ, hφ⟩ := weightTwoGraph_exists_bicoloring hB
        let K := ((weightTwoGraph B).connectedComponentMk u₀).supp
        let n'' := {j : n' // j ∉ K}
        have hu₀_mem : u₀ ∈ K := rfl
        have hlt_card : Fintype.card n'' < Fintype.card n' := by
          have hpos : 0 < Fintype.card {j : n' // j ∈ K} :=
            Fintype.card_pos_iff.mpr ⟨⟨u₀, hu₀_mem⟩⟩
          have hc := Fintype.card_subtype_compl (fun j : n' ↦ j ∈ K)
          change Fintype.card n'' = Fintype.card n' - Fintype.card {j : n' // j ∈ K} at hc
          omega
        let B'' : Matrix m n'' ℤ := B.submatrix id Subtype.val
        obtain ⟨c'', hc''⟩ :=
          ih (Fintype.card n'') (lt_of_lt_of_le hlt_card hcard) le_rfl B''
            (hB.submatrix Function.injective_id Subtype.val_injective)
        refine ⟨fun j ↦ if hj : j ∈ K then φ j else c'' ⟨j, hj⟩, fun i hi ↦ ?_⟩
        by_cases hboth :
            (∃ j₀ ∈ K, B i j₀ = 1 ∧ φ j₀ = false) ∧ (∃ j₁ ∈ K, B i j₁ = 1 ∧ φ j₁ = true)
        · rcases hboth with ⟨⟨j₀, hj₀, hB0, hφ0⟩, ⟨j₁, hj₁, hB1, hφ1⟩⟩
          exact ⟨⟨j₀, hB0, by simp [hj₀, hφ0]⟩, ⟨j₁, hB1, by simp [hj₁, hφ1]⟩⟩
        · have h_at_most_one_K : (Finset.univ.filter fun j ↦ B i j = 1 ∧ j ∈ K).card ≤ 1 := by
            rw [not_and_or] at hboth
            rw [Finset.card_le_one]
            intro x₁ hx₁ x₂ hx₂
            obtain ⟨hBx1, hx1K⟩ := (Finset.mem_filter.mp hx₁).2
            obtain ⟨hBx2, hx2K⟩ := (Finset.mem_filter.mp hx₂).2
            by_contra hne
            rcases hboth with hno_f | hno_t
            · push Not at hno_f
              have hmiss : ∀ y ∈ K, φ y = !true → B i y ≠ 1 := by
                intro y hy hfy hBy
                exact hno_f y hy hBy (by simpa using hfy)
              have hφ1 : φ x₁ = true := by
                by_contra h
                exact hno_f x₁ hx1K hBx1 (by simpa using h)
              have hφ2 : φ x₂ = true := by
                by_contra h
                exact hno_f x₂ hx2K hBx2 (by simpa using h)
              exact not_exists_two_in_bipartite_class hB hφ true i hmiss
                ⟨x₁, hx1K, x₂, hx2K, hne, hφ1, hφ2, hBx1, hBx2⟩
            · push Not at hno_t
              have hmiss : ∀ y ∈ K, φ y = !false → B i y ≠ 1 := by
                intro y hy hfy hBy
                exact hno_t y hy hBy (by simpa using hfy)
              have hφ1 : φ x₁ = false := by
                by_contra h
                exact hno_t x₁ hx1K hBx1 (by simpa using h)
              have hφ2 : φ x₂ = false := by
                by_contra h
                exact hno_t x₂ hx2K hBx2 (by simpa using h)
              exact not_exists_two_in_bipartite_class hB hφ false i hmiss
                ⟨x₁, hx1K, x₂, hx2K, hne, hφ1, hφ2, hBx1, hBx2⟩
          have h_not_split2 :
              ¬ ((Finset.univ.filter fun j ↦ B i j = 1).card = 2 ∧
                  (Finset.univ.filter fun j ↦ B i j = 1 ∧ j ∈ K).card = 1) := by
            rintro ⟨hcard2', hcardK1⟩
            rw [Finset.card_eq_two] at hcard2'
            obtain ⟨a, b, hab, hab_eq⟩ := hcard2'
            have hadj_ab : (weightTwoGraph B).Adj a b := ⟨hab, i, fun j ↦ by
              have hmem : j ∈ Finset.univ.filter (fun j ↦ B i j = 1) ↔ j = a ∨ j = b := by
                rw [hab_eq]; simp
              simpa using hmem⟩
            have ha_f : a ∈ Finset.univ.filter fun j ↦ B i j = 1 := by rw [hab_eq]; simp
            have hb_f : b ∈ Finset.univ.filter fun j ↦ B i j = 1 := by rw [hab_eq]; simp
            have ha1 : B i a = 1 := (Finset.mem_filter.mp ha_f).2
            have hb1 : B i b = 1 := (Finset.mem_filter.mp hb_f).2
            by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
            · have ha_mem : a ∈ Finset.univ.filter fun j ↦ B i j = 1 ∧ j ∈ K :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, haK⟩
              have hb_mem : b ∈ Finset.univ.filter fun j ↦ B i j = 1 ∧ j ∈ K :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1, hbK⟩
              have h1lt : 1 < (Finset.univ.filter fun j ↦ B i j = 1 ∧ j ∈ K).card :=
                Finset.one_lt_card.mpr ⟨a, ha_mem, b, hb_mem, hab⟩
              omega
            · exact hbK ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hadj_ab).mp haK)
            · exact haK ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hadj_ab).mpr hbK)
            · have h0 : (Finset.univ.filter fun j ↦ B i j = 1 ∧ j ∈ K) = ∅ := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, not_and]
                intro hBj
                have hjab : j ∈ Finset.univ.filter fun j ↦ B i j = 1 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBj⟩
                rw [hab_eq] at hjab
                rcases Finset.mem_insert.mp hjab with rfl | hjb
                · exact haK
                · rw [Finset.mem_singleton.mp hjb]; exact hbK
              rw [h0, Finset.card_empty] at hcardK1
              omega
          have h_ge2 : 2 ≤ (Finset.univ.filter fun j : n'' ↦ B'' i j = 1).card := by
            have h_eq : (Finset.univ.filter fun j : n'' ↦ B'' i j = 1).card =
                (Finset.univ.filter fun j : n' ↦ B i j = 1 ∧ j ∉ K).card := by
              refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
                (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hj).2, j.property⟩
              · obtain ⟨hBj, hjK⟩ := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j, hjK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBj⟩, rfl⟩
            have hsplit : (Finset.univ.filter fun j : n' ↦ B i j = 1).card =
                (Finset.univ.filter fun j : n' ↦ B i j = 1 ∧ j ∈ K).card +
                  (Finset.univ.filter fun j : n' ↦ B i j = 1 ∧ j ∉ K).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and]; tauto
              · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2.2 h1.2
            rw [h_eq]
            omega
          obtain ⟨⟨j₀, hB0, hc0⟩, ⟨j₁, hB1, hc1⟩⟩ := hc'' i h_ge2
          exact ⟨⟨j₀.val, hB0, by simp [j₀.property, hc0]⟩, ⟨j₁.val, hB1, by simp [j₁.property,
              hc1]⟩⟩
      · push Not at hedge
        obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n')
        let n'' := {j : n' // j ≠ j₀}
        have hlt_card : Fintype.card n'' < Fintype.card n' := by
          have hc := Fintype.card_subtype_compl (fun j : n' ↦ j = j₀)
          have hu : Fintype.card {j : n' // j = j₀} = 1 := by
            have : Unique {j : n' // j = j₀} :=
              ⟨⟨⟨j₀, rfl⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
            exact Fintype.card_unique
          change Fintype.card n'' = Fintype.card n' - Fintype.card {j : n' // j = j₀} at hc
          omega
        let B'' : Matrix m n'' ℤ := B.submatrix id Subtype.val
        obtain ⟨c'', hc''⟩ :=
          ih (Fintype.card n'') (lt_of_lt_of_le hlt_card hcard) le_rfl B''
            (hB.submatrix Function.injective_id Subtype.val_injective)
        refine ⟨fun j ↦ if hj : j = j₀ then false else c'' ⟨j, hj⟩, fun i hi ↦ ?_⟩
        have hne2 : (Finset.univ.filter fun j : n' ↦ B i j = 1).card ≠ 2 := by
          intro h2
          rw [Finset.card_eq_two] at h2
          obtain ⟨u, v, huv, huv_eq⟩ := h2
          exact hedge u v ⟨huv, i, fun j ↦ by
            have hmem : j ∈ Finset.univ.filter (fun j ↦ B i j = 1) ↔ j = u ∨ j = v := by
              rw [huv_eq]; simp
            simpa using hmem⟩
        have h3 : 3 ≤ (Finset.univ.filter fun j : n' ↦ B i j = 1).card := by omega
        have h_ge2 : 2 ≤ (Finset.univ.filter fun j : n'' ↦ B'' i j = 1).card := by
          have h_eq : (Finset.univ.filter fun j : n'' ↦ B'' i j = 1).card =
              ((Finset.univ.filter fun j : n' ↦ B i j = 1).erase j₀).card := by
            refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
            · exact Finset.mem_erase.mpr ⟨j.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hj).2⟩⟩
            · obtain ⟨hj0, hjf⟩ := Finset.mem_erase.mp hj
              exact ⟨⟨j, hj0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hjf).2⟩, rfl⟩
          rw [h_eq]
          have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun j : n' ↦ B i j = 1)
            (a := j₀)
          omega
        obtain ⟨⟨a₀, hB0, hc0⟩, ⟨a₁, hB1, hc1⟩⟩ := hc'' i h_ge2
        exact ⟨⟨a₀.val, hB0, by simp [a₀.property, hc0]⟩, ⟨a₁.val, hB1, by simp [a₁.property, hc1]⟩⟩

private lemma card_image_recolor_split {n : Type*} {k : ℕ} (S : Finset n)
    (c : n → Fin k) (α β : Fin k) (b : {j : n // c j = α ∨ c j = β} → Bool) :
    let c' : n → Fin k := fun j ↦
      if hj : c j = α ∨ c j = β then (if b ⟨j, hj⟩ then β else α) else c j
    ((S.image c).card =
      ((S.image c).filter fun γ ↦ γ ≠ α ∧ γ ≠ β).card +
        ((S.image c).filter fun γ ↦ γ = α ∨ γ = β).card) ∧
    ((S.image c').card =
      ((S.image c).filter fun γ ↦ γ ≠ α ∧ γ ≠ β).card +
        ((S.image c').filter fun γ ↦ γ = α ∨ γ = β).card) := by
  classical
  intro c'
  have hsplit (f : n → Fin k) : (S.image f).card =
      ((S.image f).filter fun γ ↦ γ ≠ α ∧ γ ≠ β).card +
        ((S.image f).filter fun γ ↦ γ = α ∨ γ = β).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext γ; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_filter]; intro γ _ h1 h2; tauto
  have hout : ((S.image c).filter fun γ ↦ γ ≠ α ∧ γ ≠ β) =
      ((S.image c').filter fun γ ↦ γ ≠ α ∧ γ ≠ β) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_image]
    refine and_congr_left fun hne ↦ ⟨?_, ?_⟩
    · rintro ⟨j, hjS, rfl⟩
      exact ⟨j, hjS, by simp [c', by tauto]⟩
    · rintro ⟨j, hjS, hcj⟩
      refine ⟨j, hjS, ?_⟩
      by_cases hjT : c j = α ∨ c j = β
      · simp only [c', hjT, ↓reduceDIte] at hcj
        split_ifs at hcj <;> simp_all
      · simp only [c', hjT, ↓reduceDIte] at hcj
        exact hcj
  exact ⟨hsplit c, hout ▸ hsplit c'⟩

/-- **Berge's good `k`-coloring theorem.** For any balanced matrix `A : Matrix m n ℤ` (`[Finite m]`,
`[Fintype n]`) and any `k > 0`, there exists a `k`-coloring `c : n → Fin k` such that every row `i`
receives `min k (weight i)` distinct colors on its `1`-entries. -/
theorem IsBalanced.exists_goodColoring {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsBalanced) (k : ℕ) (hk : 0 < k) :
    ∃ c : n → Fin k, ∀ i : m,
      ((Finset.univ.filter fun j ↦ A i j = 1).image c).card =
        min k (Finset.univ.filter fun j ↦ A i j = 1).card := by
  classical
  let _ := Fintype.ofFinite m
  let supp : m → Finset n := fun i ↦ Finset.univ.filter fun j ↦ A i j = 1
  let Φ : (n → Fin k) → ℕ := fun c ↦ ∑ i : m, ((supp i).image c).card
  obtain ⟨c, -, hc_max⟩ :=
    Finset.univ.exists_max_image Φ ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨c, fun i ↦ ?_⟩
  have hle : ((supp i).image c).card ≤ min k (supp i).card :=
    le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)) Finset.card_image_le
  refine le_antisymm hle ?_
  by_contra! hlt
  have hlt_supp : ((supp i).image c).card < (supp i).card := lt_of_lt_of_le hlt (min_le_right _ _)
  have hlt_k : ((supp i).image c).card < k := lt_of_lt_of_le hlt (min_le_left _ _)
  obtain ⟨j₁, hj₁, j₂, hj₂, hj_ne, hj_eq⟩ :
      ∃ j₁ ∈ supp i, ∃ j₂ ∈ supp i, j₁ ≠ j₂ ∧ c j₁ = c j₂ := by
    by_contra! hinj
    have hcard_eq := Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
      by_contra hne
      exact hinj x hx y hy hne hxy
    omega
  let α : Fin k := c j₁
  obtain ⟨β, hβ_not⟩ : ∃ β : Fin k, β ∉ (supp i).image c := by
    by_contra! hall
    have hsub : Finset.univ ⊆ (supp i).image c := fun x _ ↦ hall x
    have hle_univ := Finset.card_le_card hsub
    rw [Finset.card_fin] at hle_univ
    omega
  have hα_mem : α ∈ (supp i).image c := Finset.mem_image_of_mem c hj₁
  have hαβ : α ≠ β := fun h ↦ hβ_not (h ▸ hα_mem)
  let T := {j : n // c j = α ∨ c j = β}
  let A_T : Matrix m T ℤ := A.submatrix id Subtype.val
  have hA_T : A_T.IsBalanced := hA.submatrix Function.injective_id Subtype.val_injective
  obtain ⟨b, hb⟩ := hA_T.exists_bicoloring
  let c' : n → Fin k := fun j ↦
    if hj : c j = α ∨ c j = β then (if b ⟨j, hj⟩ then β else α) else c j
  have hrow_ge (r : m) : ((supp r).image c).card ≤ ((supp r).image c').card := by
    obtain ⟨hsplit_c, hsplit_c'⟩ := card_image_recolor_split (supp r) c α β b
    let in_c := ((supp r).image c).filter fun γ ↦ γ = α ∨ γ = β
    let in_c' := ((supp r).image c').filter fun γ ↦ γ = α ∨ γ = β
    change ((supp r).image c).card = _ + in_c.card at hsplit_c
    change ((supp r).image c').card = _ + in_c'.card at hsplit_c'
    have hin_le : in_c.card ≤ in_c'.card := by
      by_cases h0 : in_c.card = 0
      · omega
      obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hγ₀_img, hγ₀_ab⟩ := Finset.mem_filter.mp hγ₀
      obtain ⟨j₀, hj₀r, hj₀_eq⟩ := Finset.mem_image.mp hγ₀_img
      by_cases hT2 : 2 ≤ (Finset.univ.filter fun u : T ↦ A_T r u = 1).card
      · obtain ⟨⟨u₀, hu₀, hbu0⟩, ⟨u₁, hu₁, hbu1⟩⟩ := hb r hT2
        have hα_in : α ∈ in_c' :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u₀.val, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hu₀⟩, by simp [c', u₀.property, hbu0]⟩, Or.inl rfl⟩
        have hβ_in : β ∈ in_c' :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u₁.val, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hu₁⟩, by simp [c', u₁.property, hbu1]⟩, Or.inr rfl⟩
        have hsub : in_c ⊆ {α, β} := fun γ hγ ↦ by
          rcases (Finset.mem_filter.mp hγ).2 with rfl | rfl <;> simp
        have hle2 : in_c.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_pair hαβ).le
        have h1lt : 1 < in_c'.card := Finset.one_lt_card.mpr ⟨α, hα_in, β, hβ_in, hαβ⟩
        omega
      · have h_one : (Finset.univ.filter fun u : T ↦ A_T r u = 1).card ≤ 1 := by omega
        have hj₀T : c j₀ = α ∨ c j₀ = β := hj₀_eq ▸ hγ₀_ab
        have h_in_c_le : in_c.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro γ₁ hγ₁ γ₂ hγ₂
          obtain ⟨himg1, hab1⟩ := Finset.mem_filter.mp hγ₁
          obtain ⟨himg2, hab2⟩ := Finset.mem_filter.mp hγ₂
          obtain ⟨a₁, ha1r, ha1c⟩ := Finset.mem_image.mp himg1
          obtain ⟨a₂, ha2r, ha2c⟩ := Finset.mem_image.mp himg2
          have hu1 : (⟨a₁, ha1c ▸ hab1⟩ : T) ∈
              (Finset.univ : Finset T).filter fun u ↦ A_T r u = 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha1r).2⟩
          have hu2 : (⟨a₂, ha2c ▸ hab2⟩ : T) ∈
              (Finset.univ : Finset T).filter fun u ↦ A_T r u = 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha2r).2⟩
          have heq := Finset.card_le_one.mp h_one _ hu1 _ hu2
          have ha12 : a₁ = a₂ := congrArg Subtype.val heq
          rw [← ha1c, ← ha2c, ha12]
        have hc'_mem : c' j₀ ∈ in_c' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem c' hj₀r, ?_⟩
          simp only [c', hj₀T, ↓reduceDIte]
          split_ifs <;> simp
        have h1_le : 1 ≤ in_c'.card := Finset.card_pos.mpr ⟨c' j₀, hc'_mem⟩
        omega
    omega
  have hi_lt : ((supp i).image c).card < ((supp i).image c').card := by
    obtain ⟨hsplit_c, hsplit_c'⟩ := card_image_recolor_split (supp i) c α β b
    let in_c := ((supp i).image c).filter fun γ ↦ γ = α ∨ γ = β
    let in_c' := ((supp i).image c').filter fun γ ↦ γ = α ∨ γ = β
    change ((supp i).image c).card = _ + in_c.card at hsplit_c
    change ((supp i).image c').card = _ + in_c'.card at hsplit_c'
    have hin_eq1 : in_c = {α} := by
      ext γ
      simp only [in_c, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨himg, h⟩ ↦ h.resolve_right (fun hγ ↦ hβ_not (hγ ▸ himg)),
        by rintro rfl; exact ⟨hα_mem, Or.inl rfl⟩⟩
    have hT2_i : 2 ≤ (Finset.univ.filter fun u : T ↦ A_T i u = 1).card := by
      have hu1 : (⟨j₁, Or.inl rfl⟩ : T) ∈
          (Finset.univ : Finset T).filter fun u ↦ A_T i u = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₁).2⟩
      have hu2 : (⟨j₂, Or.inl hj_eq.symm⟩ : T) ∈
          (Finset.univ : Finset T).filter fun u ↦ A_T i u = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₂).2⟩
      have h1lt := Finset.one_lt_card.mpr ⟨_, hu1, _, hu2, fun h ↦ hj_ne (congrArg Subtype.val h)⟩
      omega
    obtain ⟨⟨u₀, hu₀, hbu0⟩, ⟨u₁, hu₁, hbu1⟩⟩ := hb i hT2_i
    have hα_in : α ∈ in_c' :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u₀.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu₀⟩, by simp [c', u₀.property, hbu0]⟩, Or.inl rfl⟩
    have hβ_in : β ∈ in_c' :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u₁.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu₁⟩, by simp [c', u₁.property, hbu1]⟩, Or.inr rfl⟩
    have h1lt : 1 < in_c'.card := Finset.one_lt_card.mpr ⟨α, hα_in, β, hβ_in, hαβ⟩
    rw [hsplit_c, hsplit_c', hin_eq1, Finset.card_singleton]
    omega
  have hΦ_lt : Φ c < Φ c' :=
    Finset.sum_lt_sum (fun r _ ↦ hrow_ge r) ⟨i, Finset.mem_univ _, hi_lt⟩
  exact absurd (hc_max c' (Finset.mem_univ _)) (not_le_of_gt hΦ_lt)

end BergeColoring

end Matrix

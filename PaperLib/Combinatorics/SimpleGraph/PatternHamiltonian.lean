module

public import PaperLib.Combinatorics.SimpleGraph.PatternCollection
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Pattern Hamilton Cycles in Simple Graph Collections

This module develops pattern Hamilton cycles in indexed collections of simple graphs
`G : ι → SimpleGraph V` on a finite vertex set `V`, building on
`PaperLib.Combinatorics.SimpleGraph.PatternCollection` and Mathlib's
`SimpleGraph.Walk.IsHamiltonianCycle`.

## Main declarations

- `SimpleGraph.IsPatternHamiltonCycle`: cyclic ordering `c : Fin (Fintype.card V) ≃ V` whose
  consecutive steps realize a prescribed color sequence `χ : Fin (Fintype.card V) → ι`, with
  `isPatternHamiltonCycle_def`, `isPatternHamiltonCycle_iff`, and `IsPatternHamiltonCycle.adj`.
- `SimpleGraph.exists_isPatternHamiltonCycle_iff_exists_walk`: for `3 ≤ Fintype.card V`,
  equivalence between pattern Hamilton cycles and Mathlib `Walk.IsHamiltonianCycle` walks in the
  union graph `⨆ j, G j` whose consecutive steps follow `χ`.
- `SimpleGraph.IsPatternHamiltonCycle.of_two_paths`: glues two internally disjoint pattern paths
  between distinct endpoints `z₁` and `z₂` covering all of `V` into a pattern Hamilton cycle.
- Concrete examples on `Fin 3` and `Fin 4`:
  `SimpleGraph.isPatternHamiltonCycle_top_fin_three` and
  `SimpleGraph.not_isPatternHamiltonCycle_fin_four`.

## References

* Candida Bowtell, Patrick Morris, Yanitsa Pehova, Katherine Staden, *Universality for
  transversal Hamilton cycles*, arXiv:2310.04138 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Pattern Hamilton Cycles and Union-Graph Walk Equivalence -/

section PatternHamiltonCycle

variable {V ι : Type*}

/-- A bijection `c : Fin (Fintype.card V) ≃ V` is a pattern Hamilton cycle for `(G, χ)` if
every cyclic step `(c i, c (i + 1))` is an edge of `G (χ i)`.
When `3 ≤ Fintype.card V`, this agrees with Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle`
(see `SimpleGraph.exists_isPatternHamiltonCycle_iff_exists_walk`). -/
def IsPatternHamiltonCycle [Fintype V] (G : ι → SimpleGraph V)
    (χ : Fin (Fintype.card V) → ι) (c : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i : Fin (Fintype.card V),
    have : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    (G (χ i)).Adj (c i) (c (i + 1))

/-- Definitional unfolding of `SimpleGraph.IsPatternHamiltonCycle`. -/
lemma isPatternHamiltonCycle_def [Fintype V] (G : ι → SimpleGraph V)
    (χ : Fin (Fintype.card V) → ι) (c : Fin (Fintype.card V) ≃ V) :
    IsPatternHamiltonCycle G χ c ↔
      ∀ i : Fin (Fintype.card V),
        have : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
        (G (χ i)).Adj (c i) (c (i + 1)) := Iff.rfl

/-- Characterization of `SimpleGraph.IsPatternHamiltonCycle`. -/
lemma isPatternHamiltonCycle_iff [Fintype V] (G : ι → SimpleGraph V)
    (χ : Fin (Fintype.card V) → ι) (c : Fin (Fintype.card V) ≃ V) :
    IsPatternHamiltonCycle G χ c ↔
      ∀ i : Fin (Fintype.card V),
        have : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
        (G (χ i)).Adj (c i) (c (i + 1)) := Iff.rfl

/-- Extract the colored cyclic step adjacency at index `i` from a pattern Hamilton cycle. -/
lemma IsPatternHamiltonCycle.adj [Fintype V] {G : ι → SimpleGraph V}
    {χ : Fin (Fintype.card V) → ι} {c : Fin (Fintype.card V) ≃ V}
    (hc : IsPatternHamiltonCycle G χ c) (i : Fin (Fintype.card V)) :
    have : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    (G (χ i)).Adj (c i) (c (i + 1)) :=
  hc i

private lemma fin_val_add_one_of_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  exact Nat.mod_eq_of_lt hi

private lemma fin_val_add_one_of_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val + 1 = n) :
    (i + 1).val = 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1, hi, Nat.mod_self]

/-- When `3 ≤ Fintype.card V`, the existence of a pattern Hamilton cycle `c` for `(G, χ)` is
equivalent to the existence of a Mathlib `Walk.IsHamiltonianCycle` in `⨆ j, G j` whose `i`-th
step lies in `G (χ i)` for every `i : Fin (Fintype.card V)`. -/
theorem exists_isPatternHamiltonCycle_iff_exists_walk [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) (χ : Fin (Fintype.card V) → ι)
    (hn : 3 ≤ Fintype.card V) :
    (∃ c : Fin (Fintype.card V) ≃ V, IsPatternHamiltonCycle G χ c) ↔
      ∃ (u : V) (w : (⨆ j, G j).Walk u u),
        w.IsHamiltonianCycle ∧
          ∀ i : Fin (Fintype.card V),
            (G (χ i)).Adj (w.getVert i.val) (w.getVert (i.val + 1)) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  have hn2 : 2 ≤ Fintype.card V := by omega
  constructor
  · rintro ⟨c, hc⟩
    have hn_pos : 0 < Fintype.card V := by omega
    let ilast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hlast_adj : (G (χ ilast)).Adj (c ilast) (c ⟨0, hn_pos⟩) := by
      have hstep : (G (χ ilast)).Adj (c ilast) (c (ilast + 1)) := hc ilast
      have hplus : ilast + 1 = ⟨0, hn_pos⟩ := by
        ext
        exact fin_val_add_one_of_eq hn2 (by simp only [ilast]; omega)
      rwa [hplus] at hstep
    let p : Fin (Fintype.card V - 1 + 1) → V := fun i ↦ c ⟨i.val, by omega⟩
    let χ' : Fin (Fintype.card V - 1) → ι := fun i ↦ χ ⟨i.val, by omega⟩
    have hp : IsPatternPath G χ' p := by
      rw [isPatternPath_iff]
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hidx : (⟨i.val, by omega⟩ : Fin (Fintype.card V)) = ⟨j.val, by omega⟩ :=
          c.injective hij
        exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card V) → ℕ) hidx)
      · intro i
        have hi_lt : i.val + 1 < Fintype.card V := by omega
        have hstep : (G (χ ⟨i.val, by omega⟩)).Adj
            (c ⟨i.val, by omega⟩) (c (⟨i.val, by omega⟩ + 1)) := hc ⟨i.val, by omega⟩
        have hplus :
            (⟨i.val, by omega⟩ : Fin (Fintype.card V)) + 1 = ⟨i.val + 1, hi_lt⟩ := by
          ext
          exact fin_val_add_one_of_lt hn2 hi_lt
        simpa only [p, χ', Fin.val_castSucc, Fin.val_succ, hplus] using hstep
    have h0eq : p 0 = c ⟨0, hn_pos⟩ := rfl
    have hlasteq : p (Fin.last (Fintype.card V - 1)) = c ilast := by
      simp only [p, ilast, Fin.val_last]
    let w0 : (⨆ j, G j).Walk (c ⟨0, hn_pos⟩) (c ilast) := hp.toWalk.copy h0eq hlasteq
    let hadj_sup : (⨆ j, G j).Adj (c ilast) (c ⟨0, hn_pos⟩) :=
      SimpleGraph.iSup_adj.mpr ⟨χ ilast, hlast_adj⟩
    let w : (⨆ j, G j).Walk (c ⟨0, hn_pos⟩) (c ⟨0, hn_pos⟩) := w0.concat hadj_sup
    have hw0_len : w0.length = Fintype.card V - 1 := by
      rw [Walk.length_copy, hp.length_toWalk]
    have hw_len : w.length = Fintype.card V := by
      have : w.length = w0.length + 1 := Walk.length_concat _ _
      omega
    have hw_dropLast : w.dropLast.IsPath := by
      have hdl := Walk.dropLast_concat w0 hadj_sup
      change w.dropLast = _ at hdl
      rw [hdl, Walk.isPath_copy, Walk.isPath_copy]
      exact hp.isPath_toWalk
    have hw_cyc : w.IsCycle :=
      Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hw_dropLast, by omega⟩
    have hw_ham : w.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hw_cyc, hw_len⟩
    have hw_getVert : ∀ k : Fin (Fintype.card V), w.getVert k.val = c k := by
      intro k
      have hk : k.val ≤ w0.length := by omega
      have hconcat : w.getVert k.val = w0.getVert k.val := by
        rw [show w = w0.append (Walk.cons _ Walk.nil) from rfl, Walk.getVert_append']
        simp only [hk, ↓reduceIte]
      rw [hconcat]
      have hcopy : w0.getVert k.val = hp.toWalk.getVert k.val :=
        Walk.getVert_copy hp.toWalk k.val h0eq hlasteq
      rw [hcopy]
      exact hp.getVert_toWalk ⟨k.val, by omega⟩
    refine ⟨c ⟨0, hn_pos⟩, w, hw_ham, fun i ↦ ?_⟩
    by_cases hi : i.val + 1 < Fintype.card V
    · rw [hw_getVert i, hw_getVert ⟨i.val + 1, hi⟩]
      have hplus : i + 1 = ⟨i.val + 1, hi⟩ := Fin.ext (fin_val_add_one_of_lt hn2 hi)
      rw [← hplus]
      exact hc i
    · have hi_val : i.val = Fintype.card V - 1 := by omega
      have hi_eq : i = ilast := Fin.ext hi_val
      rw [hw_getVert i]
      have hlen : i.val + 1 = w.length := by omega
      rw [hlen, Walk.getVert_length, hi_eq]
      exact hlast_adj
  · rintro ⟨u, w, hw, hadj⟩
    have hw_len : w.length = Fintype.card V := hw.length_eq
    have hdl_path : w.dropLast.IsPath := hw.isCycle.isPath_dropLast
    have h_inj : Function.Injective (fun i : Fin (Fintype.card V) ↦ w.getVert i.val) := by
      intro i j hij
      have hi_lt : i.val < w.length := by omega
      have hj_lt : j.val < w.length := by omega
      have hdl_len : w.dropLast.length = Fintype.card V - 1 := by
        rw [Walk.length_dropLast, hw_len]
      have hi_le : i.val ≤ w.dropLast.length := by omega
      have hj_le : j.val ≤ w.dropLast.length := by omega
      have hdl_eq : w.dropLast.getVert i.val = w.dropLast.getVert j.val := by
        rw [Walk.getVert_dropLast hi_lt, Walk.getVert_dropLast hj_lt]
        exact hij
      exact Fin.ext (hdl_path.getVert_injOn hi_le hj_le hdl_eq)
    have h_bij : Function.Bijective (fun i : Fin (Fintype.card V) ↦ w.getVert i.val) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h_inj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective _ h_bij, ?_⟩
    intro i
    simp only [Equiv.ofBijective_apply]
    by_cases hi : i.val + 1 < Fintype.card V
    · rw [fin_val_add_one_of_lt hn2 hi]
      exact hadj i
    · have hi_eq : i.val + 1 = Fintype.card V := by omega
      rw [fin_val_add_one_of_eq hn2 hi_eq, Walk.getVert_zero]
      have hstep := hadj i
      have hlen : i.val + 1 = w.length := by omega
      rwa [hlen, Walk.getVert_length] at hstep

private lemma two_paths_equiv_bijective [Fintype V] [DecidableEq V]
    {G : ι → SimpleGraph V} {t : ℕ}
    {χ₁ : Fin t → ι} {χ₂ : Fin (Fintype.card V - t) → ι}
    {p₁ : Fin (t + 1) → V} {p₂ : Fin (Fintype.card V - t + 1) → V}
    {z₁ z₂ : V}
    (ht : 2 ≤ t) (htn : t + 2 ≤ Fintype.card V)
    (hp₁ : IsPatternPath G χ₁ p₁) (hp₂ : IsPatternPath G χ₂ p₂)
    (hp₁0 : p₁ 0 = z₁) (hp₁last : p₁ (Fin.last t) = z₂)
    (hp₂0 : p₂ 0 = z₂) (hp₂last : p₂ (Fin.last (Fintype.card V - t)) = z₁)
    (hdisj : Disjoint (patternPathInternals p₁) (patternPathInternals p₂))
    (hcov : patternPathVerts p₁ ∪ patternPathVerts p₂ = Finset.univ) :
    Function.Bijective (fun i : Fin (Fintype.card V) ↦
      if h : i.val < t then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - t, by omega⟩) := by
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have h0last : (0 : Fin (t + 1)) = Fin.last t :=
      hp₁.injective (hp₁0.trans (heq.trans hp₁last.symm))
    have hval : (0 : ℕ) = t := by
      simpa only [Fin.val_zero, Fin.val_last] using congrArg Fin.val h0last
    omega
  have hp₁_int_ne_z₂ : ∀ i : Fin (t + 1), 0 < i.val → i.val < t → p₁ i ≠ z₂ := by
    intro i _ hit heq
    have hi_eq : i = Fin.last t := hp₁.injective (heq.trans hp₁last.symm)
    have hval : i.val = t := by simpa only [Fin.val_last] using congrArg Fin.val hi_eq
    omega
  have hp₂_int_ne_z₁ :
      ∀ j : Fin (Fintype.card V - t + 1),
        0 < j.val → j.val < Fintype.card V - t → p₂ j ≠ z₁ := by
    intro j _ hjt heq
    have hj_eq : j = Fin.last (Fintype.card V - t) := hp₂.injective (heq.trans hp₂last.symm)
    have hval : j.val = Fintype.card V - t := by
      simpa only [Fin.val_last] using congrArg Fin.val hj_eq
    omega
  let f : Fin (Fintype.card V) → V := fun i ↦
    if h : i.val < t then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - t, by omega⟩
  have hf_lt : ∀ {i : Fin (Fintype.card V)} (hi : i.val < t), f i = p₁ ⟨i.val, by omega⟩ :=
    fun hi ↦ by simp only [f, hi, dite_true]
  have hf_ge : ∀ {i : Fin (Fintype.card V)} (hi : t ≤ i.val),
      f i = p₂ ⟨i.val - t, by omega⟩ :=
    fun hi ↦ by simp only [f, not_lt_of_ge hi, dite_false]
  have hf_cross_false :
      ∀ {i j : Fin (Fintype.card V)} (hi : i.val < t) (hj : t ≤ j.val),
        p₁ ⟨i.val, by omega⟩ = p₂ ⟨j.val - t, by omega⟩ → False := by
    intro i j hi hj hij
    let i₁ : Fin (t + 1) := ⟨i.val, by omega⟩
    let j₂ : Fin (Fintype.card V - t + 1) := ⟨j.val - t, by omega⟩
    have hj₂_lt : j₂.val < Fintype.card V - t := by simp only [j₂]; omega
    by_cases hi0 : i₁.val = 0
    · have hp1 : p₁ i₁ = z₁ := (Fin.ext hi0 : i₁ = 0).symm ▸ hp₁0
      by_cases hj0 : j₂.val = 0
      · have hp2 : p₂ j₂ = z₂ := (Fin.ext hj0 : j₂ = 0).symm ▸ hp₂0
        exact hz_ne (hp1.symm.trans (hij.trans hp2))
      · exact hp₂_int_ne_z₁ j₂ (by omega) hj₂_lt (hij.symm.trans hp1)
    · by_cases hj0 : j₂.val = 0
      · have hp2 : p₂ j₂ = z₂ := (Fin.ext hj0 : j₂ = 0).symm ▸ hp₂0
        exact hp₁_int_ne_z₂ i₁ (by omega) hi (hij.trans hp2)
      · have hmem1 : p₁ i₁ ∈ patternPathInternals p₁ :=
          (mem_patternPathInternals_iff p₁ _).mpr ⟨i₁, ⟨by omega, hi⟩, rfl⟩
        have hmem2 : p₁ i₁ ∈ patternPathInternals p₂ :=
          (mem_patternPathInternals_iff p₂ _).mpr ⟨j₂, ⟨by omega, hj₂_lt⟩, hij.symm⟩
        exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  refine ⟨?_, ?_⟩
  · intro i j hij
    change f i = f j at hij
    by_cases hi : i.val < t <;> by_cases hj : j.val < t
    · rw [hf_lt hi, hf_lt hj] at hij
      have hidx : (⟨i.val, by omega⟩ : Fin (t + 1)) = ⟨j.val, by omega⟩ := hp₁.injective hij
      exact Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) hidx)
    · rw [hf_lt hi, hf_ge (not_lt.mp hj)] at hij
      exact (hf_cross_false hi (not_lt.mp hj) hij).elim
    · rw [hf_ge (not_lt.mp hi), hf_lt hj] at hij
      exact (hf_cross_false hj (not_lt.mp hi) hij.symm).elim
    · rw [hf_ge (not_lt.mp hi), hf_ge (not_lt.mp hj)] at hij
      have hidx :
          (⟨i.val - t, by omega⟩ : Fin (Fintype.card V - t + 1)) = ⟨j.val - t, by omega⟩ :=
        hp₂.injective hij
      have hval : i.val - t = j.val - t :=
        congrArg (Fin.val : Fin (Fintype.card V - t + 1) → ℕ) hidx
      exact Fin.ext (by omega)
  · intro v
    have hv : v ∈ patternPathVerts p₁ ∪ patternPathVerts p₂ := by
      rw [hcov]
      exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases (mem_patternPathVerts_iff p₁ v).mp hv1 with ⟨k, rfl⟩
      by_cases hkt : k.val < t
      · exact ⟨⟨k.val, by omega⟩, hf_lt hkt⟩
      · have hk_eq : k = Fin.last t := Fin.ext (by simp only [Fin.val_last]; omega)
        let idx : Fin (Fintype.card V) := ⟨t, by omega⟩
        refine ⟨idx, ?_⟩
        change f idx = p₁ k
        rw [hf_ge (le_rfl : t ≤ idx.val)]
        have hj0 : (⟨idx.val - t, by omega⟩ : Fin (Fintype.card V - t + 1)) = 0 := by
          ext; simp [idx]
        rw [hj0, hp₂0, hk_eq, hp₁last]
    · rcases (mem_patternPathVerts_iff p₂ v).mp hv2 with ⟨k, rfl⟩
      by_cases hklt : k.val < Fintype.card V - t
      · let idx : Fin (Fintype.card V) := ⟨t + k.val, by omega⟩
        refine ⟨idx, ?_⟩
        change f idx = p₂ k
        rw [hf_ge (Nat.le_add_right t k.val : t ≤ idx.val)]
        congr 1; ext; simp [idx]
      · have hk_eq : k = Fin.last (Fintype.card V - t) :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        let idx : Fin (Fintype.card V) := ⟨0, by omega⟩
        have hlt0 : idx.val < t := by change 0 < t; omega
        refine ⟨idx, ?_⟩
        change f idx = p₂ k
        rw [hf_lt hlt0]
        have hi0 : (⟨idx.val, by omega⟩ : Fin (t + 1)) = 0 := rfl
        rw [hi0, hp₁0, hk_eq, hp₂last]

/-- Close two internally disjoint pattern paths between `z₁` and `z₂` covering all vertices into
a pattern Hamilton cycle. -/
lemma IsPatternHamiltonCycle.of_two_paths [Fintype V] [DecidableEq V]
    {G : ι → SimpleGraph V} {t : ℕ}
    {χ₁ : Fin t → ι} {χ₂ : Fin (Fintype.card V - t) → ι}
    {p₁ : Fin (t + 1) → V} {p₂ : Fin (Fintype.card V - t + 1) → V}
    {z₁ z₂ : V}
    (ht : 2 ≤ t) (htn : t + 2 ≤ Fintype.card V)
    (hp₁ : IsPatternPath G χ₁ p₁) (hp₂ : IsPatternPath G χ₂ p₂)
    (hp₁0 : p₁ 0 = z₁) (hp₁last : p₁ (Fin.last t) = z₂)
    (hp₂0 : p₂ 0 = z₂) (hp₂last : p₂ (Fin.last (Fintype.card V - t)) = z₁)
    (hdisj : Disjoint (patternPathInternals p₁) (patternPathInternals p₂))
    (hcov : patternPathVerts p₁ ∪ patternPathVerts p₂ = Finset.univ) :
    ∃ c : Fin (Fintype.card V) ≃ V,
      IsPatternHamiltonCycle G
        (Fin.append χ₁ χ₂ ∘ finCongr (Nat.add_sub_of_le (by omega : t ≤ Fintype.card V)).symm)
        c := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  have hn2 : 2 ≤ Fintype.card V := by omega
  have htn_le : t ≤ Fintype.card V := by omega
  let f : Fin (Fintype.card V) → V := fun i ↦
    if h : i.val < t then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - t, by omega⟩
  have hf_lt : ∀ {i : Fin (Fintype.card V)} (hi : i.val < t), f i = p₁ ⟨i.val, by omega⟩ :=
    fun hi ↦ by simp only [f, hi, dite_true]
  have hf_ge : ∀ {i : Fin (Fintype.card V)} (hi : t ≤ i.val),
      f i = p₂ ⟨i.val - t, by omega⟩ :=
    fun hi ↦ by simp only [f, not_lt_of_ge hi, dite_false]
  have hf_bij : Function.Bijective f :=
    two_paths_equiv_bijective ht htn hp₁ hp₂ hp₁0 hp₁last hp₂0 hp₂last hdisj hcov
  refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
  intro i
  simp only [Equiv.ofBijective_apply, Function.comp_apply]
  have hcongr_val : (finCongr (Nat.add_sub_of_le htn_le).symm i).val = i.val := rfl
  by_cases hi : i.val < t
  · have hcast :
        finCongr (Nat.add_sub_of_le htn_le).symm i =
          Fin.castAdd (Fintype.card V - t) ⟨i.val, hi⟩ :=
      Fin.ext hcongr_val
    rw [hcast, Fin.append_left, hf_lt hi]
    have hplus_val : (i + 1).val = i.val + 1 := fin_val_add_one_of_lt hn2 (by omega)
    by_cases hi1 : i.val + 1 < t
    · rw [hf_lt (by omega : (i + 1).val < t)]
      have hidx : (⟨(i + 1).val, by omega⟩ : Fin (t + 1)) = (⟨i.val, hi⟩ : Fin t).succ :=
        Fin.ext hplus_val
      rw [hidx]
      exact hp₁.adj ⟨i.val, hi⟩
    · have hit : i.val + 1 = t := by omega
      rw [hf_ge (by omega : t ≤ (i + 1).val)]
      have hidx2 :
          (⟨(i + 1).val - t, by omega⟩ : Fin (Fintype.card V - t + 1)) = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      rw [hidx2, hp₂0, ← hp₁last]
      have hlast : Fin.last t = (⟨i.val, hi⟩ : Fin t).succ := Fin.ext (by simp [hit])
      rw [hlast]
      exact hp₁.adj ⟨i.val, hi⟩
  · have hjlt : i.val - t < Fintype.card V - t := by omega
    have hnat :
        finCongr (Nat.add_sub_of_le htn_le).symm i = Fin.natAdd t ⟨i.val - t, hjlt⟩ := by
      ext
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hnat, Fin.append_right, hf_ge (not_lt.mp hi)]
    by_cases hi1 : i.val + 1 < Fintype.card V
    · have hplus_val : (i + 1).val = i.val + 1 := fin_val_add_one_of_lt hn2 hi1
      rw [hf_ge (by omega : t ≤ (i + 1).val)]
      have hidx :
          (⟨(i + 1).val - t, by omega⟩ : Fin (Fintype.card V - t + 1)) =
            (⟨i.val - t, hjlt⟩ : Fin (Fintype.card V - t)).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hidx]
      exact hp₂.adj ⟨i.val - t, hjlt⟩
    · have hin : i.val + 1 = Fintype.card V := by omega
      have hplus_val : (i + 1).val = 0 := fin_val_add_one_of_eq hn2 hin
      rw [hf_lt (by omega : (i + 1).val < t)]
      have hidx0 : (⟨(i + 1).val, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext hplus_val
      rw [hidx0, hp₁0, ← hp₂last]
      have hlast :
          Fin.last (Fintype.card V - t) =
            (⟨i.val - t, hjlt⟩ : Fin (Fintype.card V - t)).succ :=
        Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)
      rw [hlast]
      exact hp₂.adj ⟨i.val - t, hjlt⟩

end PatternHamiltonCycle

/-! ### Concrete Examples -/

section Examples

/-- The identity permutation on `Fin 3` is a pattern Hamilton cycle in the complete graph
collection on `Fin 3`. -/
theorem isPatternHamiltonCycle_top_fin_three :
    IsPatternHamiltonCycle completeFinThreeCollection
      (finCongr (Fintype.card_fin 3)) (finCongr (Fintype.card_fin 3)) := by
  intro i
  have : NeZero (Fintype.card (Fin 3)) := ⟨by decide⟩
  rw [completeFinThreeCollection_apply]
  have hne : finCongr (Fintype.card_fin 3) i ≠
      finCongr (Fintype.card_fin 3) (i + (1 : Fin (Fintype.card (Fin 3)))) := by
    intro heq
    have hidx := (finCongr (Fintype.card_fin 3)).injective heq
    have hval := congrArg Fin.val hidx
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    by_cases hi : i.val + 1 < Fintype.card (Fin 3)
    · rw [fin_val_add_one_of_lt (by omega) hi] at hval
      omega
    · have hi_eq : i.val + 1 = Fintype.card (Fin 3) := by omega
      rw [fin_val_add_one_of_eq (by omega) hi_eq] at hval
      omega
  exact (top_adj _ _).mpr hne

/-- On `Fin 4`, a graph collection where color `0` is empty admits no pattern Hamilton cycle
using color `0`. -/
theorem not_isPatternHamiltonCycle_fin_four (c : Fin (Fintype.card (Fin 4)) ≃ Fin 4) :
    ¬ IsPatternHamiltonCycle
      (fun i : Fin 4 ↦ if i = 0 then (⊥ : SimpleGraph (Fin 4)) else ⊤)
      (finCongr (Fintype.card_fin 4)) c := by
  intro hc
  let i0 : Fin (Fintype.card (Fin 4)) := ⟨0, by decide⟩
  have h0 := hc i0
  have hi0 : finCongr (Fintype.card_fin 4) i0 = (0 : Fin 4) := rfl
  simp only [hi0, ↓reduceIte, bot_adj] at h0

end Examples

end SimpleGraph

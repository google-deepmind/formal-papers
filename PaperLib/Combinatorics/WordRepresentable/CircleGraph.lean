module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Combinatorics.WordRepresentable.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import PaperLib.Combinatorics.WordRepresentable.Uniformization
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Circle Graphs and 2-Uniform Word Representations

Equivalence between finite circle graphs (`SimpleGraph.IsCircleGraph`, defined on top of the
canonical chord-placement carrier `SimpleGraph.IsCircleChordGraph` from
`PaperLib.Combinatorics.StructuralDecomposition.StringGraph`) and $2$-word-representable
graphs, together with an occurrence-position characterization of alternation in $2$-uniform words
and two structural obstructions to $2$-word-representability: the triangular prism
$K_2 \mathbin{\square} K_3$ and an asteroidal triple contained in the neighborhood of a single
vertex. All results hold under standard Lean axioms.

## Main declarations

- **Occurrence-position API for $2$-uniform words**: `List.IsKUniform.exists_two_indices`,
  `List.alternatesIn_iff_indices_interleave`.
- **Circle graphs and equivalence with $2$-word-representability**: `SimpleGraph.IsCircleGraph`,
  `SimpleGraph.isCircleGraph_def`, `SimpleGraph.isCircleGraph_iff`,
  `SimpleGraph.isCircleChordGraph_iff_isKWordRepresentable_two`,
  `SimpleGraph.isCircleGraph_iff_isKWordRepresentable_two`, `SimpleGraph.Iso.isCircleGraph_iff`,
  `SimpleGraph.IsCircleGraph.of_embedding`.
- **Obstructions to $2$-word-representability**:
  `SimpleGraph.not_isKWordRepresentable_two_triangularPrism`,
  `SimpleGraph.not_isCircleGraph_triangularPrism`,
  `SimpleGraph.not_isKWordRepresentable_two_of_asteroidal_neighbor`,
  `SimpleGraph.not_isCircleGraph_of_asteroidal_neighbor`.
- **Concrete circle graphs**: `SimpleGraph.isCircleGraph_top`,
  `SimpleGraph.isCircleGraph_top_fin_three`, `SimpleGraph.isCircleGraph_cycleGraph_four`.

## References

* Sergey Kitaev, Artem Pyatkin, *On the representation number of chessboard graphs*,
  arXiv:2609.22311 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-! ### 1. Occurrence-Position API for 2-Uniform Words -/

private lemma filter_eq_map_of_indices {V : Type*} :
    ∀ (w : List V) (p : V → Bool) (idxs : List ℕ)
      (_hsorted : idxs.IsChain (· < ·))
      (hbound : ∀ i ∈ idxs, i < w.length)
      (_hp : ∀ (i : ℕ) (hi : i < w.length), p w[i] = true ↔ i ∈ idxs),
      w.filter p = idxs.attach.map (fun ⟨i, hi⟩ ↦ w[i]'(hbound i hi))
  | [], p, idxs, _, hbound, _ => by
    cases idxs with
    | nil => simp
    | cons i _ =>
      have h := hbound i (by simp)
      simp at h
  | x :: t, p, idxs, hsorted, hbound, hp => by
    cases hpx : p x with
    | true =>
      have h0 : 0 ∈ idxs := (hp 0 (by simp)).mp (by simpa using hpx)
      cases idxs with
      | nil => simp at h0
      | cons j js =>
        have hpw := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hsorted)
        have hj0 : j = 0 := by
          rcases List.mem_cons.mp h0 with rfl | hmem
          · rfl
          · have hlt : j < 0 := hpw.1 0 hmem
            omega
        subst hj0
        have hpos : ∀ k ∈ js, 0 < k := hpw.1
        have hjs_sorted : js.IsChain (· < ·) := List.isChain_iff_pairwise.mpr hpw.2
        let js' : List ℕ := js.map (· - 1)
        have hjs'_sorted : js'.IsChain (· < ·) := by
          rw [List.isChain_iff_pairwise] at hjs_sorted ⊢
          rw [List.pairwise_map]
          refine hjs_sorted.imp_of_mem fun {a b} ha hb hab ↦ ?_
          have ha0 := hpos a ha
          have hb0 := hpos b hb
          omega
        have hjs'_bound : ∀ k ∈ js', k < t.length := by
          intro k hk
          rcases List.mem_map.mp hk with ⟨m, hm, rfl⟩
          have hm0 := hpos m hm
          have hmb := hbound m (List.mem_cons_of_mem 0 hm)
          simp only [List.length_cons] at hmb
          omega
        have hjs'_hp : ∀ (i : ℕ) (hi : i < t.length), p t[i] = true ↔ i ∈ js' := by
          intro i hi
          have hi' : i + 1 < (x :: t).length := by simp; omega
          have h1 : p (x :: t)[i + 1] = true ↔ i + 1 ∈ (0 :: js) := hp (i + 1) hi'
          simp only [List.getElem_cons_succ, List.mem_cons, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, false_or] at h1
          rw [h1]
          constructor
          · intro hmem
            exact List.mem_map.mpr ⟨i + 1, hmem, by omega⟩
          · intro hmem
            rcases List.mem_map.mp hmem with ⟨m, hm, hm_eq⟩
            have hm0 := hpos m hm
            have : m = i + 1 := by omega
            rwa [← this]
        have ih := filter_eq_map_of_indices t p js' hjs'_sorted hjs'_bound hjs'_hp
        rw [List.filter_cons_of_pos hpx, ih]
        simp only [List.attach_cons, List.map_cons, List.getElem_cons_zero, List.map_map,
          Function.comp_def, js']
        congr 1
        refine List.ext_getElem ?_ ?_
        · simp
        · intro n hn1 hn2
          have hn : n < js.length := by simpa using hn1
          have hmem : js[n]'hn ∈ js := List.getElem_mem hn
          have hposn := hpos (js[n]'hn) hmem
          have hsub : (js[n]'hn) - 1 + 1 = js[n]'hn := by omega
          have hlen : (js[n]'hn) - 1 + 1 < (x :: t).length := by
            have := hbound _ (List.mem_cons_of_mem 0 hmem)
            omega
          simp only [List.getElem_map, List.getElem_attach]
          rw [← List.getElem_cons_succ (a := x) (as := t) (h := hlen)]
          congr 1
    | false =>
      have h0 : 0 ∉ idxs := by
        intro hmem
        have := (hp 0 (by simp)).mpr hmem
        simp [hpx] at this
      have hpos : ∀ k ∈ idxs, 0 < k := by
        intro k hk
        by_contra hle
        have hk0 : k = 0 := by omega
        exact h0 (hk0 ▸ hk)
      let idxs' : List ℕ := idxs.map (· - 1)
      have hsorted' : idxs'.IsChain (· < ·) := by
        rw [List.isChain_iff_pairwise] at hsorted ⊢
        rw [List.pairwise_map]
        refine hsorted.imp_of_mem fun {a b} ha hb hab ↦ ?_
        have ha0 := hpos a ha
        have hb0 := hpos b hb
        omega
      have hbound' : ∀ k ∈ idxs', k < t.length := by
        intro k hk
        rcases List.mem_map.mp hk with ⟨m, hm, rfl⟩
        have hm0 := hpos m hm
        have hmb := hbound m hm
        simp only [List.length_cons] at hmb
        omega
      have hp' : ∀ (i : ℕ) (hi : i < t.length), p t[i] = true ↔ i ∈ idxs' := by
        intro i hi
        have hi' : i + 1 < (x :: t).length := by simp; omega
        have h1 : p (x :: t)[i + 1] = true ↔ i + 1 ∈ idxs := hp (i + 1) hi'
        simp only [List.getElem_cons_succ] at h1
        rw [h1]
        constructor
        · intro hmem
          exact List.mem_map.mpr ⟨i + 1, hmem, by omega⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨m, hm, hm_eq⟩
          have hm0 := hpos m hm
          have : m = i + 1 := by omega
          rwa [← this]
      have ih := filter_eq_map_of_indices t p idxs' hsorted' hbound' hp'
      rw [List.filter_cons_of_neg (by simp [hpx]), ih]
      refine List.ext_getElem ?_ ?_
      · simp [idxs']
      · intro n hn1 hn2
        have hn : n < idxs.length := by simpa [idxs'] using hn1
        have hmem : idxs[n]'hn ∈ idxs := List.getElem_mem hn
        have hposn := hpos (idxs[n]'hn) hmem
        have hsub : (idxs[n]'hn) - 1 + 1 = idxs[n]'hn := by omega
        have hlen : (idxs[n]'hn) - 1 + 1 < (x :: t).length := by
          have := hbound _ hmem
          omega
        simp only [List.getElem_map, List.getElem_attach, idxs']
        rw [← List.getElem_cons_succ (a := x) (as := t) (h := hlen)]
        congr 1

private lemma filter_eq_four {V : Type*} (w : List V) (p : V → Bool)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < w.length)
    (hp : ∀ (i : ℕ) (hi : i < w.length),
      p w[i] = true ↔ i = a ∨ i = b ∨ i = c ∨ i = d) :
    w.filter p = [w[a]'(by omega), w[b]'(by omega), w[c]'(by omega), w[d]'hd] := by
  have hsorted : [a, b, c, d].IsChain (· < ·) := by simp [hab, hbc, hcd]
  have hbound : ∀ i ∈ [a, b, c, d], i < w.length := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have hp' : ∀ (i : ℕ) (hi : i < w.length), p w[i] = true ↔ i ∈ [a, b, c, d] := by
    intro i hi
    simpa [List.mem_cons] using hp i hi
  have h := filter_eq_map_of_indices w p [a, b, c, d] hsorted hbound hp'
  simpa using h

/-- In a `2`-uniform word `w`, every symbol `v` occurs at two unique strictly ordered indices
`i₁ < i₂ < w.length`. -/
theorem IsKUniform.exists_two_indices {V : Type*} {w : List V} (hw : w.IsKUniform 2) (v : V) :
    ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ < w.length ∧
      ∀ (i : ℕ) (hi : i < w.length), w[i] = v ↔ i = i₁ ∨ i = i₂ := by
  rw [List.isKUniform_def] at hw
  obtain ⟨f, hf⟩ := hw v
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have hlt_or : (f 0 : ℕ) < (f 1 : ℕ) ∨ (f 1 : ℕ) < (f 0 : ℕ) :=
    lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases hlt_or with hlt | hlt
  · refine ⟨(f 0).val, (f 1).val, hlt, (f 1).isLt, fun i hi ↦ ?_⟩
    have hfi : w[i] = v ↔ ⟨i, hi⟩ ∈ Set.range f := by simpa using hf ⟨i, hi⟩
    rw [hfi]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · left; exact congrArg Fin.val hj.symm
      · right; exact congrArg Fin.val hj.symm
    · rintro (rfl | rfl)
      · exact ⟨0, Fin.ext rfl⟩
      · exact ⟨1, Fin.ext rfl⟩
  · refine ⟨(f 1).val, (f 0).val, hlt, (f 0).isLt, fun i hi ↦ ?_⟩
    have hfi : w[i] = v ↔ ⟨i, hi⟩ ∈ Set.range f := by simpa using hf ⟨i, hi⟩
    rw [hfi]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · right; exact congrArg Fin.val hj.symm
      · left; exact congrArg Fin.val hj.symm
    · rintro (rfl | rfl)
      · exact ⟨1, Fin.ext rfl⟩
      · exact ⟨0, Fin.ext rfl⟩

/-- Two distinct symbols `u ≠ v` each occurring exactly twice in `w` at indices `u₁ < u₂` and
`v₁ < v₂` alternate in `w` if and only if their index intervals strictly interleave. -/
theorem alternatesIn_iff_indices_interleave {V : Type*} {w : List V} {u v : V} (huv : u ≠ v)
    {u₁ u₂ v₁ v₂ : ℕ} (hu₁₂ : u₁ < u₂) (hu₂ : u₂ < w.length)
    (hu : ∀ (i : ℕ) (hi : i < w.length), w[i] = u ↔ i = u₁ ∨ i = u₂)
    (hv₁₂ : v₁ < v₂) (hv₂ : v₂ < w.length)
    (hv : ∀ (i : ℕ) (hi : i < w.length), w[i] = v ↔ i = v₁ ∨ i = v₂) :
    w.AlternatesIn u v ↔
      (u₁ < v₁ ∧ v₁ < u₂ ∧ u₂ < v₂) ∨ (v₁ < u₁ ∧ u₁ < v₂ ∧ v₂ < u₂) := by
  classical
  have hu₁ : u₁ < w.length := by omega
  have hv₁ : v₁ < w.length := by omega
  have hwu₁ : w[u₁] = u := (hu u₁ hu₁).mpr (Or.inl rfl)
  have hwu₂ : w[u₂] = u := (hu u₂ hu₂).mpr (Or.inr rfl)
  have hwv₁ : w[v₁] = v := (hv v₁ hv₁).mpr (Or.inl rfl)
  have hwv₂ : w[v₂] = v := (hv v₂ hv₂).mpr (Or.inr rfl)
  have hne11 : u₁ ≠ v₁ := fun h ↦ huv (by rw [← hwu₁, ← hwv₁]; congr 1)
  have hne12 : u₁ ≠ v₂ := fun h ↦ huv (by rw [← hwu₁, ← hwv₂]; congr 1)
  have hne21 : u₂ ≠ v₁ := fun h ↦ huv (by rw [← hwu₂, ← hwv₁]; congr 1)
  have hne22 : u₂ ≠ v₂ := fun h ↦ huv (by rw [← hwu₂, ← hwv₂]; congr 1)
  let p : V → Bool := fun x ↦ decide (x = u ∨ x = v)
  have hp_mem : ∀ (i : ℕ) (hi : i < w.length),
      p w[i] = true ↔ i = u₁ ∨ i = u₂ ∨ i = v₁ ∨ i = v₂ := by
    intro i hi
    simp only [p, decide_eq_true_eq, hu i hi, hv i hi]
    tauto
  rw [List.alternatesIn_iff_filter]
  rcases lt_or_gt_of_ne hne11 with h1 | h1
  · rcases lt_or_gt_of_ne hne21 with h2 | h2
    · have hf := filter_eq_four w p hu₁₂ h2 hv₁₂ hv₂ hp_mem
      simp only [p] at hf
      rw [hf, hwu₁, hwu₂, hwv₁, hwv₂]
      simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff,
        List.isChain_cons_cons, ne_eq, not_true_eq_false, false_and, and_false, false_iff]
      omega
    · rcases lt_or_gt_of_ne hne22 with h3 | h3
      · have hf := filter_eq_four w p h1 h2 h3 hv₂ (fun i hi ↦ by
          rw [hp_mem i hi]; tauto)
        simp only [p] at hf
        rw [hf, hwu₁, hwv₁, hwu₂, hwv₂]
        simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff,
          List.isChain_cons_cons, ne_eq, huv, not_false_eq_true, huv.symm,
          List.isChain_singleton, and_self, true_iff]
        exact Or.inl ⟨h1, h2, h3⟩
      · have hf := filter_eq_four w p h1 hv₁₂ h3 hu₂ (fun i hi ↦ by
          rw [hp_mem i hi]; tauto)
        simp only [p] at hf
        rw [hf, hwu₁, hwv₁, hwv₂, hwu₂]
        simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff,
          List.isChain_cons_cons, ne_eq, not_true_eq_false, false_and, and_false, false_iff]
        omega
  · rcases lt_or_gt_of_ne hne12 with h2 | h2
    · rcases lt_or_gt_of_ne hne22 with h3 | h3
      · have hf := filter_eq_four w p h1 hu₁₂ h3 hv₂ (fun i hi ↦ by
          rw [hp_mem i hi]; tauto)
        simp only [p] at hf
        rw [hf, hwv₁, hwu₁, hwu₂, hwv₂]
        simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff,
          List.isChain_cons_cons, ne_eq, not_true_eq_false, false_and, and_false, false_iff]
        omega
      · have hf := filter_eq_four w p h1 h2 h3 hu₂ (fun i hi ↦ by
          rw [hp_mem i hi]; tauto)
        simp only [p] at hf
        rw [hf, hwv₁, hwu₁, hwv₂, hwu₂]
        simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff,
          List.isChain_cons_cons, ne_eq, huv.symm, not_false_eq_true, huv,
          List.isChain_singleton, and_self, true_iff]
        exact Or.inr ⟨h1, h2, h3⟩
    · have hf := filter_eq_four w p hv₁₂ h2 hu₁₂ hu₂ (fun i hi ↦ by
        rw [hp_mem i hi]; tauto)
      simp only [p] at hf
      rw [hf, hwv₁, hwv₂, hwu₁, hwu₂]
      simp only [List.length_cons, List.length_nil, Nat.reduceLeDiff,
        List.isChain_cons_cons, ne_eq, not_true_eq_false, false_and, and_false, false_iff]
      omega

end List

namespace SimpleGraph

/-! ### 2. Circle Graphs and Equivalence with 2-Word-Representability -/

/-- A simple graph `G` on `V` is a (finite) circle graph if `V` is finite and `G` admits a
circle-chord placement (`SimpleGraph.IsCircleChordGraph`). -/
def IsCircleGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Finite V ∧ G.IsCircleChordGraph

/-- Definitional unfolding lemma for `SimpleGraph.IsCircleGraph`. -/
theorem isCircleGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsCircleGraph = (Finite V ∧ G.IsCircleChordGraph) := by
  rw [IsCircleGraph]

/-- Characterization of `SimpleGraph.IsCircleGraph`. -/
theorem isCircleGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsCircleGraph ↔ Finite V ∧ G.IsCircleChordGraph := by
  rw [IsCircleGraph]

/-- A finite simple graph is a circle-chord graph if and only if it is
`2`-word-representable. -/
theorem isCircleChordGraph_iff_isKWordRepresentable_two {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.IsCircleChordGraph ↔ G.IsKWordRepresentable 2 := by
  constructor
  · intro hC
    rw [isCircleChordGraph_iff] at hC
    obtain ⟨l, r, hlt, hinj, hadj⟩ := hC
    classical
    have : Fintype V := Fintype.ofFinite V
    let val : V ⊕ V → ℝ := Sum.elim l r
    let rel : V ⊕ V → V ⊕ V → Prop := fun a b ↦ val a ≤ val b
    have : Std.Total rel := ⟨fun a b ↦ le_total (val a) (val b)⟩
    have : IsTrans (V ⊕ V) rel := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    have : Std.Antisymm rel := ⟨fun a b h1 h2 ↦ hinj (le_antisymm h1 h2)⟩
    let L : List (V ⊕ V) := (Finset.univ : Finset (V ⊕ V)).sort rel
    have hL_nodup : L.Nodup := Finset.univ.sort_nodup rel
    have hL_mem : ∀ p : V ⊕ V, p ∈ L := fun p ↦ (Finset.mem_sort rel).mpr (Finset.mem_univ p)
    have hL_sorted : L.Pairwise rel := Finset.pairwise_sort Finset.univ rel
    have hL_lt_iff : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j ↔ val L[i] < val L[j] := by
      intro i j hi hj
      constructor
      · intro hij
        have hle : val L[i] ≤ val L[j] := (List.pairwise_iff_getElem.mp hL_sorted) i j hi hj hij
        have hne : L[i] ≠ L[j] := fun h ↦ by
          have := (List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
          simp only [Fin.mk.injEq] at this
          omega
        exact lt_of_le_of_ne hle (fun h ↦ hne (hinj h))
      · intro hlt'
        by_contra hge
        have hji : j ≤ i := by omega
        rcases eq_or_lt_of_le hji with rfl | hlt''
        · exact lt_irrefl _ hlt'
        · have hle : val L[j] ≤ val L[i] :=
            (List.pairwise_iff_getElem.mp hL_sorted) j i hj hi hlt''
          linarith
    let proj : V ⊕ V → V := Sum.elim id id
    let w : List V := L.map proj
    have hw_len : w.length = L.length := List.length_map proj
    have hidx : ∀ v : V, ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length),
        i₁ < i₂ ∧ L[i₁]'hi₁ = Sum.inl v ∧ L[i₂]'hi₂ = Sum.inr v ∧
        ∀ (i : ℕ) (hi : i < w.length), w[i] = v ↔ i = i₁ ∨ i = i₂ := by
      intro v
      obtain ⟨i₁, hi₁, hLi₁⟩ := List.getElem_of_mem (hL_mem (Sum.inl v))
      obtain ⟨i₂, hi₂, hLi₂⟩ := List.getElem_of_mem (hL_mem (Sum.inr v))
      have h12 : i₁ < i₂ := by
        rw [hL_lt_iff i₁ i₂ hi₁ hi₂, hLi₁, hLi₂]
        exact hlt v
      refine ⟨i₁, i₂, hi₁, hi₂, h12, hLi₁, hLi₂, fun i hi ↦ ?_⟩
      have hiL : i < L.length := by omega
      have hwi : w[i] = proj (L[i]'hiL) := List.getElem_map proj
      rw [hwi]
      constructor
      · intro hproj
        cases hLi : L[i]'hiL with
        | inl u =>
          left
          have huv : u = v := by simpa [proj, hLi] using hproj
          subst huv
          have heq : L[i]'hiL = L[i₁]'hi₁ := hLi.trans hLi₁.symm
          have := (List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, hiL⟩) (a₂ := ⟨i₁, hi₁⟩) heq
          simpa using this
        | inr u =>
          right
          have huv : u = v := by simpa [proj, hLi] using hproj
          subst huv
          have heq : L[i]'hiL = L[i₂]'hi₂ := hLi.trans hLi₂.symm
          have := (List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, hiL⟩) (a₂ := ⟨i₂, hi₂⟩) heq
          simpa using this
      · rintro (rfl | rfl)
        · simp [proj, hLi₁]
        · simp [proj, hLi₂]
    rw [isKWordRepresentable_iff]
    refine ⟨by omega, w, ?_, ?_⟩
    · rw [List.isKUniform_def]
      intro v
      obtain ⟨i₁, i₂, hi₁L, hi₂L, h12, _, _, hiff⟩ := hidx v
      have hi₁w : i₁ < w.length := by omega
      have hi₂w : i₂ < w.length := by omega
      let f : Fin 2 ↪ Fin w.length :=
        ⟨fun j ↦ if j = 0 then ⟨i₁, hi₁w⟩ else ⟨i₂, hi₂w⟩, by
          intro a b hab
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · exact ha.trans hb.symm
          · exfalso
            simp only [ha, hb, ↓reduceIte] at hab
            have hval := congrArg Fin.val hab
            dsimp at hval
            omega
          · exfalso
            simp only [ha, hb, ↓reduceIte] at hab
            have hval := congrArg Fin.val hab
            dsimp at hval
            omega
          · ext
            have ha1 : a.val < 2 := a.isLt
            have hb1 : b.val < 2 := b.isLt
            have ha0 : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
            have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
            omega⟩
      have hf0 : (f 0).val = i₁ := rfl
      have hf1 : (f 1).val = i₂ := rfl
      refine ⟨f, fun i ↦ ?_⟩
      change w[i.val]'i.isLt = v ↔ i ∈ Set.range f
      rw [hiff i.val i.isLt]
      constructor
      · rintro (h | h)
        · exact ⟨0, Fin.ext (hf0.trans h.symm)⟩
        · exact ⟨1, Fin.ext (hf1.trans h.symm)⟩
      · rintro ⟨j, hj⟩
        fin_cases j
        · left
          exact (congrArg Fin.val hj).symm.trans hf0
        · right
          exact (congrArg Fin.val hj).symm.trans hf1
    · rw [wordRepresents_iff]
      refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
      · obtain ⟨i₁, _, hi₁L, _, _, _, _, hiff⟩ := hidx v
        have hwi₁ : w[i₁]'(by omega) = v := (hiff i₁ (by omega)).mpr (Or.inl rfl)
        exact hwi₁ ▸ List.getElem_mem _
      · obtain ⟨u₁, u₂, hu₁L, hu₂L, hu12, hLu₁, hLu₂, huiff⟩ := hidx u
        obtain ⟨v₁, v₂, hv₁L, hv₂L, hv12, hLv₁, hLv₂, hviff⟩ := hidx v
        rw [List.alternatesIn_iff_indices_interleave huv hu12 (by omega) huiff
          hv12 (by omega) hviff]
        rw [hadj u v huv, chordsAlternate_iff]
        have h1 : u₁ < v₁ ↔ l u < l v := by
          rw [hL_lt_iff u₁ v₁ hu₁L hv₁L, hLu₁, hLv₁]; rfl
        have h2 : v₁ < u₂ ↔ l v < r u := by
          rw [hL_lt_iff v₁ u₂ hv₁L hu₂L, hLv₁, hLu₂]; rfl
        have h3 : u₂ < v₂ ↔ r u < r v := by
          rw [hL_lt_iff u₂ v₂ hu₂L hv₂L, hLu₂, hLv₂]; rfl
        have h4 : v₁ < u₁ ↔ l v < l u := by
          rw [hL_lt_iff v₁ u₁ hv₁L hu₁L, hLv₁, hLu₁]; rfl
        have h5 : u₁ < v₂ ↔ l u < r v := by
          rw [hL_lt_iff u₁ v₂ hu₁L hv₂L, hLu₁, hLv₂]; rfl
        have h6 : v₂ < u₂ ↔ r v < r u := by
          rw [hL_lt_iff v₂ u₂ hv₂L hu₂L, hLv₂, hLu₂]; rfl
        rw [h1, h2, h3, h4, h5, h6]
  · intro h2
    rw [isKWordRepresentable_iff] at h2
    obtain ⟨_, w, hw, hrep⟩ := h2
    rw [wordRepresents_iff] at hrep
    choose p₁ p₂ hp₁₂ hp₂ hpiff using hw.exists_two_indices
    rw [isCircleChordGraph_iff]
    refine ⟨fun v ↦ (p₁ v : ℝ), fun v ↦ (p₂ v : ℝ), ?_, ?_, ?_⟩
    · intro v
      exact Nat.cast_lt.mpr (hp₁₂ v)
    · rintro (u | u) (v | v) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · have hpeq : p₁ u = p₁ v := Nat.cast_injective h
        have hu : w[p₁ u]'(lt_trans (hp₁₂ u) (hp₂ u)) = u :=
          (hpiff u (p₁ u) (lt_trans (hp₁₂ u) (hp₂ u))).mpr (Or.inl rfl)
        have hv : w[p₁ v]'(lt_trans (hp₁₂ v) (hp₂ v)) = v :=
          (hpiff v (p₁ v) (lt_trans (hp₁₂ v) (hp₂ v))).mpr (Or.inl rfl)
        exact congrArg Sum.inl (by rw [← hu, ← hv]; congr 1)
      · have hpeq : p₁ u = p₂ v := Nat.cast_injective h
        have hu : w[p₁ u]'(lt_trans (hp₁₂ u) (hp₂ u)) = u :=
          (hpiff u (p₁ u) (lt_trans (hp₁₂ u) (hp₂ u))).mpr (Or.inl rfl)
        have hv : w[p₂ v]'(hp₂ v) = v := (hpiff v (p₂ v) (hp₂ v)).mpr (Or.inr rfl)
        have huv : u = v := by rw [← hu, ← hv]; congr 1
        subst huv
        exact absurd hpeq (ne_of_lt (hp₁₂ u))
      · have hpeq : p₂ u = p₁ v := Nat.cast_injective h
        have hu : w[p₂ u]'(hp₂ u) = u := (hpiff u (p₂ u) (hp₂ u)).mpr (Or.inr rfl)
        have hv : w[p₁ v]'(lt_trans (hp₁₂ v) (hp₂ v)) = v :=
          (hpiff v (p₁ v) (lt_trans (hp₁₂ v) (hp₂ v))).mpr (Or.inl rfl)
        have huv : u = v := by rw [← hu, ← hv]; congr 1
        subst huv
        exact absurd hpeq (ne_of_gt (hp₁₂ u))
      · have hpeq : p₂ u = p₂ v := Nat.cast_injective h
        have hu : w[p₂ u]'(hp₂ u) = u := (hpiff u (p₂ u) (hp₂ u)).mpr (Or.inr rfl)
        have hv : w[p₂ v]'(hp₂ v) = v := (hpiff v (p₂ v) (hp₂ v)).mpr (Or.inr rfl)
        exact congrArg Sum.inr (by rw [← hu, ← hv]; congr 1)
    · intro u v huv
      rw [hrep.2 u v huv]
      rw [List.alternatesIn_iff_indices_interleave huv (hp₁₂ u) (hp₂ u) (hpiff u)
        (hp₁₂ v) (hp₂ v) (hpiff v)]
      simp only [chordsAlternate_iff, Nat.cast_lt]

/-- A simple graph is a circle graph if and only if it is `2`-word-representable. -/
theorem isCircleGraph_iff_isKWordRepresentable_two {V : Type*} (G : SimpleGraph V) :
    G.IsCircleGraph ↔ G.IsKWordRepresentable 2 :=
  ⟨fun ⟨_, hC⟩ ↦ (isCircleChordGraph_iff_isKWordRepresentable_two G).mp hC,
   fun h2 ↦ have := h2.finite; ⟨this, (isCircleChordGraph_iff_isKWordRepresentable_two G).mpr h2⟩⟩

/-- Being a circle graph is invariant under graph isomorphism. -/
theorem Iso.isCircleGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsCircleGraph ↔ H.IsCircleGraph := by
  rw [SimpleGraph.isCircleGraph_iff, SimpleGraph.isCircleGraph_iff,
    e.toEquiv.finite_iff, e.isCircleChordGraph_iff]

/-- Every induced subgraph of a circle graph is a circle graph. -/
theorem IsCircleGraph.of_embedding {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : G.IsCircleGraph) : H.IsCircleGraph := by
  rw [SimpleGraph.isCircleGraph_iff] at hG ⊢
  obtain ⟨_, l, r, hpl⟩ := hG
  exact ⟨Finite.of_injective f f.injective, l ∘ f, r ∘ f, hpl.map_comap f strictMono_id⟩

/-! ### 3. Rotation Normal Form for 2-Uniform Representations -/

private lemma exists_two_uniform_indices_with_zero {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsKWordRepresentable 2) (v₀ : V) :
    ∃ (p₁ p₂ : V → ℕ),
      p₁ v₀ = 0 ∧
      (∀ x, p₁ x < p₂ x) ∧
      (∀ x y, x ≠ y →
        p₁ x ≠ p₁ y ∧ p₁ x ≠ p₂ y ∧ p₂ x ≠ p₁ y ∧ p₂ x ≠ p₂ y) ∧
      (∀ x y, x ≠ y →
        (G.Adj x y ↔
          (p₁ x < p₁ y ∧ p₁ y < p₂ x ∧ p₂ x < p₂ y) ∨
          (p₁ y < p₁ x ∧ p₁ x < p₂ y ∧ p₂ y < p₂ x))) := by
  rw [isKWordRepresentable_iff] at h2
  obtain ⟨_, w, hw, hrep⟩ := h2
  obtain ⟨i₁, i₂, hi₁₂, hi₂, hiiff⟩ := hw.exists_two_indices v₀
  have hi₁ : i₁ < w.length := lt_trans hi₁₂ hi₂
  let w' : List V := w.rotate i₁
  have hw' : w'.IsKUniform 2 := (List.isKUniform_rotate_iff 2 i₁ w).mpr hw
  have hrep' : G.WordRepresents w' := (G.wordRepresents_rotate_iff_of_isKUniform hw i₁).mpr hrep
  rw [wordRepresents_iff] at hrep'
  have hw'_len : w'.length = w.length := List.length_rotate w i₁
  have hpos_len : 0 < w'.length := by omega
  have hw'0 : w'[0]'hpos_len = v₀ := by
    have hget := List.getElem_rotate (l := w) (n := i₁) (k := 0) (by omega)
    rw [hget]
    have hmod : (0 + i₁) % w.length = i₁ := by
      rw [zero_add, Nat.mod_eq_of_lt hi₁]
    simp only [hmod]
    exact (hiiff i₁ hi₁).mpr (Or.inl rfl)
  choose p₁ p₂ hp₁₂ hp₂ hpiff using hw'.exists_two_indices
  have hp₁v₀ : p₁ v₀ = 0 := by
    have h0 := (hpiff v₀ 0 hpos_len).mp hw'0
    rcases h0 with h | h
    · exact h.symm
    · have := hp₁₂ v₀
      omega
  refine ⟨p₁, p₂, hp₁v₀, hp₁₂, ?_, ?_⟩
  · intro x y hxy
    have hx₁ : p₁ x < w'.length := lt_trans (hp₁₂ x) (hp₂ x)
    have hy₁ : p₁ y < w'.length := lt_trans (hp₁₂ y) (hp₂ y)
    have hwx₁ : w'[p₁ x] = x := (hpiff x (p₁ x) hx₁).mpr (Or.inl rfl)
    have hwx₂ : w'[p₂ x]'(hp₂ x) = x := (hpiff x (p₂ x) (hp₂ x)).mpr (Or.inr rfl)
    have hwy₁ : w'[p₁ y] = y := (hpiff y (p₁ y) hy₁).mpr (Or.inl rfl)
    have hwy₂ : w'[p₂ y]'(hp₂ y) = y := (hpiff y (p₂ y) (hp₂ y)).mpr (Or.inr rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hxy (by rw [← hwx₁, ← hwy₁]; congr 1)
    · intro h; exact hxy (by rw [← hwx₁, ← hwy₂]; congr 1)
    · intro h; exact hxy (by rw [← hwx₂, ← hwy₁]; congr 1)
    · intro h; exact hxy (by rw [← hwx₂, ← hwy₂]; congr 1)
  · intro x y hxy
    rw [hrep'.2 x y hxy]
    exact List.alternatesIn_iff_indices_interleave hxy (hp₁₂ x) (hp₂ x) (hpiff x)
      (hp₁₂ y) (hp₂ y) (hpiff y)

/-! ### 4. Obstruction 1: The Triangular Prism -/

private lemma prism_nat_false
    {a1₁ a1₂ a2₁ a2₂ a3₁ a3₂ b1₁ b1₂ b2₁ b2₂ b3₁ b3₂ : ℕ}
    (h0 : a1₁ = 0)
    (_ha1 : a1₁ < a1₂) (_ha2 : a2₁ < a2₂) (_ha3 : a3₁ < a3₂)
    (_hb1 : b1₁ < b1₂) (_hb2 : b2₁ < b2₂) (_hb3 : b3₁ < b3₂)
    (hord : a2₁ < a3₁)
    (ha12 : (a1₁ < a2₁ ∧ a2₁ < a1₂ ∧ a1₂ < a2₂) ∨ (a2₁ < a1₁ ∧ a1₁ < a2₂ ∧ a2₂ < a1₂))
    (ha23 : (a2₁ < a3₁ ∧ a3₁ < a2₂ ∧ a2₂ < a3₂) ∨ (a3₁ < a2₁ ∧ a2₁ < a3₂ ∧ a3₂ < a2₂))
    (ha13 : (a1₁ < a3₁ ∧ a3₁ < a1₂ ∧ a1₂ < a3₂) ∨ (a3₁ < a1₁ ∧ a1₁ < a3₂ ∧ a3₂ < a1₂))
    (hb12 : (b1₁ < b2₁ ∧ b2₁ < b1₂ ∧ b1₂ < b2₂) ∨ (b2₁ < b1₁ ∧ b1₁ < b2₂ ∧ b2₂ < b1₂))
    (hb23 : (b2₁ < b3₁ ∧ b3₁ < b2₂ ∧ b2₂ < b3₂) ∨ (b3₁ < b2₁ ∧ b2₁ < b3₂ ∧ b3₂ < b2₂))
    (hb13 : (b1₁ < b3₁ ∧ b3₁ < b1₂ ∧ b1₂ < b3₂) ∨ (b3₁ < b1₁ ∧ b1₁ < b3₂ ∧ b3₂ < b1₂))
    (hc11 : (b1₁ < a1₁ ∧ a1₁ < b1₂ ∧ b1₂ < a1₂) ∨ (a1₁ < b1₁ ∧ b1₁ < a1₂ ∧ a1₂ < b1₂))
    (hc22 : (b2₁ < a2₁ ∧ a2₁ < b2₂ ∧ b2₂ < a2₂) ∨ (a2₁ < b2₁ ∧ b2₁ < a2₂ ∧ a2₂ < b2₂))
    (hc33 : (b3₁ < a3₁ ∧ a3₁ < b3₂ ∧ b3₂ < a3₂) ∨ (a3₁ < b3₁ ∧ b3₁ < a3₂ ∧ a3₂ < b3₂))
    (hnc12 : ¬ ((b1₁ < a2₁ ∧ a2₁ < b1₂ ∧ b1₂ < a2₂) ∨ (a2₁ < b1₁ ∧ b1₁ < a2₂ ∧ a2₂ < b1₂)))
    (hnc13 : ¬ ((b1₁ < a3₁ ∧ a3₁ < b1₂ ∧ b1₂ < a3₂) ∨ (a3₁ < b1₁ ∧ b1₁ < a3₂ ∧ a3₂ < b1₂)))
    (hnc21 : ¬ ((b2₁ < a1₁ ∧ a1₁ < b2₂ ∧ b2₂ < a1₂) ∨ (a1₁ < b2₁ ∧ b2₁ < a1₂ ∧ a1₂ < b2₂)))
    (hnc23 : ¬ ((b2₁ < a3₁ ∧ a3₁ < b2₂ ∧ b2₂ < a3₂) ∨ (a3₁ < b2₁ ∧ b2₁ < a3₂ ∧ a3₂ < b2₂)))
    (hnc31 : ¬ ((b3₁ < a1₁ ∧ a1₁ < b3₂ ∧ b3₂ < a1₂) ∨ (a1₁ < b3₁ ∧ b3₁ < a1₂ ∧ a1₂ < b3₂)))
    (hnc32 : ¬ ((b3₁ < a2₁ ∧ a2₁ < b3₂ ∧ b3₂ < a2₂) ∨ (a2₁ < b3₁ ∧ b3₁ < a2₂ ∧ a2₂ < b3₂)))
    (hd12 : b1₁ ≠ a2₁ ∧ b1₁ ≠ a2₂ ∧ b1₂ ≠ a2₁ ∧ b1₂ ≠ a2₂)
    (hd13 : b1₁ ≠ a3₁ ∧ b1₁ ≠ a3₂ ∧ b1₂ ≠ a3₁ ∧ b1₂ ≠ a3₂)
    (hd21 : b2₁ ≠ a1₁ ∧ b2₁ ≠ a1₂ ∧ b2₂ ≠ a1₁ ∧ b2₂ ≠ a1₂)
    (hd23 : b2₁ ≠ a3₁ ∧ b2₁ ≠ a3₂ ∧ b2₂ ≠ a3₁ ∧ b2₂ ≠ a3₂)
    (hd31 : b3₁ ≠ a1₁ ∧ b3₁ ≠ a1₂ ∧ b3₂ ≠ a1₁ ∧ b3₂ ≠ a1₂)
    (hd32 : b3₁ ≠ a2₁ ∧ b3₁ ≠ a2₂ ∧ b3₂ ≠ a2₁ ∧ b3₂ ≠ a2₂) : False := by
  have ha12' : a1₁ < a2₁ ∧ a2₁ < a1₂ ∧ a1₂ < a2₂ :=
    ha12.resolve_right fun h ↦ Nat.not_lt_zero _ (h0 ▸ h.1)
  have ha13' : a1₁ < a3₁ ∧ a3₁ < a1₂ ∧ a1₂ < a3₂ :=
    ha13.resolve_right fun h ↦ Nat.not_lt_zero _ (h0 ▸ h.1)
  have ha23' : a2₁ < a3₁ ∧ a3₁ < a2₂ ∧ a2₂ < a3₂ :=
    ha23.resolve_right fun h ↦ lt_asymm hord h.1
  have ha_ord : a1₁ < a2₁ ∧ a2₁ < a3₁ ∧ a3₁ < a1₂ ∧ a1₂ < a2₂ ∧ a2₂ < a3₂ :=
    ⟨ha12'.1, hord, ha13'.2.1, ha12'.2.2, ha23'.2.2⟩
  have hc11' : a1₁ < b1₁ ∧ b1₁ < a1₂ ∧ a1₂ < b1₂ :=
    hc11.resolve_left fun h ↦ Nat.not_lt_zero _ (h0 ▸ h.1)
  have hb1_cases :
      (a1₁ < b1₁ ∧ b1₁ < a2₁ ∧ a3₂ < b1₂) ∨
      (a3₁ < b1₁ ∧ b1₁ < a1₂ ∧ a1₂ < b1₂ ∧ b1₂ < a2₂) := by
    rcases lt_or_gt_of_ne hd12.1 with hlt | hgt
    · left
      have h2 : a3₂ < b1₂ := by
        rcases lt_or_gt_of_ne hd13.2.2.2 with h | h
        · exact False.elim (hnc13 (Or.inl
            ⟨lt_trans hlt ha_ord.2.1, lt_trans ha_ord.2.2.1 hc11'.2.2, h⟩))
        · exact h
      exact ⟨hc11'.1, hlt, h2⟩
    · right
      have h1 : b1₂ < a2₂ := by
        rcases lt_or_gt_of_ne hd12.2.2.2 with h | h
        · exact h
        · exact False.elim (hnc12 (Or.inr
            ⟨hgt, lt_trans hc11'.2.1 ha_ord.2.2.2.1, h⟩))
      have h2 : a3₁ < b1₁ := by
        rcases lt_or_gt_of_ne hd13.1 with h | h
        · exact False.elim (hnc13 (Or.inl
            ⟨h, lt_trans ha_ord.2.2.1 hc11'.2.2, lt_trans h1 ha_ord.2.2.2.2⟩))
        · exact h
      exact ⟨h2, hc11'.2.1, hc11'.2.2, h1⟩
  have hb2_cases :
      (a1₁ < b2₁ ∧ b2₁ < a2₁ ∧ a2₁ < b2₂ ∧ b2₂ < a3₁) ∨
      (a1₂ < b2₁ ∧ b2₁ < a2₂ ∧ a2₂ < b2₂ ∧ b2₂ < a3₂) := by
    rcases hc22 with hc | hc
    · left
      have h0' : a1₁ < b2₁ := by rw [h0]; exact Nat.pos_of_ne_zero (h0 ▸ hd21.1)
      have h1 : b2₂ < a1₂ := by
        rcases lt_or_gt_of_ne hd21.2.2.2 with h | h
        · exact h
        · exact False.elim (hnc21 (Or.inr
            ⟨h0', lt_trans hc.1 (lt_trans ha_ord.2.1 ha_ord.2.2.1), h⟩))
      have h2 : b2₂ < a3₁ := by
        rcases lt_or_gt_of_ne hd23.2.2.1 with h | h
        · exact h
        · exact False.elim (hnc23 (Or.inl
            ⟨lt_trans hc.1 ha_ord.2.1, h,
              lt_trans h1 (lt_trans ha_ord.2.2.2.1 ha_ord.2.2.2.2)⟩))
      exact ⟨h0', hc.1, hc.2.1, h2⟩
    · right
      have h1 : a1₂ < b2₁ := by
        rcases lt_or_gt_of_ne hd21.2.1 with h | h
        · exact False.elim (hnc21 (Or.inr
            ⟨lt_trans ha_ord.1 hc.1, h, lt_trans ha_ord.2.2.2.1 hc.2.2⟩))
        · exact h
      have h2 : b2₂ < a3₂ := by
        rcases lt_or_gt_of_ne hd23.2.2.2 with h | h
        · exact h
        · exact False.elim (hnc23 (Or.inr
            ⟨lt_trans ha_ord.2.2.1 h1, lt_trans hc.2.1 ha_ord.2.2.2.2, h⟩))
      exact ⟨h1, hc.2.1, hc.2.2, h2⟩
  have hb3_cases :
      (a2₁ < b3₁ ∧ b3₁ < a3₁ ∧ a3₁ < b3₂ ∧ b3₂ < a1₂) ∨
      (a2₂ < b3₁ ∧ b3₁ < a3₂ ∧ a3₂ < b3₂) := by
    rcases hc33 with hc | hc
    · left
      have h0' : a1₁ < b3₁ := by rw [h0]; exact Nat.pos_of_ne_zero (h0 ▸ hd31.1)
      have h1 : b3₂ < a1₂ := by
        rcases lt_or_gt_of_ne hd31.2.2.2 with h | h
        · exact h
        · exact False.elim (hnc31 (Or.inr ⟨h0', lt_trans hc.1 ha_ord.2.2.1, h⟩))
      have h2 : a2₁ < b3₁ := by
        rcases lt_or_gt_of_ne hd32.1 with h | h
        · exact False.elim (hnc32 (Or.inl
            ⟨h, lt_trans ha_ord.2.1 hc.2.1, lt_trans h1 ha_ord.2.2.2.1⟩))
        · exact h
      exact ⟨h2, hc.1, hc.2.1, h1⟩
    · right
      have h1 : a2₂ < b3₁ := by
        rcases lt_or_gt_of_ne hd32.2.1 with h | h
        · exact False.elim (hnc32 (Or.inr
            ⟨lt_trans ha_ord.2.1 hc.1, h, lt_trans ha_ord.2.2.2.2 hc.2.2⟩))
        · exact h
      exact ⟨h1, hc.2.1, hc.2.2⟩
  clear h0 _ha1 _ha2 _ha3 _hb1 _hb2 _hb3 hord ha12 ha23 ha13 ha12' ha13' ha23'
    hc11 hc11' hc22 hc33 hnc12 hnc13 hnc21 hnc23 hnc31 hnc32
    hd12 hd13 hd21 hd23 hd31 hd32
  rcases hb1_cases with h1 | h1 <;>
    rcases hb2_cases with h2 | h2 <;>
    rcases hb3_cases with h3 | h3 <;>
    omega

private lemma prism_impossible_of_ordered
    {p₁ p₂ : Fin 2 × Fin 3 → ℕ}
    (hp₁₂ : ∀ x, p₁ x < p₂ x)
    (hdisj : ∀ x y, x ≠ y → p₁ x ≠ p₁ y ∧ p₁ x ≠ p₂ y ∧ p₂ x ≠ p₁ y ∧ p₂ x ≠ p₂ y)
    (hadj : ∀ x y, x ≠ y →
      (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).Adj x y ↔
        (p₁ x < p₁ y ∧ p₁ y < p₂ x ∧ p₂ x < p₂ y) ∨
        (p₁ y < p₁ x ∧ p₁ x < p₂ y ∧ p₂ y < p₂ x)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h0 : p₁ (0, i) = 0)
    (hord : p₁ (0, j) < p₁ (0, k)) : False := by
  have ha12 : ((0 : Fin 2), i) ≠ (0, j) := fun h ↦ hij (congrArg Prod.snd h)
  have ha23 : ((0 : Fin 2), j) ≠ (0, k) := fun h ↦ hjk (congrArg Prod.snd h)
  have ha13 : ((0 : Fin 2), i) ≠ (0, k) := fun h ↦ hik (congrArg Prod.snd h)
  have hb12 : ((1 : Fin 2), i) ≠ (1, j) := fun h ↦ hij (congrArg Prod.snd h)
  have hb23 : ((1 : Fin 2), j) ≠ (1, k) := fun h ↦ hjk (congrArg Prod.snd h)
  have hb13 : ((1 : Fin 2), i) ≠ (1, k) := fun h ↦ hik (congrArg Prod.snd h)
  have hab11 : ((1 : Fin 2), i) ≠ (0, i) := by simp
  have hab12 : ((1 : Fin 2), i) ≠ (0, j) := by simp
  have hab13 : ((1 : Fin 2), i) ≠ (0, k) := by simp
  have hab21 : ((1 : Fin 2), j) ≠ (0, i) := by simp
  have hab22 : ((1 : Fin 2), j) ≠ (0, j) := by simp
  have hab23 : ((1 : Fin 2), j) ≠ (0, k) := by simp
  have hab31 : ((1 : Fin 2), k) ≠ (0, i) := by simp
  have hab32 : ((1 : Fin 2), k) ≠ (0, j) := by simp
  have hab33 : ((1 : Fin 2), k) ≠ (0, k) := by simp
  have h10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
  exact prism_nat_false h0 (hp₁₂ _) (hp₁₂ _) (hp₁₂ _) (hp₁₂ _) (hp₁₂ _) (hp₁₂ _) hord
    ((hadj _ _ ha12).mp (boxProd_adj.mpr (Or.inr ⟨hij, rfl⟩)))
    ((hadj _ _ ha23).mp (boxProd_adj.mpr (Or.inr ⟨hjk, rfl⟩)))
    ((hadj _ _ ha13).mp (boxProd_adj.mpr (Or.inr ⟨hik, rfl⟩)))
    ((hadj _ _ hb12).mp (boxProd_adj.mpr (Or.inr ⟨hij, rfl⟩)))
    ((hadj _ _ hb23).mp (boxProd_adj.mpr (Or.inr ⟨hjk, rfl⟩)))
    ((hadj _ _ hb13).mp (boxProd_adj.mpr (Or.inr ⟨hik, rfl⟩)))
    ((hadj _ _ hab11).mp (boxProd_adj.mpr (Or.inl ⟨h10, rfl⟩)))
    ((hadj _ _ hab22).mp (boxProd_adj.mpr (Or.inl ⟨h10, rfl⟩)))
    ((hadj _ _ hab33).mp (boxProd_adj.mpr (Or.inl ⟨h10, rfl⟩)))
    ((hadj _ _ hab12).not.mp (by simp [boxProd_adj, hij]))
    ((hadj _ _ hab13).not.mp (by simp [boxProd_adj, hik]))
    ((hadj _ _ hab21).not.mp (by simp [boxProd_adj, hij.symm]))
    ((hadj _ _ hab23).not.mp (by simp [boxProd_adj, hjk]))
    ((hadj _ _ hab31).not.mp (by simp [boxProd_adj, hik.symm]))
    ((hadj _ _ hab32).not.mp (by simp [boxProd_adj, hjk.symm]))
    (hdisj _ _ hab12) (hdisj _ _ hab13) (hdisj _ _ hab21)
    (hdisj _ _ hab23) (hdisj _ _ hab31) (hdisj _ _ hab32)

/-- The triangular prism `K₂ □ K₃` is not `2`-word-representable. -/
theorem not_isKWordRepresentable_two_triangularPrism :
    ¬ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsKWordRepresentable 2 := by
  intro h2
  obtain ⟨p₁, p₂, h0, hp₁₂, hdisj, hadj⟩ := exists_two_uniform_indices_with_zero h2 (0, 0)
  have hne : p₁ (0, 1) ≠ p₁ (0, 2) := (hdisj (0, 1) (0, 2) (by decide)).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact prism_impossible_of_ordered hp₁₂ hdisj hadj
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h0 hlt
  · exact prism_impossible_of_ordered hp₁₂ hdisj hadj
      (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) h0 hgt

/-- The triangular prism `K₂ □ K₃` is not a circle graph. -/
theorem not_isCircleGraph_triangularPrism :
    ¬ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsCircleGraph := by
  rw [isCircleGraph_iff_isKWordRepresentable_two]
  exact not_isKWordRepresentable_two_triangularPrism

/-! ### 5. Obstruction 2: Asteroidal Triple in a Neighborhood -/

private lemma between_iff_of_adj {V : Type*} {G : SimpleGraph V}
    {p₁ p₂ : V → ℕ}
    (hp₁₂ : ∀ x, p₁ x < p₂ x)
    (hdisj : ∀ x y, x ≠ y → p₁ x ≠ p₁ y ∧ p₁ x ≠ p₂ y ∧ p₂ x ≠ p₁ y ∧ p₂ x ≠ p₂ y)
    (hadj : ∀ x y, x ≠ y →
      (G.Adj x y ↔
        (p₁ x < p₁ y ∧ p₁ y < p₂ x ∧ p₂ x < p₂ y) ∨
        (p₁ y < p₁ x ∧ p₁ x < p₂ y ∧ p₂ y < p₂ x)))
    {m u u' : V} (hum : u ≠ m) (hnum : ¬ G.Adj u m)
    (hu'm : u' ≠ m) (hnu'm : ¬ G.Adj u' m) (huu' : G.Adj u u') :
    (p₁ m < p₁ u ∧ p₂ u < p₂ m) ↔ (p₁ m < p₁ u' ∧ p₂ u' < p₂ m) := by
  have hne : u ≠ u' := huu'.ne
  have hcross := (hadj u u' hne).mp huu'
  have hnc_u := (hadj u m hum).not.mp hnum
  have hnc_u' := (hadj u' m hu'm).not.mp hnu'm
  have := hp₁₂ m; have := hp₁₂ u; have := hp₁₂ u'
  have := hdisj u m hum
  have := hdisj u' m hu'm
  have := hdisj u u' hne
  constructor <;> intro h <;> omega

private lemma between_iff_of_walk {V : Type*} {G : SimpleGraph V}
    {p₁ p₂ : V → ℕ}
    (hp₁₂ : ∀ x, p₁ x < p₂ x)
    (hdisj : ∀ x y, x ≠ y → p₁ x ≠ p₁ y ∧ p₁ x ≠ p₂ y ∧ p₂ x ≠ p₁ y ∧ p₂ x ≠ p₂ y)
    (hadj : ∀ x y, x ≠ y →
      (G.Adj x y ↔
        (p₁ x < p₁ y ∧ p₁ y < p₂ x ∧ p₂ x < p₂ y) ∨
        (p₁ y < p₁ x ∧ p₁ x < p₂ y ∧ p₂ y < p₂ x)))
    {m x y : V} (p : G.Walk x y)
    (hp : ∀ u ∈ p.support, u ≠ m ∧ ¬ G.Adj u m) :
    (p₁ m < p₁ x ∧ p₂ x < p₂ m) ↔ (p₁ m < p₁ y ∧ p₂ y < p₂ m) := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c hab p' ih =>
    have ha := hp a (by simp)
    have hb := hp b (by simp [SimpleGraph.Walk.start_mem_support])
    have hp' : ∀ u ∈ p'.support, u ≠ m ∧ ¬ G.Adj u m := fun u hu ↦
      hp u (List.mem_cons_of_mem a hu)
    exact (between_iff_of_adj hp₁₂ hdisj hadj ha.1 ha.2 hb.1 hb.2 hab).trans (ih hp')

private lemma asteroidal_ordered_false {V : Type*} {G : SimpleGraph V}
    {p₁ p₂ : V → ℕ}
    (hp₁₂ : ∀ x, p₁ x < p₂ x)
    (hdisj : ∀ x y, x ≠ y → p₁ x ≠ p₁ y ∧ p₁ x ≠ p₂ y ∧ p₂ x ≠ p₁ y ∧ p₂ x ≠ p₂ y)
    (hadj : ∀ x y, x ≠ y →
      (G.Adj x y ↔
        (p₁ x < p₁ y ∧ p₁ y < p₂ x ∧ p₂ x < p₂ y) ∨
        (p₁ y < p₁ x ∧ p₁ x < p₂ y ∧ p₂ y < p₂ x)))
    {v x y z : V} (hv0 : p₁ v = 0)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hn_xy : ¬ G.Adj x y) (hn_yz : ¬ G.Adj y z)
    (hord1 : p₁ x < p₁ y) (hord2 : p₁ y < p₁ z)
    (p_xz : G.Walk x z) (hp_xz : ∀ u ∈ p_xz.support, u ≠ y ∧ ¬ G.Adj u y) : False := by
  have hvx_c := (hadj v x hvx.ne).mp hvx
  have hvy_c := (hadj v y hvy.ne).mp hvy
  have hvz_c := (hadj v z hvz.ne).mp hvz
  have hnc_xy := (hadj x y hxy).not.mp hn_xy
  have hnc_yz := (hadj y z hyz).not.mp hn_yz
  have := hdisj v x hvx.ne
  have := hdisj v y hvy.ne
  have := hdisj v z hvz.ne
  have := hdisj x y hxy
  have := hdisj y z hyz
  have hinv := between_iff_of_walk hp₁₂ hdisj hadj p_xz hp_xz
  have hnot_bx : ¬ (p₁ y < p₁ x ∧ p₂ x < p₂ y) := by omega
  have hbz : p₁ y < p₁ z ∧ p₂ z < p₂ y := by omega
  exact hnot_bx (hinv.mpr hbz)

/-- A graph containing an asteroidal triple `(a, b, c)` in the neighborhood of a common vertex `v`
is not `2`-word-representable. -/
theorem not_isKWordRepresentable_two_of_asteroidal_neighbor
    {V : Type*} {G : SimpleGraph V} {v a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hn_ab : ¬ G.Adj a b) (hn_bc : ¬ G.Adj b c) (hn_ca : ¬ G.Adj c a)
    (p_ab : G.Walk a b) (hp_ab : ∀ u ∈ p_ab.support, u ≠ c ∧ ¬ G.Adj u c)
    (p_bc : G.Walk b c) (hp_bc : ∀ u ∈ p_bc.support, u ≠ a ∧ ¬ G.Adj u a)
    (p_ca : G.Walk c a) (hp_ca : ∀ u ∈ p_ca.support, u ≠ b ∧ ¬ G.Adj u b) :
    ¬ G.IsKWordRepresentable 2 := by
  intro h2
  obtain ⟨p₁, p₂, hv0, hp₁₂, hdisj, hadj⟩ := exists_two_uniform_indices_with_zero h2 v
  have hne_ab : p₁ a ≠ p₁ b := (hdisj a b hab).1
  have hne_bc : p₁ b ≠ p₁ c := (hdisj b c hbc).1
  have hne_ca : p₁ c ≠ p₁ a := (hdisj c a hca).1
  have hn_ba : ¬ G.Adj b a := fun h ↦ hn_ab h.symm
  have hn_cb : ¬ G.Adj c b := fun h ↦ hn_bc h.symm
  have hn_ac : ¬ G.Adj a c := fun h ↦ hn_ca h.symm
  have hp_ac : ∀ u ∈ p_ca.reverse.support, u ≠ b ∧ ¬ G.Adj u b := by
    intro u hu
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
    exact hp_ca u hu
  have hp_ba : ∀ u ∈ p_ab.reverse.support, u ≠ c ∧ ¬ G.Adj u c := by
    intro u hu
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
    exact hp_ab u hu
  have hp_cb : ∀ u ∈ p_bc.reverse.support, u ≠ a ∧ ¬ G.Adj u a := by
    intro u hu
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
    exact hp_bc u hu
  rcases lt_or_gt_of_ne hne_ab with h_ab | h_ba
  · rcases lt_or_gt_of_ne hne_bc with h_bc | h_cb
    · exact asteroidal_ordered_false hp₁₂ hdisj hadj hv0 hva hvb hvc hab hbc
        hn_ab hn_bc h_ab h_bc p_ca.reverse hp_ac
    · rcases lt_or_gt_of_ne hne_ca with h_ca | h_ac
      · exact asteroidal_ordered_false hp₁₂ hdisj hadj hv0 hvc hva hvb hca hab
          hn_ca hn_ab h_ca h_ab p_bc.reverse hp_cb
      · exact asteroidal_ordered_false hp₁₂ hdisj hadj hv0 hva hvc hvb hca.symm hbc.symm
          hn_ac hn_cb h_ac h_cb p_ab hp_ab
  · rcases lt_or_gt_of_ne hne_bc with h_bc | h_cb
    · rcases lt_or_gt_of_ne hne_ca with h_ca | h_ac
      · exact asteroidal_ordered_false hp₁₂ hdisj hadj hv0 hvb hvc hva hbc hca
          hn_bc hn_ca h_bc h_ca p_ab.reverse hp_ba
      · exact asteroidal_ordered_false hp₁₂ hdisj hadj hv0 hvb hva hvc hab.symm hca.symm
          hn_ba hn_ac h_ba h_ac p_bc hp_bc
    · exact asteroidal_ordered_false hp₁₂ hdisj hadj hv0 hvc hvb hva hbc.symm hab.symm
        hn_cb hn_ba h_cb h_ba p_ca hp_ca

/-- A graph containing an asteroidal triple `(a, b, c)` in the neighborhood of a common vertex `v`
is not a circle graph. -/
theorem not_isCircleGraph_of_asteroidal_neighbor
    {V : Type*} {G : SimpleGraph V} {v a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hn_ab : ¬ G.Adj a b) (hn_bc : ¬ G.Adj b c) (hn_ca : ¬ G.Adj c a)
    (p_ab : G.Walk a b) (hp_ab : ∀ u ∈ p_ab.support, u ≠ c ∧ ¬ G.Adj u c)
    (p_bc : G.Walk b c) (hp_bc : ∀ u ∈ p_bc.support, u ≠ a ∧ ¬ G.Adj u a)
    (p_ca : G.Walk c a) (hp_ca : ∀ u ∈ p_ca.support, u ≠ b ∧ ¬ G.Adj u b) :
    ¬ G.IsCircleGraph := by
  rw [isCircleGraph_iff_isKWordRepresentable_two]
  exact not_isKWordRepresentable_two_of_asteroidal_neighbor hab hbc hca hva hvb hvc
    hn_ab hn_bc hn_ca p_ab hp_ab p_bc hp_bc p_ca hp_ca

/-! ### 6. Concrete Circle Graphs -/

/-- Every finite complete graph is a circle graph. -/
theorem isCircleGraph_top {V : Type*} [Finite V] : (⊤ : SimpleGraph V).IsCircleGraph := by
  rw [isCircleGraph_iff_isKWordRepresentable_two]
  exact (isPermKRepresentable_top_one.isKWordRepresentable).mono (by decide)

/-- The complete graph `K₃` is a circle graph. -/
theorem isCircleGraph_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsCircleGraph :=
  ⟨inferInstance, isCircleChordGraph_completeGraph_fin3⟩

/-- The `4`-cycle `C₄` is a circle graph, witnessed by the `2`-uniform word
`[0, 3, 1, 0, 2, 1, 3, 2]`. -/
theorem isCircleGraph_cycleGraph_four : (cycleGraph 4).IsCircleGraph := by
  rw [isCircleGraph_iff_isKWordRepresentable_two, isKWordRepresentable_iff]
  refine ⟨by decide, ([0, 3, 1, 0, 2, 1, 3, 2] : List (Fin 4)), ?_, ?_⟩
  · rw [List.isKUniform_iff_count]
    decide
  · rw [wordRepresents_iff]
    refine ⟨by decide, fun a b hab ↦ ?_⟩
    revert a b hab
    decide

end SimpleGraph

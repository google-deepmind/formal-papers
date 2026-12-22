module

public import PaperLib.Combinatorics.SimpleGraph.TwoK2Coloring.C5Base

/-!
# Wheel-Decomposition Structural Lemmas and Four-Colorability Criteria

This module develops the neighborhood decomposition around a hub `u ∈ c5U f` of a maximal
induced `5`-wheel in a `(2K_2, K_4)`-free graph, proves the lexicographic hub-selection and
maximality anticompleteness lemmas, and establishes `4`-colorability when `c5F = ∅` and all
`c5T f i` are nonempty, or when `c5F f j = ∅` for `j ∉ {0, 1}` and `c5F f 0`, `c5T f 2`,
`c5T f 3` are nonempty.

## Main declarations

- `PaperLib.SimpleGraph.IsMaxWheelC5`, `PaperLib.SimpleGraph.exists_max_wheelC5`
- `PaperLib.SimpleGraph.c5F_nadj_c5A_of_max`, `PaperLib.SimpleGraph.c5T_nadj_c5A_of_max`
- `PaperLib.SimpleGraph.exists_lex_max_u`
- `PaperLib.SimpleGraph.wheelFive_colorable_of_c5F_empty_c5T_nonempty`
- `PaperLib.SimpleGraph.wheelFive_colorable_of_c5F_zero_c5T_two_three`

## References

- S. Gaspers and S. Huang, *$(2P_2, K_4)$-free graphs are $4$-colorable*, *SIAM Journal on
  Discrete Mathematics* **33**(2) (2019), 1095–1120, doi:10.1137/18M1170667.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WheelFiveBase

variable {V : Type*}

/-! ### Wheel-5 Partition and Forced Relations -/

/-- Vertices in `c5A f i` that are adjacent to the hub `u`. -/
@[expose] def c5AN {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (u : V) (i : Fin 5) : Set V :=
  {x | x ∈ c5A f i ∧ G.Adj u x}

/-- Vertices in `c5A f i` that are non-adjacent to the hub `u`. -/
@[expose] def c5AM {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (u : V) (i : Fin 5) : Set V :=
  {x | x ∈ c5A f i ∧ ¬ G.Adj u x}

/-- Vertices in `c5Z f` that are adjacent to the hub `u`. -/
@[expose] def c5ZN {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (u : V) : Set V :=
  {x | x ∈ c5Z f ∧ G.Adj u x}

/-- Vertices in `c5Z f` that are non-adjacent to the hub `u`. -/
@[expose] def c5ZM {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (u : V) : Set V :=
  {x | x ∈ c5Z f ∧ ¬ G.Adj u x}

/-- Universal hubs of `f` other than `u`. -/
@[expose] def c5UM {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (u : V) : Set V :=
  {x | x ∈ c5U f ∧ x ≠ u}

lemma f_mem_c5AN {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) {u : V} (hu : u ∈ c5U f)
    (i : Fin 5) : f i ∈ c5AN f u i :=
  ⟨⟨f.map_rel_iff.mpr (by fin_cases i <;> decide),
    f.map_rel_iff.mpr (by fin_cases i <;> decide),
    G.loopless.irrefl _,
    f_nadj f (by fin_cases i <;> decide),
    f_nadj f (by fin_cases i <;> decide)⟩, hu i⟩

lemma u_nadj_c5T {G : SimpleGraph V} (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G)
    {u x : V} (hu : u ∈ c5U f) {i : Fin 5} (hx : x ∈ c5T f i) : ¬ G.Adj u x := fun hux ↦
  not_K4 hK4 hux (hu (i + 2)) (hu (i - 2)) hx.2.1 hx.2.2.1 (f_adj_two_three f i)

lemma u_nadj_c5F {G : SimpleGraph V} (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G)
    {u x : V} (hu : u ∈ c5U f) {i : Fin 5} (hx : x ∈ c5F f i) : ¬ G.Adj u x := fun hux ↦
  not_K4 hK4 hux (hu (i + 1)) (hu (i + 2))
    (hx.2 (i + 1) (by fin_cases i <;> decide)) (hx.2 (i + 2) (by fin_cases i <;> decide))
    (f.map_rel_iff.mpr (by fin_cases i <;> decide))

lemma c5AN_adj_succ {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {u x y : V} {i : Fin 5}
    (hx : x ∈ c5AN f u i) (hy : y ∈ c5AN f u (i + 1)) : G.Adj x y := by
  by_contra hxy
  have hy_p2 : G.Adj y (f (i + 2)) := by
    have h := hy.1.2.1; have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    rwa [heq] at h
  have hy_m1 : ¬ G.Adj y (f (i - 1)) := by
    have h := hy.1.2.2.2.2; have heq : i + 1 - 2 = i - 1 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hx.1.1 hy_p2 hxy hx.1.2.2.2.1 (fun h ↦ hy_m1 h.symm)
    (f_nadj f (by fin_cases i <;> decide))

lemma c5AN_nadj_two {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5AN f u i) (hy : y ∈ c5AN f u (i + 2)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy' : G.Adj y (f (i + 1)) := by
    have h := hy.1.1; have heq : i + 2 - 1 = i + 1 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_K4 hK4 hx.2 hy.2 (hu (i + 1)) hxy hx.1.2.1 hy'

lemma c5AN_nadj_three {G : SimpleGraph V} (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5AN f u i) (hy : y ∈ c5AN f u (i - 2)) : ¬ G.Adj x y := fun hxy ↦
  c5AN_nadj_two hK4 f hu hy
    (by have heq : i - 2 + 2 = i := (by fin_cases i <;> decide); rw [heq]; exact hx) hxy.symm

lemma c5ZN_nadj_c5A {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {u z x : V} {i : Fin 5}
    (hz : z ∈ c5ZN f u) (hx : x ∈ c5A f i) : ¬ G.Adj z x := fun hzx ↦
  not_twoK2 h2K2 hzx (f_adj_two_three f i) (hz.1 (i + 2)) (hz.1 (i - 2))
    hx.2.2.2.1 hx.2.2.2.2

lemma c5ZM_nadj_nonU {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {u z x : V} (hu : u ∈ c5U f)
    (hz : z ∈ c5ZM f u) (hx : x ∉ c5U f) : ¬ G.Adj z x := by
  intro hzx
  by_cases hux : G.Adj u x
  · rcases c5_partition h2K2 f x with hxZ | ⟨i, hxA⟩ | ⟨i, hxT⟩ | ⟨i, hxF⟩ | hxU
    · exact not_twoK2 h2K2 hzx (f_adj_succ f 0) (hz.1 0) (hz.1 1) (hxZ 0) (hxZ 1)
    · exact not_twoK2 h2K2 hzx (f_adj_two_three f i) (hz.1 (i + 2)) (hz.1 (i - 2))
        hxA.2.2.2.1 hxA.2.2.2.2
    · exact u_nadj_c5T hK4 f hu hxT hux
    · exact u_nadj_c5F hK4 f hu hxF hux
    · exact hx hxU
  · rw [mem_c5U_iff, not_forall] at hx
    obtain ⟨q, hxq⟩ := hx
    exact not_twoK2 h2K2 hzx (hu q) (fun h ↦ hz.2 h.symm) (hz.1 q) (fun h ↦ hux h.symm) hxq

lemma c5AM_incompat_succ {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5AM f u i) (hy : y ∈ c5AM f u (i + 1)) : False := by
  by_cases hxy : G.Adj x y
  · have hy' : ¬ G.Adj y (f (i - 2)) := by
      have h := hy.1.2.2.2.1; have heq : i + 1 + 2 = i - 2 := by fin_cases i <;> decide
      rwa [heq] at h
    exact not_twoK2 h2K2 hxy (hu (i - 2)) (fun h ↦ hx.2 h.symm) hx.1.2.2.2.2
      (fun h ↦ hy.2 h.symm) hy'
  · have hy_p2 : G.Adj y (f (i + 2)) := by
      have h := hy.1.2.1; have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      rwa [heq] at h
    have hy_m1 : ¬ G.Adj y (f (i - 1)) := by
      have h := hy.1.2.2.2.2; have heq : i + 1 - 2 = i - 1 := by fin_cases i <;> decide
      rwa [heq] at h
    exact not_twoK2 h2K2 hx.1.1 hy_p2 hxy hx.1.2.2.2.1 (fun h ↦ hy_m1 h.symm)
      (f_nadj f (by fin_cases i <;> decide))

lemma c5AM_nadj_two {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5AM f u i) (hy : y ∈ c5AM f u (i + 2)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy' : ¬ G.Adj y (f i) := by
    have h := hy.1.2.2.2.2; have heq : i + 2 - 2 = i := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hxy (hu i) (fun h ↦ hx.2 h.symm) hx.1.2.2.1 (fun h ↦ hy.2 h.symm) hy'

lemma c5AM_nadj_c5AM {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i j : Fin 5}
    (hx : x ∈ c5AM f u i) (hy : y ∈ c5AM f u j) : ¬ G.Adj x y := by
  rcases fin5_cases_rel i j with rfl | rfl | rfl | rfl | rfl
  · exact fun hxy ↦ c5A_indep h2K2 f _ hx.1 hy.1 hxy.ne hxy
  · exact fun _ ↦ c5AM_incompat_succ h2K2 f hu hx hy
  · exact c5AM_nadj_two h2K2 f hu hx hy
  · exact fun hxy ↦ c5AM_nadj_two h2K2 f hu hy
      (by have heq : i - 2 + 2 = i := (by fin_cases i <;> decide); rw [heq]; exact hx) hxy.symm
  · exact fun _ ↦ c5AM_incompat_succ h2K2 f hu hy
      (by have heq : i - 1 + 1 = i := (by fin_cases i <;> decide); rw [heq]; exact hx)


lemma c5T_nadj_two {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5T f i) (hy : y ∈ c5T f (i + 2)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy' : ¬ G.Adj y (f (i + 1)) := by
    have h := hy.2.2.2.1; have heq : i + 2 - 1 = i + 1 := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hxy (hu (i + 1))
    (fun h ↦ u_nadj_c5T hK4 f hu hx h.symm) hx.2.2.2.2
    (fun h ↦ u_nadj_c5T hK4 f hu hy h.symm) hy'

lemma c5T_nadj_c5AM_ne {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i j : Fin 5}
    (hx : x ∈ c5T f i) (hy : y ∈ c5AM f u j) (hne : j ≠ i) : ¬ G.Adj x y := by
  intro hxy
  rcases fin5_cases_rel i j with rfl | rfl | rfl | rfl | rfl
  · exact hne rfl
  · exact not_twoK2 h2K2 hxy (hu (i + 1)) (fun h ↦ u_nadj_c5T hK4 f hu hx h.symm) hx.2.2.2.2
      (fun h ↦ hy.2 h.symm) hy.1.2.2.1
  · have hy' : ¬ G.Adj y (f (i - 1)) := by
      have h := hy.1.2.2.2.1; have heq : i + 2 + 2 = i - 1 := by fin_cases i <;> decide
      rwa [heq] at h
    exact not_twoK2 h2K2 hxy (hu (i - 1)) (fun h ↦ u_nadj_c5T hK4 f hu hx h.symm) hx.2.2.2.1
      (fun h ↦ hy.2 h.symm) hy'
  · have hy' : ¬ G.Adj y (f (i + 1)) := by
      have h := hy.1.2.2.2.2; have heq : i - 2 - 2 = i + 1 := by fin_cases i <;> decide
      rwa [heq] at h
    exact not_twoK2 h2K2 hxy (hu (i + 1)) (fun h ↦ u_nadj_c5T hK4 f hu hx h.symm) hx.2.2.2.2
      (fun h ↦ hy.2 h.symm) hy'
  · exact not_twoK2 h2K2 hxy (hu (i - 1)) (fun h ↦ u_nadj_c5T hK4 f hu hx h.symm) hx.2.2.2.1
      (fun h ↦ hy.2 h.symm) hy.1.2.2.1


lemma c5F_nadj_c5AM_same {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5AM f u i) : ¬ G.Adj x y := fun hxy ↦
  not_twoK2 h2K2 hxy (hu i) (fun h ↦ u_nadj_c5F hK4 f hu hx h.symm) hx.1
    (fun h ↦ hy.2 h.symm) hy.1.2.2.1

lemma c5F_nadj_c5AM_two {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5AM f u (i + 2)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy' : ¬ G.Adj y (f i) := by
    have h := hy.1.2.2.2.2; have heq : i + 2 - 2 = i := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hxy (hu i) (fun h ↦ u_nadj_c5F hK4 f hu hx h.symm) hx.1
    (fun h ↦ hy.2 h.symm) hy'

lemma c5F_nadj_c5AM_three {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK4 : G.CliqueFree 4) (f : cycleGraph 5 ↪g G) {u x y : V} (hu : u ∈ c5U f) {i : Fin 5}
    (hx : x ∈ c5F f i) (hy : y ∈ c5AM f u (i - 2)) : ¬ G.Adj x y := fun hxy ↦ by
  have hy' : ¬ G.Adj y (f i) := by
    have h := hy.1.2.2.2.1; have heq : i - 2 + 2 = i := by fin_cases i <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hxy (hu i) (fun h ↦ u_nadj_c5F hK4 f hu hx h.symm) hx.1
    (fun h ↦ hy.2 h.symm) hy'


/-! ### Global Maximality of `(|U(Q)|, |F(Q)|)` and Lexicographic Choice of `u` -/

/-- Lexicographic maximality score `(|U(f)|, |F(f)|)` for an induced `5`-cycle `f`. -/
@[expose] noncomputable def c5Score {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : ℕ :=
  (c5U f).ncard * (Nat.card V + 1) + (c5FAll f).ncard

/-- Definitional expansion of `c5Score`. -/
lemma c5Score_def {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) :
    c5Score f = (c5U f).ncard * (Nat.card V + 1) + (c5FAll f).ncard := rfl

/-- Rotating an induced `5`-cycle preserves `c5Score`. -/
@[simp]
lemma c5Score_rot5 {G : SimpleGraph V} (k : Fin 5) (f : cycleGraph 5 ↪g G) :
    c5Score (rot5 k f) = c5Score f := by
  simp only [c5Score, c5U_rot5, c5FAll_rot5]

/-- Reflecting an induced `5`-cycle via `refl5` preserves `c5Score`. -/
@[simp]
lemma c5Score_refl5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) :
    c5Score (refl5 f) = c5Score f := by
  simp only [c5Score, c5U_refl5, c5FAll_refl5]

/-- Reflecting an induced `5`-cycle via `refl5One` preserves `c5Score`. -/
@[simp]
lemma c5Score_refl5One {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) :
    c5Score (refl5One f) = c5Score f := by
  simp only [c5Score, c5U_refl5One, c5FAll_refl5One]

/-- An induced `5`-cycle `f` is wheel-maximal if it maximizes `c5Score` over all induced
`5`-cycles. -/
@[expose] def IsMaxWheelC5 {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) : Prop :=
  ∀ g : cycleGraph 5 ↪g G, c5Score g ≤ c5Score f

lemma exists_max_wheelC5 [Finite V] {G : SimpleGraph V}
    (h : Nonempty (cycleGraph 5 ↪g G)) : ∃ f : cycleGraph 5 ↪g G, IsMaxWheelC5 f := by
  have : Finite (cycleGraph 5 ↪g G) :=
    Finite.of_injective (fun f : cycleGraph 5 ↪g G ↦ (f : Fin 5 → V))
      (fun _ _ heq ↦ DFunLike.ext' heq)
  exact Finite.exists_max c5Score

lemma isMaxWheelC5_rot5 {G : SimpleGraph V} {f : cycleGraph 5 ↪g G}
    (hmax : IsMaxWheelC5 f) (k : Fin 5) : IsMaxWheelC5 (rot5 k f) := fun g ↦ by
  simpa only [c5Score, c5U_rot5, c5FAll_rot5] using hmax g

lemma isMaxWheelC5_refl5 {G : SimpleGraph V} {f : cycleGraph 5 ↪g G}
    (hmax : IsMaxWheelC5 f) : IsMaxWheelC5 (refl5 f) := fun g ↦ by
  simpa only [c5Score, c5U_refl5, c5FAll_refl5] using hmax g

lemma isMaxWheelC5_refl5One {G : SimpleGraph V} {f : cycleGraph 5 ↪g G}
    (hmax : IsMaxWheelC5 f) : IsMaxWheelC5 (refl5One f) := fun g ↦ by
  simpa only [c5Score, c5U_refl5One, c5FAll_refl5One] using hmax g


private lemma c5U_subset_replaceOne {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : cycleGraph 5 ↪g G)
    (j : Fin 5) {a x : V} (ha : a ∈ c5A f j) (hxa : G.Adj x a) (hxf : ¬ G.Adj x (f j))
    (hU_nadj : ∀ u' ∈ c5U f, ¬ G.Adj u' x) :
    c5U f ⊆ c5U (replaceOne f j ha) := by
  intro u' hu' k
  change G.Adj u' (if k = j then a else f k)
  by_cases hk : k = j
  · subst hk; simp only [↓reduceIte]
    by_contra hu'a
    exact not_twoK2 h2K2 (hu' k) hxa (hU_nadj u' hu') hu'a (fun h ↦ hxf h.symm)
      (fun h ↦ ha.2.2.1 h.symm)
  · simp only [hk, ↓reduceIte]; exact hu' k

lemma c5F_nadj_c5A_of_max [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) {i : Fin 5} {x a : V}
    (hx : x ∈ c5F f i) (ha : a ∈ c5A f i) : ¬ G.Adj x a := by
  intro hxa
  let g := replaceOne f i ha
  have hsub : c5U f ⊆ c5U g :=
    c5U_subset_replaceOne h2K2 f i ha hxa hx.1 (fun u' hu' ↦ u_nadj_c5F hK4 f hu' hx)
  have hxg : x ∈ c5U g := by
    intro k; change G.Adj x (if k = i then a else f k)
    by_cases hk : k = i
    · subst hk; simp only [↓reduceIte]; exact hxa
    · simp only [hk, ↓reduceIte]; exact hx.2 k hk
  have hxnot : x ∉ c5U f := fun h ↦ hx.1 (h i)
  have hlt : (c5U f).ncard < (c5U g).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hxnot (heq ▸ hxg)⟩)
      (Set.toFinite _)
  have hF_le : (c5FAll f).ncard ≤ Nat.card V := by
    have := Set.ncard_le_ncard (Set.subset_univ (c5FAll f)) (Set.toFinite _)
    simpa [Set.ncard_univ] using this
  have hle := hmax g
  simp only [c5Score] at hle
  nlinarith

lemma c5T_nadj_c5A_of_max [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) {i j : Fin 5} {x a : V}
    (hx : x ∈ c5T f i) (hj : j = i - 1 ∨ j = i + 1) (ha : a ∈ c5A f j)
    (hF_nadj : ∀ y ∈ c5FAll f, ¬ G.Adj y x) : ¬ G.Adj x a := by
  intro hxa
  have hxfj : ¬ G.Adj x (f j) := by
    rcases hj with rfl | rfl <;> [exact hx.2.2.2.1; exact hx.2.2.2.2]
  let g := replaceOne f j ha
  have hU_sub : c5U f ⊆ c5U g :=
    c5U_subset_replaceOne h2K2 f j ha hxa hxfj (fun u' hu' ↦ u_nadj_c5T hK4 f hu' hx)
  have hU_le : (c5U f).ncard ≤ (c5U g).ncard := Set.ncard_le_ncard hU_sub (Set.toFinite _)
  have hF_sub : c5FAll f ⊆ c5FAll g := by
    rintro y ⟨m, hym⟩
    have hyU : ¬ G.Adj y x := hF_nadj y ⟨m, hym⟩
    by_cases hmj : m = j
    · subst hmj
      refine ⟨m, ?_, fun k hkm ↦ ?_⟩
      · change ¬ G.Adj y (if m = m then a else f m)
        simp only [↓reduceIte]
        exact c5F_nadj_c5A_of_max h2K2 hK4 hmax hym ha
      · change G.Adj y (if k = m then a else f k)
        simp only [hkm, ↓reduceIte]; exact hym.2 k hkm
    · refine ⟨m, ?_, fun k hkm ↦ ?_⟩
      · change ¬ G.Adj y (if m = j then a else f m)
        simp only [hmj, ↓reduceIte]; exact hym.1
      · change G.Adj y (if k = j then a else f k)
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          by_contra hya
          exact not_twoK2 h2K2 (hym.2 k (Ne.symm hmj)) hxa hyU hya
            (fun h ↦ hxfj h.symm) (fun h ↦ ha.2.2.1 h.symm)
        · simp only [hkj, ↓reduceIte]; exact hym.2 k hkm
  have hxg : x ∈ c5FAll g := by
    rcases hj with rfl | rfl
    · refine ⟨i + 1, ?_, fun k hk ↦ ?_⟩
      · change ¬ G.Adj x (if i + 1 = i - 1 then a else f (i + 1))
        have hne : i + 1 ≠ i - 1 := by fin_cases i <;> decide
        simp only [hne, ↓reduceIte]; exact hx.2.2.2.2
      · change G.Adj x (if k = i - 1 then a else f k)
        by_cases hkj : k = i - 1
        · subst hkj; simp only [↓reduceIte]; exact hxa
        · simp only [hkj, ↓reduceIte]
          rcases fin5_cases_rel i k with rfl | rfl | rfl | rfl | rfl
          · exact hx.1
          · exact absurd rfl hk
          · exact hx.2.1
          · exact hx.2.2.1
          · exact absurd rfl hkj
    · refine ⟨i - 1, ?_, fun k hk ↦ ?_⟩
      · change ¬ G.Adj x (if i - 1 = i + 1 then a else f (i - 1))
        have hne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
        simp only [hne, ↓reduceIte]; exact hx.2.2.2.1
      · change G.Adj x (if k = i + 1 then a else f k)
        by_cases hkj : k = i + 1
        · subst hkj; simp only [↓reduceIte]; exact hxa
        · simp only [hkj, ↓reduceIte]
          rcases fin5_cases_rel i k with rfl | rfl | rfl | rfl | rfl
          · exact hx.1
          · exact absurd rfl hkj
          · exact hx.2.1
          · exact hx.2.2.1
          · exact absurd rfl hk
  have hxnot : x ∉ c5FAll f := by
    rintro ⟨m, hm⟩
    by_cases h1 : m = i - 1
    · subst h1; exact hx.2.2.2.2 (hm.2 (i + 1) (by fin_cases i <;> decide))
    · exact hx.2.2.2.1 (hm.2 (i - 1) (Ne.symm h1))
  have hF_lt : (c5FAll f).ncard < (c5FAll g).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hF_sub, fun heq ↦ hxnot (heq ▸ hxg)⟩)
      (Set.toFinite _)
  have hle := hmax g
  simp only [c5Score] at hle
  nlinarith

lemma c5AM_nadj_c5AN_of_c5F {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {u x a b : V} (hu : u ∈ c5U f) {i j : Fin 5}
    (hx : x ∈ c5F f i) (hxb : ¬ G.Adj x b)
    (hj : j = i + 2 ∨ j = i - 2) (ha : a ∈ c5AM f u j) (hb : b ∈ c5AN f u i) : ¬ G.Adj a b := by
  intro hab
  rcases hj with rfl | rfl
  · exact not_twoK2 h2K2 (hx.2 (i + 2) (by fin_cases i <;> decide)) hab
      (c5F_nadj_c5AM_two h2K2 hK4 f hu hx ha) hxb
      (fun h ↦ ha.1.2.2.1 h.symm) (fun h ↦ hb.1.2.2.2.1 h.symm)
  · exact not_twoK2 h2K2 (hx.2 (i - 2) (by fin_cases i <;> decide)) hab
      (c5F_nadj_c5AM_three h2K2 hK4 f hu hx ha) hxb
      (fun h ↦ ha.1.2.2.1 h.symm) (fun h ↦ hb.1.2.2.2.2 h.symm)

lemma c5AM_nadj_c5AN_of_c5T_pred {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {u x a b : V} (hu : u ∈ c5U f) {k : Fin 5}
    (hx : x ∈ c5T f k) (hxb : ¬ G.Adj x b)
    (ha : a ∈ c5AM f u (k + 2)) (hb : b ∈ c5AN f u (k - 1)) : ¬ G.Adj a b := by
  intro hab
  have hb_p2 : ¬ G.Adj b (f (k + 2)) := by
    have h := hb.1.2.2.2.2; have heq : k - 1 - 2 = k + 2 := by fin_cases k <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hx.2.1 hab
    (c5T_nadj_c5AM_ne h2K2 hK4 f hu hx ha (by fin_cases k <;> decide)) hxb
    (fun h ↦ ha.1.2.2.1 h.symm) (fun h ↦ hb_p2 h.symm)

lemma c5AM_nadj_c5AN_of_c5T_succ {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) {u x a b : V} (hu : u ∈ c5U f) {k : Fin 5}
    (hx : x ∈ c5T f k) (hxb : ¬ G.Adj x b)
    (ha : a ∈ c5AM f u (k - 2)) (hb : b ∈ c5AN f u (k + 1)) : ¬ G.Adj a b := by
  intro hab
  have hb_m2 : ¬ G.Adj b (f (k - 2)) := by
    have h := hb.1.2.2.2.1; have heq : k + 1 + 2 = k - 2 := by fin_cases k <;> decide
    rwa [heq] at h
  exact not_twoK2 h2K2 hx.2.2.1 hab
    (c5T_nadj_c5AM_ne h2K2 hK4 f hu hx ha (by fin_cases k <;> decide)) hxb
    (fun h ↦ ha.1.2.2.1 h.symm) (fun h ↦ hb_m2 h.symm)

lemma exists_lex_max_u [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (f : cycleGraph 5 ↪g G) (i : Fin 5) (hU : (c5U f).Nonempty) :
    ∃ u ∈ c5U f,
      (∀ a ∈ c5AM f u (i + 1), ∀ u' ∈ c5UM f u, ¬ G.Adj u' a) ∧
      (∀ a ∈ c5AM f u (i - 1), (∃ b ∈ c5AN f u (i + 2), G.Adj a b) →
        ∀ u' ∈ c5UM f u, ¬ G.Adj u' a) := by
  let S1 : V → Set V := fun u ↦ {a | a ∈ c5A f (i + 1) ∧ G.Adj u a}
  let S4 : V → Set V := fun u ↦ {a | a ∈ c5A f (i - 1) ∧ G.Adj u a}
  let sc : c5U f → ℕ := fun u ↦ (S1 u.val).ncard * (Nat.card V + 1) + (S4 u.val).ncard
  have hne : Nonempty (c5U f) := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  obtain ⟨⟨u, hu⟩, hmax⟩ := Finite.exists_max sc
  refine ⟨u, hu, ?_, ?_⟩
  · intro a ha u' hu' hu'a
    have hsub : S1 u ⊆ S1 u' := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      by_contra hu'x
      exact not_twoK2 h2K2 hx.2 hu'a
        (fun h ↦ c5U_indep hK4 f hu hu'.1 hu'.2.symm h) ha.2
        (fun h ↦ hu'x h.symm) (fun h ↦ c5A_indep h2K2 f (i + 1) hx.1 ha.1 h.ne h)
    have hlt : (S1 u).ncard < (S1 u').ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq ↦ ha.2 (heq ▸ ⟨ha.1, hu'a⟩ : a ∈ S1 u).2⟩) (Set.toFinite _)
    have hS4_le : (S4 u).ncard ≤ Nat.card V := by
      have := Set.ncard_le_ncard (Set.subset_univ (S4 u)) (Set.toFinite _)
      simpa [Set.ncard_univ] using this
    have hle := hmax ⟨u', hu'.1⟩
    simp only [sc] at hle
    nlinarith
  · rintro a ha ⟨b, hb, hab⟩ u' hu' hu'a
    have hS4_sub : S4 u ⊆ S4 u' := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      by_contra hu'x
      exact not_twoK2 h2K2 hx.2 hu'a
        (fun h ↦ c5U_indep hK4 f hu hu'.1 hu'.2.symm h) ha.2
        (fun h ↦ hu'x h.symm) (fun h ↦ c5A_indep h2K2 f (i - 1) hx.1 ha.1 h.ne h)
    have hS4_lt : (S4 u).ncard < (S4 u').ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨hS4_sub, fun heq ↦ ha.2 (heq ▸ ⟨ha.1, hu'a⟩ : a ∈ S4 u).2⟩) (Set.toFinite _)
    have hle := hmax ⟨u', hu'.1⟩
    simp only [sc] at hle
    have hS1_lt : (S1 u').ncard < (S1 u).ncard := by nlinarith
    have hnot_sub : ¬ (S1 u ⊆ S1 u') := fun hsub ↦
      Nat.not_lt.mpr (Set.ncard_le_ncard hsub (Set.toFinite _)) hS1_lt
    rw [Set.not_subset] at hnot_sub
    obtain ⟨a₁, ha₁, ha₁_nu'⟩ := hnot_sub
    have ha₁_nu'2 : ¬ G.Adj u' a₁ := fun h ↦ ha₁_nu' ⟨ha₁.1, h⟩
    have ha₁_b : G.Adj a₁ b := c5AN_adj_succ h2K2 f ha₁ (by
      have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      rwa [heq])
    have hu'_nb : ¬ G.Adj u' b := fun hu'b ↦ by
      have ha_m2 : G.Adj a (f (i - 2)) := by
        have h := ha.1.1; have heq : i - 1 - 1 = i - 2 := by fin_cases i <;> decide
        rwa [heq] at h
      have hb_m2 : G.Adj b (f (i - 2)) := by
        have h := hb.1.2.1; have heq : i + 2 + 1 = i - 2 := by fin_cases i <;> decide
        rwa [heq] at h
      exact not_K4 hK4 hu'a hu'b (hu'.1 (i - 2)) hab ha_m2 hb_m2
    have ha₁_m1 : ¬ G.Adj a₁ (f (i - 1)) := by
      have h := ha₁.1.2.2.2.2; have heq : i + 1 - 2 = i - 1 := by fin_cases i <;> decide
      rwa [heq] at h
    have hb_m1 : ¬ G.Adj b (f (i - 1)) := by
      have h := hb.1.2.2.2.1; have heq : i + 2 + 2 = i - 1 := by fin_cases i <;> decide
      rwa [heq] at h
    exact not_twoK2 h2K2 ha₁_b (hu'.1 (i - 1))
      (fun h ↦ ha₁_nu'2 h.symm) ha₁_m1 (fun h ↦ hu'_nb h.symm) hb_m1


/-! ### Explicit Four-Colorability Criteria for Wheel-Maximal Five-Cycles -/

/-- A finite `(2K_2, K_4)`-free graph with a wheel-maximal `5`-cycle `f`, hub `u ∈ c5U f`,
`c5F f j = ∅` for all `j`, and `(c5T f j).Nonempty` for all `j` is `4`-colorable
(Gaspers–Huang 2019, Case 2a-1). -/
lemma wheelFive_colorable_of_c5F_empty_c5T_nonempty [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) {u : V} (hu : u ∈ c5U f)
    (hF : ∀ j : Fin 5, c5F f j = ∅) (hT : ∀ j : Fin 5, (c5T f j).Nonempty) :
    G.Colorable 4 := by
  have hFAll : ∀ y ∈ c5FAll f, False := by
    rintro y ⟨m, hm⟩; rw [hF m] at hm; exact hm
  have hTA : ∀ i j : Fin 5, j = i - 1 ∨ j = i + 1 → ∀ t ∈ c5T f i, ∀ a ∈ c5A f j, ¬ G.Adj t a :=
    fun _ _ hj _ ht _ ha ↦ c5T_nadj_c5A_of_max h2K2 hK4 hmax ht hj ha (fun y hy ↦ (hFAll y hy).elim)
  have hAM_AN2 : ∀ j : Fin 5, ∀ a ∈ c5AM f u j, ∀ b ∈ c5AN f u (j + 2), ¬ G.Adj a b := by
    intro j a ha b hb
    obtain ⟨t, ht⟩ := hT (j - 2)
    have h1 : j - 2 + 2 = j := by fin_cases j <;> decide
    have h2 : j - 2 - 1 = j + 2 := by fin_cases j <;> decide
    exact c5AM_nadj_c5AN_of_c5T_pred h2K2 hK4 f hu ht
      (hTA (j - 2) (j + 2) (.inl h2.symm) t ht b hb.1) (h1.symm ▸ ha) (h2.symm ▸ hb)
  have hAM_AN3 : ∀ j : Fin 5, ∀ a ∈ c5AM f u j, ∀ b ∈ c5AN f u (j - 2), ¬ G.Adj a b := by
    intro j a ha b hb
    obtain ⟨t, ht⟩ := hT (j + 2)
    have h1 : j + 2 - 2 = j := by fin_cases j <;> decide
    have h2 : j + 2 + 1 = j - 2 := by fin_cases j <;> decide
    exact c5AM_nadj_c5AN_of_c5T_succ h2K2 hK4 f hu ht
      (hTA (j + 2) (j - 2) (.inr h2.symm) t ht b hb.1) (h1.symm ▸ ha) (h2.symm ▸ hb)
  let C0 : Set V := {v | v ∈ c5AN f u 0 ∨ v ∈ c5T f 1 ∨ v ∈ c5T f 4 ∨ v ∈ c5ZM f u ∨
    v ∈ c5AM f u 0 ∨ v ∈ c5AM f u 2 ∨ v ∈ c5AM f u 3}
  let C1 : Set V := {v | v ∈ c5AN f u 2 ∨ v ∈ c5AN f u 4 ∨ v ∈ c5T f 3 ∨ v ∈ c5AM f u 4}
  let C2 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5AN f u 3 ∨ v ∈ c5ZN f u ∨ v ∈ c5AM f u 1}
  let C3 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 2}
  refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
  · intro v
    rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
    · by_cases huv : G.Adj u v
      · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨hvZ, huv⟩)))))
      · exact .inl (.inr (.inr (.inr (.inl ⟨hvZ, huv⟩))))
    · by_cases huv : G.Adj u v
      · fin_cases i
        · exact .inl (.inl ⟨hvA, huv⟩)
        · exact .inr (.inr (.inl (.inl ⟨hvA, huv⟩)))
        · exact .inr (.inl (.inl ⟨hvA, huv⟩))
        · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
        · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
      · fin_cases i
        · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
        · exact .inr (.inr (.inl (.inr (.inr (.inr ⟨hvA, huv⟩)))))
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))
        · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvA, huv⟩))))))
        · exact .inr (.inl (.inr (.inr (.inr ⟨hvA, huv⟩))))
    · fin_cases i
      · exact .inr (.inr (.inr (.inr (.inl hvT))))
      · exact .inl (.inr (.inl hvT))
      · exact .inr (.inr (.inr (.inr (.inr hvT))))
      · exact .inr (.inl (.inr (.inr (.inl hvT))))
      · exact .inl (.inr (.inr (.inl hvT)))
    · rw [hF i] at hvF; exact hvF.elim
    · exact .inr (.inr (.inr (.inl hvU)))
  · rintro x (hx | hx | hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact hTA 1 0 (.inl (by decide)) y hy x hx.1 hxy.symm
    · exact hTA 4 0 (.inr (by decide)) y hy x hx.1 hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact hAM_AN3 2 y hy x hx hxy.symm
    · exact hAM_AN2 3 y hy x hx hxy.symm
    · exact hTA 1 0 (.inl (by decide)) x hx y hy.1 hxy
    · exact c5T_indep hK4 f 1 hx hy hne hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact hTA 4 0 (.inr (by decide)) x hx y hy.1 hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
    · exact c5T_indep hK4 f 4 hx hy hne hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
    · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact hAM_AN3 2 x hx y hy hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact hAM_AN2 3 x hx y hy hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
    · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
  · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hx hy hxy
    · exact hTA 3 2 (.inl (by decide)) y hy x hx.1 hxy.symm
    · exact hAM_AN3 4 y hy x hx hxy.symm
    · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact hTA 3 4 (.inr (by decide)) y hy x hx.1 hxy.symm
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact hTA 3 2 (.inl (by decide)) x hx y hy.1 hxy
    · exact hTA 3 4 (.inr (by decide)) x hx y hy.1 hxy
    · exact c5T_indep hK4 f 3 hx hy hne hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
    · exact hAM_AN3 4 x hx y hy hxy
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
  · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hx hy hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
    · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact hAM_AN2 1 y hy x hx hxy.symm
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
    · exact hAM_AN2 1 x hx y hy hxy
    · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
  · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
    · exact c5U_indep hK4 f hx hy hne hxy
    · exact u_nadj_c5T hK4 f hx hy hxy
    · exact u_nadj_c5T hK4 f hx hy hxy
    · exact u_nadj_c5T hK4 f hy hx hxy.symm
    · exact c5T_indep hK4 f 0 hx hy hne hxy
    · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
    · exact u_nadj_c5T hK4 f hy hx hxy.symm
    · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
    · exact c5T_indep hK4 f 2 hx hy hne hxy

/-- A finite `(2K_2, K_4)`-free graph with a wheel-maximal `5`-cycle `f`, hub `u ∈ c5U f`,
`c5F f j = ∅` for `j ∉ {0, 1}`, and nonempty `c5F f 0`, `c5T f 2`, `c5T f 3` is `4`-colorable
(Gaspers–Huang 2019, Case 2a-2). -/
lemma wheelFive_colorable_of_c5F_zero_c5T_two_three [Finite V] {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    {f : cycleGraph 5 ↪g G} (hmax : IsMaxWheelC5 f) {u f0 t2 t3 : V}
    (hu : u ∈ c5U f) (hF234 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F f j = ∅)
    (hf0 : f0 ∈ c5F f 0) (ht2 : t2 ∈ c5T f 2) (ht3 : t3 ∈ c5T f 3) : G.Colorable 4 := by
  have hF0_A0 : ∀ x ∈ c5F f 0, ∀ a ∈ c5A f 0, ¬ G.Adj x a :=
    fun _ hx _ ha ↦ c5F_nadj_c5A_of_max h2K2 hK4 hmax hx ha
  have hT1_A0 : ∀ t ∈ c5T f 1, ∀ a ∈ c5A f 0, ¬ G.Adj t a :=
    fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_succ h2K2 hK4 f hf0 (hF0_A0 f0 hf0 _ ha) ht ha
  have hT4_A0 : ∀ t ∈ c5T f 4, ∀ a ∈ c5A f 0, ¬ G.Adj t a :=
    fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_pred h2K2 hK4 f hf0 (hF0_A0 f0 hf0 _ ha) ht ha
  have hT2_A1 : ∀ t ∈ c5T f 2, ∀ a ∈ c5A f 1, ¬ G.Adj t a :=
    fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_two h2K2 hK4 f hf0 ht ha
  have hT3_A4 : ∀ t ∈ c5T f 3, ∀ a ∈ c5A f 4, ¬ G.Adj t a :=
    fun _ ht _ ha ↦ c5T_nadj_c5A_of_c5F_three h2K2 hK4 f hf0 ht ha
  have hAM_A0 : ∀ j : Fin 5, j = 2 ∨ j = 3 → ∀ a ∈ c5AM f u j, ∀ b ∈ c5AN f u 0, ¬ G.Adj a b :=
    fun _ hj _ ha _ hb ↦ c5AM_nadj_c5AN_of_c5F h2K2 hK4 f hu hf0 (hF0_A0 f0 hf0 _ hb.1) hj ha hb
  -- Split A2N into nF0 | nT3, A3N into nF0 | nT2, ZN into nF0 | nT2 | nT3
  let A2_nF0 : Set V := {a | a ∈ c5AN f u 2 ∧ ∀ x ∈ c5F f 0, ¬ G.Adj x a}
  let A2_nT3 : Set V := {a | a ∈ c5AN f u 2 ∧ ∀ x ∈ c5T f 3, ¬ G.Adj x a}
  let A3_nF0 : Set V := {a | a ∈ c5AN f u 3 ∧ ∀ x ∈ c5F f 0, ¬ G.Adj x a}
  let A3_nT2 : Set V := {a | a ∈ c5AN f u 3 ∧ ∀ x ∈ c5T f 2, ¬ G.Adj x a}
  let ZN_nF0 : Set V := {z | z ∈ c5ZN f u ∧ ∀ x ∈ c5F f 0, ¬ G.Adj x z}
  let ZN_nT2 : Set V := {z | z ∈ c5ZN f u ∧ ∀ x ∈ c5T f 2, ¬ G.Adj x z}
  let ZN_nT3 : Set V := {z | z ∈ c5ZN f u ∧ ∀ x ∈ c5T f 3, ¬ G.Adj x z}
  have hA2_split : ∀ a ∈ c5AN f u 2, a ∈ A2_nF0 ∨ a ∈ A2_nT3 := by
    intro a ha; by_contra h; push Not at h
    have h1 : ∃ x ∈ c5F f 0, G.Adj x a := by by_contra h'; push Not at h'; exact h.1 ⟨ha, h'⟩
    have h2 : ∃ y ∈ c5T f 3, G.Adj y a := by by_contra h'; push Not at h'; exact h.2 ⟨ha, h'⟩
    obtain ⟨x, hx, hxa⟩ := h1; obtain ⟨y, hy, hya⟩ := h2
    exact not_K4 hK4 (c5F_adj_c5T_three h2K2 f hx hy) hxa (hx.2 3 (by decide))
      hya hy.1 ha.1.2.1
  have hA3_split : ∀ a ∈ c5AN f u 3, a ∈ A3_nF0 ∨ a ∈ A3_nT2 := by
    intro a ha; by_contra h; push Not at h
    have h1 : ∃ x ∈ c5F f 0, G.Adj x a := by by_contra h'; push Not at h'; exact h.1 ⟨ha, h'⟩
    have h2 : ∃ y ∈ c5T f 2, G.Adj y a := by by_contra h'; push Not at h'; exact h.2 ⟨ha, h'⟩
    obtain ⟨x, hx, hxa⟩ := h1; obtain ⟨y, hy, hya⟩ := h2
    exact not_K4 hK4 (c5F_adj_c5T_two h2K2 f hx hy) hxa (hx.2 2 (by decide))
      hya hy.1 ha.1.1
  have hZN_split : ∀ z ∈ c5ZN f u, z ∈ ZN_nF0 ∨ z ∈ ZN_nT2 ∨ z ∈ ZN_nT3 := by
    intro z hz; by_contra h; push Not at h
    have h1 : ∃ x ∈ c5F f 0, G.Adj x z := by by_contra h'; push Not at h'; exact h.1 ⟨hz, h'⟩
    have h2 : ∃ y ∈ c5T f 2, G.Adj y z := by by_contra h'; push Not at h'; exact h.2.1 ⟨hz, h'⟩
    have h3 : ∃ w ∈ c5T f 3, G.Adj w z := by by_contra h'; push Not at h'; exact h.2.2 ⟨hz, h'⟩
    obtain ⟨x, hx, hxz⟩ := h1; obtain ⟨y, hy, hyz⟩ := h2; obtain ⟨w, hw, hwz⟩ := h3
    exact not_K4 hK4 (c5F_adj_c5T_two h2K2 f hx hy) (c5F_adj_c5T_three h2K2 f hx hw) hxz
      (c5T_adj_succ h2K2 f hy hw) hyz hwz
  have hA2nF0_adj_T2 : ∀ a ∈ A2_nF0, G.Adj a t2 := fun a ha ↦ by
    by_contra h
    exact not_twoK2 h2K2 (c5F_adj_c5T_two h2K2 f hf0 ht2) ha.1.2
      (fun h' ↦ u_nadj_c5F hK4 f hu hf0 h'.symm) (ha.2 f0 hf0)
      (fun h' ↦ u_nadj_c5T hK4 f hu ht2 h'.symm) (fun h' ↦ h h'.symm)
  have hA2nF0_adj_T3 : ∀ a ∈ A2_nF0, G.Adj a t3 := fun a ha ↦ by
    by_contra h
    exact not_twoK2 h2K2 (c5F_adj_c5T_three h2K2 f hf0 ht3) ha.1.2
      (fun h' ↦ u_nadj_c5F hK4 f hu hf0 h'.symm) (ha.2 f0 hf0)
      (fun h' ↦ u_nadj_c5T hK4 f hu ht3 h'.symm) (fun h' ↦ h h'.symm)
  have hA3nF0_adj_T2 : ∀ a ∈ A3_nF0, G.Adj a t2 := fun a ha ↦ by
    by_contra h
    exact not_twoK2 h2K2 (c5F_adj_c5T_two h2K2 f hf0 ht2) ha.1.2
      (fun h' ↦ u_nadj_c5F hK4 f hu hf0 h'.symm) (ha.2 f0 hf0)
      (fun h' ↦ u_nadj_c5T hK4 f hu ht2 h'.symm) (fun h' ↦ h h'.symm)
  have hA3nF0_adj_T3 : ∀ a ∈ A3_nF0, G.Adj a t3 := fun a ha ↦ by
    by_contra h
    exact not_twoK2 h2K2 (c5F_adj_c5T_three h2K2 f hf0 ht3) ha.1.2
      (fun h' ↦ u_nadj_c5F hK4 f hu hf0 h'.symm) (ha.2 f0 hf0)
      (fun h' ↦ u_nadj_c5T hK4 f hu ht3 h'.symm) (fun h' ↦ h h'.symm)
  have hA2nF0_nA3nF0 : ∀ a ∈ A2_nF0, ∀ b ∈ A3_nF0, False := fun a ha b hb ↦
    not_K4 hK4 (c5AN_adj_succ h2K2 f ha.1 hb.1) (hA2nF0_adj_T2 a ha) (hA2nF0_adj_T3 a ha)
      (hA3nF0_adj_T2 b hb) (hA3nF0_adj_T3 b hb) (c5T_adj_succ h2K2 f ht2 ht3)
  have hA2nF0_nT1 : ∀ a ∈ A2_nF0, ∀ t ∈ c5T f 1, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_twoK2 h2K2 hat (hf0.2 2 (by decide)) (fun h ↦ ha.2 f0 hf0 h.symm) ha.1.1.2.2.1
      (fun h ↦ c5F_nadj_c5T_succ hK4 f hf0 ht h.symm) ht.2.2.2.2
  have hA2nF0_nT4 : ∀ a ∈ A2_nF0, ∀ t ∈ c5T f 4, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_K4 hK4 hat (hA2nF0_adj_T3 a ha) ha.1.1.1
      (c5T_adj_succ h2K2 f ht3 ht).symm ht.2.1 ht3.2.2.1
  have hA3nF0_nT4 : ∀ a ∈ A3_nF0, ∀ t ∈ c5T f 4, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_twoK2 h2K2 hat (hf0.2 3 (by decide)) (fun h ↦ ha.2 f0 hf0 h.symm) ha.1.1.2.2.1
      (fun h ↦ c5F_nadj_c5T_pred hK4 f hf0 ht h.symm) ht.2.2.2.1
  have hA3nF0_nT1 : ∀ a ∈ A3_nF0, ∀ t ∈ c5T f 1, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_K4 hK4 hat (hA3nF0_adj_T2 a ha) ha.1.1.2.1
      (c5T_adj_succ h2K2 f ht ht2) ht.2.2.1 ht2.2.1
  have hZNnF0_nT1 : ∀ z ∈ ZN_nF0, ∀ t ∈ c5T f 1, ¬ G.Adj z t := fun z hz t ht hzt ↦
    not_twoK2 h2K2 hzt (hf0.2 2 (by decide)) (fun h ↦ hz.2 f0 hf0 h.symm) (hz.1.1 2)
      (fun h ↦ c5F_nadj_c5T_succ hK4 f hf0 ht h.symm) ht.2.2.2.2
  have hZNnF0_nT4 : ∀ z ∈ ZN_nF0, ∀ t ∈ c5T f 4, ¬ G.Adj z t := fun z hz t ht hzt ↦
    not_twoK2 h2K2 hzt (hf0.2 3 (by decide)) (fun h ↦ hz.2 f0 hf0 h.symm) (hz.1.1 3)
      (fun h ↦ c5F_nadj_c5T_pred hK4 f hf0 ht h.symm) ht.2.2.2.1
  have hA0M_nA2nF0 : ∀ a ∈ c5AM f u 0, ∀ b ∈ A2_nF0, ¬ G.Adj a b := fun a ha b hb hab ↦
    not_twoK2 h2K2 hab (hf0.2 2 (by decide)) (fun h ↦ hF0_A0 f0 hf0 a ha.1 h.symm) ha.1.2.2.2.1
      (fun h ↦ hb.2 f0 hf0 h.symm) hb.1.1.2.2.1
  have hA0M_nA3nF0 : ∀ a ∈ c5AM f u 0, ∀ b ∈ A3_nF0, ¬ G.Adj a b := fun a ha b hb hab ↦
    not_twoK2 h2K2 hab (hf0.2 3 (by decide)) (fun h ↦ hF0_A0 f0 hf0 a ha.1 h.symm) ha.1.2.2.2.2
      (fun h ↦ hb.2 f0 hf0 h.symm) hb.1.1.2.2.1
  have hA1M_nA3nT2 : ∀ a ∈ c5AM f u 1, ∀ b ∈ A3_nT2, ¬ G.Adj a b := fun a ha b hb hab ↦ by
    have hbf0 : G.Adj f0 b := by
      by_contra h
      exact not_twoK2 h2K2 (c5F_adj_c5T_two h2K2 f hf0 ht2) hb.1.2
        (fun h' ↦ u_nadj_c5F hK4 f hu hf0 h'.symm) h
        (fun h' ↦ u_nadj_c5T hK4 f hu ht2 h'.symm) (hb.2 t2 ht2)
    exact not_K4 hK4 (c5F_adj_c5A_succ h2K2 f hf0 ha.1) hbf0 (hf0.2 2 (by decide))
      hab ha.1.2.1 hb.1.1.1
  have hA4M_nA2nT3 : ∀ a ∈ c5AM f u 4, ∀ b ∈ A2_nT3, ¬ G.Adj a b := fun a ha b hb hab ↦ by
    have hbf0 : G.Adj f0 b := by
      by_contra h
      exact not_twoK2 h2K2 (c5F_adj_c5T_three h2K2 f hf0 ht3) hb.1.2
        (fun h' ↦ u_nadj_c5F hK4 f hu hf0 h'.symm) h
        (fun h' ↦ u_nadj_c5T hK4 f hu ht3 h'.symm) (hb.2 t3 ht3)
    exact not_K4 hK4 (c5F_adj_c5A_pred h2K2 f hf0 ha.1) hbf0 (hf0.2 3 (by decide))
      hab ha.1.1 hb.1.1.2.1
  -- Case split on A2M and A3M
  by_cases hA2M : (c5AM f u 2).Nonempty
  · -- Subcase 2a-2b: A2M ≠ ∅ => A1M = A3M = ∅
    obtain ⟨a2m, ha2m⟩ := hA2M
    have hA1M_e : ∀ a ∈ c5AM f u 1, False := fun _ ha ↦ c5AM_incompat_succ h2K2 f hu ha ha2m
    have hA3M_e : ∀ a ∈ c5AM f u 3, False := fun _ ha ↦ c5AM_incompat_succ h2K2 f hu ha2m ha
    let C0 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 2 ∨ v ∈ c5F f 1}
    let C1 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5AN f u 3 ∨ v ∈ c5ZN f u}
    let C2 : Set V := {v | v ∈ c5F f 0 ∨ v ∈ c5AM f u 2 ∨ v ∈ c5AM f u 0 ∨ v ∈ c5T f 1 ∨
      v ∈ c5T f 4 ∨ v ∈ c5AN f u 0 ∨ v ∈ A2_nF0 ∨ v ∈ c5ZM f u}
    let C3 : Set V := {v | v ∈ c5T f 3 ∨ v ∈ c5AM f u 4 ∨ v ∈ c5AN f u 4 ∨ v ∈ A2_nT3}
    refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
    · intro v
      rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
      · by_cases huv : G.Adj u v
        · exact .inr (.inl (.inr (.inr ⟨hvZ, huv⟩)))
        · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvZ, huv⟩)))))))))
      · by_cases huv : G.Adj u v
        · fin_cases i
          · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))))
          · exact .inr (.inl (.inl ⟨hvA, huv⟩))
          · rcases hA2_split v ⟨hvA, huv⟩ with h2 | h2
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h2)))))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr h2)))))
          · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
          · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
        · fin_cases i
          · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨hvA, huv⟩)))))
          · exact (hA1M_e v ⟨hvA, huv⟩).elim
          · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
          · exact (hA3M_e v ⟨hvA, huv⟩).elim
          · exact .inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))
      · fin_cases i
        · exact .inl (.inr (.inl hvT))
        · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl hvT))))))
        · exact .inl (.inr (.inr (.inl hvT)))
        · exact .inr (.inr (.inr (.inl hvT)))
        · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl hvT)))))))
      · fin_cases i
        · exact .inr (.inr (.inl (.inl hvF)))
        · exact .inl (.inr (.inr (.inr hvF)))
        · exact absurd hvF (by
            change v ∉ c5F f 2; rw [hF234 2 (by decide) (by decide)]; exact Set.notMem_empty _)
        · exact absurd hvF (by
            change v ∉ c5F f 3; rw [hF234 3 (by decide) (by decide)]; exact Set.notMem_empty _)
        · exact absurd hvF (by
            change v ∉ c5F f 4; rw [hF234 4 (by decide) (by decide)]; exact Set.notMem_empty _)
      · exact .inl (.inl hvU)
    · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5U_indep hK4 f hx hy hne hxy
      · exact u_nadj_c5T hK4 f hx hy hxy
      · exact u_nadj_c5T hK4 f hx hy hxy
      · exact u_nadj_c5F hK4 f hx hy hxy
      · exact u_nadj_c5T hK4 f hy hx hxy.symm
      · exact c5T_indep hK4 f 0 hx hy hne hxy
      · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
      · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
      · exact u_nadj_c5T hK4 f hy hx hxy.symm
      · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
      · exact c5T_indep hK4 f 2 hx hy hne hxy
      · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
      · exact u_nadj_c5F hK4 f hy hx hxy.symm
      · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
      · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
      · exact c5F_indep hK4 f 1 hx hy hne hxy
    · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_two hK4 f hu hx hy hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
      · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
      · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · rintro x (hx | hx | hx | hx | hx | hx | hx | hx)
        y (hy | hy | hy | hy | hy | hy | hy | hy) hne hxy
      · exact c5F_indep hK4 f 0 hx hy hne hxy
      · exact c5F_nadj_c5AM_two h2K2 hK4 f hu hx hy hxy
      · exact hF0_A0 x hx y hy.1 hxy
      · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
      · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
      · exact hF0_A0 x hx y hy.1 hxy
      · exact hy.2 x hx hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_F f hx) hxy.symm
      · exact c5F_nadj_c5AM_two h2K2 hK4 f hu hy hx hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact hAM_A0 2 (.inl rfl) x hx y hy hxy
      · exact c5A_indep h2K2 f 2 hx.1 hy.1.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact hF0_A0 y hy x hx.1 hxy.symm
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact hA0M_nA2nF0 x hx y hy hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_indep hK4 f 1 hx hy hne hxy
      · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
      · exact hT1_A0 x hx y hy.1 hxy
      · exact hA2nF0_nT1 y hy x hx hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
      · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
      · exact c5T_indep hK4 f 4 hx hy hne hxy
      · exact hT4_A0 x hx y hy.1 hxy
      · exact hA2nF0_nT4 y hy x hx hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
      · exact hF0_A0 y hy x hx.1 hxy.symm
      · exact hAM_A0 2 (.inl rfl) y hy x hx hxy.symm
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact hT1_A0 y hy x hx.1 hxy.symm
      · exact hT4_A0 y hy x hx.1 hxy.symm
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_two hK4 f hu hx hy.1 hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
      · exact hx.2 y hy hxy.symm
      · exact c5A_indep h2K2 f 2 hx.1.1 hy.1 hne hxy
      · exact hA0M_nA2nF0 y hy x hx hxy.symm
      · exact hA2nF0_nT1 x hx y hy hxy
      · exact hA2nF0_nT4 x hx y hy hxy
      · exact c5AN_nadj_two hK4 f hu hy hx.1 hxy.symm
      · exact c5A_indep h2K2 f 2 hx.1.1 hy.1.1 hne hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1.1) hxy.symm
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_F f hy) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
      · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1.1) hxy
      · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
    · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5T_indep hK4 f 3 hx hy hne hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
      · exact hT3_A4 x hx y hy.1 hxy
      · exact hy.2 x hx hxy
      · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact hA4M_nA2nT3 x hx y hy hxy
      · exact hT3_A4 y hy x hx.1 hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
      · exact c5AN_nadj_two hK4 f hu hy.1 hx hxy.symm
      · exact hx.2 y hy hxy.symm
      · exact hA4M_nA2nT3 y hy x hx hxy.symm
      · exact c5AN_nadj_two hK4 f hu hx.1 hy hxy
      · exact c5A_indep h2K2 f 2 hx.1.1 hy.1.1 hne hxy
  · -- A2M = ∅
    have hA2M_e : ∀ a ∈ c5AM f u 2, False := fun a ha ↦ hA2M ⟨a, ha⟩
    by_cases hA3M : (c5AM f u 3).Nonempty
    · obtain ⟨a3m, ha3m⟩ := hA3M
      have hA4M_e : ∀ a ∈ c5AM f u 4, False := fun _ ha ↦ c5AM_incompat_succ h2K2 f hu ha3m ha
      by_cases hF1 : (c5F f 1).Nonempty
      · -- Subcase 2a-2c': A3M ≠ ∅, F1 ≠ ∅
        obtain ⟨f1, hf1⟩ := hF1
        have hA1M_nA3N : ∀ a ∈ c5AM f u 1, ∀ b ∈ c5AN f u 3, ¬ G.Adj a b := fun a ha b hb hab ↦ by
          have hbt2 : G.Adj t2 b := by
            by_contra h
            have h' : ∀ t ∈ c5T f 2, ¬ G.Adj t b := fun t ht htb ↦
              not_K4 hK4 (c5F_adj_c5T_two h2K2 f hf0 ht) (by
                by_contra hf0b
                exact not_twoK2 h2K2 (c5F_adj_c5T_two h2K2 f hf0 ht2) hb.2
                  (fun h1 ↦ u_nadj_c5F hK4 f hu hf0 h1.symm) hf0b
                  (fun h1 ↦ u_nadj_c5T hK4 f hu ht2 h1.symm) h)
                (hf0.2 2 (by decide)) htb ht.1 hb.1.1
            exact hA1M_nA3nT2 a ha b ⟨hb, h'⟩ hab
          have hf0b : ¬ G.Adj f0 b := fun h ↦
            not_K4 hK4 (c5F_adj_c5A_succ h2K2 f hf0 ha.1) h (hf0.2 2 (by decide))
              hab ha.1.2.1 hb.1.1
          by_cases hf1b : G.Adj f1 b
          · exact not_twoK2 h2K2 (hf0.2 1 (by decide)) hf1b
              (c5F_nadj_c5F_succ hK4 f hf0 hf1) hf0b
              (fun h ↦ hf1.1 h.symm) (fun h ↦ hb.1.2.2.2.2 h.symm)
          · exact not_twoK2 h2K2 (hf1.2 3 (by decide)) hbt2
              (c5F_nadj_c5T_succ hK4 f hf1 ht2) hf1b
              (fun h ↦ ht2.2.2.2.2 h.symm) (fun h ↦ hb.1.2.2.1 h.symm)
        have hA3M_nA2nF0 : ∀ a ∈ c5AM f u 3, ∀ b ∈ A2_nF0, ¬ G.Adj a b := fun a ha b hb hab ↦ by
          have hf1b : ¬ G.Adj f1 b := fun h ↦
            not_K4 hK4 (c5F_adj_c5T_two h2K2 f hf1 ht3) h (hf1.2 3 (by decide))
              (hA2nF0_adj_T3 b hb).symm ht3.1 hb.1.1.2.1
          exact not_twoK2 h2K2 hab (hf1.2 0 (by decide))
            (fun h ↦ c5F_nadj_c5AM_two h2K2 hK4 f hu hf1 ha h.symm) ha.1.2.2.2.1
            (fun h ↦ hf1b h.symm) hb.1.1.2.2.2.2
        let C0 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 2 ∨ v ∈ c5F f 1}
        let C1 : Set V := {v | v ∈ c5AN f u 1 ∨ v ∈ c5AN f u 3 ∨ v ∈ c5ZN f u ∨ v ∈ c5AM f u 1}
        let C2 : Set V := {v | v ∈ c5F f 0 ∨ v ∈ c5AM f u 3 ∨ v ∈ c5AM f u 0 ∨ v ∈ c5T f 1 ∨
          v ∈ c5T f 4 ∨ v ∈ c5AN f u 0 ∨ v ∈ A2_nF0 ∨ v ∈ c5ZM f u}
        let C3 : Set V := {v | v ∈ c5T f 3 ∨ v ∈ c5AN f u 4 ∨ v ∈ A2_nT3}
        refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
        · intro v
          rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
          · by_cases huv : G.Adj u v
            · exact .inr (.inl (.inr (.inr (.inl ⟨hvZ, huv⟩))))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvZ, huv⟩)))))))))
          · by_cases huv : G.Adj u v
            · fin_cases i
              · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))))
              · exact .inr (.inl (.inl ⟨hvA, huv⟩))
              · rcases hA2_split v ⟨hvA, huv⟩ with h2 | h2
                · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h2)))))))))
                · exact .inr (.inr (.inr (.inr (.inr h2))))
              · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
              · exact .inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))
            · fin_cases i
              · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨hvA, huv⟩)))))
              · exact .inr (.inl (.inr (.inr (.inr ⟨hvA, huv⟩))))
              · exact (hA2M_e v ⟨hvA, huv⟩).elim
              · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
              · exact (hA4M_e v ⟨hvA, huv⟩).elim
          · fin_cases i
            · exact .inl (.inr (.inl hvT))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl hvT))))))
            · exact .inl (.inr (.inr (.inl hvT)))
            · exact .inr (.inr (.inr (.inl hvT)))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl hvT)))))))
          · fin_cases i
            · exact .inr (.inr (.inl (.inl hvF)))
            · exact .inl (.inr (.inr (.inr hvF)))
            · exact absurd hvF (by
            change v ∉ c5F f 2; rw [hF234 2 (by decide) (by decide)]; exact Set.notMem_empty _)
            · exact absurd hvF (by
            change v ∉ c5F f 3; rw [hF234 3 (by decide) (by decide)]; exact Set.notMem_empty _)
            · exact absurd hvF (by
            change v ∉ c5F f 4; rw [hF234 4 (by decide) (by decide)]; exact Set.notMem_empty _)
          · exact .inl (.inl hvU)
        · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
          · exact c5U_indep hK4 f hx hy hne hxy
          · exact u_nadj_c5T hK4 f hx hy hxy
          · exact u_nadj_c5T hK4 f hx hy hxy
          · exact u_nadj_c5F hK4 f hx hy hxy
          · exact u_nadj_c5T hK4 f hy hx hxy.symm
          · exact c5T_indep hK4 f 0 hx hy hne hxy
          · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
          · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
          · exact u_nadj_c5T hK4 f hy hx hxy.symm
          · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
          · exact c5T_indep hK4 f 2 hx hy hne hxy
          · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
          · exact u_nadj_c5F hK4 f hy hx hxy.symm
          · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
          · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
          · exact c5F_indep hK4 f 1 hx hy hne hxy
        · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_two hK4 f hu hx hy hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
          · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact hA1M_nA3N y hy x hx hxy.symm
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact hA1M_nA3N x hx y hy hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
        · rintro x (hx | hx | hx | hx | hx | hx | hx | hx)
            y (hy | hy | hy | hy | hy | hy | hy | hy) hne hxy
          · exact c5F_indep hK4 f 0 hx hy hne hxy
          · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hx hy hxy
          · exact hF0_A0 x hx y hy.1 hxy
          · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
          · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
          · exact hF0_A0 x hx y hy.1 hxy
          · exact hy.2 x hx hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_F f hx) hxy.symm
          · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hy hx hxy.symm
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact hAM_A0 3 (.inr rfl) x hx y hy hxy
          · exact hA3M_nA2nF0 x hx y hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact hF0_A0 y hy x hx.1 hxy.symm
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
          · exact hA0M_nA2nF0 x hx y hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_indep hK4 f 1 hx hy hne hxy
          · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
          · exact hT1_A0 x hx y hy.1 hxy
          · exact hA2nF0_nT1 y hy x hx hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
          · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
          · exact c5T_indep hK4 f 4 hx hy hne hxy
          · exact hT4_A0 x hx y hy.1 hxy
          · exact hA2nF0_nT4 y hy x hx hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
          · exact hF0_A0 y hy x hx.1 hxy.symm
          · exact hAM_A0 3 (.inr rfl) y hy x hx hxy.symm
          · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
          · exact hT1_A0 y hy x hx.1 hxy.symm
          · exact hT4_A0 y hy x hx.1 hxy.symm
          · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_two hK4 f hu hx hy.1 hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact hx.2 y hy hxy.symm
          · exact hA3M_nA2nF0 y hy x hx hxy.symm
          · exact hA0M_nA2nF0 y hy x hx hxy.symm
          · exact hA2nF0_nT1 x hx y hy hxy
          · exact hA2nF0_nT4 x hx y hy hxy
          · exact c5AN_nadj_two hK4 f hu hy hx.1 hxy.symm
          · exact c5A_indep h2K2 f 2 hx.1.1 hy.1.1 hne hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1.1) hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_F f hy) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1.1) hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
          · exact c5T_indep hK4 f 3 hx hy hne hxy
          · exact hT3_A4 x hx y hy.1 hxy
          · exact hy.2 x hx hxy
          · exact hT3_A4 y hy x hx.1 hxy.symm
          · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_two hK4 f hu hy.1 hx hxy.symm
          · exact hx.2 y hy hxy.symm
          · exact c5AN_nadj_two hK4 f hu hx.1 hy hxy
          · exact c5A_indep h2K2 f 2 hx.1.1 hy.1.1 hne hxy
      · -- Subcase 2a-2c: A3M ≠ ∅, F1 = ∅
        have hF1_e : ∀ x ∈ c5F f 1, False := fun x hx ↦ hF1 ⟨x, hx⟩
        let C0 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 3}
        let C1 : Set V := {v | v ∈ c5AN f u 2 ∨ v ∈ c5AN f u 4 ∨ v ∈ c5ZN f u}
        let C2 : Set V := {v | v ∈ c5F f 0 ∨ v ∈ c5AM f u 3 ∨ v ∈ c5AM f u 0 ∨ v ∈ c5T f 1 ∨
          v ∈ c5T f 4 ∨ v ∈ c5AN f u 0 ∨ v ∈ A3_nF0 ∨ v ∈ c5ZM f u}
        let C3 : Set V := {v | v ∈ c5T f 2 ∨ v ∈ c5AM f u 1 ∨ v ∈ c5AN f u 1 ∨ v ∈ A3_nT2}
        refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
        · intro v
          rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
          · by_cases huv : G.Adj u v
            · exact .inr (.inl (.inr (.inr ⟨hvZ, huv⟩)))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvZ, huv⟩)))))))))
          · by_cases huv : G.Adj u v
            · fin_cases i
              · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
              · exact .inr (.inl (.inl ⟨hvA, huv⟩))
              · rcases hA3_split v ⟨hvA, huv⟩ with h3 | h3
                · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h3)))))))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr h3)))))
              · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
            · fin_cases i
              · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨hvA, huv⟩)))))
              · exact .inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))
              · exact (hA2M_e v ⟨hvA, huv⟩).elim
              · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
              · exact (hA4M_e v ⟨hvA, huv⟩).elim
          · fin_cases i
            · exact .inl (.inr (.inl hvT))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl hvT))))))
            · exact .inr (.inr (.inr (.inl hvT)))
            · exact .inl (.inr (.inr hvT))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl hvT)))))))
          · fin_cases i
            · exact .inr (.inr (.inl (.inl hvF)))
            · exact (hF1_e v hvF).elim
            · exact absurd hvF (by
            change v ∉ c5F f 2; rw [hF234 2 (by decide) (by decide)]; exact Set.notMem_empty _)
            · exact absurd hvF (by
            change v ∉ c5F f 3; rw [hF234 3 (by decide) (by decide)]; exact Set.notMem_empty _)
            · exact absurd hvF (by
            change v ∉ c5F f 4; rw [hF234 4 (by decide) (by decide)]; exact Set.notMem_empty _)
          · exact .inl (.inl hvU)
        · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
          · exact c5U_indep hK4 f hx hy hne hxy
          · exact u_nadj_c5T hK4 f hx hy hxy
          · exact u_nadj_c5T hK4 f hx hy hxy
          · exact u_nadj_c5T hK4 f hy hx hxy.symm
          · exact c5T_indep hK4 f 0 hx hy hne hxy
          · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
          · exact u_nadj_c5T hK4 f hy hx hxy.symm
          · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
          · exact c5T_indep hK4 f 3 hx hy hne hxy
        · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
          · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_two hK4 f hu hx hy hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact c5AN_nadj_two hK4 f hu hy hx hxy.symm
          · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
          · exact c5ZN_nadj_c5A h2K2 f hy hx.1 hxy.symm
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5ZN_nadj_c5A h2K2 f hx hy.1 hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx | hx | hx | hx | hx | hx | hx)
            y (hy | hy | hy | hy | hy | hy | hy | hy) hne hxy
          · exact c5F_indep hK4 f 0 hx hy hne hxy
          · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hx hy hxy
          · exact hF0_A0 x hx y hy.1 hxy
          · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
          · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
          · exact hF0_A0 x hx y hy.1 hxy
          · exact hy.2 x hx hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_F f hx) hxy.symm
          · exact c5F_nadj_c5AM_three h2K2 hK4 f hu hy hx hxy.symm
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact hAM_A0 3 (.inr rfl) x hx y hy hxy
          · exact c5A_indep h2K2 f 3 hx.1 hy.1.1 hne hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact hF0_A0 y hy x hx.1 hxy.symm
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5AM_nadj_c5AM h2K2 f hu hx hy hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
          · exact hA0M_nA3nF0 x hx y hy hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_indep hK4 f 1 hx hy hne hxy
          · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
          · exact hT1_A0 x hx y hy.1 hxy
          · exact hA3nF0_nT1 y hy x hx hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
          · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
          · exact c5T_indep hK4 f 4 hx hy hne hxy
          · exact hT4_A0 x hx y hy.1 hxy
          · exact hA3nF0_nT4 y hy x hx hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
          · exact hF0_A0 y hy x hx.1 hxy.symm
          · exact hAM_A0 3 (.inr rfl) y hy x hx hxy.symm
          · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
          · exact hT1_A0 y hy x hx.1 hxy.symm
          · exact hT4_A0 y hy x hx.1 hxy.symm
          · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_three hK4 f hu hx hy.1 hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
          · exact hx.2 y hy hxy.symm
          · exact c5A_indep h2K2 f 3 hx.1.1 hy.1 hne hxy
          · exact hA0M_nA3nF0 y hy x hx hxy.symm
          · exact hA3nF0_nT1 x hx y hy hxy
          · exact hA3nF0_nT4 x hx y hy hxy
          · exact c5AN_nadj_three hK4 f hu hy hx.1 hxy.symm
          · exact c5A_indep h2K2 f 3 hx.1.1 hy.1.1 hne hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1.1) hxy.symm
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_F f hy) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
          · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1.1) hxy
          · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
        · rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
          · exact c5T_indep hK4 f 2 hx hy hne hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
          · exact hT2_A1 x hx y hy.1 hxy
          · exact hy.2 x hx hxy
          · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact hA1M_nA3nT2 x hx y hy hxy
          · exact hT2_A1 y hy x hx.1 hxy.symm
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
          · exact c5AN_nadj_two hK4 f hu hx hy.1 hxy
          · exact hx.2 y hy hxy.symm
          · exact hA1M_nA3nT2 y hy x hx hxy.symm
          · exact c5AN_nadj_two hK4 f hu hy hx.1 hxy.symm
          · exact c5A_indep h2K2 f 3 hx.1.1 hy.1.1 hne hxy
    · -- Subcase 2a-2a: A2M = A3M = ∅
      have hA3M_e : ∀ a ∈ c5AM f u 3, False := fun a ha ↦ hA3M ⟨a, ha⟩
      let C0 : Set V := {v | v ∈ c5F f 0 ∨ v ∈ c5T f 1 ∨ v ∈ c5T f 4 ∨ v ∈ c5AM f u 0 ∨
        v ∈ c5AN f u 0 ∨ v ∈ A2_nF0 ∨ v ∈ A3_nF0 ∨ v ∈ ZN_nF0 ∨ v ∈ c5ZM f u}
      let C1 : Set V := {v | v ∈ c5T f 2 ∨ v ∈ c5AM f u 1 ∨ v ∈ c5AN f u 1 ∨ v ∈ A3_nT2 ∨
        v ∈ ZN_nT2}
      let C2 : Set V := {v | v ∈ c5T f 3 ∨ v ∈ c5AM f u 4 ∨ v ∈ c5AN f u 4 ∨ v ∈ A2_nT3 ∨
        v ∈ ZN_nT3}
      let C3 : Set V := {v | v ∈ c5U f ∨ v ∈ c5T f 0 ∨ v ∈ c5F f 1}
      refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
      · intro v
        rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
        · by_cases huv : G.Adj u v
          · rcases hZN_split v ⟨hvZ, huv⟩ with hz | hz | hz
            · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hz))))))))
            · exact .inr (.inl (.inr (.inr (.inr (.inr hz)))))
            · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr hz))))))
          · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hvZ, huv⟩))))))))
        · by_cases huv : G.Adj u v
          · fin_cases i
            · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨hvA, huv⟩)))))
            · exact .inr (.inl (.inr (.inr (.inl ⟨hvA, huv⟩))))
            · rcases hA2_split v ⟨hvA, huv⟩ with h2 | h2
              · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h2))))))
              · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl h2))))))
            · rcases hA3_split v ⟨hvA, huv⟩ with h3 | h3
              · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h3)))))))
              · exact .inr (.inl (.inr (.inr (.inr (.inl h3)))))
            · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨hvA, huv⟩)))))
          · fin_cases i
            · exact .inl (.inr (.inr (.inr (.inl ⟨hvA, huv⟩))))
            · exact .inr (.inl (.inr (.inl ⟨hvA, huv⟩)))
            · exact (hA2M_e v ⟨hvA, huv⟩).elim
            · exact (hA3M_e v ⟨hvA, huv⟩).elim
            · exact .inr (.inr (.inl (.inr (.inl ⟨hvA, huv⟩))))
        · fin_cases i
          · exact .inr (.inr (.inr (.inr (.inl hvT))))
          · exact .inl (.inr (.inl hvT))
          · exact .inr (.inl (.inl hvT))
          · exact .inr (.inr (.inl (.inl hvT)))
          · exact .inl (.inr (.inr (.inl hvT)))
        · fin_cases i
          · exact .inl (.inl hvF)
          · exact .inr (.inr (.inr (.inr (.inr hvF))))
          · exact absurd hvF (by
            change v ∉ c5F f 2; rw [hF234 2 (by decide) (by decide)]; exact Set.notMem_empty _)
          · exact absurd hvF (by
            change v ∉ c5F f 3; rw [hF234 3 (by decide) (by decide)]; exact Set.notMem_empty _)
          · exact absurd hvF (by
            change v ∉ c5F f 4; rw [hF234 4 (by decide) (by decide)]; exact Set.notMem_empty _)
        · exact .inr (.inr (.inr (.inl hvU)))
      · rintro x (hx | hx | hx | hx | hx | hx | hx | hx | hx)
          y (hy | hy | hy | hy | hy | hy | hy | hy | hy) hne hxy
        · exact c5F_indep hK4 f 0 hx hy hne hxy
        · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
        · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
        · exact hF0_A0 x hx y hy.1 hxy
        · exact hF0_A0 x hx y hy.1 hxy
        · exact hy.2 x hx hxy
        · exact hy.2 x hx hxy
        · exact hy.2 x hx hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_F f hx) hxy.symm
        · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
        · exact c5T_indep hK4 f 1 hx hy hne hxy
        · exact c5T_nadj_two h2K2 hK4 f hu hy hx hxy.symm
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
        · exact hT1_A0 x hx y hy.1 hxy
        · exact hA2nF0_nT1 y hy x hx hxy.symm
        · exact hA3nF0_nT1 y hy x hx hxy.symm
        · exact hZNnF0_nT1 y hy x hx hxy.symm
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
        · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
        · exact c5T_nadj_two h2K2 hK4 f hu hx hy hxy
        · exact c5T_indep hK4 f 4 hx hy hne hxy
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
        · exact hT4_A0 x hx y hy.1 hxy
        · exact hA2nF0_nT4 y hy x hx hxy.symm
        · exact hA3nF0_nT4 y hy x hx hxy.symm
        · exact hZNnF0_nT4 y hy x hx hxy.symm
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_T f hx) hxy.symm
        · exact hF0_A0 y hy x hx.1 hxy.symm
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
        · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
        · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
        · exact hA0M_nA2nF0 x hx y hy hxy
        · exact hA0M_nA3nF0 x hx y hy hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
        · exact hF0_A0 y hy x hx.1 hxy.symm
        · exact hT1_A0 y hy x hx.1 hxy.symm
        · exact hT4_A0 y hy x hx.1 hxy.symm
        · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
        · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
        · exact c5AN_nadj_two hK4 f hu hx hy.1 hxy
        · exact c5AN_nadj_three hK4 f hu hx hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1) hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact hA2nF0_nT1 x hx y hy hxy
        · exact hA2nF0_nT4 x hx y hy hxy
        · exact hA0M_nA2nF0 y hy x hx hxy.symm
        · exact c5AN_nadj_two hK4 f hu hy hx.1 hxy.symm
        · exact c5A_indep h2K2 f 2 hx.1.1 hy.1.1 hne hxy
        · exact hA2nF0_nA3nF0 x hx y hy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1.1 hxy.symm
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1.1) hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact hA3nF0_nT1 x hx y hy hxy
        · exact hA3nF0_nT4 x hx y hy hxy
        · exact hA0M_nA3nF0 y hy x hx hxy.symm
        · exact c5AN_nadj_three hK4 f hu hy hx.1 hxy.symm
        · exact hA2nF0_nA3nF0 y hy x hx
        · exact c5A_indep h2K2 f 3 hx.1.1 hy.1.1 hne hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1.1 hxy.symm
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hy (c5_not_mem_U_of_A f hx.1.1) hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact hZNnF0_nT1 x hx y hy hxy
        · exact hZNnF0_nT4 x hx y hy hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1.1 hxy
        · exact c5Z_indep h2K2 f hx.1.1 hy.1.1 hne hxy
        · exact c5Z_indep h2K2 f hx.1.1 hy.1 hne hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_F f hy) hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_T f hy) hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1) hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1.1) hxy
        · exact c5ZM_nadj_nonU h2K2 hK4 f hu hx (c5_not_mem_U_of_A f hy.1.1) hxy
        · exact c5Z_indep h2K2 f hx.1 hy.1.1 hne hxy
        · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
      · rintro x (hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy) hne hxy
        · exact c5T_indep hK4 f 2 hx hy hne hxy
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
        · exact hT2_A1 x hx y hy.1 hxy
        · exact hy.2 x hx hxy
        · exact hy.2 x hx hxy
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
        · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
        · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
        · exact hA1M_nA3nT2 x hx y hy hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
        · exact hT2_A1 y hy x hx.1 hxy.symm
        · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
        · exact c5A_indep h2K2 f 1 hx.1 hy.1 hne hxy
        · exact c5AN_nadj_two hK4 f hu hx hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact hA1M_nA3nT2 y hy x hx hxy.symm
        · exact c5AN_nadj_two hK4 f hu hy hx.1 hxy.symm
        · exact c5A_indep h2K2 f 3 hx.1.1 hy.1.1 hne hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1.1 hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1.1 hxy
        · exact c5Z_indep h2K2 f hx.1.1 hy.1.1 hne hxy
      · rintro x (hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy) hne hxy
        · exact c5T_indep hK4 f 3 hx hy hne hxy
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hx hy (by decide) hxy
        · exact hT3_A4 x hx y hy.1 hxy
        · exact hy.2 x hx hxy
        · exact hy.2 x hx hxy
        · exact c5T_nadj_c5AM_ne h2K2 hK4 f hu hy hx (by decide) hxy.symm
        · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
        · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
        · exact hA4M_nA2nT3 x hx y hy hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
        · exact hT3_A4 y hy x hx.1 hxy.symm
        · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
        · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
        · exact c5AN_nadj_two hK4 f hu hy.1 hx hxy.symm
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact hA4M_nA2nT3 y hy x hx hxy.symm
        · exact c5AN_nadj_two hK4 f hu hx.1 hy hxy
        · exact c5A_indep h2K2 f 2 hx.1.1 hy.1.1 hne hxy
        · exact c5ZN_nadj_c5A h2K2 f hy.1 hx.1.1 hxy.symm
        · exact hx.2 y hy hxy.symm
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1 hxy
        · exact c5ZN_nadj_c5A h2K2 f hx.1 hy.1.1 hxy
        · exact c5Z_indep h2K2 f hx.1.1 hy.1.1 hne hxy
      · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
        · exact c5U_indep hK4 f hx hy hne hxy
        · exact u_nadj_c5T hK4 f hx hy hxy
        · exact u_nadj_c5F hK4 f hx hy hxy
        · exact u_nadj_c5T hK4 f hy hx hxy.symm
        · exact c5T_indep hK4 f 0 hx hy hne hxy
        · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
        · exact u_nadj_c5F hK4 f hy hx hxy.symm
        · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
        · exact c5F_indep hK4 f 1 hx hy hne hxy

end WheelFiveBase

end PaperLib.SimpleGraph

module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.TwoDipathColoring
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Comprehensive Digraphs and Orientation Patterns

This module develops orientation pattern matching and `(k, t)`-comprehensive digraphs for directed
graphs (`Digraph V`):

1. **Orientation patterns (`Digraph.MatchesPattern`, `Digraph.orientationPattern`)**:
   matching a vertex `z` against a prescribed `{true, false}` orientation pattern on a finite set
   `U`, disjointness of opposing extensions on oriented digraphs, and `orientationPattern` encoding
   both injective prefixes and `2`-dipath color classes.
2. **`(k, t)`-comprehensive digraphs (`Digraph.IsComprehensive`)**:
   pattern-counting characterizations (`isComprehensive_iff_ncard`,
   `isComprehensive_iff_fintype`, `isComprehensive_two_one_iff_forall_ne`), isomorphism and
   reversal invariance, and finite loopless vertex-cardinality lower bounds
   (`IsComprehensive.card_ge_add_of_isLoopless`).
3. **Canonical tournament and multipartite orientation witnesses**:
   `Digraph.paleySeven` as a `(2, 1)`-comprehensive non-`(2, 2)`-comprehensive tournament on
   `Multiplicative (ZMod 7)`, and `Digraph.cycleFourEquipartite` as an orientation of
   `SimpleGraph.completeEquipartiteGraph 2 2`.

## Main declarations

- `Digraph.MatchesPattern`, `Digraph.orientationPattern`,
  `Digraph.IsOriented.matchesPattern_disjoint_insert`,
  `Digraph.MatchesPattern.adj_and_adj_of_orientationPattern`
- `Digraph.IsComprehensive`, `Digraph.isComprehensive_iff_ncard`,
  `Digraph.isComprehensive_iff_fintype`, `Digraph.isComprehensive_two_one_iff_forall_ne`,
  `Digraph.Iso.isComprehensive_iff`, `Digraph.isComprehensive_reverse_iff`,
  `Digraph.IsComprehensive.card_ge_add_of_isLoopless`
- `Digraph.paleySeven`, `Digraph.isTournament_paleySeven`,
  `Digraph.isComprehensive_two_one_paleySeven`, `Digraph.not_isComprehensive_two_two_paleySeven`,
  `Digraph.cycleFourEquipartite`, `Digraph.isOrientationOf_cycleFourEquipartite`

## References

* Alexander Clow, Ladislav Stacho, *Oriented Colouring Graphs of Bounded Degree and Degeneracy*,
  arXiv:2304.09320 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Orientation Patterns -/

section OrientationPatterns
variable {V W α : Type*}

/-- Vertex `z` matches the orientation pattern `a : V → Bool` on `U : Finset V` in `D` if
`D.Adj z u` whenever `a u = true` and `D.Adj u z` whenever `a u = false`, for all `u ∈ U`. -/
def MatchesPattern (D : Digraph V) (U : Finset V) (z : V) (a : V → Bool) : Prop :=
  ∀ u ∈ U, if a u then D.Adj z u else D.Adj u z

/-- Definitional expansion of `Digraph.MatchesPattern`. -/
lemma matchesPattern_def (D : Digraph V) (U : Finset V) (z : V) (a : V → Bool) :
    D.MatchesPattern U z a = ∀ u ∈ U, if a u then D.Adj z u else D.Adj u z := rfl

/-- Logical characterization of `Digraph.MatchesPattern`. -/
@[simp, grind =]
theorem matchesPattern_iff {D : Digraph V} {U : Finset V} {z : V} {a : V → Bool} :
    D.MatchesPattern U z a ↔ ∀ u ∈ U, if a u then D.Adj z u else D.Adj u z := .rfl

/-- Decidable instance for `Digraph.MatchesPattern` when `D.Adj` is decidable. -/
instance instDecidableMatchesPattern {D : Digraph V} [DecidableRel D.Adj]
    (U : Finset V) (z : V) (a : V → Bool) : Decidable (D.MatchesPattern U z a) :=
  decidable_of_iff' _ matchesPattern_iff

/-- In a loopless digraph, any vertex `z` matching a pattern on `U` lies outside `U`. -/
theorem MatchesPattern.notMem_of_isLoopless {D : Digraph V} (hD : D.IsLoopless)
    {U : Finset V} {z : V} {a : V → Bool} (hz : D.MatchesPattern U z a) : z ∉ U := by
  intro hzU
  have hzz := hz z hzU
  cases h : a z <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hzz <;>
    exact hD.not_adj_self z hzz

/-- Pattern matching is antitone with respect to finset inclusion on `U`. -/
theorem MatchesPattern.anti_finset {D : Digraph V} {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂)
    {z : V} {a : V → Bool} (hz : D.MatchesPattern U₂ z a) : D.MatchesPattern U₁ z a :=
  fun _ hu ↦ hz _ (hsub hu)

/-- Pattern matching is monotone with respect to spanning subdigraph inclusion. -/
theorem MatchesPattern.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {U : Finset V} {z : V}
    {a : V → Bool} (hz : D₁.MatchesPattern U z a) : D₂.MatchesPattern U z a := by
  intro u hu
  have h := hz u hu
  cases ha : a u <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact hle h

/-- Digraph homomorphisms push forward pattern matching onto `U.image f`. -/
theorem MatchesPattern.of_hom [DecidableEq W] {D : Digraph V} {E : Digraph W} (f : D.Hom E)
    {U : Finset V} {z : V} {b : W → Bool} (hz : D.MatchesPattern U z (b ∘ f)) :
    E.MatchesPattern (U.image f) (f z) b := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  have h := hz u hu
  cases hb : b (f u) <;> simp only [comp_apply, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact f.map_rel h

/-- Digraph embeddings preserve and reflect pattern matching onto `U.map e.toEmbedding`. -/
theorem MatchesPattern.map_embedding {D : Digraph V} {E : Digraph W} (e : D.Embedding E)
    {U : Finset V} {z : V} {b : W → Bool} :
    E.MatchesPattern (U.map e.toEmbedding) (e z) b ↔ D.MatchesPattern U z (b ∘ e) := by
  refine ⟨fun hz u hu ↦ ?_, fun hz w hw ↦ ?_⟩
  · have h := hz (e u) (Finset.mem_map_of_mem e.toEmbedding hu)
    cases hb : b (e u) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, comp_apply] at h ⊢
    · exact (e.map_rel_iff).mp h
    · exact (e.map_rel_iff).mp h
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    have h := hz u hu
    cases hb : b (e u) <;> simp only [comp_apply, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact e.map_rel_iff.mpr h
    · exact e.map_rel_iff.mpr h

/-- Reversing all arcs negates the orientation pattern. -/
theorem MatchesPattern.reverse_iff {D : Digraph V} {U : Finset V} {z : V} {a : V → Bool} :
    D.reverse.MatchesPattern U z (fun v ↦ !(a v)) ↔ D.MatchesPattern U z a := by
  simp only [matchesPattern_iff, reverse_adj]
  refine forall₂_congr fun u _ ↦ ?_
  cases a u <;> simp

/-- In an oriented digraph, extending a pattern at `u` by `true` versus `false` yields disjoint
sets of matching vertices. -/
theorem IsOriented.matchesPattern_disjoint_insert [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (U : Finset V) (u : V) (a : V → Bool) :
    Disjoint {z : V | D.MatchesPattern (insert u U) z (Function.update a u true)}
      {z : V | D.MatchesPattern (insert u U) z (Function.update a u false)} := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h1 := hz1 u (Finset.mem_insert_self u U)
  have h2 := hz2 u (Finset.mem_insert_self u U)
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2
  exact hD h1 h2

/-- When `u ∉ U`, matching an extended pattern on `insert u U` implies matching `a` on `U`. -/
theorem matchesPattern_insert_update_subset [DecidableEq V] {D : Digraph V} {U : Finset V}
    {u : V} (hu : u ∉ U) (a : V → Bool) (b : Bool) :
    {z : V | D.MatchesPattern (insert u U) z (Function.update a u b)} ⊆
      {z : V | D.MatchesPattern U z a} := by
  intro z hz v hv
  have hne : v ≠ u := fun heq ↦ hu (heq ▸ hv)
  simpa [Function.update_of_ne hne] using hz v (Finset.mem_insert_of_mem hv)

/-- Orientation pattern on `W` induced by a vertex `x : V`, a finite neighbor set `A : Finset V`,
and a map `h : V → W`: assigns `true` to `y` iff some `u ∈ A` with `h u = y` has `D.Adj x u`. -/
noncomputable def orientationPattern (D : Digraph V) (A : Finset V) (x : V) (h : V → W) :
    W → Bool :=
  let _ := Classical.propDecidable
  fun y ↦ decide (∃ u ∈ A, h u = y ∧ D.Adj x u)

/-- Definitional expansion of `Digraph.orientationPattern`. -/
lemma orientationPattern_def (D : Digraph V) (A : Finset V) (x : V) (h : V → W) :
    D.orientationPattern A x h =
      let _ := Classical.propDecidable
      fun y ↦ decide (∃ u ∈ A, h u = y ∧ D.Adj x u) := rfl

@[simp, grind =]
theorem orientationPattern_eq_true_iff {D : Digraph V} {A : Finset V} {x : V} {h : V → W}
    {y : W} : D.orientationPattern A x h y = true ↔ ∃ u ∈ A, h u = y ∧ D.Adj x u := by
  classical simp [orientationPattern]

@[simp, grind =]
theorem orientationPattern_eq_false_iff {D : Digraph V} {A : Finset V} {x : V} {h : V → W}
    {y : W} : D.orientationPattern A x h y = false ↔ ∀ u ∈ A, h u = y → ¬ D.Adj x u := by
  classical simp [orientationPattern]

/-- Outgoing arcs `D.Adj x u` for `u ∈ A` evaluate `orientationPattern` to `true` at `h u`. -/
theorem orientationPattern_apply_eq_true_of_adj {D : Digraph V} {A : Finset V} {x : V}
    {h : V → W} {u : V} (hu : u ∈ A) (hxu : D.Adj x u) :
    D.orientationPattern A x h (h u) = true :=
  orientationPattern_eq_true_iff.mpr ⟨u, hu, rfl, hxu⟩

/-- Under fiber orientation compatibility on `A`, incoming arcs `D.Adj u x` evaluate
`orientationPattern` to `false` at `h u`. -/
theorem orientationPattern_apply_eq_false_of_adj {D : Digraph V} {A : Finset V} {x : V}
    {h : V → W} (hcompat : ∀ u ∈ A, ∀ w ∈ A, h u = h w → ¬ (D.Adj x u ∧ D.Adj w x))
    {u : V} (hu : u ∈ A) (hux : D.Adj u x) :
    D.orientationPattern A x h (h u) = false :=
  orientationPattern_eq_false_iff.mpr fun w hw hwu hxw ↦ hcompat w hw u hu hwu ⟨hxw, hux⟩

/-- Under adjacency dichotomy and fiber orientation compatibility at `u ∈ A`,
`orientationPattern` evaluates to `true` at `h u` if and only if `D.Adj x u`. -/
theorem orientationPattern_eq_true_iff_of_adj_or_adj {D : Digraph V} {A : Finset V} {x : V}
    {h : V → W} (hcompat : ∀ u ∈ A, ∀ w ∈ A, h u = h w → ¬ (D.Adj x u ∧ D.Adj w x))
    {u : V} (hu : u ∈ A) (hadj : D.Adj x u ∨ D.Adj u x) :
    D.orientationPattern A x h (h u) = true ↔ D.Adj x u := by
  refine ⟨fun ht ↦ ?_, orientationPattern_apply_eq_true_of_adj hu⟩
  obtain ⟨w, hw, hwu, hxw⟩ := orientationPattern_eq_true_iff.mp ht
  exact hadj.resolve_right fun hux ↦ hcompat w hw u hu hwu ⟨hxw, hux⟩

/-- Under adjacency dichotomy and fiber orientation compatibility at `u ∈ A`,
`orientationPattern` evaluates to `false` at `h u` if and only if `D.Adj u x`. -/
theorem orientationPattern_eq_false_iff_of_adj_or_adj {D : Digraph V} {A : Finset V} {x : V}
    {h : V → W} (hcompat : ∀ u ∈ A, ∀ w ∈ A, h u = h w → ¬ (D.Adj x u ∧ D.Adj w x))
    {u : V} (hu : u ∈ A) (hadj : D.Adj x u ∨ D.Adj u x) :
    D.orientationPattern A x h (h u) = false ↔ D.Adj u x := by
  refine ⟨fun hf ↦ ?_, orientationPattern_apply_eq_false_of_adj hcompat hu⟩
  exact hadj.resolve_left (orientationPattern_eq_false_iff.mp hf u hu rfl)

/-- Injectivity of `h` on `A` in an oriented digraph yields orientation compatibility at `x`. -/
theorem IsOriented.not_adj_and_adj_of_injOn {D : Digraph V} (hD : D.IsOriented)
    {A : Finset V} {h : V → W} (hinj : Set.InjOn h (A : Set V)) (x : V) :
    ∀ u ∈ A, ∀ w ∈ A, h u = h w → ¬ (D.Adj x u ∧ D.Adj w x) := by
  intro u hu w hw heq ⟨hxu, hwx⟩
  obtain rfl : u = w := hinj hu hw heq
  exact hD hxu hwx

/-- Factoring `h` through a `2`-dipath coloring yields orientation compatibility at `x`. -/
theorem IsTwoDipathColoring.not_adj_and_adj_of_comp {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) {A : Finset V} {h : V → W}
    (hfac : ∀ u ∈ A, ∀ w ∈ A, h u = h w → c u = c w) (x : V) :
    ∀ u ∈ A, ∀ w ∈ A, h u = h w → ¬ (D.Adj x u ∧ D.Adj w x) := by
  intro u hu w hw heq ⟨hxu, hwx⟩
  exact hc.ne_of_twoDipath hwx hxu (hfac u hu w hw heq).symm

/-- Matching `D.orientationPattern A x h` on `U' ⊇ h(A)` transfers all arcs between `x` and
`A` to arcs between `z` and `h(A)` in `E`. -/
theorem MatchesPattern.adj_and_adj_of_orientationPattern {D : Digraph V} {E : Digraph W}
    {A : Finset V} {U' : Finset W} {x : V} {z : W} {h : V → W}
    (hcompat : ∀ u ∈ A, ∀ w ∈ A, h u = h w → ¬ (D.Adj x u ∧ D.Adj w x))
    (hU' : ∀ u ∈ A, h u ∈ U') (hz : E.MatchesPattern U' z (D.orientationPattern A x h)) :
    ∀ u ∈ A, (D.Adj x u → E.Adj z (h u)) ∧ (D.Adj u x → E.Adj (h u) z) := by
  intro u hu
  have hm := hz (h u) (hU' u hu)
  constructor
  · intro hxu
    simpa only [orientationPattern_apply_eq_true_of_adj hu hxu, ↓reduceIte] using hm
  · intro hux
    simpa only [orientationPattern_apply_eq_false_of_adj hcompat hu hux, Bool.false_eq_true,
      ↓reduceIte] using hm

end OrientationPatterns

/-! ### 2. `(k, t)`-Comprehensive Digraphs -/

section Comprehensive
variable {V W : Type*}

/-- A digraph `T` is `(k, t)`-comprehensive if every `k`-element vertex subset `U` and every
pattern `a : V → Bool` is matched by at least `t` vertices (`Set.encard`) in `T`. -/
def IsComprehensive (T : Digraph V) (k t : ℕ) : Prop :=
  ∀ U : Finset V, #U = k → ∀ a : V → Bool, (t : ℕ∞) ≤ {z : V | T.MatchesPattern U z a}.encard

/-- Definitional expansion of `Digraph.IsComprehensive`. -/
lemma isComprehensive_def (T : Digraph V) (k t : ℕ) :
    T.IsComprehensive k t =
      ∀ U : Finset V, #U = k → ∀ a : V → Bool,
        (t : ℕ∞) ≤ {z : V | T.MatchesPattern U z a}.encard := rfl

/-- Logical characterization of `Digraph.IsComprehensive`. -/
@[grind =]
theorem isComprehensive_iff {T : Digraph V} {k t : ℕ} :
    T.IsComprehensive k t ↔
      ∀ U : Finset V, #U = k → ∀ a : V → Bool,
        (t : ℕ∞) ≤ {z : V | T.MatchesPattern U z a}.encard := .rfl

/-- On finite vertex types, `(k, t)`-comprehensiveness compares `t` against `Set.ncard`. -/
theorem isComprehensive_iff_ncard [Finite V] {T : Digraph V} {k t : ℕ} :
    T.IsComprehensive k t ↔
      ∀ U : Finset V, #U = k → ∀ a : V → Bool,
        t ≤ {z : V | T.MatchesPattern U z a}.ncard := by
  refine forall₃_congr fun U _ a ↦ ?_
  have hfin : ({z : V | T.MatchesPattern U z a} : Set V).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq, Nat.cast_le]

/-- On `Fintype V` with decidable adjacency, `(k, t)`-comprehensiveness compares `t` against
filtered finset cardinalities. -/
theorem isComprehensive_iff_fintype {T : Digraph V} [Fintype V] [DecidableRel T.Adj]
    {k t : ℕ} :
    T.IsComprehensive k t ↔
      ∀ U : Finset V, #U = k → ∀ a : V → Bool,
        t ≤ #{z : V | T.MatchesPattern U z a} := by
  rw [isComprehensive_iff_ncard]
  refine forall₃_congr fun U _ a ↦ ?_
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]

/-- `(2, 1)`-comprehensiveness is equivalent to realizing all four patterns on every ordered pair
of distinct vertices. -/
theorem isComprehensive_two_one_iff_forall_ne {T : Digraph V} :
    T.IsComprehensive 2 1 ↔
      ∀ u v : V, u ≠ v → ∀ b₁ b₂ : Bool,
        ∃ z : V, (if b₁ then T.Adj z u else T.Adj u z) ∧
          (if b₂ then T.Adj z v else T.Adj v z) := by
  classical
  refine ⟨fun h u v huv b₁ b₂ ↦ ?_, fun h U hU a ↦ ?_⟩
  · have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have he := h {u, v} hpair (fun w ↦ if w = u then b₁ else b₂)
    rw [Nat.cast_one, Set.one_le_encard_iff_nonempty] at he
    obtain ⟨z, hz⟩ := he
    refine ⟨z, ?_, ?_⟩
    · simpa using hz u (Finset.mem_insert_self u {v})
    · simpa [huv.symm] using hz v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  · rw [Finset.card_eq_two] at hU
    obtain ⟨u, v, huv, hUeq⟩ := hU
    subst hUeq
    obtain ⟨z, hz1, hz2⟩ := h u v huv (a u) (a v)
    rw [Nat.cast_one, Set.one_le_encard_iff_nonempty]
    refine ⟨z, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hz1
    · rw [Finset.mem_singleton.mp hw']; exact hz2

/-- Downward monotonicity of `IsComprehensive` in the multiplicity parameter `t`. -/
theorem IsComprehensive.mono_right {T : Digraph V} {k t t' : ℕ} (h : T.IsComprehensive k t)
    (hle : t' ≤ t) : T.IsComprehensive k t' := fun U hU a ↦
  (Nat.cast_le.mpr hle).trans (h U hU a)

private lemma isComprehensive_of_iso {X Y : Type*} {G : Digraph X} {H : Digraph Y}
    (ψ : G.Iso H) {k t : ℕ} (hG : G.IsComprehensive k t) : H.IsComprehensive k t := by
  intro U hU b
  let U' : Finset X := U.map ψ.symm.toEquiv.toEmbedding
  have hU' : #U' = k := by simpa [U'] using hU
  have himg : ψ '' {z : X | G.MatchesPattern U' z (b ∘ ψ)} =
      {w : Y | H.MatchesPattern U w b} := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨ψ.symm w, fun u hu ↦ ?_, ψ.apply_symm_apply w⟩⟩
    · rintro ⟨z, hz, rfl⟩ u hu
      have h := hz (ψ.symm u) (Finset.mem_map_of_mem _ hu)
      cases hb : b u <;> simp only [comp_apply, RelIso.apply_symm_apply, hb,
        Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> simpa using ψ.map_rel_iff.mpr h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
      have h := hw v hv
      change if b (ψ (ψ.symm v)) = true then G.Adj (ψ.symm w) (ψ.symm v)
        else G.Adj (ψ.symm v) (ψ.symm w)
      cases hb : b v <;> simp only [RelIso.apply_symm_apply, hb,
        Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact ψ.symm.map_rel_iff.mpr h
  rw [← himg, ψ.injective.encard_image]
  exact hG U' hU' (b ∘ ψ)

/-- Digraph isomorphisms preserve and reflect `(k, t)`-comprehensiveness. -/
theorem Iso.isComprehensive_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k t : ℕ} :
    D.IsComprehensive k t ↔ E.IsComprehensive k t :=
  ⟨isComprehensive_of_iso φ, isComprehensive_of_iso φ.symm⟩

/-- Arc reversal preserves and reflects `(k, t)`-comprehensiveness. -/
theorem isComprehensive_reverse_iff {T : Digraph V} {k t : ℕ} :
    T.reverse.IsComprehensive k t ↔ T.IsComprehensive k t := by
  constructor <;> intro h U hU a
  · have h' := h U hU (fun v ↦ !(a v))
    simpa only [MatchesPattern.reverse_iff] using h'
  · have h' := h U hU (fun v ↦ !(a v))
    convert h' using 2
    ext z
    exact MatchesPattern.reverse_iff.symm

/-- On a finite loopless `(k, t)`-comprehensive digraph with `k ≤ |V|`, `k + t ≤ |V|`. -/
theorem IsComprehensive.card_ge_add_of_isLoopless [Fintype V] {T : Digraph V}
    (hT : T.IsLoopless) {k t : ℕ} (hcard : k ≤ Fintype.card V) (hcomp : T.IsComprehensive k t) :
    k + t ≤ Fintype.card V := by
  classical
  obtain ⟨U, -, hU⟩ := Finset.univ.exists_subset_card_eq (by simpa using hcard)
  let S : Finset V := Finset.univ.filter fun z ↦ T.MatchesPattern U z (fun _ ↦ true)
  have ht : t ≤ #S := by
    have he := hcomp U hU (fun _ ↦ true)
    have hcoe : (S : Set V) = {z : V | T.MatchesPattern U z (fun _ ↦ true)} := by
      ext z; simp [S]
    rwa [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at he
  have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun z hzU hzS ↦
    MatchesPattern.notMem_of_isLoopless hT (Finset.mem_filter.mp hzS).2 hzU
  calc k + t ≤ #U + #S := by omega
    _ = #(U ∪ S) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

end Comprehensive

/-! ### 3. Tournament and Multipartite Orientation Witnesses -/

section Witnesses
variable {V : Type*}

private lemma isComprehensive_two_one_of_isVertexTransitive {T : Digraph V}
    (hvt : T.IsVertexTransitive) (u₀ : V)
    (hcheck : ∀ v : V, v ≠ u₀ → ∀ b₁ b₂ : Bool,
      ∃ z : V, (if b₁ then T.Adj z u₀ else T.Adj u₀ z) ∧
        (if b₂ then T.Adj z v else T.Adj v z)) :
    T.IsComprehensive 2 1 := by
  rw [isComprehensive_two_one_iff_forall_ne]
  intro u v huv b₁ b₂
  obtain ⟨φ, hφ⟩ := hvt u u₀
  obtain ⟨z, hz1, hz2⟩ := hcheck (φ v) (hφ ▸ φ.injective.ne huv.symm) b₁ b₂
  refine ⟨φ.symm z, ?_, ?_⟩
  · cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz1 ⊢
    · rw [← φ.map_rel_iff]; simpa [hφ] using hz1
    · rw [← φ.map_rel_iff]; simpa [hφ] using hz1
  · cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz2 ⊢
    · rw [← φ.map_rel_iff]; simpa using hz2
    · rw [← φ.map_rel_iff]; simpa using hz2

/-- The Paley tournament on `Multiplicative (ZMod 7)` with quadratic-residue connection set
`{1, 2, 4}`. -/
def paleySeven : Digraph (Multiplicative (ZMod 7)) :=
  cayley (Multiplicative (ZMod 7))
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4}

/-- Definitional expansion of `Digraph.paleySeven`. -/
lemma paleySeven_def :
    paleySeven =
      cayley (Multiplicative (ZMod 7))
        {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4} := rfl

/-- Adjacency characterization for `Digraph.paleySeven`. -/
@[simp, grind =]
theorem paleySeven_adj (x y : Multiplicative (ZMod 7)) :
    paleySeven.Adj x y ↔
      x⁻¹ * y = Multiplicative.ofAdd 1 ∨
        x⁻¹ * y = Multiplicative.ofAdd 2 ∨
        x⁻¹ * y = Multiplicative.ofAdd 4 := by
  rw [paleySeven_def, cayley_adj]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Decidable adjacency instance for `Digraph.paleySeven`. -/
instance instDecidableRelPaleySevenAdj : DecidableRel paleySeven.Adj :=
  fun x y ↦ decidable_of_iff' _ (paleySeven_adj x y)

/-- `paleySeven` is a tournament on `Multiplicative (ZMod 7)`. -/
theorem isTournament_paleySeven : paleySeven.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  have hcheck : (¬ paleySeven.Adj 1 1) ∧
      ∀ w : Multiplicative (ZMod 7), w ≠ 1 →
        (paleySeven.Adj 1 w ↔ ¬ paleySeven.Adj w 1) := by decide
  refine ⟨fun x hx ↦ hcheck.1 ?_, fun x y hxy ↦ ?_⟩
  · have φ := cayleyLeftMulIso (Multiplicative (ZMod 7))
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4} x⁻¹
    simpa [paleySeven_def] using φ.map_rel_iff.mpr hx
  · have φ := cayleyLeftMulIso (Multiplicative (ZMod 7))
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4} x⁻¹
    have hne : x⁻¹ * y ≠ 1 := fun heq ↦ hxy (inv_mul_eq_one.mp heq)
    simpa [paleySeven_def, ← φ.map_rel_iff] using hcheck.2 (x⁻¹ * y) hne

/-- `paleySeven` is `(2, 1)`-comprehensive. -/
theorem isComprehensive_two_one_paleySeven : paleySeven.IsComprehensive 2 1 :=
  isComprehensive_two_one_of_isVertexTransitive (isVertexTransitive_cayley _ _) 1 (by decide)

/-- `paleySeven` is not `(2, 2)`-comprehensive. -/
theorem not_isComprehensive_two_two_paleySeven : ¬ paleySeven.IsComprehensive 2 2 := by
  rw [isComprehensive_iff_fintype]
  push Not
  refine ⟨{1, Multiplicative.ofAdd 1}, by decide, fun _ ↦ true, by decide⟩

/-- Oriented $4$-cycle `(0, 0) → (1, 0) → (0, 1) → (1, 1) → (0, 0)` on `Fin 2 × Fin 2`. -/
def cycleFourEquipartite : Digraph (Fin 2 × Fin 2) :=
  ofArcSet {((0, 0), (1, 0)), ((1, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (0, 0))}

/-- Definitional expansion of `Digraph.cycleFourEquipartite`. -/
lemma cycleFourEquipartite_def :
    cycleFourEquipartite =
      ofArcSet {((0, 0), (1, 0)), ((1, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (0, 0))} := rfl

/-- Adjacency characterization for `Digraph.cycleFourEquipartite`. -/
@[simp, grind =]
theorem cycleFourEquipartite_adj (u v : Fin 2 × Fin 2) :
    cycleFourEquipartite.Adj u v ↔
      (u = (0, 0) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (0, 1)) ∨
        (u = (0, 1) ∧ v = (1, 1)) ∨ (u = (1, 1) ∧ v = (0, 0)) := by
  simp [cycleFourEquipartite_def, ofArcSet_adj, Prod.mk.injEq]

/-- Decidable adjacency instance for `Digraph.cycleFourEquipartite`. -/
instance instDecidableRelCycleFourEquipartiteAdj : DecidableRel cycleFourEquipartite.Adj :=
  fun u v ↦ decidable_of_iff' _ (cycleFourEquipartite_adj u v)

/-- `cycleFourEquipartite` is an orientation of `SimpleGraph.completeEquipartiteGraph 2 2`. -/
theorem isOrientationOf_cycleFourEquipartite :
    cycleFourEquipartite.IsOrientationOf (SimpleGraph.completeEquipartiteGraph 2 2) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj,
      SimpleGraph.completeEquipartiteGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

end Witnesses

end Digraph

module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Analysis.Complex.Basic

/-!
# Failure of Kuratowski's Theorem for Infinite Graphs

Kuratowski's theorem characterizes finite planar graphs by the exclusion of topological minors
`K₅` and `K₃,₃`. For infinite graphs this characterization breaks down in two distinct ways, both
established here on PaperLib's canonical `SimpleGraph.IsTopologicallyPlanar` and
`SimpleGraph.IsTopologicalMinor`:

1. **Uncountable obstruction to topological planarity**: any graph on `Set ℂ` (in particular, the
   edgeless graph `⊥ : SimpleGraph (Set ℂ)`) admits no injective vertex placement into `ℂ` by
   Cantor's theorem, hence fails `SimpleGraph.IsTopologicallyPlanar`, while containing no edge and
   therefore no `TK₄`, `TK₅`, or `TK₃,₃`.
2. **Countable obstruction to locally finite planar drawings**: strengthening
   `SimpleGraph.IsPlanarDrawing` to `SimpleGraph.IsLocallyFinitePlanarDrawing` (every point of `ℂ`
   admits a neighborhood meeting only finitely many vertices and finitely many edge traces), the
   one-way infinite ray `rayGraph` on `ℕ` is a countable infinite locally finite planar graph,
   whereas the countable infinite star `infiniteStarGraph` on `Option ℕ` is topologically planar
   (`IsTopologicallyPlanar`) and contains none of `K₄`, `K₅`, `K₃,₃` as topological minors (by
   branch-vertex degree monotonicity `IsTopologicalMinorModel.encard_neighborSet_le`), yet fails
   `IsLocallyFinitePlanar`.

## Main declarations

- `SimpleGraph.not_isTopologicallyPlanar_set_complex`: no graph on `Set ℂ` is topologically planar.
- `SimpleGraph.not_isTopologicalMinor_bot`: no graph with an edge is a topological minor of `⊥`.
- `SimpleGraph.exists_infinite_not_isTopologicallyPlanar_without_kuratowski_and_K4`: existence of
  an infinite nonplanar graph containing no `TK₅`, `TK₃,₃`, or `TK₄`.
- `SimpleGraph.IsLocallyFinitePlanarDrawing`, `SimpleGraph.isLocallyFinitePlanarDrawing_def`,
  `SimpleGraph.isLocallyFinitePlanarDrawing_iff`,
  `SimpleGraph.IsLocallyFinitePlanar`, `SimpleGraph.isLocallyFinitePlanar_def`,
  `SimpleGraph.isLocallyFinitePlanar_iff`: locally finite planar drawings in `ℂ`.
- `SimpleGraph.rayGraph`, `SimpleGraph.rayGraph_isLocallyFinitePlanar`: countable infinite
  positive witness for locally finite planarity.
- `SimpleGraph.infiniteStarGraph`, `SimpleGraph.infiniteStarGraph_isTopologicallyPlanar`,
  `SimpleGraph.infiniteStarGraph_not_isLocallyFinitePlanar`,
  `SimpleGraph.infiniteStarGraph_not_isTopologicalMinor_of_two_deg_ge_two`: countable tree
  witnessing the strict separation between `IsTopologicallyPlanar` and `IsLocallyFinitePlanar`
  and avoiding `TK₄`, `TK₅`, and `TK₃,₃`.
-/

public section

namespace SimpleGraph

open Complex Function Set

/-! ### Uncountable failure of Kuratowski's theorem for `IsTopologicallyPlanar` -/

/-- No graph whose vertex type is `Set ℂ` admits a topological planar drawing in `ℂ`, since no
function `Set ℂ → ℂ` can be injective by Cantor's theorem. -/
theorem not_isTopologicallyPlanar_set_complex (G : SimpleGraph (Set ℂ)) :
    ¬ G.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff]
  rintro ⟨ν, _, hD⟩
  exact Function.cantor_injective ν hD.injective_vertex

/-- If `H` has at least one edge, then `H` cannot be a topological minor of the edgeless graph `⊥`
on any vertex type `V`. -/
theorem not_isTopologicalMinor_bot {V W : Type*} {H : SimpleGraph W} {u w : W} (h : H.Adj u w) :
    ¬ IsTopologicalMinor H (⊥ : SimpleGraph V) := by
  rintro ⟨f, hf, P, -⟩
  have hwalk := P h
  generalize hx : f u = x at hwalk
  generalize hy : f w = y at hwalk
  cases hwalk with
  | nil => exact h.ne (hf (hx.trans hy.symm))
  | cons hadj _ => exact hadj

/-- **Failure of Kuratowski's theorem for infinite graphs**: there exists an infinite graph `G`
that is not topologically planar in `ℂ` and contains none of `K₅`, `K₃,₃`, or `K₄` as topological
minors. -/
theorem exists_infinite_not_isTopologicallyPlanar_without_kuratowski_and_K4 :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
      ¬ G.IsTopologicallyPlanar ∧
      ¬ IsTopologicalMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ∧
      ¬ IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) G := by
  have hinf : Infinite (Set ℂ) :=
    Infinite.of_injective (fun n : ℕ ↦ ({(n : ℂ)} : Set ℂ)) fun m n h ↦ by
      dsimp only at h
      have hmem : (m : ℂ) ∈ ({(n : ℂ)} : Set ℂ) := h ▸ Set.mem_singleton _
      exact Nat.cast_injective (Set.mem_singleton_iff.mp hmem)
  refine ⟨Set ℂ, hinf, ⊥, not_isTopologicallyPlanar_set_complex ⊥, ?_, ?_, ?_⟩
  · exact not_isTopologicalMinor_bot (u := (0 : Fin 5)) (w := 1) (by decide)
  · exact not_isTopologicalMinor_bot
      (H := completeBipartiteGraph (Fin 3) (Fin 3))
      (u := Sum.inl 0) (w := Sum.inr 0) (by simp [completeBipartiteGraph_adj])
  · exact not_isTopologicalMinor_bot (u := (0 : Fin 4)) (w := 1) (by decide)

/-! ### Locally finite planar drawings in `ℂ` -/

/-- A topological planar drawing `(ν, γ)` of `G` in `ℂ` is **locally finite** if every point
`z ∈ ℂ` possesses a neighborhood meeting only finitely many placed vertices and finitely many
closed edge traces. -/
def IsLocallyFinitePlanarDrawing {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsPlanarDrawing ν γ ∧
    ∀ z : ℂ, ∃ U ∈ nhds z,
      {v : V | ν v ∈ U}.Finite ∧
      {e : Sym2 V | ∃ (u v : V) (h : G.Adj u v),
        e = s(u, v) ∧ (U ∩ Set.range (γ h)).Nonempty}.Finite

/-- Definitional expansion of `SimpleGraph.IsLocallyFinitePlanarDrawing`. -/
theorem isLocallyFinitePlanarDrawing_def {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.IsLocallyFinitePlanarDrawing ν γ ↔
      G.IsPlanarDrawing ν γ ∧
        ∀ z : ℂ, ∃ U ∈ nhds z,
          {v : V | ν v ∈ U}.Finite ∧
          {e : Sym2 V | ∃ (u v : V) (h : G.Adj u v),
            e = s(u, v) ∧ (U ∩ Set.range (γ h)).Nonempty}.Finite :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsLocallyFinitePlanarDrawing`. -/
@[simp, grind =]
theorem isLocallyFinitePlanarDrawing_iff {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsLocallyFinitePlanarDrawing ν γ ↔
      G.IsPlanarDrawing ν γ ∧
        ∀ z : ℂ, ∃ U ∈ nhds z,
          {v : V | ν v ∈ U}.Finite ∧
          {e : Sym2 V | ∃ (u v : V) (h : G.Adj u v),
            e = s(u, v) ∧ (U ∩ Set.range (γ h)).Nonempty}.Finite :=
  Iff.rfl

/-- A simple graph `G` is **locally finitely planar** if it admits a locally finite topological
planar drawing in `ℂ`. -/
def IsLocallyFinitePlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsLocallyFinitePlanarDrawing ν γ

/-- Definitional expansion of `SimpleGraph.IsLocallyFinitePlanar`. -/
theorem isLocallyFinitePlanar_def {V : Type*} (G : SimpleGraph V) :
    G.IsLocallyFinitePlanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsLocallyFinitePlanarDrawing ν γ :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsLocallyFinitePlanar`. -/
@[grind =]
theorem isLocallyFinitePlanar_iff {V : Type*} {G : SimpleGraph V} :
    G.IsLocallyFinitePlanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsLocallyFinitePlanarDrawing ν γ :=
  Iff.rfl

/-- Every locally finitely planar graph is topologically planar. -/
theorem IsLocallyFinitePlanar.isTopologicallyPlanar {V : Type*} {G : SimpleGraph V}
    (h : G.IsLocallyFinitePlanar) : G.IsTopologicallyPlanar :=
  let ⟨_, _, hD, _⟩ := h
  hD.isTopologicallyPlanar

/-! ### Straight-line path helper in `ℂ` -/

private noncomputable def linePath (a b : ℂ) : _root_.Path a b where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  source' := by simp
  target' := by simp

private lemma linePath_apply (a b : ℂ) (t : unitInterval) :
    linePath a b t = ((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b := by
  change (1 - (t : ℝ)) • a + (t : ℝ) • b = _
  simp [Complex.real_smul]

private lemma linePath_injective {a b : ℂ} (hab : a ≠ b) : Injective (linePath a b) := by
  intro t₁ t₂ h
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hmul : (((t₁ : ℝ) - (t₂ : ℝ) : ℝ) : ℂ) * (b - a) = 0 := by
    rw [linePath_apply, linePath_apply] at h
    have hsub : ((1 - (t₁ : ℝ) : ℝ) : ℂ) * a + ((t₁ : ℝ) : ℂ) * b -
        (((1 - (t₂ : ℝ) : ℝ) : ℂ) * a + ((t₂ : ℝ) : ℂ) * b) = 0 := sub_eq_zero.mpr h
    rw [← hsub]
    push_cast
    ring
  have hzero : (((t₁ : ℝ) - (t₂ : ℝ) : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hba
  have hsub : (t₁ : ℝ) - (t₂ : ℝ) = 0 := Complex.ofReal_eq_zero.mp hzero
  exact Subtype.ext (sub_eq_zero.mp hsub)

private lemma linePath_range_symm (a b : ℂ) :
    Set.range (linePath b a) = Set.range (linePath a b) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨unitInterval.symm t, ?_⟩
    simp only [linePath_apply, unitInterval.coe_symm_eq]
    push_cast
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨unitInterval.symm t, ?_⟩
    simp only [linePath_apply, unitInterval.coe_symm_eq]
    push_cast
    ring

/-! ### Positive countable witness: the one-way infinite ray on `ℕ` -/

/-- The one-way infinite ray graph on `ℕ`, with edges `{n, n + 1}`. -/
def rayGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional expansion of `SimpleGraph.rayGraph`. -/
theorem rayGraph_def :
    rayGraph =
      { Adj := fun m n ↦ m + 1 = n ∨ n + 1 = m
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := by
  rfl

/-- Definitional characterization of adjacency in `SimpleGraph.rayGraph`. -/
@[simp, grind =]
theorem rayGraph_adj (m n : ℕ) : rayGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m :=
  Iff.rfl

private lemma rayGraph_linePath_re (u v : ℕ) (t : unitInterval) :
    (linePath (u : ℂ) (v : ℂ) t).re = (1 - (t : ℝ)) * u + (t : ℝ) * v := by
  simp [linePath_apply]

private lemma rayGraph_linePath_re_bounds {u v : ℕ} (h : rayGraph.Adj u v) (t : unitInterval) :
    ((min u v : ℕ) : ℝ) ≤ (linePath (u : ℂ) (v : ℂ) t).re ∧
      (linePath (u : ℂ) (v : ℂ) t).re ≤ ((max u v : ℕ) : ℝ) := by
  rw [rayGraph_linePath_re]
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  rcases h with rfl | rfl
  · have hmin : min u (u + 1) = u := by omega
    have hmax : max u (u + 1) = u + 1 := by omega
    rw [hmin, hmax]
    push_cast
    constructor <;> nlinarith
  · have hmin : min (v + 1) v = v := by omega
    have hmax : max (v + 1) v = v + 1 := by omega
    rw [hmin, hmax]
    push_cast
    constructor <;> nlinarith

private lemma rayGraph_linePath_re_strict {u v : ℕ} (h : rayGraph.Adj u v)
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    ((min u v : ℕ) : ℝ) < (linePath (u : ℂ) (v : ℂ) t).re ∧
      (linePath (u : ℂ) (v : ℂ) t).re < ((max u v : ℕ) : ℝ) := by
  rw [rayGraph_linePath_re]
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rcases h with rfl | rfl
  · have hmin : min u (u + 1) = u := by omega
    have hmax : max u (u + 1) = u + 1 := by omega
    rw [hmin, hmax]
    push_cast
    constructor <;> nlinarith
  · have hmin : min (v + 1) v = v := by omega
    have hmax : max (v + 1) v = v + 1 := by omega
    rw [hmin, hmax]
    push_cast
    constructor <;> nlinarith

/-- Positive infinite witness: the one-way infinite ray `rayGraph` on `ℕ` admits a locally finite
planar drawing in `ℂ` (placing `n` at `(n : ℂ)` with straight-line unit segments). -/
theorem rayGraph_isLocallyFinitePlanar : rayGraph.IsLocallyFinitePlanar := by
  let ν : ℕ → ℂ := fun n ↦ (n : ℂ)
  let γ : ∀ ⦃u v : ℕ⦄, rayGraph.Adj u v → _root_.Path (ν u) (ν v) :=
    fun u v _ ↦ linePath (u : ℂ) (v : ℂ)
  refine ⟨ν, γ, ?_, ?_⟩
  · rw [isPlanarDrawing_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m n h
      exact Nat.cast_injective h
    · intro u v h
      apply linePath_injective
      intro heq
      exact h.ne (Nat.cast_injective heq)
    · intro u v _
      exact linePath_range_symm (u : ℂ) (v : ℂ)
    · intro u v h w ⟨t, ht, htw⟩
      have hstrict := rayGraph_linePath_re_strict h ht
      have hre : (linePath (u : ℂ) (v : ℂ) t).re = (w : ℝ) := by
        simpa [ν, γ] using congrArg Complex.re htw
      rw [hre] at hstrict
      have h1 : min u v < w := by exact_mod_cast hstrict.1
      have h2 : w < max u v := by exact_mod_cast hstrict.2
      rcases h with rfl | rfl <;> omega
    · intro u v u' v' h h' hne
      rw [Set.disjoint_left]
      rintro z ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
      have hs1 := rayGraph_linePath_re_strict h ht
      have hs2 := rayGraph_linePath_re_strict h' ht'
      have hre : (linePath (u' : ℂ) (v' : ℂ) t').re = (linePath (u : ℂ) (v : ℂ) t).re :=
        congrArg Complex.re heq
      rw [hre] at hs2
      have hlt1 : min u v < max u' v' := by exact_mod_cast hs1.1.trans hs2.2
      have hlt2 : min u' v' < max u v := by exact_mod_cast hs2.1.trans hs1.2
      apply hne
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · have : u = u' := by omega
        subst this; rfl
      · have : u = v' := by omega
        subst this; exact Sym2.eq_swap
      · have : v = u' := by omega
        subst this; exact Sym2.eq_swap
      · have : v = v' := by omega
        subst this; rfl
  · intro z
    let N : ℕ := Nat.ceil (|z.re| + 2)
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_, ?_⟩
    · refine (Set.finite_Iio N).subset fun n hn ↦ ?_
      have hdist : ‖(n : ℂ) - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, ν] using hn
      have hre : |(n : ℝ) - z.re| < 1 := by
        calc |(n : ℝ) - z.re| = |((n : ℂ) - z).re| := by simp
          _ ≤ ‖(n : ℂ) - z‖ := Complex.abs_re_le_norm _
          _ < 1 := hdist
      have hlt : (n : ℝ) < (N : ℝ) := by
        have hceil : |z.re| + 2 ≤ (N : ℝ) := Nat.le_ceil _
        have hre2 := (abs_lt.mp hre).2
        have hle2 := le_abs_self z.re
        linarith
      exact_mod_cast hlt
    · refine ((Set.finite_Iio (N + 1)).image (fun n : ℕ ↦ s(n, n + 1))).subset ?_
      rintro e ⟨u, v, h, rfl, w, hw_ball, t, rfl⟩
      have hdist : ‖linePath (u : ℂ) (v : ℂ) t - z‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, γ] using hw_ball
      have hre : |(linePath (u : ℂ) (v : ℂ) t).re - z.re| < 1 := by
        calc |(linePath (u : ℂ) (v : ℂ) t).re - z.re|
            = |(linePath (u : ℂ) (v : ℂ) t - z).re| := by simp
          _ ≤ ‖linePath (u : ℂ) (v : ℂ) t - z‖ := Complex.abs_re_le_norm _
          _ < 1 := hdist
      have hbounds := rayGraph_linePath_re_bounds h t
      have hmin_lt : ((min u v : ℕ) : ℝ) < (N : ℝ) := by
        have hceil : |z.re| + 2 ≤ (N : ℝ) := Nat.le_ceil _
        have hre2 := (abs_lt.mp hre).2
        have hle2 := le_abs_self z.re
        linarith
      have hmin_nat : min u v < N + 1 := by
        have : min u v < N := by exact_mod_cast hmin_lt
        omega
      rcases h with rfl | rfl
      · refine ⟨u, ?_, rfl⟩
        have : min u (u + 1) = u := by omega
        rw [this] at hmin_nat
        exact hmin_nat
      · refine ⟨v, ?_, Sym2.eq_swap⟩
        have : min (v + 1) v = v := by omega
        rw [this] at hmin_nat
        exact hmin_nat

/-! ### Countable obstruction: the infinite star on `Option ℕ` -/

/-- The countable infinite star `K_{1, ℵ₀}` on `Option ℕ`, with hub `none` adjacent to every
leaf `some n`. -/
def infiniteStarGraph : SimpleGraph (Option ℕ) where
  Adj u v := (u = none ∧ ∃ n, v = some n) ∨ (v = none ∧ ∃ n, u = some n)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Definitional expansion of `SimpleGraph.infiniteStarGraph`. -/
theorem infiniteStarGraph_def :
    infiniteStarGraph =
      { Adj := fun u v ↦ (u = none ∧ ∃ n, v = some n) ∨ (v = none ∧ ∃ n, u = some n)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩ } := by
  rfl

/-- Definitional characterization of adjacency in `SimpleGraph.infiniteStarGraph`. -/
@[simp, grind =]
theorem infiniteStarGraph_adj (u v : Option ℕ) :
    infiniteStarGraph.Adj u v ↔
      (u = none ∧ ∃ n, v = some n) ∨ (v = none ∧ ∃ n, u = some n) :=
  Iff.rfl

private noncomputable def starPos : Option ℕ → ℂ
  | none => 0
  | some n => ⟨1, (n : ℝ)⟩

private lemma starPos_injective : Injective starPos := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some n =>
      have hre := congrArg Complex.re h
      simp [starPos] at hre
  | some m =>
    cases v with
    | none =>
      have hre := congrArg Complex.re h
      simp [starPos] at hre
    | some n =>
      have him := congrArg Complex.im h
      simp only [starPos] at him
      exact congrArg some (Nat.cast_injective him)

private lemma star_linePath_re_im {u v : Option ℕ} (h : infiniteStarGraph.Adj u v)
    (t : unitInterval) :
    ∃ (n : ℕ) (s : ℝ),
      (u = none ∧ v = some n ∧ s = (t : ℝ) ∨ u = some n ∧ v = none ∧ s = 1 - (t : ℝ)) ∧
      (linePath (starPos u) (starPos v) t).re = s ∧
      (linePath (starPos u) (starPos v) t).im = s * (n : ℝ) := by
  rcases h with ⟨rfl, n, rfl⟩ | ⟨rfl, n, rfl⟩
  · refine ⟨n, (t : ℝ), Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [linePath_apply]; simp [starPos]
    · rw [linePath_apply]; simp [starPos]
  · refine ⟨n, 1 - (t : ℝ), Or.inr ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [linePath_apply]; simp [starPos]
    · rw [linePath_apply]; simp [starPos]

/-- The countable infinite star `infiniteStarGraph` is topologically planar in `ℂ` (placing the
hub at `0` and leaf `n` at `1 + n i` along straight segments). -/
theorem infiniteStarGraph_isTopologicallyPlanar : infiniteStarGraph.IsTopologicallyPlanar := by
  let γ : ∀ ⦃u v : Option ℕ⦄, infiniteStarGraph.Adj u v → _root_.Path (starPos u) (starPos v) :=
    fun u v _ ↦ linePath (starPos u) (starPos v)
  rw [isTopologicallyPlanar_iff]
  refine ⟨starPos, γ, ?_⟩
  rw [isPlanarDrawing_iff]
  refine ⟨starPos_injective, ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact linePath_injective (fun heq ↦ h.ne (starPos_injective heq))
  · intro u v _
    exact linePath_range_symm (starPos u) (starPos v)
  · intro u v h w ⟨t, ht, htw⟩
    obtain ⟨n, s, hcase, hre, _⟩ := star_linePath_re_im h t
    have hs : 0 < s ∧ s < 1 := by
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> constructor <;> linarith
    have hwre : (starPos w).re = s := by
      rw [← hre]
      exact (congrArg Complex.re htw).symm
    cases w with
    | none => simp [starPos] at hwre; linarith
    | some k => simp [starPos] at hwre; linarith
  · intro u v u' v' h h' hne
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
    obtain ⟨n, s, hcase, hre, him⟩ := star_linePath_re_im h t
    obtain ⟨n', s', hcase', hre', him'⟩ := star_linePath_re_im h' t'
    have hs_pos : 0 < s := by
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
    have hss' : s = s' := by
      have := congrArg Complex.re heq
      dsimp [γ] at this
      linarith
    have hnn' : (n : ℝ) = (n' : ℝ) := by
      have him_eq := congrArg Complex.im heq
      dsimp [γ] at him_eq
      rw [him, him', ← hss'] at him_eq
      exact mul_left_cancel₀ (ne_of_gt hs_pos) him_eq.symm
    have hneq : n = n' := Nat.cast_injective hnn'
    subst hneq
    apply hne
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      rcases hcase' with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rfl
    · exact Sym2.eq_swap
    · exact Sym2.eq_swap
    · rfl

/-- The countable infinite star `infiniteStarGraph` admits no locally finite planar drawing in `ℂ`,
because every neighborhood of the placed hub meets all infinitely many incident edge traces. -/
theorem infiniteStarGraph_not_isLocallyFinitePlanar :
    ¬ infiniteStarGraph.IsLocallyFinitePlanar := by
  rintro ⟨ν, γ, _, hlf⟩
  obtain ⟨U, hU_nhds, _, hE_fin⟩ := hlf (ν none)
  have hmemU : ν none ∈ U := mem_of_mem_nhds hU_nhds
  have hsub : Set.range (fun n : ℕ ↦ s((none : Option ℕ), some n)) ⊆
      {e : Sym2 (Option ℕ) | ∃ (u v : Option ℕ) (h : infiniteStarGraph.Adj u v),
        e = s(u, v) ∧ (U ∩ Set.range (γ h)).Nonempty} := by
    rintro _ ⟨n, rfl⟩
    have hadj : infiniteStarGraph.Adj none (some n) := Or.inl ⟨rfl, n, rfl⟩
    refine ⟨none, some n, hadj, rfl, ν none, hmemU, 0, (γ hadj).source⟩
  have hinf : (Set.range (fun n : ℕ ↦ s((none : Option ℕ), some n))).Infinite := by
    refine Set.infinite_range_of_injective fun m n h ↦ ?_
    have hmem : (some m : Option ℕ) ∈ s((none : Option ℕ), some n) := by
      rw [← h]; exact Sym2.mem_mk_right _ _
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact absurd h1 (by simp)
    · exact Option.some.inj h2
  exact hinf (hE_fin.subset hsub)

/-- No graph `H` possessing two distinct vertices of degree at least `2` can be a topological
minor of `infiniteStarGraph` (since every leaf `some n` has only one neighbor). -/
theorem infiniteStarGraph_not_isTopologicalMinor_of_two_deg_ge_two {W : Type*}
    {H : SimpleGraph W} {w₁ w₂ : W} (hne : w₁ ≠ w₂)
    (h1 : (2 : ℕ∞) ≤ (H.neighborSet w₁).encard) (h2 : (2 : ℕ∞) ≤ (H.neighborSet w₂).encard) :
    ¬ IsTopologicalMinor H infiniteStarGraph := by
  rintro ⟨f, hf⟩
  have hleaf : ∀ n : ℕ, (infiniteStarGraph.neighborSet (some n)).encard = 1 := by
    intro n
    have hset : infiniteStarGraph.neighborSet (some n) = {none} := by
      ext x
      simp only [mem_neighborSet, infiniteStarGraph_adj, Set.mem_singleton_iff]
      cases x <;> simp
    rw [hset, Set.encard_singleton]
  have hbound : ∀ w : W, (2 : ℕ∞) ≤ (H.neighborSet w).encard → f w = none := by
    intro w hw
    cases hfw : f w with
    | none => rfl
    | some n =>
      have hle := hf.encard_neighborSet_le w
      rw [hfw, hleaf n] at hle
      have h21 : (2 : ℕ∞) ≤ 1 := hw.trans hle
      norm_num at h21
  exact hne (hf.injective ((hbound w₁ h1).trans (hbound w₂ h2).symm))

/-- Countable failure of Kuratowski's theorem for locally finite planarity: `infiniteStarGraph` is
a countable infinite topologically planar graph containing none of `K₅`, `K₃,₃`, or `K₄` as
topological minors, yet failing `IsLocallyFinitePlanar`. -/
theorem infiniteStarGraph_countable_obstruction :
    Countable (Option ℕ) ∧ Infinite (Option ℕ) ∧
    infiniteStarGraph.IsTopologicallyPlanar ∧
    ¬ infiniteStarGraph.IsLocallyFinitePlanar ∧
    ¬ IsTopologicalMinor (⊤ : SimpleGraph (Fin 5)) infiniteStarGraph ∧
    ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) infiniteStarGraph ∧
    ¬ IsTopologicalMinor (⊤ : SimpleGraph (Fin 4)) infiniteStarGraph := by
  refine ⟨inferInstance, inferInstance, infiniteStarGraph_isTopologicallyPlanar,
    infiniteStarGraph_not_isLocallyFinitePlanar, ?_, ?_, ?_⟩
  · refine infiniteStarGraph_not_isTopologicalMinor_of_two_deg_ge_two
      (w₁ := (0 : Fin 5)) (w₂ := 1) (by decide) ?_ ?_
    · calc (2 : ℕ∞) = ({(1 : Fin 5), 2} : Set (Fin 5)).encard := by
            rw [Set.encard_pair (by decide)]
        _ ≤ ((⊤ : SimpleGraph (Fin 5)).neighborSet 0).encard := Set.encard_le_encard (by
            rintro x (rfl | rfl) <;> simp)
    · calc (2 : ℕ∞) = ({(0 : Fin 5), 2} : Set (Fin 5)).encard := by
            rw [Set.encard_pair (by decide)]
        _ ≤ ((⊤ : SimpleGraph (Fin 5)).neighborSet 1).encard := Set.encard_le_encard (by
            rintro x (rfl | rfl) <;> simp)
  · refine infiniteStarGraph_not_isTopologicalMinor_of_two_deg_ge_two
      (H := completeBipartiteGraph (Fin 3) (Fin 3))
      (w₁ := Sum.inl 0) (w₂ := Sum.inl 1) (by simp) ?_ ?_
    · calc (2 : ℕ∞) = ({Sum.inr (0 : Fin 3), Sum.inr 1} : Set (Fin 3 ⊕ Fin 3)).encard := by
            rw [Set.encard_pair (by simp)]
        _ ≤ ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inl 0)).encard :=
            Set.encard_le_encard (by rintro x (rfl | rfl) <;> simp [completeBipartiteGraph_adj])
    · calc (2 : ℕ∞) = ({Sum.inr (0 : Fin 3), Sum.inr 1} : Set (Fin 3 ⊕ Fin 3)).encard := by
            rw [Set.encard_pair (by simp)]
        _ ≤ ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inl 1)).encard :=
            Set.encard_le_encard (by rintro x (rfl | rfl) <;> simp [completeBipartiteGraph_adj])
  · refine infiniteStarGraph_not_isTopologicalMinor_of_two_deg_ge_two
      (w₁ := (0 : Fin 4)) (w₂ := 1) (by decide) ?_ ?_
    · calc (2 : ℕ∞) = ({(1 : Fin 4), 2} : Set (Fin 4)).encard := by
            rw [Set.encard_pair (by decide)]
        _ ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet 0).encard := Set.encard_le_encard (by
            rintro x (rfl | rfl) <;> simp)
    · calc (2 : ℕ∞) = ({(0 : Fin 4), 2} : Set (Fin 4)).encard := by
            rw [Set.encard_pair (by decide)]
        _ ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet 1).encard := Set.encard_le_encard (by
            rintro x (rfl | rfl) <;> simp)

end SimpleGraph

module

public import PaperLib.Combinatorics.Digraph.OrientedColoring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# 2-Dipath Colorings, Directed Squares, and Weak-Component Locality

This module develops $2$-dipath vertex colorings and $2$-dipath chromatic numbers for directed
graphs (`Digraph V`) on arbitrary and finite vertex types, building on
`PaperLib.Combinatorics.Digraph.OrientedColoring`:

1. **$2$-dipath colorings and the directed square**:
   `Digraph.IsTwoDipathColoring`, `Digraph.twoDipathGraph`, `Digraph.TwoDipathColorable`,
   `Digraph.twoDipathEchromaticNumber`, and `Digraph.twoDipathChromaticNumber`, together with
   proper-coloring equivalence on `D.twoDipathGraph` for oriented digraphs
   (`Digraph.IsOriented.isTwoDipathColoring_iff_twoDipathGraph`,
   `Digraph.IsOriented.twoDipathColorable_iff_colorable_twoDipathGraph`), homomorphism pullback,
   monotonicity, converse invariance, and disjoint-union factorization
   (`Digraph.twoDipathColorable_sum_iff`).
2. **Comparison $\chi_2 \le \chi_o$ and weak-component locality**:
   `Digraph.IsOrientedColoring.isTwoDipathColoring`,
   `Digraph.twoDipathEchromaticNumber_le_orientedEchromaticNumber`,
   `Digraph.IsOriented.twoDipathChromaticNumber_le_orientedChromaticNumber`, and the
   weakly-connected-component characterizations `Digraph.twoDipathColorable_iff_forall_wcc`,
   `Digraph.twoDipathEchromaticNumber_eq_iSup_wcc`, and
   `Digraph.IsOriented.twoDipathChromaticNumber_eq_sup_wcc`.
3. **Concrete `[Nontrivial]` witnesses and component-locality separation**:
   `Digraph.twoDipathChromaticNumber_cycTournamentFinThree`, `Digraph.dipathFinFour`,
   `Digraph.twoDipathNotOrientedExample` ($T_3 \sqcup P_4$), and
   `Digraph.separation_twoDipathNotOrientedExample`, witnessing $\chi_2 = 3 < 4 = \chi_o$ and
   strict failure of weak-component locality for $\chi_o$.
4. **Open quadratic lower-bound conjecture on bounded-degeneracy classes**:
   `Digraph.BoundedDegeneracyOrientedLowerBoundConjecture` (Clow and Stacho, 2026).

### Boundary regimes
Any $2$-dipath coloring forces `D.IsOriented` (since a self-loop or symmetric $2$-cycle gives a
$2$-dipath from a vertex to itself), so every non-oriented digraph has
`twoDipathEchromaticNumber = ⊤` (with `.toNat = 0`). All `ℕ`-valued formulas are guarded by
`[Finite V]` and `D.IsOriented`. On an empty vertex type, both `twoDipathEchromaticNumber` and
`twoDipathChromaticNumber` equal `0`.

## Main declarations

- `Digraph.IsTwoDipathColoring`, `Digraph.twoDipathGraph`, `Digraph.TwoDipathColorable`,
  `Digraph.twoDipathEchromaticNumber`, `Digraph.twoDipathChromaticNumber`
- `Digraph.IsOrientedColoring.isTwoDipathColoring`,
  `Digraph.OrientedColorable.twoDipathColorable`,
  `Digraph.twoDipathEchromaticNumber_le_orientedEchromaticNumber`,
  `Digraph.IsOriented.twoDipathChromaticNumber_eq_sup_wcc`
- `Digraph.twoDipathChromaticNumber_cycTournamentFinThree`, `Digraph.dipathFinFour`,
  `Digraph.chromaticNumbers_dipathFinFour`, `Digraph.twoDipathNotOrientedExample`,
  `Digraph.separation_twoDipathNotOrientedExample`,
  `Digraph.exists_fin_two_twoDipathColoring_boundary_witnesses`
- `Digraph.BoundedDegeneracyOrientedLowerBoundConjecture`

## References

* Alexander Clow, Ladislav Stacho, *Oriented Colouring Graphs of Bounded Degree and Degeneracy*,
  arXiv:2304.09320 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. 2-Dipath Colorings and 2-Dipath Chromatic Numbers -/

section TwoDipathColoring
variable {U V W α β : Type*}

/-- A *$2$-dipath coloring* of `D` into `α` is a proper vertex coloring in which endpoints of
every directed $2$-path `(u, v)`, `(v, w)` receive distinct colors. -/
def IsTwoDipathColoring (D : Digraph V) (c : V → α) : Prop :=
  (∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
    ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → c u ≠ c w

lemma isTwoDipathColoring_def (D : Digraph V) (c : V → α) :
    D.IsTwoDipathColoring c =
      ((∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → c u ≠ c w) := rfl

@[grind =] theorem isTwoDipathColoring_iff {D : Digraph V} {c : V → α} :
    D.IsTwoDipathColoring c ↔
      (∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → c u ≠ c w := .rfl

theorem IsTwoDipathColoring.ne_of_adj {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) {u v : V} (huv : D.Adj u v) : c u ≠ c v := hc.1 huv

theorem IsTwoDipathColoring.ne_of_twoDipath {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) {u v w : V} (huv : D.Adj u v) (hvw : D.Adj v w) :
    c u ≠ c w := hc.2 huv hvw

/-- Any digraph admitting a $2$-dipath coloring is oriented. -/
theorem IsTwoDipathColoring.isOriented {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) : D.IsOriented :=
  fun _ _ huv hvu ↦ hc.ne_of_twoDipath huv hvu rfl

theorem IsTwoDipathColoring.isLoopless {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) : D.IsLoopless := hc.isOriented.isLoopless

/-- Every oriented coloring of `D` is a $2$-dipath coloring of `D`. -/
theorem IsOrientedColoring.isTwoDipathColoring {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) : D.IsTwoDipathColoring c :=
  ⟨fun {_ _} huv ↦ hc.ne_of_adj huv, fun _ _ _ huv hvw heq ↦ hc.ne_of_adj_of_eq huv hvw heq rfl⟩

theorem IsTwoDipathColoring.isAcyclicColoring {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) : D.IsAcyclicColoring c := by
  intro a; rw [isAcyclic_iff]; intro x hx
  obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hx
  exact hc.ne_of_adj (induce_adj.mp hxy) (x.property.trans y.property.symm)

/-- The undirected $2$-dipath graph (directed square) of a digraph `D`: distinct vertices `u ≠ v`
are adjacent when joined by an arc or by a directed $2$-path in either direction. -/
def twoDipathGraph (D : Digraph V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ (∃ x, D.Adj u x ∧ D.Adj x v) ∨ ∃ x, D.Adj v x ∧ D.Adj x u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ .inr (.inl h1))
    (fun h1 ↦ h1.elim .inl fun h2 ↦ h2.elim (.inr ∘ .inr ∘ .inr) (.inr ∘ .inr ∘ .inl))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma twoDipathGraph_def (D : Digraph V) :
    D.twoDipathGraph =
      ⟨fun u v ↦ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨
        (∃ x, D.Adj u x ∧ D.Adj x v) ∨ ∃ x, D.Adj v x ∧ D.Adj x u),
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ .inr (.inl h1))
        (fun h1 ↦ h1.elim .inl fun h2 ↦ h2.elim (.inr ∘ .inr ∘ .inr) (.inr ∘ .inr ∘ .inl))⟩⟩,
      ⟨fun _ h ↦ h.1 rfl⟩⟩ := rfl

@[simp, grind =] theorem twoDipathGraph_adj (D : Digraph V) (u v : V) :
    D.twoDipathGraph.Adj u v ↔
      u ≠ v ∧
        (D.Adj u v ∨ D.Adj v u ∨ (∃ x, D.Adj u x ∧ D.Adj x v) ∨ ∃ x, D.Adj v x ∧ D.Adj x u) :=
  .rfl

/-- For an oriented digraph `D`, `D.IsTwoDipathColoring c` coincides with proper vertex coloring
of `D.twoDipathGraph`. -/
theorem IsOriented.isTwoDipathColoring_iff_twoDipathGraph {D : Digraph V} (hD : D.IsOriented)
    {c : V → α} : D.IsTwoDipathColoring c ↔ ∀ ⦃u v : V⦄, D.twoDipathGraph.Adj u v → c u ≠ c v := by
  refine ⟨fun hc u v huv ↦ ?_, fun h ↦ ⟨fun u v huv ↦ h ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩,
    fun u v w huv hvw ↦ h ⟨fun heq ↦ hD huv (heq ▸ hvw), .inr (.inr (.inl ⟨v, huv, hvw⟩))⟩⟩⟩
  rcases huv.2 with h1 | h1 | ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  exacts [hc.ne_of_adj h1, (hc.ne_of_adj h1).symm, hc.ne_of_twoDipath h1 h2,
    (hc.ne_of_twoDipath h1 h2).symm]

theorem IsTwoDipathColoring.comp_injective {D : Digraph V} {c : V → α}
    (hc : D.IsTwoDipathColoring c) {f : α → β} (hf : Injective f) :
    D.IsTwoDipathColoring (f ∘ c) :=
  ⟨fun _ _ huv h ↦ hc.ne_of_adj huv (hf h),
    fun _ _ _ huv hvw h ↦ hc.ne_of_twoDipath huv hvw (hf h)⟩

theorem IsTwoDipathColoring.comp_hom {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Hom D₂)
    {c : V → α} (hc : D₂.IsTwoDipathColoring c) : D₁.IsTwoDipathColoring (c ∘ φ) :=
  ⟨fun _ _ huv ↦ hc.ne_of_adj (φ.map_rel huv),
    fun _ _ _ huv hvw ↦ hc.ne_of_twoDipath (φ.map_rel huv) (φ.map_rel hvw)⟩

theorem IsTwoDipathColoring.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {c : V → α}
    (hc : D₂.IsTwoDipathColoring c) : D₁.IsTwoDipathColoring c :=
  hc.comp_hom ⟨_root_.id, fun huv ↦ hle huv⟩

theorem IsTwoDipathColoring.induce {D : Digraph V} {c : V → α} (hc : D.IsTwoDipathColoring c)
    (S : Set V) : (D.induce S).IsTwoDipathColoring (fun x : S ↦ c x.val) :=
  hc.comp_hom ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩

theorem IsTwoDipathColoring.of_copy {D₁ : Digraph U} {D₂ : Digraph V} (f : D₁.Copy D₂)
    {c : V → α} (hc : D₂.IsTwoDipathColoring c) : D₁.IsTwoDipathColoring (c ∘ f) :=
  hc.comp_hom f.toHom

theorem Iso.isTwoDipathColoring_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {c : W → α}
    (hc : E.IsTwoDipathColoring c) : D.IsTwoDipathColoring (c ∘ φ) :=
  hc.comp_hom φ.toRelEmbedding.toRelHom

theorem Iso.isTwoDipathColoring_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {c : W → α} :
    D.IsTwoDipathColoring (c ∘ φ) ↔ E.IsTwoDipathColoring c :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_hom φ.symm.toRelEmbedding.toRelHom,
    φ.isTwoDipathColoring_comp⟩

@[simp] theorem isTwoDipathColoring_reverse_iff {D : Digraph V} {c : V → α} :
    D.reverse.IsTwoDipathColoring c ↔ D.IsTwoDipathColoring c :=
  ⟨fun h ↦ ⟨fun _ _ huv ↦ (h.ne_of_adj huv).symm,
    fun _ _ _ huv hvw ↦ (h.ne_of_twoDipath hvw huv).symm⟩,
  fun h ↦ ⟨fun _ _ huv ↦ (h.ne_of_adj huv).symm,
    fun _ _ _ huv hvw ↦ (h.ne_of_twoDipath hvw huv).symm⟩⟩

theorem IsOriented.isTwoDipathColoring_of_injective {D : Digraph V} (hD : D.IsOriented)
    {c : V → α} (hc : Injective c) : D.IsTwoDipathColoring c :=
  (hD.isOrientedColoring_of_injective hc).isTwoDipathColoring

/-- A digraph `D` is `n`-$2$-dipath-colorable if it admits a $2$-dipath coloring with `Fin n`. -/
def TwoDipathColorable (D : Digraph V) (n : ℕ) : Prop := ∃ c : V → Fin n, D.IsTwoDipathColoring c

lemma twoDipathColorable_def (D : Digraph V) (n : ℕ) :
    D.TwoDipathColorable n = ∃ c : V → Fin n, D.IsTwoDipathColoring c := rfl

@[grind =] theorem twoDipathColorable_iff {D : Digraph V} {n : ℕ} :
    D.TwoDipathColorable n ↔ ∃ c : V → Fin n, D.IsTwoDipathColoring c := .rfl

theorem TwoDipathColorable.mono {D : Digraph V} {m n : ℕ} (h : D.TwoDipathColorable m)
    (hle : m ≤ n) : D.TwoDipathColorable n :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

theorem TwoDipathColorable.isOriented {D : Digraph V} {n : ℕ} (h : D.TwoDipathColorable n) :
    D.IsOriented := let ⟨_, hc⟩ := h; hc.isOriented

theorem TwoDipathColorable.isLoopless {D : Digraph V} {n : ℕ} (h : D.TwoDipathColorable n) :
    D.IsLoopless := h.isOriented.isLoopless

/-- Every `n`-oriented-colorable digraph is `n`-$2$-dipath-colorable. -/
theorem OrientedColorable.twoDipathColorable {D : Digraph V} {n : ℕ}
    (h : D.OrientedColorable n) : D.TwoDipathColorable n := by
  obtain ⟨c, hc⟩ := orientedColorable_iff.mp h
  exact ⟨c, hc.isTwoDipathColoring⟩

theorem TwoDipathColorable.acyclicColorable {D : Digraph V} {n : ℕ}
    (h : D.TwoDipathColorable n) : D.AcyclicColorable n :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isAcyclicColoring⟩

theorem TwoDipathColorable.colorable_toSimpleGraphInclusive {D : Digraph V} {n : ℕ}
    (h : D.TwoDipathColorable n) : D.toSimpleGraphInclusive.Colorable n :=
  let ⟨c, hc⟩ := h
  ⟨SimpleGraph.Coloring.mk c fun hadj ↦
    hadj.2.elim (fun huv ↦ hc.ne_of_adj huv) fun hvu ↦ (hc.ne_of_adj hvu).symm⟩

/-- For an oriented digraph `D`, `n`-$2$-dipath-colorability coincides with `n`-colorability of
`D.twoDipathGraph`. -/
theorem IsOriented.twoDipathColorable_iff_colorable_twoDipathGraph {D : Digraph V}
    (hD : D.IsOriented) {n : ℕ} : D.TwoDipathColorable n ↔ D.twoDipathGraph.Colorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨SimpleGraph.Coloring.mk c
    (fun {_ _} h ↦ hD.isTwoDipathColoring_iff_twoDipathGraph.mp hc h)⟩,
  fun ⟨C⟩ ↦ ⟨C, hD.isTwoDipathColoring_iff_twoDipathGraph.mpr fun _ _ h ↦ C.valid h⟩⟩

theorem TwoDipathColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) :
    D.TwoDipathColorable n := ⟨isEmptyElim, ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩

@[simp] theorem twoDipathColorable_zero_iff {D : Digraph V} :
    D.TwoDipathColorable 0 ↔ IsEmpty V := ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ .of_isEmpty D 0⟩

@[simp] theorem twoDipathColorable_one_iff {D : Digraph V} : D.TwoDipathColorable 1 ↔ D = ⊥ :=
  ⟨fun ⟨c, hc⟩ ↦ Digraph.ext (funext₂ fun u v ↦ propext (iff_of_false
    (fun huv ↦ hc.ne_of_adj huv (Subsingleton.elim (c u) (c v))) id)),
  fun h ↦ h ▸ ⟨fun _ ↦ 0, ⟨fun _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩⟩⟩

theorem TwoDipathColorable.of_hom {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Hom D₂) {n : ℕ}
    (h : D₂.TwoDipathColorable n) : D₁.TwoDipathColorable n :=
  let ⟨c, hc⟩ := h; ⟨c ∘ φ, hc.comp_hom φ⟩

theorem TwoDipathColorable.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {n : ℕ}
    (h : D₂.TwoDipathColorable n) : D₁.TwoDipathColorable n :=
  h.of_hom ⟨_root_.id, fun huv ↦ hle huv⟩

theorem TwoDipathColorable.induce {D : Digraph V} {n : ℕ} (h : D.TwoDipathColorable n)
    (S : Set V) : (D.induce S).TwoDipathColorable n :=
  let ⟨c, hc⟩ := h; ⟨fun x ↦ c x.val, hc.induce S⟩

theorem TwoDipathColorable.of_copy {D₁ : Digraph U} {D₂ : Digraph V} (f : D₁.Copy D₂) {n : ℕ}
    (h : D₂.TwoDipathColorable n) : D₁.TwoDipathColorable n := h.of_hom f.toHom

theorem Iso.twoDipathColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.TwoDipathColorable n ↔ E.TwoDipathColorable n :=
  ⟨fun h ↦ h.of_hom φ.symm.toRelEmbedding.toRelHom, fun h ↦ h.of_hom φ.toRelEmbedding.toRelHom⟩

@[simp] theorem twoDipathColorable_reverse_iff {D : Digraph V} {n : ℕ} :
    D.reverse.TwoDipathColorable n ↔ D.TwoDipathColorable n := by
  simp only [twoDipathColorable_iff, isTwoDipathColoring_reverse_iff]

theorem twoDipathColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsOriented) :
    D.TwoDipathColorable (Nat.card V) := (orientedColorable_of_finite hD).twoDipathColorable

/-- A disjoint union `D₁.sum D₂` is `n`-$2$-dipath-colorable if and only if both `D₁` and `D₂` are
`n`-$2$-dipath-colorable. -/
theorem twoDipathColorable_sum_iff {D₁ : Digraph U} {D₂ : Digraph W} {n : ℕ} :
    (D₁.sum D₂).TwoDipathColorable n ↔ D₁.TwoDipathColorable n ∧ D₂.TwoDipathColorable n := by
  refine ⟨fun h ↦ ⟨h.of_copy (Copy.inl D₁ D₂), h.of_copy (Copy.inr D₁ D₂)⟩,
    fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ⟨Sum.elim c₁ c₂, ⟨?_, ?_⟩⟩⟩
  · rintro (u | u) (v | v) huv
    exacts [hc₁.ne_of_adj ((sum_adj_inl_inl D₁ D₂ u v).mp huv), huv.elim, huv.elim,
      hc₂.ne_of_adj ((sum_adj_inr_inr D₁ D₂ u v).mp huv)]
  · rintro (u | u) (v | v) (w | w) huv hvw
    all_goals first | exact huv.elim | exact hvw.elim |
      exact hc₁.ne_of_twoDipath ((sum_adj_inl_inl D₁ D₂ u v).mp huv)
        ((sum_adj_inl_inl D₁ D₂ v w).mp hvw) |
      exact hc₂.ne_of_twoDipath ((sum_adj_inr_inr D₁ D₂ u v).mp huv)
        ((sum_adj_inr_inr D₁ D₂ v w).mp hvw)

/-- **Weak-component locality for $2$-dipath colorings**: `D` is `n`-$2$-dipath-colorable if and
only if every weakly connected component `D.induce W.carrier` is `n`-$2$-dipath-colorable. -/
theorem twoDipathColorable_iff_forall_wcc {D : Digraph V} {n : ℕ} :
    D.TwoDipathColorable n ↔ ∀ W : D.WCC, (D.induce W.carrier).TwoDipathColorable n := by
  refine ⟨fun h W ↦ h.induce W.carrier, fun hW ↦ ?_⟩
  choose f hf using hW
  have hcast : ∀ {W₁ W₂ : D.WCC} (hc : W₁ = W₂) (v : V) (hv : v ∈ W₁.carrier),
      f W₁ ⟨v, hv⟩ = f W₂ ⟨v, hc ▸ hv⟩ := by rintro W _ rfl _ _; rfl
  refine ⟨fun v ↦ f (D.toWCC v) ⟨v, WCC.mem_carrier_self D v⟩, ⟨fun u v huv ↦ ?_,
    fun u v w huv hvw ↦ ?_⟩⟩
  · have hEq : D.toWCC u = D.toWCC v := toWCC_eq_of_adj huv
    have hv : v ∈ (D.toWCC u).carrier := WCC.mem_carrier_of_adj_left (WCC.mem_carrier_self D u) huv
    dsimp only
    rw [hcast hEq.symm v (WCC.mem_carrier_self D v)]
    exact (hf (D.toWCC u)).ne_of_adj (u := ⟨u, WCC.mem_carrier_self D u⟩) (v := ⟨v, hv⟩)
      (induce_adj.mpr huv)
  · have hEq1 : D.toWCC u = D.toWCC v := toWCC_eq_of_adj huv
    have hEq2 : D.toWCC v = D.toWCC w := toWCC_eq_of_adj hvw
    have hv : v ∈ (D.toWCC u).carrier := WCC.mem_carrier_of_adj_left (WCC.mem_carrier_self D u) huv
    have hw : w ∈ (D.toWCC u).carrier := WCC.mem_carrier_of_adj_left hv hvw
    dsimp only
    rw [hcast (hEq1.trans hEq2).symm w (WCC.mem_carrier_self D w)]
    exact (hf (D.toWCC u)).ne_of_twoDipath (u := ⟨u, WCC.mem_carrier_self D u⟩) (v := ⟨v, hv⟩)
      (w := ⟨w, hw⟩) (induce_adj.mpr huv) (induce_adj.mpr hvw)

/-- Extended (`ℕ∞`) $2$-dipath chromatic number of `D`. -/
noncomputable def twoDipathEchromaticNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.TwoDipathColorable, (n : ℕ∞)

lemma twoDipathEchromaticNumber_def (D : Digraph V) :
    D.twoDipathEchromaticNumber = ⨅ n ∈ Set.ofPred D.TwoDipathColorable, (n : ℕ∞) := rfl

/-- The `ℕ`-valued $2$-dipath chromatic number of `D`, defined as
`D.twoDipathEchromaticNumber.toNat`. -/
noncomputable def twoDipathChromaticNumber (D : Digraph V) : ℕ := D.twoDipathEchromaticNumber.toNat

lemma twoDipathChromaticNumber_def (D : Digraph V) :
    D.twoDipathChromaticNumber = D.twoDipathEchromaticNumber.toNat := rfl

theorem le_twoDipathEchromaticNumber_iff_twoDipathColorable {D : Digraph V} {k : ℕ∞} :
    k ≤ D.twoDipathEchromaticNumber ↔ ∀ n : ℕ, D.TwoDipathColorable n → k ≤ (n : ℕ∞) := by
  simp [twoDipathEchromaticNumber]

theorem TwoDipathColorable.twoDipathEchromaticNumber_le {D : Digraph V} {n : ℕ}
    (h : D.TwoDipathColorable n) : D.twoDipathEchromaticNumber ≤ n :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

theorem TwoDipathColorable.twoDipathEchromaticNumber_eq_sInf {D : Digraph V} {n : ℕ}
    (h : D.TwoDipathColorable n) :
    D.twoDipathEchromaticNumber = (sInf {m : ℕ | D.TwoDipathColorable m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨n, h⟩, twoDipathEchromaticNumber]

theorem twoDipathEchromaticNumber_ne_top_iff {D : Digraph V} :
    D.twoDipathEchromaticNumber ≠ ⊤ ↔ ∃ n : ℕ, D.TwoDipathColorable n := by
  simp [twoDipathEchromaticNumber]

theorem twoDipathEchromaticNumber_le_iff_twoDipathColorable {D : Digraph V} {n : ℕ} :
    D.twoDipathEchromaticNumber ≤ n ↔ D.TwoDipathColorable n := by
  refine ⟨fun h ↦ ?_, TwoDipathColorable.twoDipathEchromaticNumber_le⟩
  obtain ⟨m, hm⟩ := twoDipathEchromaticNumber_ne_top_iff.mp
    (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  rw [hm.twoDipathEchromaticNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {k : ℕ | D.TwoDipathColorable k}) ⟨m, hm⟩).mono h

theorem twoDipathEchromaticNumber_eq_add_one_iff {D : Digraph V} {n : ℕ} :
    D.twoDipathEchromaticNumber = n + 1 ↔
      D.TwoDipathColorable (n + 1) ∧ ¬ D.TwoDipathColorable n := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    twoDipathEchromaticNumber_le_iff_twoDipathColorable, ← Nat.cast_add_one,
    twoDipathEchromaticNumber_le_iff_twoDipathColorable]

theorem twoDipathColorable_twoDipathChromaticNumber_of_ne_top {D : Digraph V}
    (h : D.twoDipathEchromaticNumber ≠ ⊤) : D.TwoDipathColorable D.twoDipathChromaticNumber := by
  rw [← twoDipathEchromaticNumber_le_iff_twoDipathColorable, twoDipathChromaticNumber_def,
    ENat.natCast_toNat h]

theorem twoDipathEchromaticNumber_eq_top_of_not_isOriented {D : Digraph V} (h : ¬ D.IsOriented) :
    D.twoDipathEchromaticNumber = ⊤ :=
  by_contra fun hne ↦ h (twoDipathEchromaticNumber_ne_top_iff.mp hne).choose_spec.isOriented

theorem IsOriented.twoDipathEchromaticNumber_ne_top [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.twoDipathEchromaticNumber ≠ ⊤ :=
  twoDipathEchromaticNumber_ne_top_iff.mpr ⟨Nat.card V, twoDipathColorable_of_finite hD⟩

theorem IsOriented.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsOriented) :
    (D.twoDipathChromaticNumber : ℕ∞) = D.twoDipathEchromaticNumber :=
  ENat.natCast_toNat hD.twoDipathEchromaticNumber_ne_top

theorem IsOriented.twoDipathChromaticNumber_le_iff_twoDipathColorable [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {n : ℕ} : D.twoDipathChromaticNumber ≤ n ↔ D.TwoDipathColorable n := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber,
    twoDipathEchromaticNumber_le_iff_twoDipathColorable]

theorem IsOriented.le_twoDipathChromaticNumber_iff_twoDipathColorable [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {k : ℕ} :
    k ≤ D.twoDipathChromaticNumber ↔ ∀ n : ℕ, D.TwoDipathColorable n → k ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber,
    le_twoDipathEchromaticNumber_iff_twoDipathColorable]
  simp only [Nat.cast_le]

theorem IsOriented.twoDipathChromaticNumber_eq_add_one_iff [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {n : ℕ} :
    D.twoDipathChromaticNumber = n + 1 ↔
      D.TwoDipathColorable (n + 1) ∧ ¬ D.TwoDipathColorable n := by
  rw [← Nat.cast_inj (R := ℕ∞), hD.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber,
    Nat.cast_add_one, twoDipathEchromaticNumber_eq_add_one_iff]

theorem IsOriented.twoDipathColorable_twoDipathChromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.TwoDipathColorable D.twoDipathChromaticNumber :=
  twoDipathColorable_twoDipathChromaticNumber_of_ne_top hD.twoDipathEchromaticNumber_ne_top

theorem IsOriented.twoDipathChromaticNumber_le_card [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.twoDipathChromaticNumber ≤ Nat.card V :=
  hD.twoDipathChromaticNumber_le_iff_twoDipathColorable.mpr (twoDipathColorable_of_finite hD)

theorem twoDipathEchromaticNumber_le_of_hom {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Hom D₂) :
    D₁.twoDipathEchromaticNumber ≤ D₂.twoDipathEchromaticNumber :=
  le_twoDipathEchromaticNumber_iff_twoDipathColorable.mpr fun _ hn ↦
    twoDipathEchromaticNumber_le_iff_twoDipathColorable.mpr (hn.of_hom φ)

theorem IsOriented.twoDipathChromaticNumber_le_of_hom [Finite U] [Finite V] {D₁ : Digraph U}
    {D₂ : Digraph V} (h₁ : D₁.IsOriented) (h₂ : D₂.IsOriented) (φ : D₁.Hom D₂) :
    D₁.twoDipathChromaticNumber ≤ D₂.twoDipathChromaticNumber := by
  have hle := twoDipathEchromaticNumber_le_of_hom φ
  rwa [← h₁.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber,
    ← h₂.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber, Nat.cast_le] at hle

@[gcongr] theorem twoDipathEchromaticNumber_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.twoDipathEchromaticNumber ≤ D₂.twoDipathEchromaticNumber :=
  twoDipathEchromaticNumber_le_of_hom ⟨_root_.id, fun huv ↦ h huv⟩

theorem IsOriented.twoDipathChromaticNumber_mono [Finite V] {D₁ D₂ : Digraph V}
    (h₂ : D₂.IsOriented) (hle : D₁ ≤ D₂) :
    D₁.twoDipathChromaticNumber ≤ D₂.twoDipathChromaticNumber :=
  (h₂.anti hle).twoDipathChromaticNumber_le_of_hom h₂ ⟨_root_.id, fun huv ↦ hle huv⟩

theorem twoDipathEchromaticNumber_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).twoDipathEchromaticNumber ≤ D.twoDipathEchromaticNumber :=
  twoDipathEchromaticNumber_le_of_hom ⟨Subtype.val, fun huv ↦ induce_adj.mp huv⟩

theorem IsOriented.twoDipathChromaticNumber_induce_le [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (S : Set V) :
    (D.induce S).twoDipathChromaticNumber ≤ D.twoDipathChromaticNumber :=
  (hD.induce S).twoDipathChromaticNumber_le_of_hom hD ⟨Subtype.val, fun huv ↦ induce_adj.mp huv⟩

theorem twoDipathEchromaticNumber_le_of_copy {D₁ : Digraph U} {D₂ : Digraph V} (f : D₁.Copy D₂) :
    D₁.twoDipathEchromaticNumber ≤ D₂.twoDipathEchromaticNumber :=
  twoDipathEchromaticNumber_le_of_hom f.toHom

theorem IsOriented.twoDipathChromaticNumber_le_of_copy [Finite U] [Finite V] {D₁ : Digraph U}
    {D₂ : Digraph V} (h₁ : D₁.IsOriented) (h₂ : D₂.IsOriented) (f : D₁.Copy D₂) :
    D₁.twoDipathChromaticNumber ≤ D₂.twoDipathChromaticNumber :=
  h₁.twoDipathChromaticNumber_le_of_hom h₂ f.toHom

theorem Iso.twoDipathEchromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.twoDipathEchromaticNumber = E.twoDipathEchromaticNumber := by
  simp only [twoDipathEchromaticNumber, Set.mem_ofPred_eq, φ.twoDipathColorable_iff]

theorem Iso.twoDipathChromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.twoDipathChromaticNumber = E.twoDipathChromaticNumber :=
  congrArg ENat.toNat φ.twoDipathEchromaticNumber_eq

@[simp] theorem twoDipathEchromaticNumber_reverse (D : Digraph V) :
    D.reverse.twoDipathEchromaticNumber = D.twoDipathEchromaticNumber := by
  simp only [twoDipathEchromaticNumber, Set.mem_ofPred_eq, twoDipathColorable_reverse_iff]

@[simp] theorem twoDipathChromaticNumber_reverse (D : Digraph V) :
    D.reverse.twoDipathChromaticNumber = D.twoDipathChromaticNumber :=
  congrArg ENat.toNat (twoDipathEchromaticNumber_reverse D)

@[simp] theorem twoDipathEchromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.twoDipathEchromaticNumber = 0 := nonpos_iff_eq_zero.mp <|
  (twoDipathEchromaticNumber_le_iff_twoDipathColorable (n := 0)).mpr
    (TwoDipathColorable.of_isEmpty D 0)

@[simp] theorem twoDipathChromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.twoDipathChromaticNumber = 0 := by simp [twoDipathChromaticNumber]

theorem twoDipathEchromaticNumber_bot [Nonempty V] :
    (⊥ : Digraph V).twoDipathEchromaticNumber = 1 :=
  (twoDipathEchromaticNumber_eq_add_one_iff (n := 0)).mpr
    ⟨twoDipathColorable_one_iff.mpr rfl, by simp⟩

theorem twoDipathChromaticNumber_bot [Nonempty V] :
    (⊥ : Digraph V).twoDipathChromaticNumber = 1 := by
  simp [twoDipathChromaticNumber, twoDipathEchromaticNumber_bot]

/-- The extended $2$-dipath chromatic number never exceeds the extended oriented chromatic number.
-/
theorem twoDipathEchromaticNumber_le_orientedEchromaticNumber (D : Digraph V) :
    D.twoDipathEchromaticNumber ≤ D.orientedEchromaticNumber :=
  le_orientedEchromaticNumber_iff_orientedColorable.mpr fun _ hn ↦
    twoDipathEchromaticNumber_le_iff_twoDipathColorable.mpr hn.twoDipathColorable

/-- For a finite oriented digraph `D`, `D.twoDipathChromaticNumber ≤ D.orientedChromaticNumber`. -/
theorem IsOriented.twoDipathChromaticNumber_le_orientedChromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.twoDipathChromaticNumber ≤ D.orientedChromaticNumber := by
  have hle := twoDipathEchromaticNumber_le_orientedEchromaticNumber D
  rwa [← hD.natCast_twoDipathChromaticNumber_eq_twoDipathEchromaticNumber,
    ← hD.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber, Nat.cast_le] at hle

/-- **Weak-component supremum formula (`ℕ∞`)**: `D.twoDipathEchromaticNumber` equals the supremum
of `(D.induce W.carrier).twoDipathEchromaticNumber` over all `W : D.WCC`. -/
theorem twoDipathEchromaticNumber_eq_iSup_wcc (D : Digraph V) :
    D.twoDipathEchromaticNumber = ⨆ W : D.WCC, (D.induce W.carrier).twoDipathEchromaticNumber := by
  apply le_antisymm
  · set S : ℕ∞ := ⨆ W : D.WCC, (D.induce W.carrier).twoDipathEchromaticNumber
    by_cases hS : S = ⊤
    · exact hS ▸ le_top
    · have hcov : D.TwoDipathColorable S.toNat := twoDipathColorable_iff_forall_wcc.mpr fun W ↦ by
        rw [← twoDipathEchromaticNumber_le_iff_twoDipathColorable, ENat.natCast_toNat hS]
        exact le_iSup (fun W : D.WCC ↦ (D.induce W.carrier).twoDipathEchromaticNumber) W
      rw [← ENat.natCast_toNat hS, twoDipathEchromaticNumber_le_iff_twoDipathColorable]
      exact hcov
  · exact iSup_le fun W ↦ twoDipathEchromaticNumber_induce_le D W.carrier

/-- **Weak-component supremum formula (`ℕ`)**: for a finite oriented digraph `D`,
`D.twoDipathChromaticNumber` equals `Finset.univ.sup` of
`(D.induce W.carrier).twoDipathChromaticNumber` over `W : D.WCC`. -/
theorem IsOriented.twoDipathChromaticNumber_eq_sup_wcc [Finite V] {D : Digraph V}
    [Fintype D.WCC] (hD : D.IsOriented) :
    D.twoDipathChromaticNumber =
      Finset.univ.sup fun W : D.WCC ↦ (D.induce W.carrier).twoDipathChromaticNumber := by
  apply le_antisymm
  · rw [hD.twoDipathChromaticNumber_le_iff_twoDipathColorable, twoDipathColorable_iff_forall_wcc]
    intro W
    rw [← (hD.induce W.carrier).twoDipathChromaticNumber_le_iff_twoDipathColorable]
    exact Finset.le_sup (f := fun W : D.WCC ↦ (D.induce W.carrier).twoDipathChromaticNumber)
      (Finset.mem_univ W)
  · exact Finset.sup_le fun W _ ↦ hD.twoDipathChromaticNumber_induce_le W.carrier

end TwoDipathColoring

/-! ### 2. Concrete `[Nontrivial]` Witnesses and Component-Locality Separation -/

section Witnesses
variable {U W : Type*}

/-- `cycTournamentFinThree` has `twoDipathChromaticNumber = 3`. -/
theorem twoDipathChromaticNumber_cycTournamentFinThree :
    cycTournamentFinThree.twoDipathChromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using isTournament_cycTournamentFinThree.isOriented.twoDipathChromaticNumber_le_card
  · rw [isTournament_cycTournamentFinThree.isOriented
      |>.le_twoDipathChromaticNumber_iff_twoDipathColorable]
    intro n ⟨c, hc⟩
    have hinj : Injective c := fun u v heq ↦ by_contra fun hne ↦
      (isTournament_cycTournamentFinThree.adj_or_adj hne).elim
        (fun h ↦ hc.ne_of_adj h heq) (fun h ↦ hc.ne_of_adj h heq.symm)
    simpa using Fintype.card_le_of_injective c hinj

/-- The directed $4$-vertex path `0 → 1 → 2 → 3` on `Fin 4`. -/
def dipathFinFour : Digraph (Fin 4) := ofArcSet {(0, 1), (1, 2), (2, 3)}

lemma dipathFinFour_def : dipathFinFour = ofArcSet {(0, 1), (1, 2), (2, 3)} := rfl

@[simp, grind =] theorem dipathFinFour_adj (u v : Fin 4) :
    dipathFinFour.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  simp [dipathFinFour_def, ofArcSet_adj, Prod.mk.injEq]

/-- Decidable adjacency instance for `Digraph.dipathFinFour`. -/
instance instDecidableRelDipathFinFourAdj : DecidableRel dipathFinFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (dipathFinFour_adj u v)

theorem isOriented_dipathFinFour : dipathFinFour.IsOriented := fun u v huv hvu ↦ by
  fin_cases u <;> fin_cases v <;> simp_all

theorem orientedColorable_three_dipathFinFour : dipathFinFour.OrientedColorable 3 := by
  rw [orientedColorable_iff_exists_isOriented_hom]
  refine ⟨cycTournamentFinThree, isTournament_cycTournamentFinThree.isOriented,
    ⟨⟨![0, 1, 2, 0], fun {u v} huv ↦ ?_⟩⟩⟩
  fin_cases u <;> fin_cases v <;> simp_all

theorem not_twoDipathColorable_two_dipathFinFour : ¬ dipathFinFour.TwoDipathColorable 2 := by
  rintro ⟨c, hc⟩
  have h01 := hc.ne_of_adj (by simp : dipathFinFour.Adj 0 1)
  have h12 := hc.ne_of_adj (by simp : dipathFinFour.Adj 1 2)
  have h02 := hc.ne_of_twoDipath (by simp : dipathFinFour.Adj 0 1) (by simp : dipathFinFour.Adj 1 2)
  omega

/-- `dipathFinFour` has `twoDipathChromaticNumber = 3` and `orientedChromaticNumber = 3`. -/
theorem chromaticNumbers_dipathFinFour :
    dipathFinFour.twoDipathChromaticNumber = 3 ∧ dipathFinFour.orientedChromaticNumber = 3 := by
  have h2_le : dipathFinFour.twoDipathChromaticNumber ≤ 3 :=
    isOriented_dipathFinFour.twoDipathChromaticNumber_le_iff_twoDipathColorable.mpr
      orientedColorable_three_dipathFinFour.twoDipathColorable
  have h2_ge : 3 ≤ dipathFinFour.twoDipathChromaticNumber := by
    by_contra hlt
    exact not_twoDipathColorable_two_dipathFinFour
      ((isOriented_dipathFinFour.twoDipathChromaticNumber_le_iff_twoDipathColorable (n := 2)).mp
        (by omega))
  have ho_le : dipathFinFour.orientedChromaticNumber ≤ 3 :=
    isOriented_dipathFinFour.orientedChromaticNumber_le_iff_orientedColorable.mpr
      orientedColorable_three_dipathFinFour
  have hle := isOriented_dipathFinFour.twoDipathChromaticNumber_le_orientedChromaticNumber
  omega

/-- Disjoint union of `ofLinearOrder (Fin 3)` and `dipathFinFour` on `Fin 3 ⊕ Fin 4`, separating
`twoDipathChromaticNumber = 3` from `orientedChromaticNumber = 4`. -/
def twoDipathNotOrientedExample : Digraph (Fin 3 ⊕ Fin 4) :=
  (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).sum dipathFinFour

lemma twoDipathNotOrientedExample_def :
    twoDipathNotOrientedExample =
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).sum dipathFinFour := rfl

theorem isOriented_twoDipathNotOrientedExample : twoDipathNotOrientedExample.IsOriented := by
  rw [twoDipathNotOrientedExample_def, isOriented_sum_iff]
  exact ⟨(isTournament_ofLinearOrder _).isOriented, isOriented_dipathFinFour⟩

/-- `twoDipathNotOrientedExample` has `twoDipathChromaticNumber = 3`. -/
theorem twoDipathChromaticNumber_twoDipathNotOrientedExample :
    twoDipathNotOrientedExample.twoDipathChromaticNumber = 3 := by
  have h3_left : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).TwoDipathColorable 3 := by
    simpa using twoDipathColorable_of_finite
      (isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 3))).isOriented
  have h3 : twoDipathNotOrientedExample.TwoDipathColorable 3 := by
    rw [twoDipathNotOrientedExample_def, twoDipathColorable_sum_iff]
    exact ⟨h3_left, orientedColorable_three_dipathFinFour.twoDipathColorable⟩
  have hnot2 : ¬ twoDipathNotOrientedExample.TwoDipathColorable 2 := fun h ↦
    not_twoDipathColorable_two_dipathFinFour
      (h.of_copy (Copy.inr (ofLinearOrder (inferInstance : LinearOrder (Fin 3))) dipathFinFour))
  exact isOriented_twoDipathNotOrientedExample.twoDipathChromaticNumber_eq_add_one_iff.mpr
    ⟨h3, hnot2⟩

/-- `twoDipathNotOrientedExample` has `orientedChromaticNumber = 4`. -/
theorem orientedChromaticNumber_twoDipathNotOrientedExample :
    twoDipathNotOrientedExample.orientedChromaticNumber = 4 := by
  have h4 : twoDipathNotOrientedExample.OrientedColorable 4 := by
    rw [orientedColorable_iff_exists_isOriented_hom]
    refine ⟨ofLinearOrder inferInstance, (isTournament_ofLinearOrder _).isOriented,
      ⟨⟨Sum.elim (Fin.castAdd 1) id, fun {x y} hxy ↦ ?_⟩⟩⟩
    rcases x with u | u <;> rcases y with v | v
    · exact Fin.lt_def.mpr ((sum_adj_inl_inl _ _ u v).mp hxy)
    · exact hxy.elim
    · exact hxy.elim
    · have huv : dipathFinFour.Adj u v := (sum_adj_inr_inr _ _ u v).mp hxy
      fin_cases u <;> fin_cases v <;> simp_all
  have hnot3 : ¬ twoDipathNotOrientedExample.OrientedColorable 3 := by
    rw [orientedColorable_iff_exists_isOriented_hom]
    rintro ⟨H, hH, ⟨φ⟩⟩
    let a0 := φ (.inl 0); let a1 := φ (.inl 1); let a2 := φ (.inl 2)
    have h01 : H.Adj a0 a1 := φ.map_rel (by simp [twoDipathNotOrientedExample_def])
    have h12 : H.Adj a1 a2 := φ.map_rel (by simp [twoDipathNotOrientedExample_def])
    have h02 : H.Adj a0 a2 := φ.map_rel (by simp [twoDipathNotOrientedExample_def])
    have hne01 := hH.isLoopless.ne_of_adj h01
    have hne12 := hH.isLoopless.ne_of_adj h12
    have hne02 := hH.isLoopless.ne_of_adj h02
    let rk : Fin 3 → ℕ := fun z ↦ if z = a0 then 0 else if z = a1 then 1 else 2
    have hcov : ∀ z : Fin 3, z = a0 ∨ z = a1 ∨ z = a2 := fun z ↦ by
      have hcard : ({a0, a1, a2} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]; simp [hne01, hne02]
      have huniv : ({a0, a1, a2} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      simpa [← huniv, or_assoc] using Finset.mem_univ z
    have hrk_lt : ∀ x y : Fin 3, H.Adj x y → rk x < rk y := fun x y hxy ↦ by
      rcases hcov x with rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl
      all_goals try exact (hH.isLoopless.not_adj_self _ hxy).elim
      all_goals try exact (hH h01 hxy).elim
      all_goals try exact (hH h12 hxy).elim
      all_goals try exact (hH h02 hxy).elim
      all_goals simp [rk, hne01.symm, hne02.symm, hne12.symm]
    have hb01 := hrk_lt _ _ (φ.map_rel (by simp [twoDipathNotOrientedExample_def] :
      twoDipathNotOrientedExample.Adj (.inr 0) (.inr 1)))
    have hb12 := hrk_lt _ _ (φ.map_rel (by simp [twoDipathNotOrientedExample_def] :
      twoDipathNotOrientedExample.Adj (.inr 1) (.inr 2)))
    have hb23 := hrk_lt _ _ (φ.map_rel (by simp [twoDipathNotOrientedExample_def] :
      twoDipathNotOrientedExample.Adj (.inr 2) (.inr 3)))
    have hle2 : rk (φ (.inr 3)) ≤ 2 := by dsimp [rk]; split_ifs <;> omega
    omega
  exact isOriented_twoDipathNotOrientedExample.orientedChromaticNumber_eq_add_one_iff.mpr
    ⟨h4, hnot3⟩

/-- Every weakly connected component of a disjoint union `D₁.sum D₂` lies entirely in the left
summand or entirely in the right summand. -/
theorem wcc_subset_inl_or_inr {D₁ : Digraph U} {D₂ : Digraph W} (Comp : (D₁.sum D₂).WCC) :
    (∀ x ∈ Comp.carrier, ∃ u : U, x = .inl u) ∨
      (∀ x ∈ Comp.carrier, ∃ w : W, x = .inr w) := by
  have hwalk : ∀ {a b : U ⊕ W} (p : (D₁.sum D₂).toSimpleGraphInclusive.Walk a b),
      (∀ u : U, a = .inl u → ∃ u', b = .inl u') ∧
        (∀ w : W, a = .inr w → ∃ w', b = .inr w') := fun p ↦ by
    induction p with
    | nil => exact ⟨fun u h ↦ ⟨u, h⟩, fun w h ↦ ⟨w, h⟩⟩
    | @cons x y _ hxy _ ih =>
      rcases hxy.2 with hadj | hadj
      · cases x <;> cases y <;> first | exact hadj.elim |
          exact ⟨fun _ _ ↦ ih.1 _ rfl, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩ |
          exact ⟨fun _ h ↦ (Sum.inl_ne_inr h.symm).elim, fun _ _ ↦ ih.2 _ rfl⟩
      · cases x <;> cases y <;> first | exact hadj.elim |
          exact ⟨fun _ _ ↦ ih.1 _ rfl, fun _ h ↦ (Sum.inl_ne_inr h).elim⟩ |
          exact ⟨fun _ h ↦ (Sum.inl_ne_inr h.symm).elim, fun _ _ ↦ ih.2 _ rfl⟩
  obtain ⟨r, hr⟩ := Comp.carrier_nonempty
  cases r with
  | inl u₀ => refine .inl fun x hx ↦ ?_; obtain ⟨p⟩ := toWCC_eq_iff_reachable.mp (hr.trans hx.symm)
              exact (hwalk p).1 u₀ rfl
  | inr w₀ => refine .inr fun x hx ↦ ?_; obtain ⟨p⟩ := toWCC_eq_iff_reachable.mp (hr.trans hx.symm)
              exact (hwalk p).2 w₀ rfl

/-- Separation witness: `twoDipathNotOrientedExample` has
`twoDipathChromaticNumber = 3 < 4 = orientedChromaticNumber`, and every weak component has
`orientedChromaticNumber < 4 = twoDipathNotOrientedExample.orientedChromaticNumber`. -/
theorem separation_twoDipathNotOrientedExample :
    twoDipathNotOrientedExample.twoDipathChromaticNumber = 3 ∧
      twoDipathNotOrientedExample.orientedChromaticNumber = 4 ∧
      ∀ Comp : twoDipathNotOrientedExample.WCC,
        (twoDipathNotOrientedExample.induce Comp.carrier).orientedChromaticNumber <
          twoDipathNotOrientedExample.orientedChromaticNumber := by
  refine ⟨twoDipathChromaticNumber_twoDipathNotOrientedExample,
    orientedChromaticNumber_twoDipathNotOrientedExample, fun Comp ↦ ?_⟩
  rw [orientedChromaticNumber_twoDipathNotOrientedExample]
  have hle : (twoDipathNotOrientedExample.induce Comp.carrier).orientedChromaticNumber ≤ 3 := by
    have hcomp_or := isOriented_twoDipathNotOrientedExample.induce Comp.carrier
    rcases wcc_subset_inl_or_inr Comp with hinl | hinr
    · have hex : ∀ x : Comp.carrier, ∃ u : Fin 3, x.val = .inl u := fun x ↦ hinl x.val x.property
      let φ : (twoDipathNotOrientedExample.induce Comp.carrier).Hom
          (ofLinearOrder (inferInstance : LinearOrder (Fin 3))) :=
        ⟨fun x ↦ (hex x).choose, fun {x y} hxy ↦ by
          have hadj := induce_adj.mp hxy; rw [(hex x).choose_spec, (hex y).choose_spec] at hadj
          exact (sum_adj_inl_inl _ _ _ _).mp hadj⟩
      exact (hcomp_or.orientedChromaticNumber_le_of_hom
        (isTournament_ofLinearOrder _).isOriented φ).trans_eq
        (by simpa using (isTournament_ofLinearOrder
          (inferInstance : LinearOrder (Fin 3))).orientedChromaticNumber_eq_card)
    · have hex : ∀ x : Comp.carrier, ∃ w : Fin 4, x.val = .inr w := fun x ↦ hinr x.val x.property
      let φ : (twoDipathNotOrientedExample.induce Comp.carrier).Hom dipathFinFour :=
        ⟨fun x ↦ (hex x).choose, fun {x y} hxy ↦ by
          have hadj := induce_adj.mp hxy; rw [(hex x).choose_spec, (hex y).choose_spec] at hadj
          exact (sum_adj_inr_inr _ _ _ _).mp hadj⟩
      exact (hcomp_or.orientedChromaticNumber_le_of_hom isOriented_dipathFinFour φ).trans_eq
        chromaticNumbers_dipathFinFour.2
  omega

/-- Non-oriented vs oriented boundary witnesses for $2$-dipath colorings on `Fin 2`. -/
theorem exists_fin_two_twoDipathColoring_boundary_witnesses :
    ((⊤ : Digraph (Fin 2)).loopless.IsLoopless ∧
      ¬ (⊤ : Digraph (Fin 2)).loopless.IsOriented ∧
      (⊤ : Digraph (Fin 2)).loopless.twoDipathEchromaticNumber = ⊤) ∧
      (singleArc.IsOriented ∧ singleArc.twoDipathChromaticNumber = 2) := by
  have hnot_or : ¬ (⊤ : Digraph (Fin 2)).loopless.IsOriented :=
    fun h ↦ h ⟨trivial, Fin.zero_ne_one⟩ ⟨trivial, Fin.zero_ne_one.symm⟩
  have hsingle_2 : singleArc.TwoDipathColorable 2 :=
    (orientedColorable_two_iff_forall_not_twoDipath.mpr fun u v w huv hvw ↦ by
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all).twoDipathColorable
  have hsingle_not1 : ¬ singleArc.TwoDipathColorable 1 := by
    rw [twoDipathColorable_one_iff]
    intro h
    have h01 : singleArc.Adj 0 1 := by simp
    rwa [h] at h01
  exact ⟨⟨isLoopless_loopless ⊤, hnot_or,
    twoDipathEchromaticNumber_eq_top_of_not_isOriented hnot_or⟩,
    ⟨isOriented_singleArc,
      isOriented_singleArc.twoDipathChromaticNumber_eq_add_one_iff.mpr ⟨hsingle_2, hsingle_not1⟩⟩⟩

end Witnesses

/-! ### 3. Open Conjectures -/

section Conjectures

universe u

/-- **Bounded-degeneracy quadratic lower-bound conjecture** (A. Clow and L. Stacho,
*Discrete Mathematics*, 114746 (2026), DOI `10.1016/j.disc.2025.114746`): there exist a
degeneracy bound `d : ℕ` and a sequence of finite oriented digraphs `G n` of degeneracy at most
`d` whose $2$-dipath chromatic numbers tend to infinity and satisfy
`c * χ₂(G n) ^ 2 ≤ χ_o(G n)` eventually for some constant `c > 0`. -/
def BoundedDegeneracyOrientedLowerBoundConjecture : Prop :=
  ∃ (d : ℕ) (V : ℕ → Type u) (_ : ∀ n, Finite (V n)) (G : ∀ n, Digraph (V n)),
    (∀ n, (G n).IsOriented) ∧
    (∀ n, (G n).toSimpleGraphInclusive.degeneracy ≤ d) ∧
    Filter.Tendsto (fun n ↦ (G n).twoDipathChromaticNumber) Filter.atTop Filter.atTop ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * ((G n).twoDipathChromaticNumber : ℝ) ^ 2 ≤ ((G n).orientedChromaticNumber : ℝ)

/-- Definitional expansion of `Digraph.BoundedDegeneracyOrientedLowerBoundConjecture`. -/
lemma boundedDegeneracyOrientedLowerBoundConjecture_def :
    BoundedDegeneracyOrientedLowerBoundConjecture.{u} =
      ∃ (d : ℕ) (V : ℕ → Type u) (_ : ∀ n, Finite (V n)) (G : ∀ n, Digraph (V n)),
        (∀ n, (G n).IsOriented) ∧
        (∀ n, (G n).toSimpleGraphInclusive.degeneracy ≤ d) ∧
        Filter.Tendsto (fun n ↦ (G n).twoDipathChromaticNumber) Filter.atTop Filter.atTop ∧
        ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
          c * ((G n).twoDipathChromaticNumber : ℝ) ^ 2 ≤
            ((G n).orientedChromaticNumber : ℝ) := rfl

/-- Logical characterization of `Digraph.BoundedDegeneracyOrientedLowerBoundConjecture`. -/
@[simp]
theorem boundedDegeneracyOrientedLowerBoundConjecture_iff :
    BoundedDegeneracyOrientedLowerBoundConjecture.{u} ↔
      ∃ (d : ℕ) (V : ℕ → Type u) (_ : ∀ n, Finite (V n)) (G : ∀ n, Digraph (V n)),
        (∀ n, (G n).IsOriented) ∧
        (∀ n, (G n).toSimpleGraphInclusive.degeneracy ≤ d) ∧
        Filter.Tendsto (fun n ↦ (G n).twoDipathChromaticNumber) Filter.atTop Filter.atTop ∧
        ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
          c * ((G n).twoDipathChromaticNumber : ℝ) ^ 2 ≤
            ((G n).orientedChromaticNumber : ℝ) :=
  Iff.rfl

end Conjectures

end Digraph

module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Oriented Colorings, Maximum-Degree Bounds, and Arc-Deletion Degeneracy

This module develops oriented vertex colorings, oriented chromatic numbers, maximum-degree bounds,
and single-arc deletion degeneracy and coloring extensions for directed graphs (`Digraph V`) on
arbitrary and finite vertex types:

1. **Oriented colorings and oriented chromatic numbers**:
   `Digraph.IsOrientedColoring`, `Digraph.OrientedColorable`, `Digraph.orientedEchromaticNumber`,
   and `Digraph.orientedChromaticNumber`, together with the symmetric two-bullet characterization
   (`Digraph.isOrientedColoring_iff_paper`), oriented-graph and tournament homomorphism
   characterizations (`Digraph.isOrientedColoring_iff_exists_isOriented_hom`,
   `Digraph.orientedColorable_iff_exists_isOriented_hom`,
   `Digraph.orientedColorable_iff_exists_isTournament_hom`), $2$-colorability via absence of
   $2$-dipaths (`Digraph.orientedColorable_two_iff_forall_not_twoDipath`), disjoint-union coloring
   (`Digraph.orientedColorable_sum`), exact tournament values
   (`Digraph.IsTournament.orientedChromaticNumber_eq_card`), homomorphism pullback, monotonicity,
   converse invariance, and acyclic/simple-graph comparisons.
2. **Maximum degree, degeneracy, and single-arc deletion bounds**:
   `Digraph.maxDegree` (`D.toSimpleGraphInclusive.maxDegree`), total-degree bounds
   (`Digraph.IsOriented.outDegree_add_inDegree_le_maxDegree`,
   `Digraph.IsOriented.totalDegree_le_maxDegree`),
   `Digraph.degeneracy_toSimpleGraphInclusive_le_maxDegree`, preconnected arc-deletion degeneracy
   drop (`Digraph.IsOriented.isSubgraphDegenerate_sub_one_eraseArc`,
   `Digraph.IsOriented.degeneracy_eraseArc_lt_maxDegree`), and the $+2$-color extension under
   single-arc deletion (`Digraph.orientedColorable_add_two_of_eraseArc`,
   `Digraph.IsOriented.orientedChromaticNumber_le_eraseArc_add_two`).
3. **Concrete `[Nontrivial]` boundary witnesses**:
   exact oriented chromatic numbers on `Digraph.cycTournamentFinThree`, `Digraph.singleArc`, and
   the symmetric loopless digraph `(⊤: Digraph (Fin 2)).loopless`.

### Boundary regimes
Any digraph admitting an oriented coloring is forced to be oriented (`IsOriented`); hence every
non-oriented digraph (including digraphs with self-loops or symmetric $2$-cycles) has
`orientedEchromaticNumber = ⊤` (with `.toNat = 0`). All `ℕ`-valued chromatic identities are
therefore guarded by `[Finite V]` and `D.IsOriented`. On an empty vertex type, both
`orientedEchromaticNumber` and `orientedChromaticNumber` equal `0`.

## Main declarations

- `Digraph.IsOrientedColoring`, `Digraph.OrientedColorable`, `Digraph.orientedEchromaticNumber`,
  `Digraph.orientedChromaticNumber`, `Digraph.isOrientedColoring_iff_paper`,
  `Digraph.isOrientedColoring_iff_exists_isOriented_hom`,
  `Digraph.orientedColorable_iff_exists_isOriented_hom`,
  `Digraph.orientedColorable_iff_exists_isTournament_hom`,
  `Digraph.orientedColorable_two_iff_forall_not_twoDipath`,
  `Digraph.IsTournament.orientedChromaticNumber_eq_card`
- `Digraph.maxDegree`, `Digraph.IsOriented.outDegree_add_inDegree_le_maxDegree`,
  `Digraph.IsOriented.totalDegree_le_maxDegree`,
  `Digraph.degeneracy_toSimpleGraphInclusive_le_maxDegree`,
  `Digraph.IsOriented.isSubgraphDegenerate_sub_one_eraseArc`,
  `Digraph.IsOriented.degeneracy_eraseArc_lt_maxDegree`,
  `Digraph.orientedColorable_add_two_of_eraseArc`,
  `Digraph.IsOriented.orientedChromaticNumber_le_eraseArc_add_two`
- `Digraph.orientedChromaticNumber_cycTournamentFinThree`,
  `Digraph.exists_fin_two_orientedColoring_boundary_witnesses`

## References

* Alexander Clow, Ladislav Stacho, *Oriented Colouring Graphs of Bounded Degree and Degeneracy*,
  arXiv:2304.09320 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Oriented Colorings and Oriented Chromatic Numbers -/

section OrientedColoring
variable {U V W α β : Type*}

/-- An *oriented coloring* of a digraph `D` into a color palette `α` is a proper vertex coloring
such that no two arcs `(u, v)` and `(x, y)` satisfy `c u = c y` and `c v = c x`. -/
def IsOrientedColoring (D : Digraph V) (c : V → α) : Prop :=
  (∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
    ∀ ⦃u v x y : V⦄, D.Adj u v → D.Adj x y → c u = c y → c v ≠ c x

lemma isOrientedColoring_def (D : Digraph V) (c : V → α) :
    D.IsOrientedColoring c =
      ((∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v x y : V⦄, D.Adj u v → D.Adj x y → c u = c y → c v ≠ c x) := rfl

@[grind =] theorem isOrientedColoring_iff {D : Digraph V} {c : V → α} :
    D.IsOrientedColoring c ↔
      (∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v x y : V⦄, D.Adj u v → D.Adj x y → c u = c y → c v ≠ c x := .rfl

theorem IsOrientedColoring.ne_of_adj {D : Digraph V} {c : V → α} (hc : D.IsOrientedColoring c)
    {u v : V} (huv : D.Adj u v) : c u ≠ c v := hc.1 huv

theorem IsOrientedColoring.ne_of_adj_of_eq {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) {u v x y : V} (huv : D.Adj u v) (hxy : D.Adj x y)
    (heq : c u = c y) : c v ≠ c x := hc.2 huv hxy heq

/-- Any digraph admitting an oriented coloring is oriented (`IsOriented`). -/
theorem IsOrientedColoring.isOriented {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) : D.IsOriented :=
  fun _ _ huv hvu ↦ hc.ne_of_adj_of_eq huv hvu rfl rfl

theorem IsOrientedColoring.isLoopless {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) : D.IsLoopless := hc.isOriented.isLoopless

/-- Symmetric two-bullet paper characterization of `Digraph.IsOrientedColoring`. -/
theorem isOrientedColoring_iff_paper {D : Digraph V} {c : V → α} :
    D.IsOrientedColoring c ↔
      (∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v x y : V⦄, D.Adj u v → D.Adj x y →
          (c u = c y → c v ≠ c x) ∧ (c v = c x → c u ≠ c y) := by
  rw [isOrientedColoring_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v x y huv hxy ↦
    ⟨fun h ↦ h2 huv hxy h, fun h ↦ (h2 hxy huv h.symm).symm⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ huv hxy ↦ (h2 huv hxy).1⟩⟩

theorem isOrientedColoring_iff_toSimpleGraphInclusive {D : Digraph V} {c : V → α} :
    D.IsOrientedColoring c ↔
      (∀ ⦃u v : V⦄, D.toSimpleGraphInclusive.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v x y : V⦄, D.Adj u v → D.Adj x y → c u = c y → c v ≠ c x := by
  rw [isOrientedColoring_iff]
  refine and_congr_left fun h2 ↦ ⟨fun h1 _ _ huv ↦ huv.2.elim (fun h ↦ h1 h)
    fun h ↦ (h1 h).symm, fun h1 u v huv ↦ ?_⟩
  by_cases hne : u = v
  · subst hne; exact (h2 huv huv rfl rfl).elim
  · exact h1 ⟨hne, .inl huv⟩

/-- View an oriented coloring of `D` as a proper coloring of `D.toSimpleGraphInclusive`. -/
def IsOrientedColoring.toSimpleGraphColoring {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) : D.toSimpleGraphInclusive.Coloring α :=
  SimpleGraph.Coloring.mk c fun h ↦
    h.2.elim (fun huv ↦ hc.ne_of_adj huv) fun hvu ↦ (hc.ne_of_adj hvu).symm

@[simp] theorem IsOrientedColoring.coe_toSimpleGraphColoring {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) : ⇑hc.toSimpleGraphColoring = c := rfl

private lemma exists_tournament_ge_of_isOriented {H : Digraph α} (hH : H.IsOriented) :
    ∃ T : Digraph α, T.IsTournament ∧ H ≤ T := by
  refine ⟨⟨fun a b ↦ H.Adj a b ∨ (¬ H.Adj b a ∧ WellOrderingRel a b)⟩, ?_, fun _ _ h ↦ .inl h⟩
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun a ha ↦ ha.elim (hH.isLoopless.not_adj_self a) fun h ↦ irrefl_of WellOrderingRel a h.2,
    fun a b hne ↦ ⟨?_, ?_⟩⟩
  · rintro (hab | ⟨hnba, hrel⟩) (hba | ⟨hnab, hrel'⟩)
    exacts [hH hab hba, hnab hab, hnba hba, asymm_of WellOrderingRel hrel hrel']
  · intro hnba; by_cases hab : H.Adj a b
    · exact .inl hab
    · rcases trichotomous_of WellOrderingRel a b with hrel | rfl | hrel
      · exact .inr ⟨fun hba ↦ hnba (.inl hba), hrel⟩
      · exact (hne rfl).elim
      · exact (hnba (.inr ⟨hab, hrel⟩)).elim

/-- Homomorphism characterization: `D.IsOrientedColoring c` holds if and only if `c` maps `D`
into some oriented digraph on `α`. -/
theorem isOrientedColoring_iff_exists_isOriented_hom {D : Digraph V} {c : V → α} :
    D.IsOrientedColoring c ↔
      ∃ H : Digraph α, H.IsOriented ∧ ∀ ⦃u v : V⦄, D.Adj u v → H.Adj (c u) (c v) := by
  refine ⟨fun hc ↦ ⟨⟨fun a b ↦ ∃ u v, D.Adj u v ∧ c u = a ∧ c v = b⟩, ?_, fun _ _ h ↦
    ⟨_, _, h, rfl, rfl⟩⟩, fun ⟨H, hH, hhom⟩ ↦ ⟨fun _ _ huv ↦ hH.isLoopless.ne_of_adj (hhom huv),
      fun _ _ _ _ huv hxy heq hvx ↦ hH (hhom huv) (heq ▸ hvx ▸ hhom hxy)⟩⟩
  rintro a b ⟨u, v, huv, rfl, rfl⟩ ⟨x, y, hxy, hcx, hcy⟩
  exact hc.ne_of_adj_of_eq huv hxy hcy.symm hcx.symm

/-- Tournament homomorphism characterization of `Digraph.IsOrientedColoring`. -/
theorem isOrientedColoring_iff_exists_isTournament_hom {D : Digraph V} {c : V → α} :
    D.IsOrientedColoring c ↔
      ∃ T : Digraph α, T.IsTournament ∧ ∀ ⦃u v : V⦄, D.Adj u v → T.Adj (c u) (c v) := by
  rw [isOrientedColoring_iff_exists_isOriented_hom]
  refine ⟨fun ⟨H, hH, hhom⟩ ↦ ?_, fun ⟨T, hT, hhom⟩ ↦ ⟨T, hT.isOriented, hhom⟩⟩
  obtain ⟨T, hT, hle⟩ := exists_tournament_ge_of_isOriented hH
  exact ⟨T, hT, fun _ _ huv ↦ hle (hhom huv)⟩

/-- Every oriented coloring of `D` is an acyclic coloring of `D`. -/
theorem IsOrientedColoring.isAcyclicColoring {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) : D.IsAcyclicColoring c := by
  intro a; rw [isAcyclic_iff]; intro x hx
  obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hx
  exact hc.ne_of_adj (induce_adj.mp hxy) (x.property.trans y.property.symm)

theorem IsOrientedColoring.comp_injective {D : Digraph V} {c : V → α}
    (hc : D.IsOrientedColoring c) {f : α → β} (hf : Injective f) :
    D.IsOrientedColoring (f ∘ c) :=
  ⟨fun _ _ huv h ↦ hc.ne_of_adj huv (hf h),
    fun _ _ _ _ huv hxy heq h ↦ hc.ne_of_adj_of_eq huv hxy (hf heq) (hf h)⟩

theorem IsOrientedColoring.comp_hom {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Hom D₂)
    {c : V → α} (hc : D₂.IsOrientedColoring c) : D₁.IsOrientedColoring (c ∘ φ) :=
  ⟨fun _ _ huv ↦ hc.ne_of_adj (φ.map_rel huv),
    fun _ _ _ _ huv hxy heq ↦ hc.ne_of_adj_of_eq (φ.map_rel huv) (φ.map_rel hxy) heq⟩

theorem IsOrientedColoring.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {c : V → α}
    (hc : D₂.IsOrientedColoring c) : D₁.IsOrientedColoring c :=
  hc.comp_hom ⟨_root_.id, fun huv ↦ hle huv⟩

theorem IsOrientedColoring.induce {D : Digraph V} {c : V → α} (hc : D.IsOrientedColoring c)
    (S : Set V) : (D.induce S).IsOrientedColoring (fun x : S ↦ c x.val) :=
  hc.comp_hom ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩

theorem IsOrientedColoring.of_copy {D₁ : Digraph U} {D₂ : Digraph V} (f : D₁.Copy D₂)
    {c : V → α} (hc : D₂.IsOrientedColoring c) : D₁.IsOrientedColoring (c ∘ f) :=
  hc.comp_hom f.toHom

theorem Iso.isOrientedColoring_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {c : W → α}
    (hc : E.IsOrientedColoring c) : D.IsOrientedColoring (c ∘ φ) :=
  hc.comp_hom φ.toRelEmbedding.toRelHom

theorem Iso.isOrientedColoring_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {c : W → α} :
    D.IsOrientedColoring (c ∘ φ) ↔ E.IsOrientedColoring c :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_hom φ.symm.toRelEmbedding.toRelHom,
    φ.isOrientedColoring_comp⟩

@[simp] theorem isOrientedColoring_reverse_iff {D : Digraph V} {c : V → α} :
    D.reverse.IsOrientedColoring c ↔ D.IsOrientedColoring c :=
  ⟨fun h ↦ ⟨fun _ _ huv ↦ (h.ne_of_adj huv).symm,
    fun _ _ _ _ huv hxy heq hvx ↦ h.ne_of_adj_of_eq hxy huv heq.symm hvx.symm⟩,
  fun h ↦ ⟨fun _ _ huv ↦ (h.ne_of_adj huv).symm,
    fun _ _ _ _ huv hxy heq hvx ↦ h.ne_of_adj_of_eq hxy huv heq.symm hvx.symm⟩⟩

theorem IsOriented.isOrientedColoring_of_injective {D : Digraph V} (hD : D.IsOriented)
    {c : V → α} (hc : Injective c) : D.IsOrientedColoring c :=
  ⟨fun _ _ huv h ↦ hD.isLoopless.ne_of_adj huv (hc h),
    fun _ _ _ _ huv hxy heq h ↦ hD huv ((hc heq) ▸ (hc h) ▸ hxy)⟩

/-- A digraph `D` is `n`-oriented-colorable if it admits an oriented coloring with `Fin n`. -/
def OrientedColorable (D : Digraph V) (n : ℕ) : Prop := ∃ c : V → Fin n, D.IsOrientedColoring c

lemma orientedColorable_def (D : Digraph V) (n : ℕ) :
    D.OrientedColorable n = ∃ c : V → Fin n, D.IsOrientedColoring c := rfl

@[grind =] theorem orientedColorable_iff {D : Digraph V} {n : ℕ} :
    D.OrientedColorable n ↔ ∃ c : V → Fin n, D.IsOrientedColoring c := .rfl

theorem OrientedColorable.mono {D : Digraph V} {m n : ℕ} (h : D.OrientedColorable m)
    (hle : m ≤ n) : D.OrientedColorable n :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

theorem OrientedColorable.isOriented {D : Digraph V} {n : ℕ} (h : D.OrientedColorable n) :
    D.IsOriented := let ⟨_, hc⟩ := h; hc.isOriented

theorem OrientedColorable.isLoopless {D : Digraph V} {n : ℕ} (h : D.OrientedColorable n) :
    D.IsLoopless := h.isOriented.isLoopless

theorem OrientedColorable.acyclicColorable {D : Digraph V} {n : ℕ}
    (h : D.OrientedColorable n) : D.AcyclicColorable n :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isAcyclicColoring⟩

theorem OrientedColorable.colorable_toSimpleGraphInclusive {D : Digraph V} {n : ℕ}
    (h : D.OrientedColorable n) : D.toSimpleGraphInclusive.Colorable n :=
  let ⟨_, hc⟩ := h; ⟨hc.toSimpleGraphColoring⟩

theorem OrientedColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) :
    D.OrientedColorable n := ⟨isEmptyElim, ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩

@[simp] theorem orientedColorable_zero_iff {D : Digraph V} :
    D.OrientedColorable 0 ↔ IsEmpty V := ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ .of_isEmpty D 0⟩

@[simp] theorem orientedColorable_one_iff {D : Digraph V} : D.OrientedColorable 1 ↔ D = ⊥ :=
  ⟨fun ⟨c, hc⟩ ↦ Digraph.ext (funext₂ fun u v ↦ propext (iff_of_false
    (fun huv ↦ hc.ne_of_adj huv (Subsingleton.elim (c u) (c v))) id)),
  fun h ↦ h ▸ ⟨fun _ ↦ 0, ⟨fun _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim⟩⟩⟩

/-- A digraph is `2`-oriented-colorable if and only if it contains no directed $2$-path
(`u → v → w`). -/
theorem orientedColorable_two_iff_forall_not_twoDipath {D : Digraph V} :
    D.OrientedColorable 2 ↔ ∀ ⦃u v w : V⦄, D.Adj u v → ¬ D.Adj v w := by
  classical
  constructor
  · rintro ⟨c, hc⟩ u v w huv hvw
    have huv_ne : c u ≠ c v := hc.ne_of_adj huv
    have hvw_ne : c v ≠ c w := hc.ne_of_adj hvw
    exact hc.ne_of_adj_of_eq huv hvw (by omega) rfl
  · intro hno
    refine ⟨fun v ↦ if ∃ w, D.Adj v w then 0 else 1, ⟨fun u v huv ↦ ?_, fun u v x y huv hxy ↦ ?_⟩⟩
    · have h1 : ∃ w, D.Adj u w := ⟨v, huv⟩
      have h2 : ¬ ∃ w, D.Adj v w := fun ⟨w, hvw⟩ ↦ hno huv hvw
      simp [h1, h2]
    · have h1 : ∃ w, D.Adj u w := ⟨v, huv⟩
      have h2 : ¬ ∃ z, D.Adj y z := fun ⟨z, hyz⟩ ↦ hno hxy hyz
      simp [h1, h2]

theorem OrientedColorable.of_hom {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Hom D₂) {n : ℕ}
    (h : D₂.OrientedColorable n) : D₁.OrientedColorable n :=
  let ⟨c, hc⟩ := h; ⟨c ∘ φ, hc.comp_hom φ⟩

theorem OrientedColorable.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {n : ℕ}
    (h : D₂.OrientedColorable n) : D₁.OrientedColorable n :=
  h.of_hom ⟨_root_.id, fun huv ↦ hle huv⟩

theorem OrientedColorable.induce {D : Digraph V} {n : ℕ} (h : D.OrientedColorable n) (S : Set V) :
    (D.induce S).OrientedColorable n := let ⟨c, hc⟩ := h; ⟨fun x ↦ c x.val, hc.induce S⟩

theorem OrientedColorable.of_copy {D₁ : Digraph U} {D₂ : Digraph V} (f : D₁.Copy D₂) {n : ℕ}
    (h : D₂.OrientedColorable n) : D₁.OrientedColorable n := h.of_hom f.toHom

theorem Iso.orientedColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.OrientedColorable n ↔ E.OrientedColorable n :=
  ⟨fun h ↦ h.of_hom φ.symm.toRelEmbedding.toRelHom, fun h ↦ h.of_hom φ.toRelEmbedding.toRelHom⟩

@[simp] theorem orientedColorable_reverse_iff {D : Digraph V} {n : ℕ} :
    D.reverse.OrientedColorable n ↔ D.OrientedColorable n := by
  simp only [orientedColorable_iff, isOrientedColoring_reverse_iff]

/-- Every oriented digraph on a finite vertex type `V` is `(Nat.card V)`-oriented-colorable. -/
theorem orientedColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsOriented) :
    D.OrientedColorable (Nat.card V) := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact ⟨e, hD.isOrientedColoring_of_injective e.injective⟩

theorem IsOriented.orientedColorable_of_hom [Finite α] {D : Digraph V} {H : Digraph α}
    (hH : H.IsOriented) (φ : D.Hom H) : D.OrientedColorable (Nat.card α) :=
  (orientedColorable_of_finite hH).of_hom φ

/-- Homomorphism characterization of `OrientedColorable`: `D` is `n`-oriented-colorable if and
only if there exists an oriented digraph `H` on `Fin n` receiving a homomorphism from `D`. -/
theorem orientedColorable_iff_exists_isOriented_hom {D : Digraph V} {n : ℕ} :
    D.OrientedColorable n ↔ ∃ H : Digraph (Fin n), H.IsOriented ∧ Nonempty (D.Hom H) :=
  ⟨fun ⟨c, hc⟩ ↦ let ⟨H, hH, h⟩ := isOrientedColoring_iff_exists_isOriented_hom.mp hc
    ⟨H, hH, ⟨⟨c, fun {_ _} hab ↦ h hab⟩⟩⟩,
  fun ⟨H, hH, ⟨φ⟩⟩ ↦ ⟨φ, isOrientedColoring_iff_exists_isOriented_hom.mpr
    ⟨H, hH, fun _ _ h ↦ φ.map_rel h⟩⟩⟩

/-- Tournament homomorphism characterization of `OrientedColorable`. -/
theorem orientedColorable_iff_exists_isTournament_hom {D : Digraph V} {n : ℕ} :
    D.OrientedColorable n ↔ ∃ T : Digraph (Fin n), T.IsTournament ∧ Nonempty (D.Hom T) :=
  ⟨fun ⟨c, hc⟩ ↦ let ⟨T, hT, h⟩ := isOrientedColoring_iff_exists_isTournament_hom.mp hc
    ⟨T, hT, ⟨⟨c, fun {_ _} hab ↦ h hab⟩⟩⟩,
  fun ⟨T, hT, ⟨φ⟩⟩ ↦ ⟨φ, isOrientedColoring_iff_exists_isTournament_hom.mpr
    ⟨T, hT, fun _ _ h ↦ φ.map_rel h⟩⟩⟩

/-- Disjoint unions of oriented-colorable digraphs are oriented-colorable with `m + n` colors. -/
theorem orientedColorable_sum {D₁ : Digraph U} {D₂ : Digraph W} {m n : ℕ}
    (h₁ : D₁.OrientedColorable m) (h₂ : D₂.OrientedColorable n) :
    (D₁.sum D₂).OrientedColorable (m + n) := by
  obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨Sum.elim (Fin.castAdd n ∘ c₁) (Fin.natAdd m ∘ c₂), ⟨?_, ?_⟩⟩
  · rintro (u | u) (v | v) huv
    · exact (Fin.castAdd_injective m n).ne (hc₁.ne_of_adj ((sum_adj_inl_inl D₁ D₂ u v).mp huv))
    · exact huv.elim
    · exact huv.elim
    · exact (Fin.natAdd_injective n m).ne (hc₂.ne_of_adj ((sum_adj_inr_inr D₁ D₂ u v).mp huv))
  · rintro (u | u) (v | v) (x | x) (y | y) huv hxy heq
    all_goals first
      | exact huv.elim
      | exact hxy.elim
      | exact (Fin.castAdd_injective m n).ne (hc₁.ne_of_adj_of_eq
          ((sum_adj_inl_inl D₁ D₂ u v).mp huv) ((sum_adj_inl_inl D₁ D₂ x y).mp hxy)
          (Fin.castAdd_injective m n heq))
      | exact (Fin.natAdd_injective n m).ne (hc₂.ne_of_adj_of_eq
          ((sum_adj_inr_inr D₁ D₂ u v).mp huv) ((sum_adj_inr_inr D₁ D₂ x y).mp hxy)
          (Fin.natAdd_injective n m heq))
      | (simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.ext_iff,
           Fin.val_castAdd, Fin.val_natAdd] at heq
         have hcu : (c₁ u).val < m := (c₁ u).isLt
         omega)
      | (simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply, Fin.ext_iff,
           Fin.val_natAdd, Fin.val_castAdd] at heq
         have hcy : (c₁ y).val < m := (c₁ y).isLt
         omega)

/-- Extended (`ℕ∞`) oriented chromatic number of `D`: infimum of `n : ℕ∞` with
`D.OrientedColorable n`. -/
noncomputable def orientedEchromaticNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.OrientedColorable, (n : ℕ∞)

lemma orientedEchromaticNumber_def (D : Digraph V) :
    D.orientedEchromaticNumber = ⨅ n ∈ Set.ofPred D.OrientedColorable, (n : ℕ∞) := rfl

/-- The `ℕ`-valued oriented chromatic number of `D`, defined as `D.orientedEchromaticNumber.toNat`.
-/
noncomputable def orientedChromaticNumber (D : Digraph V) : ℕ := D.orientedEchromaticNumber.toNat

lemma orientedChromaticNumber_def (D : Digraph V) :
    D.orientedChromaticNumber = D.orientedEchromaticNumber.toNat := rfl

theorem le_orientedEchromaticNumber_iff_orientedColorable {D : Digraph V} {k : ℕ∞} :
    k ≤ D.orientedEchromaticNumber ↔ ∀ n : ℕ, D.OrientedColorable n → k ≤ (n : ℕ∞) := by
  simp [orientedEchromaticNumber]

theorem OrientedColorable.orientedEchromaticNumber_le {D : Digraph V} {n : ℕ}
    (h : D.OrientedColorable n) : D.orientedEchromaticNumber ≤ n :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

theorem OrientedColorable.orientedEchromaticNumber_eq_sInf {D : Digraph V} {n : ℕ}
    (h : D.OrientedColorable n) :
    D.orientedEchromaticNumber = (sInf {m : ℕ | D.OrientedColorable m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨n, h⟩, orientedEchromaticNumber]

theorem orientedEchromaticNumber_ne_top_iff {D : Digraph V} :
    D.orientedEchromaticNumber ≠ ⊤ ↔ ∃ n : ℕ, D.OrientedColorable n := by
  simp [orientedEchromaticNumber]

theorem orientedEchromaticNumber_le_iff_orientedColorable {D : Digraph V} {n : ℕ} :
    D.orientedEchromaticNumber ≤ n ↔ D.OrientedColorable n := by
  refine ⟨fun h ↦ ?_, OrientedColorable.orientedEchromaticNumber_le⟩
  obtain ⟨m, hm⟩ := orientedEchromaticNumber_ne_top_iff.mp
    (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  rw [hm.orientedEchromaticNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {k : ℕ | D.OrientedColorable k}) ⟨m, hm⟩).mono h

theorem orientedEchromaticNumber_eq_add_one_iff {D : Digraph V} {n : ℕ} :
    D.orientedEchromaticNumber = n + 1 ↔ D.OrientedColorable (n + 1) ∧ ¬ D.OrientedColorable n := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    orientedEchromaticNumber_le_iff_orientedColorable, ← Nat.cast_add_one,
    orientedEchromaticNumber_le_iff_orientedColorable]

theorem orientedColorable_orientedChromaticNumber_of_ne_top {D : Digraph V}
    (h : D.orientedEchromaticNumber ≠ ⊤) : D.OrientedColorable D.orientedChromaticNumber := by
  rw [← orientedEchromaticNumber_le_iff_orientedColorable, orientedChromaticNumber_def,
    ENat.natCast_toNat h]

theorem orientedEchromaticNumber_eq_top_of_not_isOriented {D : Digraph V} (h : ¬ D.IsOriented) :
    D.orientedEchromaticNumber = ⊤ :=
  by_contra fun hne ↦ h (orientedEchromaticNumber_ne_top_iff.mp hne).choose_spec.isOriented

theorem IsOriented.orientedEchromaticNumber_ne_top [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.orientedEchromaticNumber ≠ ⊤ :=
  orientedEchromaticNumber_ne_top_iff.mpr ⟨Nat.card V, orientedColorable_of_finite hD⟩

theorem IsOriented.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsOriented) :
    (D.orientedChromaticNumber : ℕ∞) = D.orientedEchromaticNumber :=
  ENat.natCast_toNat hD.orientedEchromaticNumber_ne_top

theorem IsOriented.orientedChromaticNumber_le_iff_orientedColorable [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {n : ℕ} : D.orientedChromaticNumber ≤ n ↔ D.OrientedColorable n := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    orientedEchromaticNumber_le_iff_orientedColorable]

theorem IsOriented.le_orientedChromaticNumber_iff_orientedColorable [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {k : ℕ} :
    k ≤ D.orientedChromaticNumber ↔ ∀ n : ℕ, D.OrientedColorable n → k ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    le_orientedEchromaticNumber_iff_orientedColorable]
  simp only [Nat.cast_le]

theorem IsOriented.orientedChromaticNumber_eq_add_one_iff [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {n : ℕ} :
    D.orientedChromaticNumber = n + 1 ↔ D.OrientedColorable (n + 1) ∧ ¬ D.OrientedColorable n := by
  rw [← Nat.cast_inj (R := ℕ∞), hD.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    Nat.cast_add_one, orientedEchromaticNumber_eq_add_one_iff]

theorem IsOriented.orientedColorable_orientedChromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.OrientedColorable D.orientedChromaticNumber :=
  orientedColorable_orientedChromaticNumber_of_ne_top hD.orientedEchromaticNumber_ne_top

theorem IsOriented.orientedChromaticNumber_le_card [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.orientedChromaticNumber ≤ Nat.card V :=
  hD.orientedChromaticNumber_le_iff_orientedColorable.mpr (orientedColorable_of_finite hD)

theorem orientedEchromaticNumber_le_of_hom {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Hom D₂) :
    D₁.orientedEchromaticNumber ≤ D₂.orientedEchromaticNumber :=
  le_orientedEchromaticNumber_iff_orientedColorable.mpr fun _ hn ↦
    orientedEchromaticNumber_le_iff_orientedColorable.mpr (hn.of_hom φ)

theorem IsOriented.orientedChromaticNumber_le_of_hom [Finite U] [Finite V] {D₁ : Digraph U}
    {D₂ : Digraph V} (h₁ : D₁.IsOriented) (h₂ : D₂.IsOriented) (φ : D₁.Hom D₂) :
    D₁.orientedChromaticNumber ≤ D₂.orientedChromaticNumber := by
  have hle := orientedEchromaticNumber_le_of_hom φ
  rwa [← h₁.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    ← h₂.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber, Nat.cast_le] at hle

@[gcongr] theorem orientedEchromaticNumber_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.orientedEchromaticNumber ≤ D₂.orientedEchromaticNumber :=
  orientedEchromaticNumber_le_of_hom ⟨_root_.id, fun huv ↦ h huv⟩

theorem IsOriented.orientedChromaticNumber_mono [Finite V] {D₁ D₂ : Digraph V}
    (h₂ : D₂.IsOriented) (hle : D₁ ≤ D₂) :
    D₁.orientedChromaticNumber ≤ D₂.orientedChromaticNumber :=
  (h₂.anti hle).orientedChromaticNumber_le_of_hom h₂ ⟨_root_.id, fun huv ↦ hle huv⟩

theorem orientedEchromaticNumber_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).orientedEchromaticNumber ≤ D.orientedEchromaticNumber :=
  orientedEchromaticNumber_le_of_hom ⟨Subtype.val, fun huv ↦ induce_adj.mp huv⟩

theorem IsOriented.orientedChromaticNumber_induce_le [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (S : Set V) :
    (D.induce S).orientedChromaticNumber ≤ D.orientedChromaticNumber :=
  (hD.induce S).orientedChromaticNumber_le_of_hom hD ⟨Subtype.val, fun huv ↦ induce_adj.mp huv⟩

theorem orientedEchromaticNumber_le_of_copy {D₁ : Digraph U} {D₂ : Digraph V} (f : D₁.Copy D₂) :
    D₁.orientedEchromaticNumber ≤ D₂.orientedEchromaticNumber :=
  orientedEchromaticNumber_le_of_hom f.toHom

theorem IsOriented.orientedChromaticNumber_le_of_copy [Finite U] [Finite V] {D₁ : Digraph U}
    {D₂ : Digraph V} (h₁ : D₁.IsOriented) (h₂ : D₂.IsOriented) (f : D₁.Copy D₂) :
    D₁.orientedChromaticNumber ≤ D₂.orientedChromaticNumber :=
  h₁.orientedChromaticNumber_le_of_hom h₂ f.toHom

theorem Iso.orientedEchromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.orientedEchromaticNumber = E.orientedEchromaticNumber := by
  simp only [orientedEchromaticNumber, Set.mem_ofPred_eq, φ.orientedColorable_iff]

theorem Iso.orientedChromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.orientedChromaticNumber = E.orientedChromaticNumber :=
  congrArg ENat.toNat φ.orientedEchromaticNumber_eq

@[simp] theorem orientedEchromaticNumber_reverse (D : Digraph V) :
    D.reverse.orientedEchromaticNumber = D.orientedEchromaticNumber := by
  simp only [orientedEchromaticNumber, Set.mem_ofPred_eq, orientedColorable_reverse_iff]

@[simp] theorem orientedChromaticNumber_reverse (D : Digraph V) :
    D.reverse.orientedChromaticNumber = D.orientedChromaticNumber :=
  congrArg ENat.toNat (orientedEchromaticNumber_reverse D)

@[simp] theorem orientedEchromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.orientedEchromaticNumber = 0 := nonpos_iff_eq_zero.mp <|
  (orientedEchromaticNumber_le_iff_orientedColorable (n := 0)).mpr
    (OrientedColorable.of_isEmpty D 0)

@[simp] theorem orientedChromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.orientedChromaticNumber = 0 := by simp [orientedChromaticNumber]

theorem orientedEchromaticNumber_bot [Nonempty V] : (⊥ : Digraph V).orientedEchromaticNumber = 1 :=
  (orientedEchromaticNumber_eq_add_one_iff (n := 0)).mpr
    ⟨orientedColorable_one_iff.mpr rfl, by simp⟩

theorem orientedChromaticNumber_bot [Nonempty V] : (⊥ : Digraph V).orientedChromaticNumber = 1 := by
  simp [orientedChromaticNumber, orientedEchromaticNumber_bot]

theorem echromaticNumber_le_orientedEchromaticNumber (D : Digraph V) :
    D.echromaticNumber ≤ D.orientedEchromaticNumber :=
  le_orientedEchromaticNumber_iff_orientedColorable.mpr fun _ hn ↦
    echromaticNumber_le_iff_acyclicColorable.mpr hn.acyclicColorable

theorem IsOriented.chromaticNumber_le_orientedChromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsOriented) : D.chromaticNumber ≤ D.orientedChromaticNumber := by
  have hle := echromaticNumber_le_orientedEchromaticNumber D
  rwa [← natCast_chromaticNumber_eq_echromaticNumber hD.isLoopless,
    ← hD.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber, Nat.cast_le] at hle

theorem chromaticNumber_toSimpleGraphInclusive_le_orientedEchromaticNumber (D : Digraph V) :
    D.toSimpleGraphInclusive.chromaticNumber ≤ D.orientedEchromaticNumber :=
  le_orientedEchromaticNumber_iff_orientedColorable.mpr fun _ hn ↦
    hn.colorable_toSimpleGraphInclusive.chromaticNumber_le

/-- Every tournament on a finite type `V` has oriented chromatic number `Fintype.card V`. -/
theorem IsTournament.orientedChromaticNumber_eq_card [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) : T.orientedChromaticNumber = Fintype.card V := by
  apply le_antisymm
  · simpa [Nat.card_eq_fintype_card] using hT.isOriented.orientedChromaticNumber_le_card
  · rw [hT.isOriented.le_orientedChromaticNumber_iff_orientedColorable]
    intro n ⟨c, hc⟩
    have hinj : Injective c := fun u v heq ↦ by_contra fun hne ↦
      (hT.adj_or_adj hne).elim (fun h ↦ hc.ne_of_adj h heq) (fun h ↦ hc.ne_of_adj h heq.symm)
    simpa using Fintype.card_le_of_injective c hinj

theorem IsTournament.orientedEchromaticNumber_eq_card [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) : T.orientedEchromaticNumber = Fintype.card V := by
  rw [← hT.isOriented.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    hT.orientedChromaticNumber_eq_card]

end OrientedColoring

/-! ### 2. Maximum Degree, Degeneracy, and Single-Arc Deletion Bounds -/

section MaxDegreeAndDeletion
variable {V W : Type*}

/-- Any non-empty digraph (`D ≠ ⊥`) has at least one directed arc. -/
theorem exists_adj_of_ne_bot {D : Digraph V} (h : D ≠ ⊥) : ∃ u v : V, D.Adj u v := by
  by_contra hnone
  push Not at hnone
  exact h (Digraph.ext (funext₂ fun u v ↦ propext (iff_of_false (hnone u v) id)))

/-- The maximum undirected degree `Δ(D)` of a finite digraph `D`, defined as
`D.toSimpleGraphInclusive.maxDegree`. -/
noncomputable def maxDegree [Fintype V] (D : Digraph V) : ℕ := by
  classical exact D.toSimpleGraphInclusive.maxDegree

lemma maxDegree_def [Fintype V] (D : Digraph V) :
    D.maxDegree =
      let _ : DecidableRel D.toSimpleGraphInclusive.Adj := Classical.decRel _
      D.toSimpleGraphInclusive.maxDegree := rfl

theorem maxDegree_eq_toSimpleGraphInclusive [Fintype V] (D : Digraph V)
    [DecidableRel D.toSimpleGraphInclusive.Adj] :
    D.maxDegree = D.toSimpleGraphInclusive.maxDegree := by
  rw [maxDegree_def]; dsimp only; convert rfl

theorem degree_toSimpleGraphInclusive_le_maxDegree [Fintype V] (D : Digraph V)
    [DecidableRel D.toSimpleGraphInclusive.Adj] (v : V) :
    D.toSimpleGraphInclusive.degree v ≤ D.maxDegree := by
  rw [maxDegree_eq_toSimpleGraphInclusive]; exact D.toSimpleGraphInclusive.degree_le_maxDegree v

theorem ncard_neighborSet_toSimpleGraphInclusive_le_maxDegree [Fintype V] (D : Digraph V) (v : V) :
    (D.toSimpleGraphInclusive.neighborSet v).ncard ≤ D.maxDegree := by
  classical rw [SimpleGraph.ncard_neighborSet]; exact D.degree_toSimpleGraphInclusive_le_maxDegree v

theorem maxDegree_le_of_forall_degree_le [Fintype V] (D : Digraph V)
    [DecidableRel D.toSimpleGraphInclusive.Adj] {k : ℕ}
    (h : ∀ v : V, D.toSimpleGraphInclusive.degree v ≤ k) : D.maxDegree ≤ k := by
  rw [maxDegree_eq_toSimpleGraphInclusive]
  exact D.toSimpleGraphInclusive.maxDegree_le_of_forall_degree_le k h

@[simp] theorem maxDegree_reverse [Fintype V] (D : Digraph V) :
    D.reverse.maxDegree = D.maxDegree := by
  classical simp only [maxDegree_eq_toSimpleGraphInclusive, toSimpleGraphInclusive_reverse]

@[gcongr] theorem maxDegree_mono [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.maxDegree ≤ D₂.maxDegree := by
  classical
  exact D₁.maxDegree_le_of_forall_degree_le fun v ↦
    (SimpleGraph.degree_le_of_le (v := v) (toSimpleGraphInclusive_mono h)).trans
      (D₂.degree_toSimpleGraphInclusive_le_maxDegree v)

@[simp] theorem maxDegree_bot [Fintype V] : (⊥ : Digraph V).maxDegree = 0 := by
  classical simp [maxDegree_eq_toSimpleGraphInclusive]

@[simp] theorem maxDegree_of_subsingleton [Fintype V] [Subsingleton V] (D : Digraph V) :
    D.maxDegree = 0 := by classical simp [maxDegree_eq_toSimpleGraphInclusive]

theorem maxDegree_eq_zero_iff [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.maxDegree = 0 ↔ D = ⊥ := by
  classical
  rw [maxDegree_eq_toSimpleGraphInclusive, SimpleGraph.maxDegree_eq_zero_iff]
  refine ⟨fun hbot ↦ Digraph.ext (funext₂ fun u v ↦ propext (iff_of_false (fun huv ↦ ?_) id)),
    by rintro rfl; simp⟩
  have hadj : D.toSimpleGraphInclusive.Adj u v := ⟨hD.ne_of_adj huv, .inl huv⟩
  rwa [hbot] at hadj

theorem maxDegree_pos_iff [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    0 < D.maxDegree ↔ D ≠ ⊥ := Nat.pos_iff_ne_zero.trans (not_congr (D.maxDegree_eq_zero_iff hD))

theorem IsOriented.maxDegree_pos_of_adj [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {u v : V} (huv : D.Adj u v) : 0 < D.maxDegree :=
  (D.maxDegree_pos_iff hD.isLoopless).mpr fun hbot ↦ by rw [hbot] at huv; exact huv

theorem Iso.maxDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.maxDegree = E.maxDegree := by
  classical
  let e : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv,
          φ.injective.ne_iff, φ.map_rel_iff] }
  refine le_antisymm (D.maxDegree_le_of_forall_degree_le fun v ↦ ?_)
    (E.maxDegree_le_of_forall_degree_le fun w ↦ ?_)
  · rw [← e.degree_eq v]; exact E.degree_toSimpleGraphInclusive_le_maxDegree (e v)
  · rw [← e.symm.degree_eq w]; exact D.degree_toSimpleGraphInclusive_le_maxDegree (e.symm w)

theorem IsOriented.outDegree_add_inDegree_eq_degree_toSimpleGraphInclusive [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) [DecidableRel D.toSimpleGraphInclusive.Adj] (v : V) :
    D.outDegree v + D.inDegree v = D.toSimpleGraphInclusive.degree v :=
  IsOrientationOf.outDegree_add_inDegree (isOrientationOf_iff.mpr ⟨hD, rfl⟩) v

/-- For a finite oriented digraph `D`, `D.outDegree v + D.inDegree v ≤ D.maxDegree`. -/
theorem IsOriented.outDegree_add_inDegree_le_maxDegree [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (v : V) : D.outDegree v + D.inDegree v ≤ D.maxDegree := by
  classical
  rw [hD.outDegree_add_inDegree_eq_degree_toSimpleGraphInclusive]
  exact D.degree_toSimpleGraphInclusive_le_maxDegree v

/-- For a finite oriented digraph `D`, `D.totalDegree v ≤ D.maxDegree`. -/
theorem IsOriented.totalDegree_le_maxDegree [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (v : V) : D.totalDegree v ≤ D.maxDegree := by
  rw [totalDegree_def]; exact hD.outDegree_add_inDegree_le_maxDegree v

/-- The degeneracy of `D.toSimpleGraphInclusive` is at most `D.maxDegree`. -/
theorem degeneracy_toSimpleGraphInclusive_le_maxDegree [Fintype V] (D : Digraph V) :
    D.toSimpleGraphInclusive.degeneracy ≤ D.maxDegree := by
  classical
  rw [maxDegree_eq_toSimpleGraphInclusive]
  exact SimpleGraph.degeneracy_le_maxDegree D.toSimpleGraphInclusive

/-- **Preconnected arc-deletion degeneracy drop**: if `D` is a finite oriented digraph with
preconnected inclusive underlying graph and `D.Adj u v`, then `(D.eraseArc u v)`'s inclusive
simple graph is `(D.maxDegree - 1)`-subgraph-degenerate. -/
theorem IsOriented.isSubgraphDegenerate_sub_one_eraseArc [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hconn : D.toSimpleGraphInclusive.Preconnected) {u v : V}
    (huv : D.Adj u v) : (D.eraseArc u v).toSimpleGraphInclusive.IsSubgraphDegenerate
      (D.maxDegree - 1) := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S _ hSne
  have hdrop : ∀ x ∈ S, ∀ y : V, D.toSimpleGraphInclusive.Adj x y →
      y ∉ {z ∈ S | (D.eraseArc u v).toSimpleGraphInclusive.Adj x z} →
      ({z ∈ S | (D.eraseArc u v).toSimpleGraphInclusive.Adj x z} : Set V).ncard ≤
        D.maxDegree - 1 := by
    intro x _ y hxy hy_not
    have hsub : insert y {z ∈ S | (D.eraseArc u v).toSimpleGraphInclusive.Adj x z} ⊆
        D.toSimpleGraphInclusive.neighborSet x := by
      rintro z (rfl | hz)
      exacts [hxy, toSimpleGraphInclusive_mono (D.eraseArc_le u v) hz.2]
    have hle : ({z ∈ S | (D.eraseArc u v).toSimpleGraphInclusive.Adj x z} : Set V).ncard + 1 ≤
        D.maxDegree := by
      rw [← Set.ncard_insert_of_notMem hy_not (Set.toFinite _)]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (D.ncard_neighborSet_toSimpleGraphInclusive_le_maxDegree x)
    omega
  by_cases huniv : S = Set.univ
  · refine ⟨u, huniv ▸ Set.mem_univ u, hdrop u (huniv ▸ Set.mem_univ u) v
      ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩ ?_⟩
    rintro ⟨-, ⟨-, h1 | h2⟩⟩
    exacts [h1.2 ⟨rfl, rfl⟩, hD huv h2.1]
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_notMem_of_preconnected hconn hSne huniv
    exact ⟨x, hx, hdrop x hx y ⟨fun heq ↦ hy (heq ▸ hx), hxy⟩ fun hmem ↦ hy hmem.1⟩

/-- Under the hypotheses of `IsOriented.isSubgraphDegenerate_sub_one_eraseArc`,
`(D.eraseArc u v).toSimpleGraphInclusive.degeneracy < D.maxDegree`. -/
theorem IsOriented.degeneracy_eraseArc_lt_maxDegree [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hconn : D.toSimpleGraphInclusive.Preconnected) {u v : V}
    (huv : D.Adj u v) : (D.eraseArc u v).toSimpleGraphInclusive.degeneracy < D.maxDegree := by
  have hle := (hD.isSubgraphDegenerate_sub_one_eraseArc hconn huv).degeneracy_le
  have hpos := hD.maxDegree_pos_of_adj huv
  omega

/-- **Single-arc deletion $+2$-color extension**: any oriented `k`-coloring of `D.eraseArc u v`
extends to an oriented `(k + 2)`-coloring of an oriented digraph `D`. -/
theorem orientedColorable_add_two_of_eraseArc {D : Digraph V} (hD : D.IsOriented) {u v : V}
    {k : ℕ} (hc : (D.eraseArc u v).OrientedColorable k) : D.OrientedColorable (k + 2) := by
  classical
  by_cases huv_eq : u = v
  · subst huv_eq
    have heq : D.eraseArc u u = D := by
      ext x y; simp only [eraseArc_adj, and_iff_left_iff_imp]
      rintro hadj ⟨rfl, rfl⟩; exact hD.isLoopless.not_adj_self _ hadj
    exact (heq ▸ hc).mono (Nat.le_add_right k 2)
  · obtain ⟨c, hc⟩ := hc
    let c' : V → Fin (k + 2) := fun w ↦
      if w = u then Fin.natAdd k 0 else if w = v then Fin.natAdd k 1 else Fin.castAdd 2 (c w)
    have h0 : ∀ w : V, c' w = Fin.natAdd k 0 ↔ w = u := fun w ↦ by
      by_cases hwu : w = u
      · simp [c', hwu]
      · by_cases hwv : w = v
        · simp [c', hwv, Fin.ext_iff]
        · simp only [c', hwu, hwv, ↓reduceIte, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
            iff_false]
          exact Nat.ne_of_lt (c w).isLt
    have h1 : ∀ w : V, c' w = Fin.natAdd k 1 ↔ w = v := fun w ↦ by
      by_cases hwu : w = u
      · subst hwu; simp [c', huv_eq, Fin.ext_iff]
      · by_cases hwv : w = v
        · subst hwv; simp [c', Ne.symm huv_eq]
        · simp only [c', hwu, hwv, ↓reduceIte, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
            iff_false]
          exact Nat.ne_of_lt (Nat.lt_succ_of_lt (c w).isLt)
    have hsame : ∀ {w₁ w₂ : V}, c' w₁ = c' w₂ → c w₁ = c w₂ := fun {w₁ w₂} heq ↦ by
      by_cases hw1u : w₁ = u
      · rw [hw1u, (h0 w₂).mp (heq.symm.trans ((h0 w₁).mpr hw1u))]
      · by_cases hw1v : w₁ = v
        · rw [hw1v, (h1 w₂).mp (heq.symm.trans ((h1 w₁).mpr hw1v))]
        · have hw2u : w₂ ≠ u := fun h ↦ hw1u ((h0 w₁).mp (heq.trans ((h0 w₂).mpr h)))
          have hw2v : w₂ ≠ v := fun h ↦ hw1v ((h1 w₁).mp (heq.trans ((h1 w₂).mpr h)))
          simpa [c', hw1u, hw1v, hw2u, hw2v, Fin.ext_iff] using heq
    refine ⟨c', ⟨fun a b hab heq ↦ ?_, fun a b x y hab hxy heq hbx ↦ ?_⟩⟩
    · have hne : a ≠ b := hD.isLoopless.ne_of_adj hab
      by_cases hau : a = u
      · exact hne (hau.trans ((h0 b).mp (heq.symm.trans ((h0 a).mpr hau))).symm)
      · by_cases hav : a = v
        · exact hne (hav.trans ((h1 b).mp (heq.symm.trans ((h1 a).mpr hav))).symm)
        · exact hc.ne_of_adj ⟨hab, fun h ↦ hau h.1⟩ (hsame heq)
    · have hab' : (D.eraseArc u v).Adj a b := ⟨hab, fun ⟨ha, hb⟩ ↦ by
        have hyu : y = u := (h0 y).mp (heq.symm.trans ((h0 a).mpr ha))
        have hxv : x = v := (h1 x).mp (hbx.symm.trans ((h1 b).mpr hb))
        subst ha; subst hb; subst hyu; subst hxv
        exact hD hab hxy⟩
      have hxy' : (D.eraseArc u v).Adj x y := ⟨hxy, fun ⟨hx, hy⟩ ↦ by
        have hav : a = v := (h1 a).mp (heq.trans ((h1 y).mpr hy))
        have hbu : b = u := (h0 b).mp (hbx.trans ((h0 x).mpr hx))
        subst hx; subst hy; subst hav; subst hbu
        exact hD hxy hab⟩
      exact hc.ne_of_adj_of_eq hab' hxy' (hsame heq) (hsame hbx)

theorem orientedEchromaticNumber_le_eraseArc_add_two {D : Digraph V} (hD : D.IsOriented)
    (u v : V) : D.orientedEchromaticNumber ≤ (D.eraseArc u v).orientedEchromaticNumber + 2 := by
  by_cases htop : (D.eraseArc u v).orientedEchromaticNumber = ⊤
  · simp [htop]
  · have hc := orientedColorable_orientedChromaticNumber_of_ne_top htop
    have hle : D.orientedEchromaticNumber ≤ ((D.eraseArc u v).orientedChromaticNumber + 2 : ℕ) :=
      (orientedColorable_add_two_of_eraseArc hD hc).orientedEchromaticNumber_le
    rwa [Nat.cast_add, orientedChromaticNumber_def, ENat.natCast_toNat htop] at hle

/-- Finite chromatic bound under single-arc deletion:
`D.orientedChromaticNumber ≤ (D.eraseArc u v).orientedChromaticNumber + 2`. -/
theorem IsOriented.orientedChromaticNumber_le_eraseArc_add_two [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (u v : V) :
    D.orientedChromaticNumber ≤ (D.eraseArc u v).orientedChromaticNumber + 2 := by
  have hle := orientedEchromaticNumber_le_eraseArc_add_two hD u v
  rw [← hD.natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    ← (hD.eraseArc u v).natCast_orientedChromaticNumber_eq_orientedEchromaticNumber,
    ← Nat.cast_ofNat (n := 2), ← Nat.cast_add, Nat.cast_le] at hle
  exact hle

end MaxDegreeAndDeletion

/-! ### 3. Concrete `[Nontrivial]` Oriented Boundary Witnesses -/

section Witnesses

/-- `cycTournamentFinThree` has `orientedChromaticNumber = 3`. -/
theorem orientedChromaticNumber_cycTournamentFinThree :
    cycTournamentFinThree.orientedChromaticNumber = 3 := by
  simpa using isTournament_cycTournamentFinThree.orientedChromaticNumber_eq_card

/-- Non-oriented vs oriented boundary witnesses on `Fin 2`: `(⊤ : Digraph (Fin 2)).loopless` is
loopless yet not oriented (hence `orientedEchromaticNumber = ⊤`), whereas `singleArc` is oriented
with `orientedChromaticNumber = 2`. -/
theorem exists_fin_two_orientedColoring_boundary_witnesses :
    ((⊤ : Digraph (Fin 2)).loopless.IsLoopless ∧
      ¬ (⊤ : Digraph (Fin 2)).loopless.IsOriented ∧
      (⊤ : Digraph (Fin 2)).loopless.orientedEchromaticNumber = ⊤) ∧
      (singleArc.IsOriented ∧ singleArc.orientedChromaticNumber = 2) := by
  have hnot_or : ¬ (⊤ : Digraph (Fin 2)).loopless.IsOriented :=
    fun h ↦ h ⟨trivial, Fin.zero_ne_one⟩ ⟨trivial, Fin.zero_ne_one.symm⟩
  have hsingle_2 : singleArc.OrientedColorable 2 :=
    orientedColorable_two_iff_forall_not_twoDipath.mpr fun u v w huv hvw ↦ by
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  have hsingle_not1 : ¬ singleArc.OrientedColorable 1 := by
    rw [orientedColorable_one_iff]
    intro h
    have h01 : singleArc.Adj 0 1 := by simp
    rwa [h] at h01
  exact ⟨⟨isLoopless_loopless ⊤, hnot_or,
    orientedEchromaticNumber_eq_top_of_not_isOriented hnot_or⟩,
    ⟨isOriented_singleArc,
      isOriented_singleArc.orientedChromaticNumber_eq_add_one_iff.mpr ⟨hsingle_2, hsingle_not1⟩⟩⟩

end Witnesses

end Digraph

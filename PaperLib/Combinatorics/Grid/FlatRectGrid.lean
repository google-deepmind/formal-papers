module

public import PaperLib.Combinatorics.Grid.RectGrid

/-!
# Row-Major Linear Indexing and Flattened Rectangular Grid Graphs

This module formalizes row-major linear indexing $\mathrm{Fin}\,m \times \mathrm{Fin}\,n
\simeq \mathrm{Fin}\,(m \cdot n)$ via `finProdFinEquiv` and transports adjacency, linear-offset
step characterizations, directional walk step balance, checkerboard $2$-coloring, bipartiteness,
connectedness, and exact shortest-path Manhattan distances to the flattened rectangular grid graph
$\Gamma^{\mathrm{flat}}_{m, n}$.

## Main declarations
- `Combinatorics.Grid.flatRectGridGraph`, `Combinatorics.Grid.rectGridIsoFlat`,
  `Combinatorics.Grid.flatRectGridGraph_adj_iff_div_mod`,
  `Combinatorics.Grid.flatRectGridGraph_adj_iff_offset`: the flattened rectangular grid graph on
  $\mathrm{Fin}\,(m \cdot n)$, its canonical row-major graph isomorphism with
  `Combinatorics.Grid.rectGridGraph`, and its quotient-remainder and linear-offset adjacency
  characterizations.
- `Combinatorics.Grid.IsFlatUpStep`, `Combinatorics.Grid.IsFlatDownStep`,
  `Combinatorics.Grid.IsFlatLeftStep`, `Combinatorics.Grid.IsFlatRightStep`,
  `Combinatorics.Grid.flatUpStepCount`, `Combinatorics.Grid.flatDownStepCount`,
  `Combinatorics.Grid.flatLeftStepCount`, `Combinatorics.Grid.flatRightStepCount`: flattened
  directional step predicates and walk step counters, linear-offset equivalences, displacement
  identities (`Combinatorics.Grid.div_add_flatDownStepCount_eq`,
  `Combinatorics.Grid.mod_add_flatRightStepCount_eq`,
  `Combinatorics.Grid.val_add_flat_stepCounts_eq`), and closed-walk balance and parity
  (`Combinatorics.Grid.flatUpStepCount_eq_flatDownStepCount_of_closed`,
  `Combinatorics.Grid.flatLeftStepCount_eq_flatRightStepCount_of_closed`,
  `Combinatorics.Grid.even_length_of_flat_closed_walk`).
- `Combinatorics.Grid.flatRectGridColoring`, `Combinatorics.Grid.isBipartite_flatRectGridGraph`,
  `Combinatorics.Grid.connected_flatRectGridGraph`, `Combinatorics.Grid.flatRectGridGraph_dist`,
  `Combinatorics.Grid.flatRectGridGraph_edist`: transported checkerboard $2$-coloring,
  bipartiteness, connectedness, and exact graph metric.

## References

* Viren Khandal, *Modeling the 15 Tile Puzzle Through the Lens of Group Theory*,
  arXiv:2112.11634 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Grid

section RowMajorFlattenedGrid

/-- The flattened $m \times n$ rectangular grid graph on row-major linear indices
$\mathrm{Fin}\,(m \cdot n)$, in which two linear indices $p$ and $q$ are adjacent if and only if
their row-major grid coordinates under `finProdFinEquiv` are
adjacent in `Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
def flatRectGridGraph (m n : ℕ) : SimpleGraph (Fin (m * n)) where
  Adj p q := (rectGridGraph m n).Adj (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (rectGridGraph m n).loopless.irrefl _ h⟩

/-- Definitional unfolding of `Combinatorics.Grid.flatRectGridGraph`. -/
lemma flatRectGridGraph_def (m n : ℕ) :
    flatRectGridGraph m n =
      { Adj := fun p q ↦
          (rectGridGraph m n).Adj (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ (rectGridGraph m n).loopless.irrefl _ h⟩ } := rfl

/-- Adjacency in `Combinatorics.Grid.flatRectGridGraph` is unit Manhattan distance between
row-major grid coordinates. -/
@[simp, grind =] lemma flatRectGridGraph_adj {m n : ℕ} {p q : Fin (m * n)} :
    (flatRectGridGraph m n).Adj p q ↔
      rectGridDist (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) = 1 := Iff.rfl

/- Global `DecidableRel` instance on `(flatRectGridGraph m n).Adj` is safe because it is keyed on
the irreducible project constant `flatRectGridGraph`. -/
/-- Adjacency in `Combinatorics.Grid.flatRectGridGraph` is decidable. -/
instance instDecidableRelFlatRectGridGraphAdj (m n : ℕ) :
    DecidableRel (flatRectGridGraph m n).Adj :=
  fun p q ↦ inferInstanceAs
    (Decidable ((rectGridGraph m n).Adj (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)))

/-- Canonical graph isomorphism $(u_1, u_2) \mapsto u_1 n + u_2$ between
`Combinatorics.Grid.rectGridGraph` $m$ $n$ and `Combinatorics.Grid.flatRectGridGraph` $m$ $n$ via
`finProdFinEquiv`. -/
def rectGridIsoFlat (m n : ℕ) : rectGridGraph m n ≃g flatRectGridGraph m n where
  toEquiv := finProdFinEquiv
  map_rel_iff' {u v} := by
    simp only [flatRectGridGraph_adj, Equiv.symm_apply_apply, rectGridGraph_adj]

/-- The underlying equivalence of `Combinatorics.Grid.rectGridIsoFlat` is `finProdFinEquiv`. -/
lemma rectGridIsoFlat_def (m n : ℕ) :
    (rectGridIsoFlat m n).toEquiv = finProdFinEquiv := rfl

/-- Forward action of `Combinatorics.Grid.rectGridIsoFlat`: row-major linear indexing
`finProdFinEquiv`. -/
@[simp, grind =] lemma rectGridIsoFlat_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridIsoFlat m n u = finProdFinEquiv u := rfl

/-- Inverse action of `Combinatorics.Grid.rectGridIsoFlat`: row-major coordinate decoding
`finProdFinEquiv.symm`. -/
@[simp, grind =] lemma rectGridIsoFlat_symm_apply {m n : ℕ} (p : Fin (m * n)) :
    (rectGridIsoFlat m n).symm p = finProdFinEquiv.symm p := rfl

/-- Row-major linear index formula for `Combinatorics.Grid.rectGridIsoFlat`:
$(u_1, u_2) \mapsto u_1 \cdot n + u_2$. -/
lemma val_rectGridIsoFlat_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridIsoFlat m n u : ℕ) = (u.1 : ℕ) * n + u.2 := by
  simp only [rectGridIsoFlat_apply, finProdFinEquiv_apply_val]; ring

/-- Row coordinate formula $\lfloor p / n \rfloor$ for the inverse of
`Combinatorics.Grid.rectGridIsoFlat`. -/
lemma fst_rectGridIsoFlat_symm_apply {m n : ℕ} (p : Fin (m * n)) :
    (((rectGridIsoFlat m n).symm p).1 : ℕ) = p.val / n := by
  simp only [rectGridIsoFlat_symm_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat]

/-- Column coordinate formula $p \bmod n$ for the inverse of
`Combinatorics.Grid.rectGridIsoFlat`. -/
lemma snd_rectGridIsoFlat_symm_apply {m n : ℕ} (p : Fin (m * n)) :
    (((rectGridIsoFlat m n).symm p).2 : ℕ) = p.val % n := by
  simp only [rectGridIsoFlat_symm_apply, finProdFinEquiv_symm_apply, Fin.coe_modNat]

/-- Quotient-remainder characterization of adjacency in `Combinatorics.Grid.flatRectGridGraph`. -/
lemma flatRectGridGraph_adj_iff_div_mod {m n : ℕ} {p q : Fin (m * n)} :
    (flatRectGridGraph m n).Adj p q ↔
      (p.val / n = q.val / n ∧ ((p.val % n) + 1 = q.val % n ∨ (q.val % n) + 1 = p.val % n)) ∨
        (p.val % n = q.val % n ∧ ((p.val / n) + 1 = q.val / n ∨ (q.val / n) + 1 = p.val / n)) := by
  rw [flatRectGridGraph_adj, rectGridDist_eq_one_iff]
  simp only [Fin.ext_iff, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]

private lemma pos_right_of_fin_mul {m n : ℕ} (p : Fin (m * n)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (Nat.not_lt_zero p.val (by simpa using p.isLt))
  · exact hn

private lemma offset_add_n_iff {m n : ℕ} (p q : Fin (m * n)) :
    (p.val / n + 1 = q.val / n ∧ q.val % n = p.val % n) ↔ p.val + n = q.val := by
  have hn : 0 < n := pos_right_of_fin_mul p
  have hp : n * (p.val / n) + p.val % n = p.val := Nat.div_add_mod p.val n
  have hq : n * (q.val / n) + q.val % n = q.val := Nat.div_add_mod q.val n
  constructor
  · rintro ⟨hdiv, hmod⟩
    have hmul : n * (q.val / n) = n * (p.val / n) + n := by rw [← hdiv, Nat.mul_add, Nat.mul_one]
    omega
  · intro hstep
    exact ⟨by rw [← hstep, Nat.add_div_right p.val hn], by rw [← hstep, Nat.add_mod_right]⟩

private lemma same_row_succ_iff {m n : ℕ} (p q : Fin (m * n)) :
    (q.val / n = p.val / n ∧ p.val % n + 1 = q.val % n) ↔
        p.val / n = q.val / n ∧ p.val + 1 = q.val := by
  have hp : n * (p.val / n) + p.val % n = p.val := Nat.div_add_mod p.val n
  have hq : n * (q.val / n) + q.val % n = q.val := Nat.div_add_mod q.val n
  constructor
  · rintro ⟨hdiv, hmod⟩
    refine ⟨hdiv.symm, ?_⟩
    rw [← hdiv] at hp; omega
  · rintro ⟨hdiv, h1⟩
    refine ⟨hdiv.symm, ?_⟩
    rw [hdiv] at hp; omega

/-- **Row-Major Linear-Offset Adjacency Theorem**: two indices $p, q \in \mathrm{Fin}\,(m \cdot n)$
are adjacent in `Combinatorics.Grid.flatRectGridGraph` $m$ $n$ if and only if either they lie in
the same row ($\lfloor p / n \rfloor = \lfloor q / n \rfloor$) and differ by $1$, or they differ by
$n$. -/
theorem flatRectGridGraph_adj_iff_offset {m n : ℕ} {p q : Fin (m * n)} :
    (flatRectGridGraph m n).Adj p q ↔
      (p.val / n = q.val / n ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨
        (p.val + n = q.val ∨ q.val + n = p.val) := by
  rw [flatRectGridGraph_adj_iff_div_mod]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨hd, h⟩ ↦ ⟨hd, h.imp
        (fun h1 ↦ ((same_row_succ_iff p q).mp ⟨hd.symm, h1⟩).2)
        (fun h2 ↦ ((same_row_succ_iff q p).mp ⟨hd, h2⟩).2)⟩,
      fun ⟨hd, h⟩ ↦ ⟨hd, h.imp
        (fun h1 ↦ ((same_row_succ_iff p q).mpr ⟨hd, h1⟩).2)
        (fun h2 ↦ ((same_row_succ_iff q p).mpr ⟨hd.symm, h2⟩).2)⟩⟩
  · exact ⟨fun ⟨hm, h⟩ ↦ h.imp
        (fun h1 ↦ (offset_add_n_iff p q).mp ⟨h1, hm.symm⟩)
        (fun h2 ↦ (offset_add_n_iff q p).mp ⟨h2, hm⟩),
      fun h ↦ h.elim
        (fun h1 ↦ let ⟨hd, hm⟩ := (offset_add_n_iff p q).mpr h1; ⟨hm.symm, Or.inl hd⟩)
        (fun h2 ↦ let ⟨hd, hm⟩ := (offset_add_n_iff q p).mpr h2; ⟨hm, Or.inr hd⟩)⟩

/-- Upward step predicate on row-major linear indices $\mathrm{Fin}\,(m \cdot n)$. -/
def IsFlatUpStep {m n : ℕ} (p q : Fin (m * n)) : Prop :=
  IsUpStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)

/-- Downward step predicate on row-major linear indices $\mathrm{Fin}\,(m \cdot n)$. -/
def IsFlatDownStep {m n : ℕ} (p q : Fin (m * n)) : Prop :=
  IsDownStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)

/-- Leftward step predicate on row-major linear indices $\mathrm{Fin}\,(m \cdot n)$. -/
def IsFlatLeftStep {m n : ℕ} (p q : Fin (m * n)) : Prop :=
  IsLeftStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)

/-- Rightward step predicate on row-major linear indices $\mathrm{Fin}\,(m \cdot n)$. -/
def IsFlatRightStep {m n : ℕ} (p q : Fin (m * n)) : Prop :=
  IsRightStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)

/-- Characterization of `Combinatorics.Grid.IsFlatUpStep` via `Combinatorics.Grid.IsUpStep` on
row-major coordinates. -/
@[simp, grind =] lemma isFlatUpStep_iff {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatUpStep p q ↔ IsUpStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := Iff.rfl

/-- Characterization of `Combinatorics.Grid.IsFlatDownStep` via `Combinatorics.Grid.IsDownStep`
on row-major coordinates. -/
@[simp, grind =] lemma isFlatDownStep_iff {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatDownStep p q ↔ IsDownStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := Iff.rfl

/-- Characterization of `Combinatorics.Grid.IsFlatLeftStep` via `Combinatorics.Grid.IsLeftStep`
on row-major coordinates. -/
@[simp, grind =] lemma isFlatLeftStep_iff {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatLeftStep p q ↔ IsLeftStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := Iff.rfl

/-- Characterization of `Combinatorics.Grid.IsFlatRightStep` via `Combinatorics.Grid.IsRightStep`
on row-major coordinates. -/
@[simp, grind =] lemma isFlatRightStep_iff {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatRightStep p q ↔ IsRightStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := Iff.rfl

/- Global `Decidable` instances on flattened directional step predicates are safe because each is
keyed on its dedicated irreducible predicate in `Combinatorics.Grid`. -/
/-- Decidability of `Combinatorics.Grid.IsFlatUpStep`. -/
instance instDecidableIsFlatUpStep {m n : ℕ} (p q : Fin (m * n)) : Decidable (IsFlatUpStep p q) :=
  inferInstanceAs (Decidable (IsUpStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)))

/-- Decidability of `Combinatorics.Grid.IsFlatDownStep`. -/
instance instDecidableIsFlatDownStep {m n : ℕ} (p q : Fin (m * n)) :
    Decidable (IsFlatDownStep p q) :=
  inferInstanceAs (Decidable (IsDownStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)))

/-- Decidability of `Combinatorics.Grid.IsFlatLeftStep`. -/
instance instDecidableIsFlatLeftStep {m n : ℕ} (p q : Fin (m * n)) :
    Decidable (IsFlatLeftStep p q) :=
  inferInstanceAs (Decidable (IsLeftStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)))

/-- Decidability of `Combinatorics.Grid.IsFlatRightStep`. -/
instance instDecidableIsFlatRightStep {m n : ℕ} (p q : Fin (m * n)) :
    Decidable (IsFlatRightStep p q) :=
  inferInstanceAs (Decidable (IsRightStep (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)))

/-- In row-major indexing, $(p, q)$ is an upward step if and only if $q + n = p$. -/
lemma isFlatUpStep_iff_offset {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatUpStep p q ↔ q.val + n = p.val := by
  simpa [isFlatUpStep_iff, isUpStep_iff, Fin.ext_iff, finProdFinEquiv_symm_apply, Fin.coe_divNat,
    Fin.coe_modNat, eq_comm] using offset_add_n_iff q p

/-- In row-major indexing, $(p, q)$ is a downward step if and only if $p + n = q$. -/
lemma isFlatDownStep_iff_offset {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatDownStep p q ↔ p.val + n = q.val := by
  simpa [isFlatDownStep_iff, isDownStep_iff, Fin.ext_iff, finProdFinEquiv_symm_apply,
    Fin.coe_divNat, Fin.coe_modNat] using offset_add_n_iff p q

/-- In row-major indexing, $(p, q)$ is a leftward step if and only if $\lfloor p / n \rfloor =
\lfloor q / n \rfloor$ and $q + 1 = p$. -/
lemma isFlatLeftStep_iff_offset {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatLeftStep p q ↔ p.val / n = q.val / n ∧ q.val + 1 = p.val := by
  simpa [isFlatLeftStep_iff, isLeftStep_iff, Fin.ext_iff, finProdFinEquiv_symm_apply,
    Fin.coe_divNat, Fin.coe_modNat, eq_comm] using same_row_succ_iff q p

/-- In row-major indexing, $(p, q)$ is a rightward step if and only if $\lfloor p / n \rfloor =
\lfloor q / n \rfloor$ and $p + 1 = q$. -/
lemma isFlatRightStep_iff_offset {m n : ℕ} {p q : Fin (m * n)} :
    IsFlatRightStep p q ↔ p.val / n = q.val / n ∧ p.val + 1 = q.val := by
  simpa [isFlatRightStep_iff, isRightStep_iff, Fin.ext_iff, finProdFinEquiv_symm_apply,
    Fin.coe_divNat, Fin.coe_modNat] using same_row_succ_iff p q

/-- Adjacency in `Combinatorics.Grid.flatRectGridGraph` partitions into flattened upward, downward,
leftward, and rightward steps. -/
theorem flatRectGridGraph_adj_step {m n : ℕ} {p q : Fin (m * n)} :
    (flatRectGridGraph m n).Adj p q ↔
      IsFlatUpStep p q ∨ IsFlatDownStep p q ∨ IsFlatLeftStep p q ∨ IsFlatRightStep p q :=
  rectGridGraph_adj_iff_step

/-- Number of upward steps along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
def flatUpStepCount {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) : ℕ :=
  upStepCount (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Number of downward steps along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
def flatDownStepCount {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) : ℕ :=
  downStepCount (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Number of leftward steps along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
def flatLeftStepCount {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) : ℕ :=
  leftStepCount (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Number of rightward steps along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
def flatRightStepCount {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) : ℕ :=
  rightStepCount (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Definitional unfolding of `Combinatorics.Grid.flatUpStepCount`. -/
lemma flatUpStepCount_def {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) :
    flatUpStepCount w = upStepCount (w.map (rectGridIsoFlat m n).symm.toHom) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.flatDownStepCount`. -/
lemma flatDownStepCount_def {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) :
    flatDownStepCount w = downStepCount (w.map (rectGridIsoFlat m n).symm.toHom) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.flatLeftStepCount`. -/
lemma flatLeftStepCount_def {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) :
    flatLeftStepCount w = leftStepCount (w.map (rectGridIsoFlat m n).symm.toHom) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.flatRightStepCount`. -/
lemma flatRightStepCount_def {m n : ℕ} {p q : Fin (m * n)} (w : (flatRectGridGraph m n).Walk p q) :
    flatRightStepCount w = rightStepCount (w.map (rectGridIsoFlat m n).symm.toHom) := rfl

/-- The empty walk in `Combinatorics.Grid.flatRectGridGraph` has zero upward steps. -/
@[simp, grind =] lemma flatUpStepCount_nil {m n : ℕ} (p : Fin (m * n)) :
    flatUpStepCount (.nil : (flatRectGridGraph m n).Walk p p) = 0 := rfl

/-- The empty walk in `Combinatorics.Grid.flatRectGridGraph` has zero downward steps. -/
@[simp, grind =] lemma flatDownStepCount_nil {m n : ℕ} (p : Fin (m * n)) :
    flatDownStepCount (.nil : (flatRectGridGraph m n).Walk p p) = 0 := rfl

/-- The empty walk in `Combinatorics.Grid.flatRectGridGraph` has zero leftward steps. -/
@[simp, grind =] lemma flatLeftStepCount_nil {m n : ℕ} (p : Fin (m * n)) :
    flatLeftStepCount (.nil : (flatRectGridGraph m n).Walk p p) = 0 := rfl

/-- The empty walk in `Combinatorics.Grid.flatRectGridGraph` has zero rightward steps. -/
@[simp, grind =] lemma flatRightStepCount_nil {m n : ℕ} (p : Fin (m * n)) :
    flatRightStepCount (.nil : (flatRectGridGraph m n).Walk p p) = 0 := rfl

/-- Step-cons recursion for `Combinatorics.Grid.flatUpStepCount`. -/
@[simp, grind =] lemma flatUpStepCount_cons {m n : ℕ} {p r q : Fin (m * n)}
    (h : (flatRectGridGraph m n).Adj p r) (w : (flatRectGridGraph m n).Walk r q) :
    flatUpStepCount (.cons h w) = (if IsFlatUpStep p r then 1 else 0) + flatUpStepCount w := by
  rw [flatUpStepCount_def, SimpleGraph.Walk.map_cons, upStepCount_cons]; rfl

/-- Step-cons recursion for `Combinatorics.Grid.flatDownStepCount`. -/
@[simp, grind =] lemma flatDownStepCount_cons {m n : ℕ} {p r q : Fin (m * n)}
    (h : (flatRectGridGraph m n).Adj p r) (w : (flatRectGridGraph m n).Walk r q) :
    flatDownStepCount (.cons h w) =
      (if IsFlatDownStep p r then 1 else 0) + flatDownStepCount w := by
  rw [flatDownStepCount_def, SimpleGraph.Walk.map_cons, downStepCount_cons]; rfl

/-- Step-cons recursion for `Combinatorics.Grid.flatLeftStepCount`. -/
@[simp, grind =] lemma flatLeftStepCount_cons {m n : ℕ} {p r q : Fin (m * n)}
    (h : (flatRectGridGraph m n).Adj p r) (w : (flatRectGridGraph m n).Walk r q) :
    flatLeftStepCount (.cons h w) =
      (if IsFlatLeftStep p r then 1 else 0) + flatLeftStepCount w := by
  rw [flatLeftStepCount_def, SimpleGraph.Walk.map_cons, leftStepCount_cons]; rfl

/-- Step-cons recursion for `Combinatorics.Grid.flatRightStepCount`. -/
@[simp, grind =] lemma flatRightStepCount_cons {m n : ℕ} {p r q : Fin (m * n)}
    (h : (flatRectGridGraph m n).Adj p r) (w : (flatRectGridGraph m n).Walk r q) :
    flatRightStepCount (.cons h w) =
      (if IsFlatRightStep p r then 1 else 0) + flatRightStepCount w := by
  rw [flatRightStepCount_def, SimpleGraph.Walk.map_cons, rightStepCount_cons]; rfl

/-- Additivity of `Combinatorics.Grid.flatUpStepCount` under walk concatenation. -/
@[simp, grind =] lemma flatUpStepCount_append {m n : ℕ} {p q r : Fin (m * n)}
    (w₁ : (flatRectGridGraph m n).Walk p q) (w₂ : (flatRectGridGraph m n).Walk q r) :
    flatUpStepCount (w₁.append w₂) = flatUpStepCount w₁ + flatUpStepCount w₂ := by
  rw [flatUpStepCount_def, SimpleGraph.Walk.map_append, upStepCount_append]; rfl

/-- Additivity of `Combinatorics.Grid.flatDownStepCount` under walk concatenation. -/
@[simp, grind =] lemma flatDownStepCount_append {m n : ℕ} {p q r : Fin (m * n)}
    (w₁ : (flatRectGridGraph m n).Walk p q) (w₂ : (flatRectGridGraph m n).Walk q r) :
    flatDownStepCount (w₁.append w₂) = flatDownStepCount w₁ + flatDownStepCount w₂ := by
  rw [flatDownStepCount_def, SimpleGraph.Walk.map_append, downStepCount_append]; rfl

/-- Additivity of `Combinatorics.Grid.flatLeftStepCount` under walk concatenation. -/
@[simp, grind =] lemma flatLeftStepCount_append {m n : ℕ} {p q r : Fin (m * n)}
    (w₁ : (flatRectGridGraph m n).Walk p q) (w₂ : (flatRectGridGraph m n).Walk q r) :
    flatLeftStepCount (w₁.append w₂) = flatLeftStepCount w₁ + flatLeftStepCount w₂ := by
  rw [flatLeftStepCount_def, SimpleGraph.Walk.map_append, leftStepCount_append]; rfl

/-- Additivity of `Combinatorics.Grid.flatRightStepCount` under walk concatenation. -/
@[simp, grind =] lemma flatRightStepCount_append {m n : ℕ} {p q r : Fin (m * n)}
    (w₁ : (flatRectGridGraph m n).Walk p q) (w₂ : (flatRectGridGraph m n).Walk q r) :
    flatRightStepCount (w₁.append w₂) = flatRightStepCount w₁ + flatRightStepCount w₂ := by
  rw [flatRightStepCount_def, SimpleGraph.Walk.map_append, rightStepCount_append]; rfl

/-- Invariance of `Combinatorics.Grid.flatUpStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma flatUpStepCount_copy {m n : ℕ} {p q p' q' : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) (hp : p = p') (hq : q = q') :
    flatUpStepCount (w.copy hp hq) = flatUpStepCount w := by subst hp hq; rfl

/-- Invariance of `Combinatorics.Grid.flatDownStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma flatDownStepCount_copy {m n : ℕ} {p q p' q' : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) (hp : p = p') (hq : q = q') :
    flatDownStepCount (w.copy hp hq) = flatDownStepCount w := by subst hp hq; rfl

/-- Invariance of `Combinatorics.Grid.flatLeftStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma flatLeftStepCount_copy {m n : ℕ} {p q p' q' : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) (hp : p = p') (hq : q = q') :
    flatLeftStepCount (w.copy hp hq) = flatLeftStepCount w := by subst hp hq; rfl

/-- Invariance of `Combinatorics.Grid.flatRightStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma flatRightStepCount_copy {m n : ℕ} {p q p' q' : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) (hp : p = p') (hq : q = q') :
    flatRightStepCount (w.copy hp hq) = flatRightStepCount w := by subst hp hq; rfl

private lemma walk_map_reverse_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (w : G.Walk u v) :
    w.reverse.map f = (w.map f).reverse := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    simp only [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.map_append,
      SimpleGraph.Walk.map_cons, SimpleGraph.Walk.map_nil, ih]

/-- Reversing a walk turns flattened downward steps into upward steps. -/
@[simp, grind =] lemma flatUpStepCount_reverse {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    flatUpStepCount w.reverse = flatDownStepCount w := by
  rw [flatUpStepCount_def, walk_map_reverse_eq, upStepCount_reverse]; rfl

/-- Reversing a walk turns flattened upward steps into downward steps. -/
@[simp, grind =] lemma flatDownStepCount_reverse {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    flatDownStepCount w.reverse = flatUpStepCount w := by
  rw [flatDownStepCount_def, walk_map_reverse_eq, downStepCount_reverse]; rfl

/-- Reversing a walk turns flattened rightward steps into leftward steps. -/
@[simp, grind =] lemma flatLeftStepCount_reverse {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    flatLeftStepCount w.reverse = flatRightStepCount w := by
  rw [flatLeftStepCount_def, walk_map_reverse_eq, leftStepCount_reverse]; rfl

/-- Reversing a walk turns flattened leftward steps into rightward steps. -/
@[simp, grind =] lemma flatRightStepCount_reverse {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    flatRightStepCount w.reverse = flatLeftStepCount w := by
  rw [flatRightStepCount_def, walk_map_reverse_eq, rightStepCount_reverse]; rfl

/-- Walk length decomposition into directional step counts on
`Combinatorics.Grid.flatRectGridGraph`. -/
theorem flat_walk_length_eq_stepCounts {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    w.length =
      flatUpStepCount w + flatDownStepCount w + flatLeftStepCount w + flatRightStepCount w := by
  have h := walk_length_eq_stepCounts (w.map (rectGridIsoFlat m n).symm.toHom)
  rwa [SimpleGraph.Walk.length_map] at h

/-- Row-quotient displacement along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
theorem div_add_flatDownStepCount_eq {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    p.val / n + flatDownStepCount w = q.val / n + flatUpStepCount w := by
  simpa [flatDownStepCount_def, flatUpStepCount_def, fst_rectGridIsoFlat_symm_apply] using
    fst_add_downStepCount_eq (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Column-remainder displacement along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
theorem mod_add_flatRightStepCount_eq {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    p.val % n + flatRightStepCount w = q.val % n + flatLeftStepCount w := by
  simpa [flatRightStepCount_def, flatLeftStepCount_def, snd_rectGridIsoFlat_symm_apply] using
    snd_add_rightStepCount_eq (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Row-major linear index displacement along a walk in `Combinatorics.Grid.flatRectGridGraph`. -/
theorem val_add_flat_stepCounts_eq {m n : ℕ} {p q : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p q) :
    p.val + n * flatDownStepCount w + flatRightStepCount w =
      q.val + n * flatUpStepCount w + flatLeftStepCount w := by
  have hp : n * (p.val / n) + p.val % n = p.val := Nat.div_add_mod p.val n
  have hq : n * (q.val / n) + q.val % n = q.val := Nat.div_add_mod q.val n
  have hdiv := congrArg (n * ·) (div_add_flatDownStepCount_eq w)
  have hmod := mod_add_flatRightStepCount_eq w
  rw [Nat.mul_add, Nat.mul_add] at hdiv
  omega

/-- Closed walks in `Combinatorics.Grid.flatRectGridGraph` take equal numbers of upward and
downward steps. -/
theorem flatUpStepCount_eq_flatDownStepCount_of_closed {m n : ℕ} {p : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p p) :
    flatUpStepCount w = flatDownStepCount w :=
  upStepCount_eq_downStepCount_of_closed (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Closed walks in `Combinatorics.Grid.flatRectGridGraph` take equal numbers of leftward and
rightward steps. -/
theorem flatLeftStepCount_eq_flatRightStepCount_of_closed {m n : ℕ} {p : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p p) :
    flatLeftStepCount w = flatRightStepCount w :=
  leftStepCount_eq_rightStepCount_of_closed (w.map (rectGridIsoFlat m n).symm.toHom)

/-- Every closed walk $w$ in `Combinatorics.Grid.flatRectGridGraph` has length
$2 (\mathrm{flatUpStepCount}(w) + \mathrm{flatLeftStepCount}(w))$. -/
theorem flat_closed_walk_length_eq_two_mul {m n : ℕ} {p : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p p) :
    w.length = 2 * (flatUpStepCount w + flatLeftStepCount w) := by
  have h := closed_walk_length_eq_two_mul (w.map (rectGridIsoFlat m n).symm.toHom)
  rwa [SimpleGraph.Walk.length_map] at h

/-- Every closed walk in `Combinatorics.Grid.flatRectGridGraph` has even length. -/
theorem even_length_of_flat_closed_walk {m n : ℕ} {p : Fin (m * n)}
    (w : (flatRectGridGraph m n).Walk p p) :
    Even w.length :=
  ⟨flatUpStepCount w + flatLeftStepCount w, by rw [flat_closed_walk_length_eq_two_mul, two_mul]⟩

/-- Proper $2$-coloring of `Combinatorics.Grid.flatRectGridGraph` transported from
`Combinatorics.Grid.rectGridColoring` along `Combinatorics.Grid.rectGridIsoFlat`. -/
def flatRectGridColoring (m n : ℕ) : (flatRectGridGraph m n).Coloring (Fin 2) :=
  (rectGridColoring m n).comp (rectGridIsoFlat m n).symm.toHom

/-- Definitional unfolding of `Combinatorics.Grid.flatRectGridColoring`. -/
lemma flatRectGridColoring_def (m n : ℕ) :
    flatRectGridColoring m n =
      (rectGridColoring m n).comp (rectGridIsoFlat m n).symm.toHom := rfl

/-- Evaluation of `Combinatorics.Grid.flatRectGridColoring` at a linear index $p$. -/
@[simp, grind =] lemma flatRectGridColoring_apply {m n : ℕ} (p : Fin (m * n)) :
    flatRectGridColoring m n p = rectGridParity (finProdFinEquiv.symm p) := rfl

/-- Every flattened rectangular grid graph `Combinatorics.Grid.flatRectGridGraph` is bipartite. -/
theorem isBipartite_flatRectGridGraph (m n : ℕ) : (flatRectGridGraph m n).IsBipartite :=
  ⟨flatRectGridColoring m n⟩

/-- `Combinatorics.Grid.flatRectGridGraph` $m$ $n$ is preconnected for all $m, n \in \mathbb{N}$. -/
theorem preconnected_flatRectGridGraph (m n : ℕ) : (flatRectGridGraph m n).Preconnected := by
  intro p q
  obtain ⟨w⟩ := reachable_rectGridGraph (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
  exact ⟨(w.map (rectGridIsoFlat m n).toHom).copy
    (finProdFinEquiv.apply_symm_apply p) (finProdFinEquiv.apply_symm_apply q)⟩

/-- For nonempty dimensions ($m, n \ge 1$), `Combinatorics.Grid.flatRectGridGraph`
$m$ $n$ is connected. -/
theorem connected_flatRectGridGraph {m n : ℕ} [NeZero m] [NeZero n] :
    (flatRectGridGraph m n).Connected :=
  (rectGridIsoFlat m n).connected_iff.mp connected_rectGridGraph

/-- Explicit positivity form of `Combinatorics.Grid.connected_flatRectGridGraph`. -/
theorem connected_flatRectGridGraph_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (flatRectGridGraph m n).Connected := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact connected_flatRectGridGraph

/-- Exact shortest-path distance in `Combinatorics.Grid.flatRectGridGraph`. -/
@[simp, grind =] theorem flatRectGridGraph_dist {m n : ℕ} (p q : Fin (m * n)) :
    (flatRectGridGraph m n).dist p q =
      rectGridDist (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (reachable_rectGridGraph (finProdFinEquiv.symm p)
      (finProdFinEquiv.symm q)).exists_walk_length_eq_dist
    have hp : (rectGridIsoFlat m n).toHom (finProdFinEquiv.symm p) = p :=
      finProdFinEquiv.apply_symm_apply p
    have hq : (rectGridIsoFlat m n).toHom (finProdFinEquiv.symm q) = q :=
      finProdFinEquiv.apply_symm_apply q
    let wf : (flatRectGridGraph m n).Walk p q :=
      (w.map (rectGridIsoFlat m n).toHom).copy hp hq
    calc (flatRectGridGraph m n).dist p q ≤ wf.length := SimpleGraph.dist_le wf
      _ = w.length :=
        ((w.map (rectGridIsoFlat m n).toHom).length_copy hp hq).trans (w.length_map _)
      _ = rectGridDist (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := by
        rw [hw, rectGridGraph_dist]
  · obtain ⟨wf, hwf⟩ := (preconnected_flatRectGridGraph m n p q).exists_walk_length_eq_dist
    let w := wf.map (rectGridIsoFlat m n).symm.toHom
    calc rectGridDist (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
        ≤ w.length := rectGridDist_le_walk_length w
      _ = wf.length := SimpleGraph.Walk.length_map _ _
      _ = (flatRectGridGraph m n).dist p q := hwf

/-- Exact extended shortest-path distance in `Combinatorics.Grid.flatRectGridGraph`. -/
@[simp, grind =] theorem flatRectGridGraph_edist {m n : ℕ} (p q : Fin (m * n)) :
    (flatRectGridGraph m n).edist p q =
      rectGridDist (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := by
  rw [← (preconnected_flatRectGridGraph m n p q).coe_dist_eq_edist, flatRectGridGraph_dist]


end RowMajorFlattenedGrid

section ConcreteWitnesses

/-- Concrete positive witness of distinct adjacent indices in
`Combinatorics.Grid.flatRectGridGraph` $4$ $4$. -/
lemma exists_ne_flatRectGridGraph_adj :
    ∃ p q : Fin (4 * 4), p ≠ q ∧ (flatRectGridGraph 4 4).Adj p q :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by rw [flatRectGridGraph_adj_iff_offset]; decide⟩

/-- Concrete non-tautology witness of distinct non-adjacent indices in
`Combinatorics.Grid.flatRectGridGraph` $4$ $4$ (including row-wrap boundary indices $3$ and $4$). -/
lemma exists_ne_not_flatRectGridGraph_adj :
    ∃ p q : Fin (4 * 4), p ≠ q ∧ ¬ (flatRectGridGraph 4 4).Adj p q :=
  ⟨⟨3, by omega⟩, ⟨4, by omega⟩, by decide, by rw [flatRectGridGraph_adj_iff_offset]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsFlatUpStep` on the flattened $4 \times 4$
grid. -/
lemma exists_ne_isFlatUpStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ IsFlatUpStep p q :=
  ⟨⟨4, by omega⟩, ⟨0, by omega⟩, by decide, isFlatUpStep_iff_offset.mpr rfl⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsFlatUpStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_not_isFlatUpStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ ¬ IsFlatUpStep p q :=
  ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by decide, by rw [isFlatUpStep_iff_offset]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsFlatDownStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_isFlatDownStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ IsFlatDownStep p q :=
  ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by decide, isFlatDownStep_iff_offset.mpr rfl⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsFlatDownStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_not_isFlatDownStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ ¬ IsFlatDownStep p q :=
  ⟨⟨4, by omega⟩, ⟨0, by omega⟩, by decide, by rw [isFlatDownStep_iff_offset]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsFlatLeftStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_isFlatLeftStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ IsFlatLeftStep p q :=
  ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by decide, by rw [isFlatLeftStep_iff_offset]; decide⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsFlatLeftStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_not_isFlatLeftStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ ¬ IsFlatLeftStep p q :=
  ⟨⟨4, by omega⟩, ⟨3, by omega⟩, by decide, by rw [isFlatLeftStep_iff_offset]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsFlatRightStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_isFlatRightStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ IsFlatRightStep p q :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by rw [isFlatRightStep_iff_offset]; decide⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsFlatRightStep` on the flattened
$4 \times 4$ grid. -/
lemma exists_ne_not_isFlatRightStep : ∃ p q : Fin (4 * 4), p ≠ q ∧ ¬ IsFlatRightStep p q :=
  ⟨⟨3, by omega⟩, ⟨4, by omega⟩, by decide, by rw [isFlatRightStep_iff_offset]; decide⟩

/-- Opposite corner indices $0$ and $15$ in `Combinatorics.Grid.flatRectGridGraph` $4$ $4$ have
shortest-path distance $6$. -/
lemma flatRectGridGraph_dist_corner_four :
    (flatRectGridGraph 4 4).dist ⟨0, by omega⟩ ⟨15, by omega⟩ = 6 := by
  rw [flatRectGridGraph_dist, rectGridDist_def]
  simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
  decide

end ConcreteWitnesses

end Combinatorics.Grid
